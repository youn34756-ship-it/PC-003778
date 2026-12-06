import Geometry
import MobiusCore
import ShiftBridge

open scoped BigOperators
open PhysicsCommons.PC003778
open PC3778Geometry PC3778Shift

namespace PC3778Anchor

variable {I J A : Type*} [Fintype I] [Fintype J] [Fintype A]
  [DecidableEq I] [DecidableEq J] [DecidableEq A]

def support (e : J ↪ I) : Finset I := Finset.univ.map e

theorem mem_support (e : J ↪ I) (i : I) :
    i ∈ support e ↔ i ∈ Set.range e := by
  classical
  simp [support, Finset.mem_map, Set.mem_range]

def incl (S : Finset I) : ↥S ↪ I := ⟨Subtype.val, Subtype.val_injective⟩

noncomputable def subEmb (e : J ↪ I) (S : Finset I) (h : S ⊆ support e) : ↥S ↪ J := by
  classical
  let f : ↥S → J := fun i => Classical.choose ((mem_support e i.val).mp (h i.property))
  have hf (i : ↥S) : e (f i) = i.val :=
    Classical.choose_spec ((mem_support e i.val).mp (h i.property))
  refine ⟨f, ?_⟩
  intro i j hij
  apply Subtype.ext
  rw [← hf i, ← hf j, hij]

@[simp] theorem subEmb_apply (e : J ↪ I) (S : Finset I) (h : S ⊆ support e)
    (i : ↥S) : e (subEmb e S h i) = i.val := by
  classical
  exact Classical.choose_spec ((mem_support e i.val).mp (h i.property))

theorem subEmb_trans (e : J ↪ I) (S : Finset I) (h : S ⊆ support e) :
    (subEmb e S h).trans e = incl S := by
  ext i
  exact subEmb_apply e S h i

def anchor (c : A) (u : I → A) (T : Finset I) : I → A :=
  fun i => if i ∈ T then u i else c

def extend (c : A) (S : Finset I) (w : ↥S → A) : I → A :=
  fun i => if h : i ∈ S then w ⟨i, h⟩ else c

theorem anchor_extend (c : A) (u : I → A) (S T : Finset I) (h : T ⊆ S) :
    anchor c (extend c S (fun i : ↥S => u i)) T = anchor c u T := by
  funext i
  by_cases hi : i ∈ T
  · simp [anchor, extend, hi, h hi]
  · simp [anchor, hi]

theorem anchor_inter (c : A) (u : I → A) (T : Finset I) (e : J ↪ I) :
    anchor c u T ∘ e = anchor c u (T ∩ support e) ∘ e := by
  funext j
  have hj : e j ∈ support e := (mem_support e (e j)).mpr ⟨j, rfl⟩
  simp [Function.comp_def, anchor, hj]

/-- Anchored component of a local occupation-shift row sum, on a canonical site subtype. -/
noncomputable def g (e : J ↪ I) (M : Matrix (J → A) (J → A) ℂ)
    (δ : A → ℤ) (c : A) (S : Finset I) (w : ↥S → A) : ℂ :=
  PC3778Mobius.component
    (fun T => shiftSum M δ (anchor c (extend c S w) T ∘ e)) S

theorem g_restrict (e : J ↪ I) (M : Matrix (J → A) (J → A) ℂ)
    (δ : A → ℤ) (c : A) (S : Finset I) (u : I → A) :
    g e M δ c S (fun i : ↥S => u i) =
      PC3778Mobius.component (fun T => shiftSum M δ (anchor c u T ∘ e)) S := by
  classical
  unfold g PC3778Mobius.component
  apply Finset.sum_congr rfl
  intro T hT
  rw [anchor_extend c u S T (Finset.mem_powerset.mp hT)]

theorem g_zero_outside (e : J ↪ I) (M : Matrix (J → A) (J → A) ℂ)
    (δ : A → ℤ) (c : A) (S : Finset I) (w : ↥S → A)
    (h : ¬ S ⊆ support e) : g e M δ c S w = 0 := by
  unfold g
  apply PC3778Mobius.component_zero_of_not_subset _ S (support e) _ h
  intro T
  rw [anchor_inter c (extend c S w) T e]

/-- The sum of anchored components reconstructs every local shift row sum. -/
theorem g_reconstruct (e : J ↪ I) (M : Matrix (J → A) (J → A) ℂ)
    (δ : A → ℤ) (c : A) (u : I → A) :
    (∑ S ∈ (support e).powerset, g e M δ c S (fun i : ↥S => u i)) =
      shiftSum M δ (u ∘ e) := by
  classical
  simp_rw [g_restrict]
  rw [PC3778Mobius.reconstruct]
  congr 1
  funext j
  have hj : e j ∈ support e := (mem_support e (e j)).mpr ⟨j, rfl⟩
  simp [anchor, Function.comp_def, hj]

/-- Components cancel site-set by site-set whenever the global shift row sum is zero. -/
theorem g_cancel {T : Type*} [Fintype T] (e : T → J ↪ I)
    (M : T → Matrix (J → A) (J → A) ℂ) (δ : A → ℤ) (c : A)
    (h : ∀ u : I → A, ∑ j, shiftSum (M j) δ (u ∘ e j) = 0)
    (S : Finset I) (w : ↥S → A) :
    (∑ j ∈ Finset.univ.filter (fun j => S ⊆ support (e j)),
      g (e j) (M j) δ c S w) = 0 := by
  classical
  unfold g
  apply PC3778Mobius.local_components_cancel (fun j => support (e j))
  · intro j U
    rw [anchor_inter c (extend c S w) U (e j)]
  · intro U
    exact h (anchor c (extend c S w) U)

/-- A non-reference count in a word cannot increase when some coordinates are reset. -/
theorem intOcc_anchor_le (c a : A) (hca : c ≠ a) (w : I → A) (T : Finset I) :
    intOcc (anchor c w T) a ≤ intOcc w a := by
  classical
  unfold intOcc
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : i ∈ T
  · simp [anchor, hi]
  · simp [anchor, hi, hca]
    split <;> omega

theorem intOcc_const_zero (c a : A) (hca : c ≠ a) :
    intOcc (fun _ : I => c) a = 0 := by
  simp [intOcc, hca]

/-- An anchored local word is a patch of a constant word on its canonical subset. -/
theorem anchor_local_patch (e : J ↪ I) (S : Finset I) (h : S ⊆ support e)
    (c : A) (w : ↥S → A) (T : Finset I) (hT : T ⊆ S) :
    anchor c (extend c S w) T ∘ e =
      patch (subEmb e S h) (fun _ : J => c)
        (anchor c w (S.attach.filter (fun i => i.val ∈ T))) := by
  classical
  funext j
  by_cases hj : j ∈ Set.range (subEmb e S h)
  · obtain ⟨i, rfl⟩ := hj
    rw [patch_inside]
    simp [Function.comp_def, anchor, extend, i.property]
  · rw [patch_outside _ _ _ _ hj]
    change anchor c (extend c S w) T (e j) = c
    have ht : e j ∉ T := by
      intro he
      let i : ↥S := ⟨e j, hT he⟩
      have hh : subEmb e S h i = j := e.injective (subEmb_apply e S h i)
      exact hj ⟨i, hh⟩
    simp [anchor, ht]

theorem intOcc_anchor_local_le (e : J ↪ I) (S : Finset I) (h : S ⊆ support e)
    (c a : A) (hca : c ≠ a) (w : ↥S → A) (T : Finset I) (hT : T ⊆ S) :
    intOcc (anchor c (extend c S w) T ∘ e) a ≤ intOcc w a := by
  classical
  rw [anchor_local_patch e S h c w T hT]
  have hh := congrFun (intOcc_patch (subEmb e S h) (fun _ : J => c)
    (anchor c w (S.attach.filter (fun i => i.val ∈ T)))) a
  simp only [Pi.sub_apply, intOcc_const_zero c a hca, sub_zero] at hh
  have he : (fun _ : J => c) ∘ subEmb e S h = (fun _ : ↥S => c) := rfl
  rw [he, intOcc_const_zero c a hca, sub_zero] at hh
  rw [hh]
  exact intOcc_anchor_le c a hca w _

/-- If a proposed shift would demand a negative occupation at a non-reference
label, then the entire anchored component vanishes. -/
theorem g_zero_negative (e : J ↪ I) (S : Finset I) (h : S ⊆ support e)
    (M : Matrix (J → A) (J → A) ℂ) (δ : A → ℤ) (c a : A)
    (hca : c ≠ a) (w : ↥S → A) (hn : intOcc w a + δ a < 0) :
    g e M δ c S w = 0 := by
  classical
  unfold g PC3778Mobius.component
  apply Finset.sum_eq_zero
  intro T hT
  have hle := intOcc_anchor_local_le e S h c a hca w T (Finset.mem_powerset.mp hT)
  have hz : shiftSum M δ (anchor c (extend c S w) T ∘ e) = 0 := by
    apply shiftSum_no_input
    intro v hv
    have hv' := congrFun hv a
    change intOcc v a - intOcc (anchor c (extend c S w) T ∘ e) a = δ a at hv'
    have hp := intOcc_nonneg v a
    omega
  rw [hz, mul_zero]

end PC3778Anchor

#print axioms PC3778Anchor.g_reconstruct
#print axioms PC3778Anchor.g_cancel
#print axioms PC3778Anchor.intOcc_anchor_local_le
#print axioms PC3778Anchor.g_zero_negative
