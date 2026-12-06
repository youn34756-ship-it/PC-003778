import Challenge

open scoped BigOperators
open PhysicsCommons.PC003778

namespace PC3778Geometry

variable {I J K A : Type*} [Fintype I] [Fintype J] [Fintype K]
  [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq A]

/-- Change the coordinates in the image of an embedding, leaving the complement fixed. -/
noncomputable def patch (e : I ↪ J) (u : J → A) (w : I → A) : J → A := by
  classical
  exact fun j => if h : ∃ i, e i = j then w (Classical.choose h) else u j

@[simp] theorem patch_inside (e : I ↪ J) (u : J → A) (w : I → A) (i : I) :
    patch e u w (e i) = w i := by
  classical
  unfold patch
  have h : ∃ k, e k = e i := ⟨i, rfl⟩
  rw [dif_pos h]
  exact congrArg w (e.injective (Classical.choose_spec h))

theorem patch_outside (e : I ↪ J) (u : J → A) (w : I → A) (j : J)
    (hj : j ∉ Set.range e) : patch e u w j = u j := by
  classical
  unfold patch
  rw [dif_neg hj]

theorem patch_restrict (e : I ↪ J) (u v : J → A)
    (h : ∀ j ∉ Set.range e, v j = u j) :
    patch e u (v ∘ e) = v := by
  funext j
  by_cases hj : j ∈ Set.range e
  · obtain ⟨i, rfl⟩ := hj
    simp [Function.comp_def]
  · rw [patch_outside e u _ j hj, h j hj]

theorem patch_injective (e : I ↪ J) (u : J → A) :
    Function.Injective (patch e u) := by
  intro v w h
  funext i
  have hi := congrFun h (e i)
  simpa using hi

/-- Sum over all words agreeing with u outside the image of e. -/
theorem sum_patched [Fintype A] (e : I ↪ J) (u : J → A) (g : (J → A) → ℂ) :
    (∑ w : I → A, g (patch e u w)) =
      ∑ v ∈ Finset.univ.filter (fun v : J → A => ∀ j ∉ Set.range e, v j = u j), g v := by
  classical
  refine Finset.sum_bij (fun w _ => patch e u w) ?_ ?_ ?_ ?_
  · intro w _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact fun j hj => patch_outside e u w j hj
  · intro w _ w' _ h
    exact patch_injective e u h
  · intro v hv
    have h := (Finset.mem_filter.mp hv).2
    exact ⟨v ∘ e, Finset.mem_univ _, patch_restrict e u v h⟩
  · intros
    rfl

/-- Occupation count in integers, allowing subtraction of occupation vectors. -/
def intOcc (u : I → A) : A → ℤ := fun a =>
  ∑ i, if u i = a then (1 : ℤ) else 0

theorem intOcc_fin {N d : ℕ} (u : Word N d) (a : Fin d) :
    intOcc u a = (occupation u a : ℤ) := by
  classical
  unfold intOcc occupation
  rw [Finset.card_filter]
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  split <;> simp_all

/-- Locality of the change in occupation counts under patching. -/
theorem intOcc_patch (e : I ↪ J) (u : J → A) (w : I → A) :
    intOcc (patch e u w) - intOcc u = intOcc w - intOcc (u ∘ e) := by
  classical
  funext a
  change (∑ j, if patch e u w j = a then (1 : ℤ) else 0) -
      (∑ j, if u j = a then (1 : ℤ) else 0) =
    (∑ i, if w i = a then (1 : ℤ) else 0) -
      (∑ i, if u (e i) = a then (1 : ℤ) else 0)
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  let S : Finset J := Finset.univ.map e
  calc
    (∑ j, ((if patch e u w j = a then (1 : ℤ) else 0) -
      (if u j = a then (1 : ℤ) else 0))) =
      ∑ j ∈ S, ((if patch e u w j = a then (1 : ℤ) else 0) -
        (if u j = a then (1 : ℤ) else 0)) := by
      symm
      apply Finset.sum_subset (Finset.subset_univ S)
      intro j _ hj
      have hnot : j ∉ Set.range e := by
        rintro ⟨i, rfl⟩
        exact hj (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩)
      rw [patch_outside e u w j hnot]
      exact sub_self _
    _ = _ := by
      simp [S, Finset.sum_map]

/-- Generic tensor-with-identity embedding, with any injective indexing of the block. -/
noncomputable def emb (e : I ↪ J) (M : Matrix (I → A) (I → A) ℂ) :
    Matrix (J → A) (J → A) ℂ := by
  classical
  exact fun u v =>
    if ∀ j ∉ Set.range e, u j = v j then M (u ∘ e) (v ∘ e) else 0

theorem emb_zero (e : I ↪ J) :
    emb (A := A) e 0 = 0 := by
  classical
  ext u v
  simp [emb]

theorem emb_add (e : I ↪ J) (M L : Matrix (I → A) (I → A) ℂ) :
    emb e (M + L) = emb e M + emb e L := by
  classical
  ext u v
  by_cases h : ∀ j ∉ Set.range e, u j = v j <;> simp [emb, h]

theorem emb_sub (e : I ↪ J) (M L : Matrix (I → A) (I → A) ℂ) :
    emb e (M - L) = emb e M - emb e L := by
  classical
  ext u v
  by_cases h : ∀ j ∉ Set.range e, u j = v j <;> simp [emb, h]

theorem emb_sum {T : Type*} (S : Finset T) (e : I ↪ J)
    (M : T → Matrix (I → A) (I → A) ℂ) :
    emb e (∑ t ∈ S, M t) = ∑ t ∈ S, emb e (M t) := by
  classical
  ext u v
  by_cases h : ∀ j ∉ Set.range e, u j = v j <;>
    simp [emb, h, Matrix.sum_apply]

/-- Nested tensor embeddings agree with the composite site embedding. -/
theorem emb_trans (e : I ↪ J) (f : J ↪ K)
    (M : Matrix (I → A) (I → A) ℂ) :
    emb f (emb e M) = emb (e.trans f) M := by
  classical
  ext u v
  have heq : (∀ k ∉ Set.range f, u k = v k) ∧
      (∀ j ∉ Set.range e, u (f j) = v (f j)) ↔
      ∀ k ∉ Set.range (e.trans f), u k = v k := by
    constructor
    · rintro ⟨h₁, h₂⟩ k hk
      by_cases hf : k ∈ Set.range f
      · obtain ⟨j, rfl⟩ := hf
        apply h₂ j
        rintro ⟨i, rfl⟩
        exact hk ⟨i, rfl⟩
      · exact h₁ k hf
    · intro h
      constructor
      · intro k hk
        apply h k
        rintro ⟨i, rfl⟩
        exact hk ⟨e i, rfl⟩
      · intro j hj
        apply h (f j)
        rintro ⟨i, hi⟩
        exact hj ⟨i, f.injective hi⟩
  simp only [emb]
  change (if (∀ k ∉ Set.range f, u k = v k) then
    if (∀ j ∉ Set.range e, u (f j) = v (f j)) then
      M (u ∘ f ∘ e) (v ∘ f ∘ e) else 0 else 0) =
    if (∀ k ∉ Set.range (e.trans f), u k = v k) then
      M (u ∘ f ∘ e) (v ∘ f ∘ e) else 0
  by_cases h₁ : ∀ k ∉ Set.range f, u k = v k <;>
    by_cases h₂ : ∀ j ∉ Set.range e, u (f j) = v (f j) <;>
    simp [← heq, h₁, h₂]

/-- Row sum for a fixed occupation shift, on an arbitrary site set. -/
noncomputable def shiftSum [Fintype A] (M : Matrix (I → A) (I → A) ℂ)
    (δ : A → ℤ) (u : I → A) : ℂ := by
  classical
  exact ∑ v, if intOcc v - intOcc u = δ then M u v else 0

theorem shiftSum_emb [Fintype A] (e : I ↪ J)
    (M : Matrix (I → A) (I → A) ℂ) (δ : A → ℤ) (u : J → A) :
    shiftSum (emb e M) δ u = shiftSum M δ (u ∘ e) := by
  classical
  unfold shiftSum
  let g : (J → A) → ℂ := fun v =>
    if intOcc v - intOcc u = δ then M (u ∘ e) (v ∘ e) else 0
  calc
    (∑ v, if intOcc v - intOcc u = δ then emb e M u v else 0) =
        ∑ v ∈ Finset.univ.filter (fun v : J → A => ∀ j ∉ Set.range e, v j = u j), g v := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro v _
      by_cases h : ∀ j ∉ Set.range e, v j = u j
      · have hh : ∀ j ∉ Set.range e, u j = v j := fun j hj => (h j hj).symm
        simp [emb, g, h, hh]
      · have hh : ¬ ∀ j ∉ Set.range e, u j = v j := fun h' =>
          h (fun j hj => (h' j hj).symm)
        simp [emb, g, h, hh]
    _ = ∑ w : I → A, g (patch e u w) := (sum_patched e u g).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro w _
      have hr : patch e u w ∘ e = w := by funext i; simp
      simp [g, intOcc_patch e u w, hr]

/-- Cyclic block indices are injective, including the full-chain case. -/
def blockEmbedding {s N : ℕ} (hsN : s ≤ N) (start : Fin N) : Fin s ↪ Fin N where
  toFun := blockSite hsN start
  inj' := by
    intro i j h
    letI : NeZero N := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt start.isLt)⟩
    have hh : Fin.castLE hsN i = Fin.castLE hsN j := add_left_cancel h
    exact Fin.ext (congrArg Fin.val hh)

theorem emb_block {s N d : ℕ} (hsN : s ≤ N) (start : Fin N) (M : ChainMatrix s d) :
    emb (blockEmbedding hsN start) M = embedBlock hsN start M := by
  rfl

end PC3778Geometry

#print axioms PC3778Geometry.sum_patched
#print axioms PC3778Geometry.intOcc_patch
#print axioms PC3778Geometry.emb_trans
#print axioms PC3778Geometry.shiftSum_emb
#print axioms PC3778Geometry.blockEmbedding
