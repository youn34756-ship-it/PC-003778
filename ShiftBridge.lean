import Geometry
import CubeCore
import SmallCase
import LiftCore

open scoped BigOperators
open PhysicsCommons.PC003778
open PC3778Geometry

namespace PC3778Shift

variable {I A : Type*} [Fintype I] [Fintype A] [DecidableEq A]

theorem intOcc_total (u : I → A) : ∑ a, intOcc u a = (Fintype.card I : ℤ) := by
  classical
  unfold intOcc
  rw [Finset.sum_comm]
  simp

theorem intOcc_nonneg (u : I → A) (a : A) : 0 ≤ intOcc u a := by
  classical
  unfold intOcc
  exact Finset.sum_nonneg (fun i _ => by split <;> omega)

theorem shift_total (u v : I → A) : ∑ a, (intOcc v - intOcc u) a = 0 := by
  simp only [Pi.sub_apply, Finset.sum_sub_distrib, intOcc_total, sub_self]

theorem shiftSum_add (M L : Matrix (I → A) (I → A) ℂ) (δ : A → ℤ) (u : I → A) :
    shiftSum (M + L) δ u = shiftSum M δ u + shiftSum L δ u := by
  classical
  unfold shiftSum
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  by_cases h : intOcc v - intOcc u = δ <;> simp [h]

theorem shiftSum_sub (M L : Matrix (I → A) (I → A) ℂ) (δ : A → ℤ) (u : I → A) :
    shiftSum (M - L) δ u = shiftSum M δ u - shiftSum L δ u := by
  classical
  unfold shiftSum
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro v _
  by_cases h : intOcc v - intOcc u = δ <;> simp [h]

theorem shiftSum_sum {T : Type*} (S : Finset T)
    (M : T → Matrix (I → A) (I → A) ℂ) (δ : A → ℤ) (u : I → A) :
    shiftSum (∑ j ∈ S, M j) δ u = ∑ j ∈ S, shiftSum (M j) δ u := by
  classical
  unfold shiftSum
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  by_cases h : intOcc v - intOcc u = δ <;> simp [h, Matrix.sum_apply]

theorem shiftSum_no_input (M : Matrix (I → A) (I → A) ℂ) (δ : A → ℤ) (u : I → A)
    (h : ∀ v, intOcc v - intOcc u ≠ δ) : shiftSum M δ u = 0 := by
  classical
  simp [shiftSum, h]

theorem shiftSum_eq_sector (M : Matrix (I → A) (I → A) ℂ)
    (δ : A → ℤ) (u : I → A) :
    shiftSum M δ u = PC3778Lift.sector intOcc M δ u := by
  classical
  unfold shiftSum PC3778Lift.sector PC3778Lift.fiber
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro v _
  have he : intOcc v - intOcc u = δ ↔ intOcc v = intOcc u + δ := by
    constructor
    · intro h
      rw [← h]
      abel
    · intro h
      rw [h]
      abel
  simp [he]

theorem intOcc_eq_iff {N d : ℕ} (u v : Word N d) :
    intOcc u = intOcc v ↔ occupation u = occupation v := by
  constructor
  · intro h
    funext a
    have ha := congrFun h a
    rw [intOcc_fin, intOcc_fin] at ha
    exact_mod_cast ha
  · intro h
    funext a
    rw [intOcc_fin, intOcc_fin, h]

/-- Every sector row sum vanishes on the selected parity of input occupations. -/
theorem even_annihilator_shift {N d : ℕ} (b : Fin d) (H : ChainMatrix N d)
    (hann : ∀ m ∈ evenOccupations N b, H.mulVec (dickeVector N m) = 0)
    (δ : Fin d → ℤ) (u : Word N d) (hp : (intOcc u b + δ b) % 2 = 0) :
    shiftSum H δ u = 0 := by
  classical
  by_cases h : ∃ v : Word N d, intOcc v - intOcc u = δ
  · obtain ⟨v₀, hv₀⟩ := h
    have hm : occupation v₀ ∈ evenOccupations N b := by
      refine ⟨PC3778Small.occupation_total v₀, ?_⟩
      have hv := congrFun hv₀ b
      change intOcc v₀ b - intOcc u b = δ b at hv
      rw [intOcc_fin] at hv
      refine ⟨occupation v₀ b / 2, ?_⟩
      omega
    have he (v : Word N d) : intOcc v - intOcc u = δ ↔ occupation v = occupation v₀ := by
      rw [← hv₀, ← intOcc_eq_iff]
      constructor
      · intro h'
        exact sub_right_cancel h'
      · intro h'
        rw [h']
    have hh := congrFun (hann (occupation v₀) hm) u
    simpa [shiftSum, he, Matrix.mulVec, dotProduct, dickeVector, mul_ite] using hh
  · exact shiftSum_no_input H δ u (fun v hv => h ⟨v, hv⟩)

/-- In the large-chain regime, the official even-state hypothesis forces every
occupation-shift row sum to vanish, not just those with even input occupation. -/
theorem large_chain_shift_zero {N d r : ℕ} (hrN : r ≤ N) (hd : 2 ≤ d)
    (hN : 2 * r < N) (b : Fin d) (H : ChainMatrix N d)
    (hlocal : IsRangeLocal hrN H)
    (hann : ∀ m ∈ evenOccupations N b, H.mulVec (dickeVector N m) = 0)
    (δ : Fin d → ℤ) (u : Word N d) : shiftSum H δ u = 0 := by
  classical
  obtain ⟨terms, hterms⟩ := hlocal
  obtain ⟨a, ha⟩ : ∃ a : Fin d, a ≠ b := by
    let z : Fin d := ⟨0, by omega⟩
    let o : Fin d := ⟨1, by omega⟩
    by_cases h : z = b
    · refine ⟨o, ?_⟩
      intro ho
      have hh := congrArg Fin.val (ho.trans h.symm)
      change 1 = 0 at hh
      omega
    · exact ⟨z, h⟩
  obtain ⟨c, hc, x, hx⟩ := PC3778Cube.encode_surjective_at b a ha u
  let S (j : Fin N) : Finset (Fin N) := Finset.univ.map (blockEmbedding hrN j)
  let f (j : Fin N) (y : Fin N → Bool) : ℂ :=
    shiftSum (terms j) δ (PC3778Cube.encode b c y ∘ blockEmbedding hrN j)
  have hS (j : Fin N) : (S j).card ≤ r := by simp [S]
  have hloc (j : Fin N) (y z : Fin N → Bool)
      (h : ∀ i ∈ S j, y i = z i) : f j y = f j z := by
    unfold f
    congr 1
    funext i
    have he := h (blockEmbedding hrN j i)
      (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    simp [PC3778Cube.encode, Function.comp_def, he]
  have hsum (y : Fin N → Bool) :
      shiftSum H δ (PC3778Cube.encode b c y) = ∑ j, f j y := by
    rw [hterms, shiftSum_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [← emb_block, shiftSum_emb]
  have hz (y : Fin N → Bool) (h : (PC3778Cube.count y + δ b) % 2 = 0) :
      ∑ j, f j y = 0 := by
    rw [← hsum]
    apply even_annihilator_shift b H hann
    rw [intOcc_fin, PC3778Cube.count_encode b c hc]
    exact h
  have hall := PC3778Cube.cube_rigidity hN S hS f hloc (δ b) hz x
  rw [← hx, hsum]
  exact hall

theorem all_dicke_of_shift_zero {N d : ℕ} (H : ChainMatrix N d)
    (h : ∀ δ u, shiftSum H δ u = 0) (m : Occupation d) :
    H.mulVec (dickeVector N m) = 0 := by
  classical
  let q : Fin d → ℤ := fun a => m a
  have he (v : Word N d) : intOcc v = q ↔ occupation v = m := by
    constructor
    · intro hh
      funext a
      have ha := congrFun hh a
      rw [intOcc_fin] at ha
      exact_mod_cast ha
    · intro hh
      funext a
      rw [intOcc_fin, hh]
      rfl
  have hh := PC3778Lift.annihilate_indicator intOcc H (fun δ u => by
    rw [← shiftSum_eq_sector]
    exact h δ u) q
  simpa [dickeVector, he] using hh

end PC3778Shift

#print axioms PC3778Shift.even_annihilator_shift
#print axioms PC3778Shift.large_chain_shift_zero
#print axioms PC3778Shift.all_dicke_of_shift_zero
