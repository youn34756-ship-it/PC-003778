import Feasible

open scoped BigOperators
open PC3778Geometry PC3778Shift PC3778Anchor PC3778Feasible

namespace PC3778Correction

variable {I J A : Type*} [Fintype I] [Fintype J] [Fintype A]
  [DecidableEq I] [DecidableEq J] [DecidableEq A]

noncomputable def correction (e : J ↪ I) (M : Matrix (J → A) (J → A) ℂ)
    (δ : A → ℤ) (c : A) (S : Finset I) : Matrix (J → A) (J → A) ℂ := by
  classical
  exact if h : S ⊆ support e then
    emb (subEmb e S h) (PC3778Lift.lift intOcc δ (g e M δ c S))
  else 0

noncomputable def totalCorrection (e : J ↪ I) (M : Matrix (J → A) (J → A) ℂ)
    (δ : A → ℤ) (c : A) : Matrix (J → A) (J → A) ℂ :=
  ∑ S ∈ (support e).powerset, correction e M δ c S

theorem correction_global (e : J ↪ I) (M : Matrix (J → A) (J → A) ℂ)
    (δ : A → ℤ) (c : A) (S : Finset I) :
    emb e (correction e M δ c S) =
      if S ⊆ support e then
        emb (incl S) (PC3778Lift.lift intOcc δ (g e M δ c S))
      else 0 := by
  classical
  by_cases h : S ⊆ support e
  · rw [correction, dif_pos h, if_pos h, emb_trans, subEmb_trans]
  · rw [correction, dif_neg h, if_neg h, emb_zero]

theorem correction_shift (e : J ↪ I) (M : Matrix (J → A) (J → A) ℂ)
    (δ ε : A → ℤ) (hδ : ∑ a, δ a = 0) (c : A) (hc : 0 ≤ δ c)
    (S : Finset I) (hS : S ⊆ support e) (u : I → A) :
    shiftSum (correction e M δ c S) ε (u ∘ e) =
      if δ = ε then g e M δ c S (fun i : ↥S => u i) else 0 := by
  classical
  rw [correction, dif_pos hS, shiftSum_emb, shiftSum_eq_sector]
  have he : (u ∘ e) ∘ subEmb e S hS = (fun i : ↥S => u i) := by
    funext i
    simp [Function.comp_def]
  rw [he]
  by_cases h : δ = ε
  · subst ε
    rw [if_pos rfl]
    apply PC3778Lift.sector_lift_self
    intro w hw
    exact g_zero_empty_fiber e S hS M δ hδ c hc w hw
  · rw [if_neg h, PC3778Lift.sector_lift_other _ _ _ _ h]

theorem totalCorrection_shift (e : J ↪ I) (M : Matrix (J → A) (J → A) ℂ)
    (δ ε : A → ℤ) (hδ : ∑ a, δ a = 0) (c : A) (hc : 0 ≤ δ c)
    (u : I → A) :
    shiftSum (totalCorrection e M δ c) ε (u ∘ e) =
      if δ = ε then shiftSum M δ (u ∘ e) else 0 := by
  classical
  unfold totalCorrection
  rw [shiftSum_sum]
  have he : (∑ S ∈ (support e).powerset,
      shiftSum (correction e M δ c S) ε (u ∘ e)) =
      ∑ S ∈ (support e).powerset,
        if δ = ε then g e M δ c S (fun i : ↥S => u i) else 0 := by
    apply Finset.sum_congr rfl
    intro S hS
    exact correction_shift e M δ ε hδ c hc S (Finset.mem_powerset.mp hS) u
  rw [he]
  by_cases h : δ = ε
  · simp only [h, if_true]
    exact g_reconstruct e M ε c u
  · simp [h]

/-- Every fixed-shift family of corrections sums to zero after global embedding. -/
theorem totalCorrection_cancel {T : Type*} [Fintype T] (e : T → J ↪ I)
    (M : T → Matrix (J → A) (J → A) ℂ) (δ : A → ℤ) (c : A)
    (h : ∀ u : I → A, ∑ j, shiftSum (M j) δ (u ∘ e j) = 0) :
    (∑ j, emb (e j) (totalCorrection (e j) (M j) δ c)) = 0 := by
  classical
  let P : Finset (Finset I) := (Finset.univ : Finset I).powerset
  have hP (j : T) : (support (e j)).powerset =
      P.filter (fun S => S ⊆ support (e j)) := by
    ext S
    simp [P, Finset.mem_powerset]
  have hj (j : T) : emb (e j) (totalCorrection (e j) (M j) δ c) =
      ∑ S ∈ P, if S ⊆ support (e j) then
        emb (incl S) (PC3778Lift.lift intOcc δ (g (e j) (M j) δ c S)) else 0 := by
    unfold totalCorrection
    rw [emb_sum, hP, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro S _
    by_cases hs : S ⊆ support (e j) <;>
      simp [hs, correction_global]
  simp_rw [hj]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro S _
  rw [← Finset.sum_filter, ← emb_sum, ← PC3778Lift.lift_sum]
  have hz : (fun w : ↥S → A =>
      ∑ j ∈ Finset.univ.filter (fun j => S ⊆ support (e j)),
        g (e j) (M j) δ c S w) = fun _ => 0 := by
    funext w
    exact g_cancel e M δ c h S w
  rw [hz, PC3778Lift.lift_zero, emb_zero]

end PC3778Correction

#print axioms PC3778Correction.correction_shift
#print axioms PC3778Correction.totalCorrection_shift
#print axioms PC3778Correction.totalCorrection_cancel
