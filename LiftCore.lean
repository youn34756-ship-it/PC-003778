import Mathlib

open scoped BigOperators

namespace PC3778Lift

variable {U V : Type*} [Fintype U] [DecidableEq V] [AddCommGroup V]

/-- All input words of a specified occupation. -/
noncomputable def fiber (occ : U → V) (m : V) : Finset U :=
  Finset.univ.filter fun v => occ v = m

/-- The occupation-shift row sum. -/
noncomputable def sector (occ : U → V) (K : Matrix U U ℂ) (δ : V) (u : U) : ℂ :=
  ∑ v ∈ fiber occ (occ u + δ), K u v

/-- A canonical matrix with a prescribed row sum at one occupation shift. -/
noncomputable def lift (occ : U → V) (δ : V) (g : U → ℂ) : Matrix U U ℂ :=
  fun u v => if occ v = occ u + δ then
    g u / ((fiber occ (occ u + δ)).card : ℂ)
  else 0

theorem mem_fiber (occ : U → V) (m : V) (v : U) :
    v ∈ fiber occ m ↔ occ v = m := by
  simp [fiber]

/-- The canonical lift recovers exactly the prescribed shift row sum. -/
theorem sector_lift_self (occ : U → V) (δ : V) (g : U → ℂ)
    (hzero : ∀ u, (fiber occ (occ u + δ)).card = 0 → g u = 0)
    (u : U) : sector occ (lift occ δ g) δ u = g u := by
  classical
  unfold sector
  calc
    (∑ v ∈ fiber occ (occ u + δ), lift occ δ g u v) =
        ∑ _v ∈ fiber occ (occ u + δ), g u / ((fiber occ (occ u + δ)).card : ℂ) := by
      apply Finset.sum_congr rfl
      intro v hv
      simp [lift, (mem_fiber occ _ v).mp hv]
    _ = g u := by
      rw [Finset.sum_const, nsmul_eq_mul]
      by_cases hz : (fiber occ (occ u + δ)).card = 0
      · simp [hz, hzero u hz]
      · have hc : ((fiber occ (occ u + δ)).card : ℂ) ≠ 0 := by exact_mod_cast hz
        field_simp

/-- Other occupation shifts have identically zero row sums. -/
theorem sector_lift_other (occ : U → V) (δ ε : V) (g : U → ℂ)
    (hne : δ ≠ ε) (u : U) : sector occ (lift occ δ g) ε u = 0 := by
  classical
  unfold sector
  apply Finset.sum_eq_zero
  intro v hv
  have he := (mem_fiber occ _ v).mp hv
  have hn : occ v ≠ occ u + δ := by
    intro hd
    apply hne
    exact add_left_cancel (hd.symm.trans he)
  simp [lift, hn]

theorem sector_add (occ : U → V) (K L : Matrix U U ℂ) (δ : V) (u : U) :
    sector occ (K + L) δ u = sector occ K δ u + sector occ L δ u := by
  simp [sector, Finset.sum_add_distrib]

theorem sector_sub (occ : U → V) (K L : Matrix U U ℂ) (δ : V) (u : U) :
    sector occ (K - L) δ u = sector occ K δ u - sector occ L δ u := by
  simp [sector, Finset.sum_sub_distrib]

theorem sector_sum {J : Type*} (S : Finset J) (occ : U → V)
    (K : J → Matrix U U ℂ) (δ : V) (u : U) :
    sector occ (∑ j ∈ S, K j) δ u = ∑ j ∈ S, sector occ (K j) δ u := by
  classical
  unfold sector
  simp only [Matrix.sum_apply]
  exact Finset.sum_comm

theorem lift_sum {J : Type*} (S : Finset J) (occ : U → V)
    (δ : V) (g : J → U → ℂ) :
    lift occ δ (fun u => ∑ j ∈ S, g j u) = ∑ j ∈ S, lift occ δ (g j) := by
  classical
  ext u v
  by_cases hv : occ v = occ u + δ
  · simp [lift, hv, Finset.sum_div, Matrix.sum_apply]
  · simp [lift, hv, Matrix.sum_apply]

theorem lift_zero (occ : U → V) (δ : V) :
    lift occ δ (fun _ => 0) = 0 := by
  classical
  ext u v
  by_cases hv : occ v = occ u + δ <;> simp [lift, hv]

/-- When all shift row sums vanish, every occupation indicator is annihilated. -/
theorem annihilate_indicator (occ : U → V) (K : Matrix U U ℂ)
    (h : ∀ δ u, sector occ K δ u = 0) (m : V) :
    K.mulVec (fun v => if occ v = m then 1 else 0) = 0 := by
  classical
  funext u
  have he : occ u + (m - occ u) = m := by abel
  have hh := h (m - occ u) u
  unfold sector at hh
  rw [he] at hh
  simpa [Matrix.mulVec, dotProduct, fiber, Finset.sum_filter, mul_ite] using hh

end PC3778Lift

#print axioms PC3778Lift.sector_lift_self
#print axioms PC3778Lift.sector_lift_other
#print axioms PC3778Lift.lift_sum
#print axioms PC3778Lift.annihilate_indicator
