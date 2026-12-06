import AnchorCore

open scoped BigOperators
open PC3778Geometry PC3778Shift PC3778Anchor

namespace PC3778Feasible

variable {I A : Type*} [Fintype I] [Fintype A] [DecidableEq A]

/-- Every nonnegative integral occupation vector of the right total is realized by a word. -/
theorem intOcc_exists (q : A → ℤ) (hq : ∀ a, 0 ≤ q a)
    (ht : ∑ a, q a = (Fintype.card I : ℤ)) :
    ∃ w : I → A, intOcc w = q := by
  classical
  have hnat : (∑ a, (q a).toNat) = Fintype.card I := by
    have hc : ((∑ a, (q a).toNat : ℕ) : ℤ) = (Fintype.card I : ℤ) := by
      push_cast
      simp_rw [Int.toNat_of_nonneg (hq _)]
      exact ht
    exact_mod_cast hc
  let Z := Σ a : A, Fin (q a).toNat
  have hcard : Fintype.card I = Fintype.card Z := by
    simp [Z, Fintype.card_sigma, hnat]
  let e : I ≃ Z := Fintype.equivOfCardEq hcard
  refine ⟨fun i => (e i).1, ?_⟩
  funext a
  unfold intOcc
  calc
    (∑ i, if (e i).1 = a then (1 : ℤ) else 0) =
        ∑ z : Z, if z.1 = a then (1 : ℤ) else 0 :=
      Equiv.sum_comp e (fun z : Z => if z.1 = a then (1 : ℤ) else 0)
    _ = ∑ b : A, ∑ _j : Fin (q b).toNat, if b = a then (1 : ℤ) else 0 := by
      exact Fintype.sum_sigma_type (fun z : Z => if z.1 = a then (1 : ℤ) else 0)
    _ = q a := by
      rw [Finset.sum_eq_single a]
      · simp [Int.toNat_of_nonneg (hq a)]
      · intro b _ hba
        simp [hba]
      · simp

theorem g_zero_empty_fiber {J : Type*} [Fintype J] [DecidableEq I] [DecidableEq J]
    (e : J ↪ I) (S : Finset I) (hS : S ⊆ support e)
    (M : Matrix (J → A) (J → A) ℂ) (δ : A → ℤ)
    (hδ : ∑ a, δ a = 0) (c : A) (hc : 0 ≤ δ c)
    (w : ↥S → A)
    (hz : (PC3778Lift.fiber intOcc (intOcc w + δ) : Finset (↥S → A)).card = 0) :
    g e M δ c S w = 0 := by
  classical
  by_contra hg
  have hn : ∀ a, 0 ≤ (intOcc w + δ) a := by
    intro a
    by_contra! hneg
    have hca : c ≠ a := by
      intro he
      subst a
      have hp := intOcc_nonneg w c
      change intOcc w c + δ c < 0 at hneg
      omega
    exact hg (g_zero_negative e S hS M δ c a hca w hneg)
  have ht : ∑ a, (intOcc w + δ) a = (Fintype.card (↥S) : ℤ) := by
    simp only [Pi.add_apply, Finset.sum_add_distrib, intOcc_total, hδ, add_zero]
  obtain ⟨v, hv⟩ := intOcc_exists (I := ↥S) (intOcc w + δ) hn ht
  have hm : v ∈ (PC3778Lift.fiber intOcc (intOcc w + δ) : Finset (↥S → A)) :=
    (PC3778Lift.mem_fiber _ _ _).mpr hv
  have he := Finset.card_eq_zero.mp hz
  rw [he] at hm
  exact Finset.notMem_empty v hm

end PC3778Feasible

#print axioms PC3778Feasible.intOcc_exists
#print axioms PC3778Feasible.g_zero_empty_fiber
