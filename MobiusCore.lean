import Mathlib

open scoped BigOperators

namespace PC3778Mobius

variable {I : Type*} [DecidableEq I]

/-- Anchored inclusion-exclusion, regarded as a transform on finite subsets. -/
noncomputable def component (f : Finset I → ℂ) (A : Finset I) : ℂ :=
  ∑ T ∈ A.powerset, (-1 : ℂ) ^ (A.card - T.card) * f T

theorem component_insert (f : Finset I → ℂ) (A : Finset I) (a : I)
    (ha : a ∉ A) :
    component f (insert a A) =
      component (fun T => f (insert a T) - f T) A := by
  classical
  unfold component
  rw [Finset.sum_powerset_insert ha, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro T hT
  have hsub : T ⊆ A := Finset.mem_powerset.mp hT
  have haT : a ∉ T := fun h => ha (hsub h)
  have hle : T.card ≤ A.card := Finset.card_le_card hsub
  have hA : (insert a A).card = A.card + 1 := by simp [ha]
  have hT' : (insert a T).card = T.card + 1 := by simp [haT]
  have h1 : (insert a A).card - T.card = (A.card - T.card) + 1 := by omega
  have h2 : (insert a A).card - (insert a T).card = A.card - T.card := by omega
  rw [h1, h2, pow_succ]
  ring

/-- The inverse transform sums all anchored components. -/
theorem reconstruct (f : Finset I → ℂ) (A : Finset I) :
    (∑ T ∈ A.powerset, component f T) = f A := by
  classical
  induction A using Finset.induction_on generalizing f with
  | empty => simp [component]
  | @insert a A ha ih =>
      rw [Finset.sum_powerset_insert ha, ih]
      have he : (∑ T ∈ A.powerset, component f (insert a T)) =
          ∑ T ∈ A.powerset, component (fun U => f (insert a U) - f U) T := by
        apply Finset.sum_congr rfl
        intro T hT
        exact component_insert f T a (fun ht => ha ((Finset.mem_powerset.mp hT) ht))
      rw [he, ih]
      ring

/-- An anchored component vanishes when it contains an unused site. -/
theorem component_zero_of_unused (f : Finset I → ℂ) (A : Finset I) (a : I)
    (ha : a ∈ A) (h : ∀ T, f (insert a T) = f T) : component f A = 0 := by
  have he : insert a (A.erase a) = A := Finset.insert_erase ha
  rw [← he, component_insert f _ a (by simp)]
  simp [component, h]

theorem component_zero_of_not_subset (f : Finset I → ℂ) (A B : Finset I)
    (hf : ∀ T, f T = f (T ∩ B)) (hn : ¬ A ⊆ B) : component f A = 0 := by
  classical
  have hw : ∃ a ∈ A, a ∉ B := by
    by_contra! h
    exact hn (fun a ha => h a ha)
  obtain ⟨a, ha, hb⟩ := hw
  apply component_zero_of_unused f A a ha
  intro T
  have he : insert a T ∩ B = T ∩ B := by
    ext i
    by_cases hi : i = a
    · subst i
      simp [hb]
    · simp [hi]
  rw [hf (insert a T), hf T, he]

theorem component_sum {J : Type*} [Fintype J] (f : J → Finset I → ℂ)
    (A : Finset I) :
    component (fun T => ∑ j, f j T) A = ∑ j, component (f j) A := by
  classical
  unfold component
  simp only [Finset.mul_sum]
  exact Finset.sum_comm

/-- Components of a globally zero sum cancel separately for each support. -/
theorem local_components_cancel {J : Type*} [Fintype J]
    (B : J → Finset I) (f : J → Finset I → ℂ)
    (hf : ∀ j T, f j T = f j (T ∩ B j))
    (hz : ∀ T, (∑ j, f j T) = 0) (A : Finset I) :
    (∑ j ∈ Finset.univ.filter (fun j => A ⊆ B j), component (f j) A) = 0 := by
  classical
  have hsum : (∑ j, component (f j) A) = 0 := by
    rw [← component_sum]
    have hfun : (fun T => ∑ j, f j T) = (fun _ : Finset I => 0) := funext hz
    rw [hfun]
    simp [component]
  rw [Finset.sum_filter]
  calc
    (∑ j, if A ⊆ B j then component (f j) A else 0) =
        ∑ j, component (f j) A := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : A ⊆ B j
      · simp [hj]
      · simp [hj, component_zero_of_not_subset (f j) A (B j) (hf j) hj]
    _ = 0 := hsum

end PC3778Mobius

#print axioms PC3778Mobius.component_insert
#print axioms PC3778Mobius.reconstruct
#print axioms PC3778Mobius.component_zero_of_unused
#print axioms PC3778Mobius.local_components_cancel
