import Mathlib

open scoped BigOperators

namespace PC3778Parity

/-- Abstract signed cancellation by a permutation reversing the sign. -/
theorem signed_sum_zero {X : Type*} [Fintype X] (g : X → ℝ)
    (e : X ≃ X) (he : ∀ x, g (e x) = -g x) :
    (∑ x, g x) = 0 := by
  classical
  have hp : (∑ x, g (e x)) = ∑ x, g x := Equiv.sum_comp e g
  simp_rw [he] at hp
  rw [Finset.sum_neg_distrib] at hp
  linarith

/-- If every pair of local terms admits a sign-reversing permutation preserving
both terms, a sum of such terms cannot be supported on only one parity. -/
theorem parity_rigidity_real {X J : Type*} [Fintype X] [Fintype J]
    (σ : X → ℝ) (f : J → X → ℝ)
    (hs : ∀ x, σ x = 1 ∨ σ x = -1)
    (hz : ∀ x, σ x = 1 → (∑ j, f j x) = 0)
    (hflip : ∀ j k, ∃ e : X ≃ X, (∀ x, σ (e x) = -σ x) ∧
      (∀ x, f j (e x) = f j x) ∧ (∀ x, f k (e x) = f k x)) :
    ∀ x, (∑ j, f j x) = 0 := by
  classical
  have hp (j k : J) : (∑ x, σ x * (f j x * f k x)) = 0 := by
    obtain ⟨e, he, hj, hk⟩ := hflip j k
    apply signed_sum_zero _ e
    intro x
    simp [he x, hj x, hk x]
  have hExpand (x : X) : σ x * (∑ j, f j x)^2 =
      ∑ j, ∑ k, σ x * (f j x * f k x) := by
    simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm
  have hw : (∑ x, σ x * (∑ j, f j x)^2) = 0 := by
    simp_rw [hExpand]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro j _
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero (fun k _ => hp j k)
  have hsign (x : X) : σ x * (∑ j, f j x)^2 = -(∑ j, f j x)^2 := by
    rcases hs x with hx | hx
    · rw [hz x hx]
      simp
    · rw [hx]
      ring
  simp_rw [hsign] at hw
  rw [Finset.sum_neg_distrib] at hw
  have htotal : (∑ x, (∑ j, f j x)^2) = 0 := by linarith
  intro x
  have hle : (∑ j, f j x)^2 ≤ ∑ y, (∑ j, f j y)^2 :=
    Finset.single_le_sum (fun y _ => sq_nonneg (∑ j, f j y)) (Finset.mem_univ x)
  rw [htotal] at hle
  by_contra hne
  exact (not_lt_of_ge hle) (sq_pos_of_ne_zero hne)

/-- Complex-valued version by separately applying the real theorem to both parts. -/
theorem parity_rigidity_complex {X J : Type*} [Fintype X] [Fintype J]
    (σ : X → ℝ) (f : J → X → ℂ)
    (hs : ∀ x, σ x = 1 ∨ σ x = -1)
    (hz : ∀ x, σ x = 1 → (∑ j, f j x) = 0)
    (hflip : ∀ j k, ∃ e : X ≃ X, (∀ x, σ (e x) = -σ x) ∧
      (∀ x, f j (e x) = f j x) ∧ (∀ x, f k (e x) = f k x)) :
    ∀ x, (∑ j, f j x) = 0 := by
  classical
  have hRe (x : X) : (∑ j, f j x).re = ∑ j, (f j x).re := by
    generalize (Finset.univ : Finset J) = S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih => simp [Finset.sum_insert ha, Complex.add_re, ih]
  have hIm (x : X) : (∑ j, f j x).im = ∑ j, (f j x).im := by
    generalize (Finset.univ : Finset J) = S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih => simp [Finset.sum_insert ha, Complex.add_im, ih]
  have hr := parity_rigidity_real σ (fun j x => (f j x).re) hs
    (by
      intro x hx
      have hh := congrArg Complex.re (hz x hx)
      simpa only [hRe, Complex.zero_re] using hh)
    (by
      intro j k
      obtain ⟨e, he, hj, hk⟩ := hflip j k
      exact ⟨e, he, fun x => congrArg Complex.re (hj x), fun x => congrArg Complex.re (hk x)⟩)
  have hi := parity_rigidity_real σ (fun j x => (f j x).im) hs
    (by
      intro x hx
      have hh := congrArg Complex.im (hz x hx)
      simpa only [hIm, Complex.zero_im] using hh)
    (by
      intro j k
      obtain ⟨e, he, hj, hk⟩ := hflip j k
      exact ⟨e, he, fun x => congrArg Complex.im (hj x), fun x => congrArg Complex.im (hk x)⟩)
  intro x
  apply Complex.ext
  · simpa only [hRe, Complex.zero_re] using hr x
  · simpa only [hIm, Complex.zero_im] using hi x

end PC3778Parity

#print axioms PC3778Parity.signed_sum_zero
#print axioms PC3778Parity.parity_rigidity_real
#print axioms PC3778Parity.parity_rigidity_complex
