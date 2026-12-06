import Challenge
import ParityCore
import Partial

open scoped BigOperators
open PhysicsCommons.PC003778

namespace PC3778Cube

variable {I : Type*} [Fintype I] [DecidableEq I]

def flip (i : I) : (I → Bool) ≃ (I → Bool) where
  toFun x j := if j = i then !x j else x j
  invFun x j := if j = i then !x j else x j
  left_inv := by
    intro x
    funext j
    by_cases h : j = i <;> simp [h]
  right_inv := by
    intro x
    funext j
    by_cases h : j = i <;> simp [h]

theorem flip_away (i j : I) (x : I → Bool) (h : j ≠ i) :
    flip i x j = x j := by simp [flip, h]

def count (x : I → Bool) : ℤ := ∑ i, if x i then (1 : ℤ) else 0

theorem count_flip (i : I) (x : I → Bool) :
    count (flip i x) - count x = if x i then -1 else 1 := by
  classical
  unfold count
  rw [← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single i]
  · cases hx : x i <;> simp [flip, hx]
  · intro j _ hj
    simp [flip_away i j x hj]
  · simp

def sign (t : ℤ) (x : I → Bool) : ℝ :=
  if (count x + t) % 2 = 0 then 1 else -1

theorem sign_cases (t : ℤ) (x : I → Bool) :
    sign t x = 1 ∨ sign t x = -1 := by
  unfold sign
  split <;> simp

theorem sign_one_iff (t : ℤ) (x : I → Bool) :
    sign t x = 1 ↔ (count x + t) % 2 = 0 := by
  unfold sign
  split <;> simp_all

theorem sign_flip (i : I) (t : ℤ) (x : I → Bool) :
    sign t (flip i x) = -sign t x := by
  have hc := count_flip i x
  have hm : (count (flip i x) + t) % 2 = 0 ↔ (count x + t) % 2 ≠ 0 := by
    cases hx : x i <;> simp [hx] at hc <;> omega
  unfold sign
  rw [hm]
  split <;> simp_all

/-- A sum of functions supported on at most r sites is determined by its
values on either parity class of a Boolean cube with more than 2r sites. -/
theorem cube_rigidity {N r : ℕ} (hN : 2 * r < N)
    (S : Fin N → Finset (Fin N)) (hS : ∀ j, (S j).card ≤ r)
    (f : Fin N → (Fin N → Bool) → ℂ)
    (hloc : ∀ j x y, (∀ i ∈ S j, x i = y i) → f j x = f j y)
    (t : ℤ)
    (hz : ∀ x, (count x + t) % 2 = 0 → ∑ j, f j x = 0) :
    ∀ x, ∑ j, f j x = 0 := by
  classical
  apply PC3778Parity.parity_rigidity_complex (sign t) f
  · exact sign_cases t
  · intro x hx
    exact hz x ((sign_one_iff t x).mp hx)
  · intro j k
    obtain ⟨i, hi⟩ := PC3778Partial.outside_union hN (S j) (S k) (hS j) (hS k)
    have hj : i ∉ S j := fun h => hi (Finset.mem_union_left _ h)
    have hk : i ∉ S k := fun h => hi (Finset.mem_union_right _ h)
    refine ⟨flip i, sign_flip i t, ?_, ?_⟩
    · intro x
      apply hloc
      intro a ha
      exact flip_away i a x (fun h => hj (h ▸ ha))
    · intro x
      apply hloc
      intro a ha
      exact flip_away i a x (fun h => hk (h ▸ ha))

def encode {N d : ℕ} (b : Fin d) (c : Word N d) (x : Fin N → Bool) :
    Word N d := fun i => if x i then b else c i

theorem count_encode {N d : ℕ} (b : Fin d) (c : Word N d)
    (hc : ∀ i, c i ≠ b) (x : Fin N → Bool) :
    (occupation (encode b c x) b : ℤ) = count x := by
  classical
  unfold occupation count
  rw [Finset.card_filter]
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  cases hx : x i <;> simp [encode, hx, hc i]

/-- Every word belongs to a cube which uses b and a non-b label at each site. -/
theorem encode_surjective_at {N d : ℕ} (b a : Fin d) (ha : a ≠ b)
    (u : Word N d) :
    ∃ c : Word N d, (∀ i, c i ≠ b) ∧ ∃ x : Fin N → Bool, encode b c x = u := by
  classical
  let c : Word N d := fun i => if u i = b then a else u i
  let x : Fin N → Bool := fun i => decide (u i = b)
  refine ⟨c, ?_, x, ?_⟩
  · intro i
    by_cases h : u i = b <;> simp [c, h, ha]
  · funext i
    by_cases h : u i = b <;> simp [encode, c, x, h]

end PC3778Cube

#print axioms PC3778Cube.count_flip
#print axioms PC3778Cube.sign_flip
#print axioms PC3778Cube.cube_rigidity
#print axioms PC3778Cube.count_encode
#print axioms PC3778Cube.encode_surjective_at
