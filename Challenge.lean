import Mathlib

open scoped BigOperators

namespace PhysicsCommons.PC003778

abbrev Word (N d : ℕ) := Fin N → Fin d
abbrev Occupation (d : ℕ) := Fin d → ℕ
abbrev ChainMatrix (N d : ℕ) := Matrix (Word N d) (Word N d) ℂ

def occupation {N d : ℕ} (word : Word N d) : Occupation d :=
  fun a => (Finset.univ.filter fun site => word site = a).card

/-- Coordinates of the unnormalized equal sum of the words of occupation `m`. -/
noncomputable def dickeVector (N : ℕ) {d : ℕ} (m : Occupation d) : Word N d → ℂ := by
  classical
  exact fun word => if occupation word = m then 1 else 0

def evenOccupations (N : ℕ) {d : ℕ} (label : Fin d) : Set (Occupation d) :=
  {m | (∑ a, m a) = N ∧ Even (m label)}

/-- The site at `offset` in the cyclic block of length `s` starting at `start`. -/
def blockSite {s N : ℕ} (hsN : s ≤ N) (start : Fin N) (offset : Fin s) : Fin N :=
  start + Fin.castLE hsN offset

/-- Tensor a block operator with the identity outside the block. -/
noncomputable def embedBlock {s N d : ℕ} (hsN : s ≤ N) (start : Fin N)
    (block : ChainMatrix s d) : ChainMatrix N d := by
  classical
  exact fun u v =>
    if ∀ site ∉ Set.range (blockSite hsN start), u site = v site then
      block (u ∘ blockSite hsN start) (v ∘ blockSite hsN start)
    else 0

noncomputable def IsRangeLocal {r N d : ℕ} (hrN : r ≤ N) (H : ChainMatrix N d) : Prop :=
  ∃ terms : Fin N → ChainMatrix r d, H = ∑ start, embedBlock hrN start (terms start)

/-- Orthogonal projector onto the span of the reduced supports for the selected occupations. -/
noncomputable def jointSupport (s : ℕ) {d : ℕ} (selected : Set (Occupation d)) :
    ChainMatrix s d := by
  classical
  exact fun u v =>
    if occupation u = occupation v ∧ ∃ m ∈ selected, ∀ a, occupation u a ≤ m a then
      ((Finset.univ.filter fun w : Word s d => occupation w = occupation u).card : ℂ)⁻¹
    else 0

noncomputable def HasLocalRightFactors {s N d : ℕ} (hsN : s ≤ N)
    (selected : Set (Occupation d)) (H : ChainMatrix N d) : Prop := by
  classical
  exact ∃ factors : Fin N → ChainMatrix s d,
    H = ∑ start, embedBlock hsN start (factors start * (1 - jointSupport s selected))

end PhysicsCommons.PC003778

open PhysicsCommons.PC003778

/-- Bounded-range right-projector decomposition for annihilators of all even occupations
of a designated label. The local factors may be non-Hermitian. -/
theorem evenOccupation_uniformLocalRightFactors :
    ∀ (d r : ℕ), 2 ≤ d → 0 < r →
      ∃ R : ℕ, 0 < R ∧
        ∀ (N : ℕ) (hrN : r ≤ N) (label : Fin d) (H : ChainMatrix N d),
          H.IsHermitian → IsRangeLocal hrN H →
          (∀ m ∈ evenOccupations N label, H.mulVec (dickeVector N m) = 0) →
          HasLocalRightFactors (Nat.min_le_right R N) (evenOccupations N label) H := by sorry
