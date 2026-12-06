import Decompose
import SmallCase

open scoped BigOperators
open PhysicsCommons.PC003778
open PC3778Geometry PC3778Shift PC3778Decompose

namespace PC3778Final

/-- Annihilation of every Dicke vector implies annihilation of any joint
support projector, even if the selected occupations come from a larger chain. -/
theorem annihilate_jointSupport {s d : ℕ} (selected : Set (Occupation d))
    (K : ChainMatrix s d)
    (h : ∀ m, K.mulVec (dickeVector s m) = 0) :
    K * jointSupport s selected = 0 := by
  classical
  ext u v
  let q : ℂ := ((Finset.univ.filter fun w : Word s d =>
    occupation w = occupation v).card : ℂ)⁻¹
  by_cases hv : ∃ m ∈ selected, ∀ a, occupation v a ≤ m a
  · have hcol (w : Word s d) :
        jointSupport s selected w v = q * dickeVector s (occupation v) w := by
      by_cases hw : occupation w = occupation v
      · simp [jointSupport, dickeVector, hw, hv, q]
      · simp [jointSupport, dickeVector, hw]
    have hrow := congrFun (h (occupation v)) u
    change (∑ w, K u w * dickeVector s (occupation v) w) = 0 at hrow
    simp only [Matrix.mul_apply, Matrix.zero_apply, hcol]
    calc
      (∑ w, K u w * (q * dickeVector s (occupation v) w)) =
          q * ∑ w, K u w * dickeVector s (occupation v) w := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro w _
        ring
      _ = 0 := by rw [hrow, mul_zero]
  · have hcol (w : Word s d) : jointSupport s selected w v = 0 := by
      by_cases hw : occupation w = occupation v
      · simp [jointSupport, hw, hv]
      · simp [jointSupport, hw]
    simp [Matrix.mul_apply, hcol]

def offsetEmbedding {r s : ℕ} (hrs : r ≤ s) : Fin r ↪ Fin s where
  toFun := Fin.castLE hrs
  inj' := fun i j h => Fin.ext (congrArg Fin.val h)

theorem block_comp {r s N : ℕ} (hrs : r ≤ s) (hsN : s ≤ N) (j : Fin N) :
    (offsetEmbedding hrs).trans (blockEmbedding hsN j) =
      blockEmbedding (hrs.trans hsN) j := by
  ext i
  change j + Fin.castLE hsN (Fin.castLE hrs i) = j + Fin.castLE (hrs.trans hsN) i
  rfl

/-- The large-chain branch with support enlarged from r to 2r. -/
theorem large_chain_right_factors {N d r : ℕ} (hrN : r ≤ N) (hd : 2 ≤ d)
    (hN : 2 * r < N) (b : Fin d) (H : ChainMatrix N d)
    (hlocal : IsRangeLocal hrN H)
    (hann : ∀ m ∈ evenOccupations N b, H.mulVec (dickeVector N m) = 0) :
    HasLocalRightFactors (show 2 * r ≤ N by omega) (evenOccupations N b) H := by
  classical
  obtain ⟨M, hM⟩ := hlocal
  let e (j : Fin N) := blockEmbedding hrN j
  have hall (δ : Fin d → ℤ) (u : Word N d) :
      ∑ j, shiftSum (M j) δ (u ∘ e j) = 0 := by
    have hz := large_chain_shift_zero hrN hd hN b H ⟨M, hM⟩ hann δ u
    rw [hM, shiftSum_sum] at hz
    simpa only [e, ← emb_block, shiftSum_emb] using hz
  obtain ⟨K, hK, hzK⟩ := local_decompose e M b hall
  let h₂ : 2 * r ≤ N := by omega
  let hrs : r ≤ 2 * r := by omega
  let F (j : Fin N) : ChainMatrix (2 * r) d := emb (offsetEmbedding hrs) (K j)
  have hprod (j : Fin N) :
      F j * (1 - jointSupport (2 * r) (evenOccupations N b)) = F j := by
    rw [mul_sub, mul_one]
    have hzero : F j * jointSupport (2 * r) (evenOccupations N b) = 0 := by
      apply annihilate_jointSupport
      apply all_dicke_of_shift_zero
      intro δ u
      exact (shiftSum_emb (offsetEmbedding hrs) (K j) δ u).trans (hzK j δ _)
    rw [hzero, sub_zero]
  refine ⟨F, ?_⟩
  calc
    H = ∑ j, embedBlock hrN j (M j) := hM
    _ = ∑ j, emb (e j) (M j) := by simp only [e, emb_block]
    _ = ∑ j, emb (e j) (K j) := hK.symm
    _ = ∑ j, embedBlock h₂ j (F j * (1 - jointSupport (2 * r) (evenOccupations N b))) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [hprod, ← emb_block]
      change emb (blockEmbedding hrN j) (K j) =
        emb (blockEmbedding h₂ j) (emb (offsetEmbedding hrs) (K j))
      rw [emb_trans, block_comp]

/-- Complete registered statement, strengthened by an explicit witness R = 2r. -/
theorem uniform_bound :
    ∀ (d r : ℕ), 2 ≤ d → 0 < r →
      ∃ R : ℕ, 0 < R ∧
        ∀ (N : ℕ) (hrN : r ≤ N) (label : Fin d) (H : ChainMatrix N d),
          H.IsHermitian → IsRangeLocal hrN H →
          (∀ m ∈ evenOccupations N label, H.mulVec (dickeVector N m) = 0) →
          HasLocalRightFactors (Nat.min_le_right R N) (evenOccupations N label) H := by
  intro d r hd hr
  refine ⟨2 * r, by omega, ?_⟩
  intro N hrN b H _ hlocal hann
  by_cases h : 2 * r < N
  · simpa [Nat.min_eq_left (show 2 * r ≤ N by omega)] using
      large_chain_right_factors hrN hd h b H hlocal hann
  · simpa [Nat.min_eq_right (show N ≤ 2 * r by omega)] using
      PC3778Small.full_chain_right_factors (show 0 < N by omega) b H hann

end PC3778Final

#print axioms PC3778Final.annihilate_jointSupport
#print axioms PC3778Final.large_chain_right_factors
#print axioms PC3778Final.uniform_bound
