import Challenge

open scoped BigOperators
open PhysicsCommons.PC003778

namespace PC3778Small

theorem occupation_total {N d : ℕ} (u : Word N d) :
    ∑ a, occupation u a = N := by
  classical
  unfold occupation
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  simp

theorem full_support_iff {N d : ℕ} (label : Fin d) (v : Word N d) :
    (∃ m ∈ evenOccupations N label, ∀ a, occupation v a ≤ m a) ↔
      occupation v ∈ evenOccupations N label := by
  constructor
  · rintro ⟨m, hm, hle⟩
    have hmN : (∑ a, m a) = N := hm.1
    have heq : occupation v = m := by
      funext a
      apply le_antisymm (hle a)
      by_contra! hlt
      have hs : (∑ i, occupation v i) < ∑ i, m i :=
        Finset.sum_lt_sum (fun i _ => hle i) ⟨a, Finset.mem_univ _, hlt⟩
      rw [occupation_total, hmN] at hs
      omega
    rwa [heq]
  · intro hv
    exact ⟨occupation v, hv, fun _ => le_rfl⟩

theorem full_projector_annihilation {N d : ℕ} (label : Fin d)
    (H : ChainMatrix N d)
    (hann : ∀ m ∈ evenOccupations N label, H.mulVec (dickeVector N m) = 0) :
    H * jointSupport N (evenOccupations N label) = 0 := by
  classical
  ext u v
  let q : ℂ := ((Finset.univ.filter fun w : Word N d =>
    occupation w = occupation v).card : ℂ)⁻¹
  by_cases hv : occupation v ∈ evenOccupations N label
  · have hcol (w : Word N d) :
        jointSupport N (evenOccupations N label) w v =
          q * dickeVector N (occupation v) w := by
      by_cases hw : occupation w = occupation v
      · simp [jointSupport, full_support_iff, dickeVector, hw, hv, q]
      · simp [jointSupport, dickeVector, hw]
    have hrow := congrFun (hann (occupation v) hv) u
    change (∑ w, H u w * dickeVector N (occupation v) w) = 0 at hrow
    simp only [Matrix.mul_apply, Matrix.zero_apply, hcol]
    calc
      (∑ w, H u w * (q * dickeVector N (occupation v) w)) =
          q * ∑ w, H u w * dickeVector N (occupation v) w := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro w _
        ring
      _ = 0 := by rw [hrow, mul_zero]
  · have hcol (w : Word N d) :
        jointSupport N (evenOccupations N label) w v = 0 := by
      by_cases hw : occupation w = occupation v
      · simp [jointSupport, full_support_iff, hw, hv]
      · simp [jointSupport, hw]
    simp [Matrix.mul_apply, hcol]

theorem embed_full_zero {N d : ℕ} [NeZero N] (K : ChainMatrix N d) :
    embedBlock (Nat.le_refl N) (0 : Fin N) K = K := by
  classical
  have hb : blockSite (Nat.le_refl N) (0 : Fin N) = id := by
    funext i
    simp [blockSite, id]
  ext u v
  simp [embedBlock, hb, Function.comp_def]

theorem full_chain_right_factors {N d : ℕ} (hN : 0 < N)
    (label : Fin d) (H : ChainMatrix N d)
    (hann : ∀ m ∈ evenOccupations N label, H.mulVec (dickeVector N m) = 0) :
    HasLocalRightFactors (Nat.le_refl N) (evenOccupations N label) H := by
  classical
  letI : NeZero N := ⟨Nat.ne_of_gt hN⟩
  let F : Fin N → ChainMatrix N d := fun j => if j = 0 then H else 0
  refine ⟨F, ?_⟩
  have hprod : H * (1 - jointSupport N (evenOccupations N label)) = H := by
    rw [mul_sub, mul_one, full_projector_annihilation label H hann, sub_zero]
  calc
    H = embedBlock (Nat.le_refl N) 0
        (F 0 * (1 - jointSupport N (evenOccupations N label))) := by
      simp [F, hprod, embed_full_zero]
    _ = ∑ j, embedBlock (Nat.le_refl N) j
        (F j * (1 - jointSupport N (evenOccupations N label))) := by
      symm
      apply Finset.sum_eq_single 0
      · intro j _ hj
        simp only [F, if_neg hj, zero_mul]
        ext u v
        simp [embedBlock]
      · simp

end PC3778Small

#print axioms PC3778Small.occupation_total
#print axioms PC3778Small.full_support_iff
#print axioms PC3778Small.full_projector_annihilation
#print axioms PC3778Small.full_chain_right_factors
