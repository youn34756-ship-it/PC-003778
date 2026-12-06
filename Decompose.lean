import Correction

open scoped BigOperators
open PC3778Geometry PC3778Shift PC3778Anchor PC3778Correction

namespace PC3778Decompose

variable {I J A : Type*} [Fintype I] [Fintype J] [Fintype A]
  [DecidableEq I] [DecidableEq J] [DecidableEq A]

/-- The finite set of occupation differences of two local words. -/
noncomputable def shifts (J A : Type*) [Fintype J] [Fintype A] [DecidableEq A] :
    Finset (A → ℤ) := by
  classical
  exact (Finset.univ : Finset ((J → A) × (J → A))).image
    (fun p => intOcc p.2 - intOcc p.1)

theorem shift_mem (u v : J → A) : intOcc v - intOcc u ∈ shifts J A := by
  classical
  unfold shifts
  exact Finset.mem_image.mpr ⟨(u, v), Finset.mem_univ _, rfl⟩

theorem shift_sum_zero (δ : A → ℤ) (h : δ ∈ shifts J A) : ∑ a, δ a = 0 := by
  classical
  unfold shifts at h
  obtain ⟨⟨u, v⟩, _, hv⟩ := Finset.mem_image.mp h
  rw [← hv]
  exact shift_total u v

theorem reference_exists (b : A) (δ : A → ℤ) (hδ : ∑ a, δ a = 0) :
    ∃ c, 0 ≤ δ c := by
  classical
  by_contra! h
  have hn : (∑ a, δ a) < 0 :=
    Finset.sum_neg (fun a _ => h a) (Finset.univ_nonempty_iff.mpr ⟨b⟩)
  omega

noncomputable def reference (b : A) (δ : A → ℤ) : A := by
  classical
  exact if h : ∃ c, 0 ≤ δ c then Classical.choose h else b

theorem reference_nonnegative (b : A) (δ : A → ℤ) (hδ : ∑ a, δ a = 0) :
    0 ≤ δ (reference b δ) := by
  classical
  have h := reference_exists b δ hδ
  rw [reference, dif_pos h]
  exact Classical.choose_spec h

/-- A sum of local matrices whose global shift row sums vanish admits a decomposition
into matrices on the very same supports whose own shift row sums vanish. -/
theorem local_decompose {T : Type*} [Fintype T] (e : T → J ↪ I)
    (M : T → Matrix (J → A) (J → A) ℂ) (b : A)
    (hall : ∀ δ (u : I → A), ∑ j, shiftSum (M j) δ (u ∘ e j) = 0) :
    ∃ K : T → Matrix (J → A) (J → A) ℂ,
      (∑ j, emb (e j) (K j)) = (∑ j, emb (e j) (M j)) ∧
      ∀ j δ w, shiftSum (K j) δ w = 0 := by
  classical
  let D := shifts J A
  let C (j : T) (δ : A → ℤ) := totalCorrection (e j) (M j) δ (reference b δ)
  let K (j : T) := M j - ∑ δ ∈ D, C j δ
  refine ⟨K, ?_, ?_⟩
  · calc
      (∑ j, emb (e j) (K j)) =
          (∑ j, emb (e j) (M j)) - ∑ j, ∑ δ ∈ D, emb (e j) (C j δ) := by
        simp only [K, emb_sub, emb_sum, Finset.sum_sub_distrib]
      _ = _ := by
        rw [Finset.sum_comm]
        have hz : (∑ δ ∈ D, ∑ j, emb (e j) (C j δ)) = 0 := by
          apply Finset.sum_eq_zero
          intro δ _
          exact totalCorrection_cancel e M δ (reference b δ) (hall δ)
        rw [hz, sub_zero]
  · intro j ε w
    let u : I → A := patch (e j) (fun _ => b) w
    have hu : u ∘ e j = w := by
      funext i
      simp [u]
    rw [← hu]
    change shiftSum (M j - ∑ δ ∈ D, C j δ) ε (u ∘ e j) = 0
    rw [shiftSum_sub, shiftSum_sum]
    have hsum : (∑ δ ∈ D, shiftSum (C j δ) ε (u ∘ e j)) =
        ∑ δ ∈ D, if δ = ε then shiftSum (M j) δ (u ∘ e j) else 0 := by
      apply Finset.sum_congr rfl
      intro δ hδ
      have ht := shift_sum_zero (J := J) δ hδ
      exact totalCorrection_shift (e j) (M j) δ ε ht
        (reference b δ) (reference_nonnegative b δ ht) u
    rw [hsum]
    by_cases hε : ε ∈ D
    · rw [Finset.sum_eq_single ε]
      · simp
      · intro δ _ hne
        simp [hne]
      · intro h
        exact (h hε).elim
    · have hz : shiftSum (M j) ε (u ∘ e j) = 0 := by
        apply shiftSum_no_input
        intro v hv
        exact hε (hv ▸ shift_mem (u ∘ e j) v)
      have hs : (∑ δ ∈ D, if δ = ε then shiftSum (M j) δ (u ∘ e j) else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro δ hδ
        have hne : δ ≠ ε := fun he => hε (he ▸ hδ)
        simp [hne]
      rw [hz, hs, sub_zero]

end PC3778Decompose

#print axioms PC3778Decompose.local_decompose
