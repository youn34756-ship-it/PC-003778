import Challenge

open scoped BigOperators
open PhysicsCommons.PC003778

namespace PC3778Partial

theorem bound_positive (r : ℕ) (hr : 0 < r) : 0 < 2 * r := by omega

theorem outside_union {N r : ℕ} (hN : 2 * r < N)
    (A B : Finset (Fin N)) (hA : A.card ≤ r) (hB : B.card ≤ r) :
    ∃ i : Fin N, i ∉ A ∪ B := by
  classical
  by_contra! h
  have hu : A ∪ B = Finset.univ := by
    ext i
    simp [h i]
  have hc := Finset.card_union_le A B
  rw [hu, Finset.card_univ, Fintype.card_fin] at hc
  omega

theorem reference_label {d : ℕ} (hd : 0 < d) (δ : Fin d → ℤ)
    (hδ : ∑ a, δ a = 0) : ∃ c, 0 ≤ δ c := by
  classical
  by_contra! h
  have hn : (∑ a, δ a) < 0 := by
    apply Finset.sum_neg
    · intro i hi
      exact h i
    · exact Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩
  omega

theorem occupation_total {N d : ℕ} (u : Word N d) :
    ∑ a, occupation u a = N := by
  classical
  unfold occupation
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  simp

end PC3778Partial

#print axioms PC3778Partial.bound_positive
#print axioms PC3778Partial.outside_union
#print axioms PC3778Partial.reference_label
#print axioms PC3778Partial.occupation_total
