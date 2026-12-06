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


set_option maxHeartbeats 4000000
set_option maxRecDepth 4096


-- Proof module: Partial.lean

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


-- Proof module: SmallCase.lean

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


-- Proof module: ParityCore.lean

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


-- Proof module: MobiusCore.lean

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


-- Proof module: LiftCore.lean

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


-- Proof module: Geometry.lean

open scoped BigOperators
open PhysicsCommons.PC003778

namespace PC3778Geometry

variable {I J K A : Type*} [Fintype I] [Fintype J] [Fintype K]
  [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq A]

/-- Change the coordinates in the image of an embedding, leaving the complement fixed. -/
noncomputable def patch (e : I ↪ J) (u : J → A) (w : I → A) : J → A := by
  classical
  exact fun j => if h : ∃ i, e i = j then w (Classical.choose h) else u j

@[simp] theorem patch_inside (e : I ↪ J) (u : J → A) (w : I → A) (i : I) :
    patch e u w (e i) = w i := by
  classical
  unfold patch
  have h : ∃ k, e k = e i := ⟨i, rfl⟩
  rw [dif_pos h]
  exact congrArg w (e.injective (Classical.choose_spec h))

theorem patch_outside (e : I ↪ J) (u : J → A) (w : I → A) (j : J)
    (hj : j ∉ Set.range e) : patch e u w j = u j := by
  classical
  unfold patch
  have hn : ¬ ∃ i, e i = j := hj
  rw [dif_neg hn]

theorem patch_restrict (e : I ↪ J) (u v : J → A)
    (h : ∀ j ∉ Set.range e, v j = u j) :
    patch e u (v ∘ e) = v := by
  funext j
  by_cases hj : j ∈ Set.range e
  · obtain ⟨i, rfl⟩ := hj
    simp [Function.comp_def]
  · rw [patch_outside e u _ j hj, h j hj]

theorem patch_injective (e : I ↪ J) (u : J → A) :
    Function.Injective (patch e u) := by
  intro v w h
  funext i
  have hi := congrFun h (e i)
  simpa using hi

/-- Sum over all words agreeing with u outside the image of e. -/
theorem sum_patched [Fintype A] (e : I ↪ J) (u : J → A) (g : (J → A) → ℂ) :
    (∑ w : I → A, g (patch e u w)) =
      ∑ v ∈ Finset.univ.filter (fun v : J → A => ∀ j ∉ Set.range e, v j = u j), g v := by
  classical
  refine Finset.sum_bij (fun w _ => patch e u w) ?_ ?_ ?_ ?_
  · intro w _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact fun j hj => patch_outside e u w j hj
  · intro w _ w' _ h
    exact patch_injective e u h
  · intro v hv
    have h := (Finset.mem_filter.mp hv).2
    exact ⟨v ∘ e, Finset.mem_univ _, patch_restrict e u v h⟩
  · intros
    rfl

/-- Occupation count in integers, allowing subtraction of occupation vectors. -/
def intOcc (u : I → A) : A → ℤ := fun a =>
  ∑ i, if u i = a then (1 : ℤ) else 0

theorem intOcc_fin {N d : ℕ} (u : Word N d) (a : Fin d) :
    intOcc u a = (occupation u a : ℤ) := by
  classical
  unfold intOcc occupation
  rw [Finset.card_filter]
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  split <;> simp_all

/-- Locality of the change in occupation counts under patching. -/
theorem intOcc_patch (e : I ↪ J) (u : J → A) (w : I → A) :
    intOcc (patch e u w) - intOcc u = intOcc w - intOcc (u ∘ e) := by
  classical
  funext a
  change (∑ j, if patch e u w j = a then (1 : ℤ) else 0) -
      (∑ j, if u j = a then (1 : ℤ) else 0) =
    (∑ i, if w i = a then (1 : ℤ) else 0) -
      (∑ i, if u (e i) = a then (1 : ℤ) else 0)
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  let S : Finset J := Finset.univ.map e
  calc
    (∑ j, ((if patch e u w j = a then (1 : ℤ) else 0) -
      (if u j = a then (1 : ℤ) else 0))) =
      ∑ j ∈ S, ((if patch e u w j = a then (1 : ℤ) else 0) -
        (if u j = a then (1 : ℤ) else 0)) := by
      symm
      apply Finset.sum_subset (Finset.subset_univ S)
      intro j _ hj
      have hnot : j ∉ Set.range e := by
        rintro ⟨i, rfl⟩
        exact hj (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩)
      rw [patch_outside e u w j hnot]
      exact sub_self _
    _ = _ := by
      unfold S
      rw [Finset.sum_map]
      apply Finset.sum_congr rfl
      intro i _
      rw [patch_inside]

/-- Generic tensor-with-identity embedding, with any injective indexing of the block. -/
noncomputable def emb (e : I ↪ J) (M : Matrix (I → A) (I → A) ℂ) :
    Matrix (J → A) (J → A) ℂ := by
  classical
  exact fun u v =>
    if ∀ j ∉ Set.range e, u j = v j then M (u ∘ e) (v ∘ e) else 0

theorem emb_zero (e : I ↪ J) :
    emb (A := A) e 0 = 0 := by
  classical
  ext u v
  simp [emb]

theorem emb_add (e : I ↪ J) (M L : Matrix (I → A) (I → A) ℂ) :
    emb e (M + L) = emb e M + emb e L := by
  classical
  ext u v
  simp only [emb, Matrix.add_apply]
  split_ifs <;> simp_all

theorem emb_sub (e : I ↪ J) (M L : Matrix (I → A) (I → A) ℂ) :
    emb e (M - L) = emb e M - emb e L := by
  classical
  ext u v
  simp only [emb, Matrix.sub_apply]
  split_ifs <;> simp_all

theorem emb_sum {T : Type*} (S : Finset T) (e : I ↪ J)
    (M : T → Matrix (I → A) (I → A) ℂ) :
    emb e (∑ t ∈ S, M t) = ∑ t ∈ S, emb e (M t) := by
  classical
  ext u v
  by_cases h : ∀ j ∉ Set.range e, u j = v j <;>
    simp [emb, h, Matrix.sum_apply]

/-- Nested tensor embeddings agree with the composite site embedding. -/
theorem emb_trans (e : I ↪ J) (f : J ↪ K)
    (M : Matrix (I → A) (I → A) ℂ) :
    emb f (emb e M) = emb (e.trans f) M := by
  classical
  ext u v
  have heq : (∀ k ∉ Set.range f, u k = v k) ∧
      (∀ j ∉ Set.range e, u (f j) = v (f j)) ↔
      ∀ k ∉ Set.range (e.trans f), u k = v k := by
    constructor
    · rintro ⟨h₁, h₂⟩ k hk
      by_cases hf : k ∈ Set.range f
      · obtain ⟨j, rfl⟩ := hf
        apply h₂ j
        rintro ⟨i, rfl⟩
        exact hk ⟨i, rfl⟩
      · exact h₁ k hf
    · intro h
      constructor
      · intro k hk
        apply h k
        rintro ⟨i, rfl⟩
        exact hk ⟨e i, rfl⟩
      · intro j hj
        apply h (f j)
        rintro ⟨i, hi⟩
        exact hj ⟨i, f.injective hi⟩
  simp only [emb]
  change (if (∀ k ∉ Set.range f, u k = v k) then
    if (∀ j ∉ Set.range e, u (f j) = v (f j)) then
      M (u ∘ f ∘ e) (v ∘ f ∘ e) else 0 else 0) =
    if (∀ k ∉ Set.range (e.trans f), u k = v k) then
      M (u ∘ f ∘ e) (v ∘ f ∘ e) else 0
  by_cases h₁ : ∀ k ∉ Set.range f, u k = v k
  · by_cases h₂ : ∀ j ∉ Set.range e, u (f j) = v (f j)
    · have h₃ := heq.mp ⟨h₁, h₂⟩
      rw [if_pos h₁, if_pos h₂, if_pos h₃]
    · have h₃ : ¬ (∀ k ∉ Set.range (e.trans f), u k = v k) := fun h => h₂ (heq.mpr h).2
      rw [if_pos h₁, if_neg h₂, if_neg h₃]
  · have h₃ : ¬ (∀ k ∉ Set.range (e.trans f), u k = v k) := fun h => h₁ (heq.mpr h).1
    rw [if_neg h₁, if_neg h₃]

/-- Row sum for a fixed occupation shift, on an arbitrary site set. -/
noncomputable def shiftSum [Fintype A] (M : Matrix (I → A) (I → A) ℂ)
    (δ : A → ℤ) (u : I → A) : ℂ := by
  classical
  exact ∑ v, if intOcc v - intOcc u = δ then M u v else 0

theorem shiftSum_emb [Fintype A] (e : I ↪ J)
    (M : Matrix (I → A) (I → A) ℂ) (δ : A → ℤ) (u : J → A) :
    shiftSum (emb e M) δ u = shiftSum M δ (u ∘ e) := by
  classical
  unfold shiftSum
  let g : (J → A) → ℂ := fun v =>
    if intOcc v - intOcc u = δ then M (u ∘ e) (v ∘ e) else 0
  calc
    (∑ v, if intOcc v - intOcc u = δ then emb e M u v else 0) =
        ∑ v ∈ Finset.univ.filter (fun v : J → A => ∀ j ∉ Set.range e, v j = u j), g v := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro v _
      by_cases h : ∀ j ∉ Set.range e, v j = u j
      · have hh : ∀ j ∉ Set.range e, u j = v j := fun j hj => (h j hj).symm
        simp only [emb, g]
        rw [if_pos hh, if_pos h]
      · have hh : ¬ ∀ j ∉ Set.range e, u j = v j := fun h' =>
          h (fun j hj => (h' j hj).symm)
        simp only [emb, g]
        rw [if_neg hh, if_neg h]
        split_ifs <;> rfl
    _ = ∑ w : I → A, g (patch e u w) := (sum_patched e u g).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro w _
      have hr : patch e u w ∘ e = w := by funext i; simp
      simp [g, intOcc_patch e u w, hr]

/-- Cyclic block indices are injective, including the full-chain case. -/
def blockEmbedding {s N : ℕ} (hsN : s ≤ N) (start : Fin N) : Fin s ↪ Fin N where
  toFun := blockSite hsN start
  inj' := by
    intro i j h
    letI : NeZero N := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt start.isLt)⟩
    have hh : Fin.castLE hsN i = Fin.castLE hsN j := add_left_cancel h
    exact Fin.ext (congrArg (fun k : Fin N => k.val) hh)

theorem emb_block {s N d : ℕ} (hsN : s ≤ N) (start : Fin N) (M : ChainMatrix s d) :
    emb (blockEmbedding hsN start) M = embedBlock hsN start M := by
  classical
  ext u v
  have he : (⇑(blockEmbedding hsN start) : Fin s → Fin N) = blockSite hsN start := rfl
  simp only [emb, embedBlock, he]
  split_ifs <;> rfl

end PC3778Geometry

#print axioms PC3778Geometry.sum_patched
#print axioms PC3778Geometry.intOcc_patch
#print axioms PC3778Geometry.emb_trans
#print axioms PC3778Geometry.shiftSum_emb
#print axioms PC3778Geometry.blockEmbedding


-- Proof module: CubeCore.lean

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
  split <;> simp_all <;> norm_num

theorem sign_flip (i : I) (t : ℤ) (x : I → Bool) :
    sign t (flip i x) = -sign t x := by
  have hc := count_flip i x
  have hm : (count (flip i x) + t) % 2 = 0 ↔ (count x + t) % 2 ≠ 0 := by
    cases hx : x i <;> simp [hx] at hc <;> omega
  by_cases h : (count x + t) % 2 = 0
  · have hh : (count (flip i x) + t) % 2 ≠ 0 := fun h' => hm.mp h' h
    simp [sign, h, hh]
  · have hh : (count (flip i x) + t) % 2 = 0 := hm.mpr h
    simp [sign, h, hh]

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


-- Proof module: ShiftBridge.lean

open scoped BigOperators
open PhysicsCommons.PC003778
open PC3778Geometry

namespace PC3778Shift

variable {I A : Type*} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A]

theorem intOcc_total (u : I → A) : ∑ a, intOcc u a = (Fintype.card I : ℤ) := by
  classical
  unfold intOcc
  rw [Finset.sum_comm]
  simp

theorem intOcc_nonneg (u : I → A) (a : A) : 0 ≤ intOcc u a := by
  classical
  unfold intOcc
  exact Finset.sum_nonneg (fun i _ => by split <;> omega)

theorem shift_total (u v : I → A) : ∑ a, (intOcc v - intOcc u) a = 0 := by
  simp only [Pi.sub_apply, Finset.sum_sub_distrib, intOcc_total, sub_self]

theorem shiftSum_add (M L : Matrix (I → A) (I → A) ℂ) (δ : A → ℤ) (u : I → A) :
    shiftSum (M + L) δ u = shiftSum M δ u + shiftSum L δ u := by
  classical
  unfold shiftSum
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  by_cases h : intOcc v - intOcc u = δ <;> simp [h]

theorem shiftSum_sub (M L : Matrix (I → A) (I → A) ℂ) (δ : A → ℤ) (u : I → A) :
    shiftSum (M - L) δ u = shiftSum M δ u - shiftSum L δ u := by
  classical
  unfold shiftSum
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro v _
  by_cases h : intOcc v - intOcc u = δ <;> simp [h]

theorem shiftSum_sum {T : Type*} (S : Finset T)
    (M : T → Matrix (I → A) (I → A) ℂ) (δ : A → ℤ) (u : I → A) :
    shiftSum (∑ j ∈ S, M j) δ u = ∑ j ∈ S, shiftSum (M j) δ u := by
  classical
  unfold shiftSum
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  by_cases h : intOcc v - intOcc u = δ <;> simp [h, Matrix.sum_apply]

theorem shiftSum_no_input (M : Matrix (I → A) (I → A) ℂ) (δ : A → ℤ) (u : I → A)
    (h : ∀ v : I → A, intOcc v - intOcc u ≠ δ) : shiftSum M δ u = 0 := by
  classical
  simp [shiftSum, h]

theorem shiftSum_eq_sector (M : Matrix (I → A) (I → A) ℂ)
    (δ : A → ℤ) (u : I → A) :
    shiftSum M δ u = PC3778Lift.sector intOcc M δ u := by
  classical
  unfold shiftSum PC3778Lift.sector PC3778Lift.fiber
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro v _
  have he : intOcc v - intOcc u = δ ↔ intOcc v = intOcc u + δ := by
    constructor
    · intro h
      rw [← h]
      abel
    · intro h
      rw [h]
      abel
  simp [he]

theorem intOcc_eq_iff {N d : ℕ} (u v : Word N d) :
    intOcc u = intOcc v ↔ occupation u = occupation v := by
  constructor
  · intro h
    funext a
    have ha := congrFun h a
    rw [intOcc_fin, intOcc_fin] at ha
    exact_mod_cast ha
  · intro h
    funext a
    rw [intOcc_fin, intOcc_fin, h]

/-- Every sector row sum vanishes on the selected parity of input occupations. -/
theorem even_annihilator_shift {N d : ℕ} (b : Fin d) (H : ChainMatrix N d)
    (hann : ∀ m ∈ evenOccupations N b, H.mulVec (dickeVector N m) = 0)
    (δ : Fin d → ℤ) (u : Word N d) (hp : (intOcc u b + δ b) % 2 = 0) :
    shiftSum H δ u = 0 := by
  classical
  by_cases h : ∃ v : Word N d, intOcc v - intOcc u = δ
  · obtain ⟨v₀, hv₀⟩ := h
    have hm : occupation v₀ ∈ evenOccupations N b := by
      refine ⟨PC3778Small.occupation_total v₀, ?_⟩
      have hv := congrFun hv₀ b
      change intOcc v₀ b - intOcc u b = δ b at hv
      rw [intOcc_fin] at hv
      refine ⟨occupation v₀ b / 2, ?_⟩
      omega
    have he (v : Word N d) : intOcc v - intOcc u = δ ↔ occupation v = occupation v₀ := by
      rw [← hv₀, ← intOcc_eq_iff]
      constructor
      · intro h'
        have hh := congrArg (fun z : Fin d → ℤ => z + intOcc u) h'
        simpa only [sub_add_cancel] using hh
      · intro h'
        rw [h']
    have hh := congrFun (hann (occupation v₀) hm) u
    simpa [shiftSum, he, Matrix.mulVec, dotProduct, dickeVector, mul_ite] using hh
  · exact shiftSum_no_input H δ u (fun v hv => h ⟨v, hv⟩)

/-- In the large-chain regime, the official even-state hypothesis forces every
occupation-shift row sum to vanish, not just those with even input occupation. -/
theorem large_chain_shift_zero {N d r : ℕ} (hrN : r ≤ N) (hd : 2 ≤ d)
    (hN : 2 * r < N) (b : Fin d) (H : ChainMatrix N d)
    (hlocal : IsRangeLocal hrN H)
    (hann : ∀ m ∈ evenOccupations N b, H.mulVec (dickeVector N m) = 0)
    (δ : Fin d → ℤ) (u : Word N d) : shiftSum H δ u = 0 := by
  classical
  obtain ⟨terms, hterms⟩ := hlocal
  obtain ⟨a, ha⟩ : ∃ a : Fin d, a ≠ b := by
    let z : Fin d := ⟨0, by omega⟩
    let o : Fin d := ⟨1, by omega⟩
    by_cases h : z = b
    · refine ⟨o, ?_⟩
      intro ho
      have hh := congrArg Fin.val (ho.trans h.symm)
      change 1 = 0 at hh
      omega
    · exact ⟨z, h⟩
  obtain ⟨c, hc, x, hx⟩ := PC3778Cube.encode_surjective_at b a ha u
  let S (j : Fin N) : Finset (Fin N) := Finset.univ.map (blockEmbedding hrN j)
  let f (j : Fin N) (y : Fin N → Bool) : ℂ :=
    shiftSum (terms j) δ (PC3778Cube.encode b c y ∘ blockEmbedding hrN j)
  have hS (j : Fin N) : (S j).card ≤ r := by simp [S]
  have hloc (j : Fin N) (y z : Fin N → Bool)
      (h : ∀ i ∈ S j, y i = z i) : f j y = f j z := by
    unfold f
    congr 1
    funext i
    have he := h (blockEmbedding hrN j i)
      (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    simp [PC3778Cube.encode, Function.comp_def, he]
  have hsum (y : Fin N → Bool) :
      shiftSum H δ (PC3778Cube.encode b c y) = ∑ j, f j y := by
    rw [hterms, shiftSum_sum (Finset.univ : Finset (Fin N))]
    apply Finset.sum_congr rfl
    intro j _
    rw [← emb_block, shiftSum_emb]
  have hz (y : Fin N → Bool) (h : (PC3778Cube.count y + δ b) % 2 = 0) :
      ∑ j, f j y = 0 := by
    rw [← hsum]
    apply even_annihilator_shift b H hann
    rw [intOcc_fin, PC3778Cube.count_encode b c hc]
    exact h
  have hall := PC3778Cube.cube_rigidity hN S hS f hloc (δ b) hz x
  rw [← hx, hsum]
  exact hall

theorem all_dicke_of_shift_zero {N d : ℕ} (H : ChainMatrix N d)
    (h : ∀ δ u, shiftSum H δ u = 0) (m : Occupation d) :
    H.mulVec (dickeVector N m) = 0 := by
  classical
  let q : Fin d → ℤ := fun a => m a
  have he (v : Word N d) : intOcc v = q ↔ occupation v = m := by
    constructor
    · intro hh
      funext a
      have ha := congrFun hh a
      rw [intOcc_fin] at ha
      change (occupation v a : ℤ) = (m a : ℤ) at ha
      exact_mod_cast ha
    · intro hh
      funext a
      rw [intOcc_fin, hh]
  have hh := PC3778Lift.annihilate_indicator intOcc H (fun δ u => by
    rw [← shiftSum_eq_sector]
    exact h δ u) q
  have hv : (fun v : Word N d => if intOcc v = q then (1 : ℂ) else 0) = dickeVector N m := by
    funext v
    simp only [dickeVector, he]
  rw [hv] at hh
  exact hh

end PC3778Shift

#print axioms PC3778Shift.even_annihilator_shift
#print axioms PC3778Shift.large_chain_shift_zero
#print axioms PC3778Shift.all_dicke_of_shift_zero


-- Proof module: AnchorCore.lean

open scoped BigOperators
open PhysicsCommons.PC003778
open PC3778Geometry PC3778Shift

namespace PC3778Anchor

variable {I J A : Type*} [Fintype I] [Fintype J] [Fintype A]
  [DecidableEq I] [DecidableEq J] [DecidableEq A]

def support (e : J ↪ I) : Finset I := Finset.univ.map e

theorem mem_support (e : J ↪ I) (i : I) :
    i ∈ support e ↔ i ∈ Set.range e := by
  classical
  simp [support, Finset.mem_map, Set.mem_range]

def incl (S : Finset I) : ↥S ↪ I := ⟨Subtype.val, Subtype.val_injective⟩

noncomputable def subEmb (e : J ↪ I) (S : Finset I) (h : S ⊆ support e) : ↥S ↪ J := by
  classical
  let f : ↥S → J := fun i => Classical.choose ((mem_support e i.val).mp (h i.property))
  have hf (i : ↥S) : e (f i) = i.val :=
    Classical.choose_spec ((mem_support e i.val).mp (h i.property))
  refine ⟨f, ?_⟩
  intro i j hij
  apply Subtype.ext
  rw [← hf i, ← hf j, hij]

@[simp] theorem subEmb_apply (e : J ↪ I) (S : Finset I) (h : S ⊆ support e)
    (i : ↥S) : e (subEmb e S h i) = i.val := by
  classical
  exact Classical.choose_spec ((mem_support e i.val).mp (h i.property))

theorem subEmb_trans (e : J ↪ I) (S : Finset I) (h : S ⊆ support e) :
    (subEmb e S h).trans e = incl S := by
  ext i
  exact subEmb_apply e S h i

def anchor (c : A) (u : I → A) (T : Finset I) : I → A :=
  fun i => if i ∈ T then u i else c

def extend (c : A) (S : Finset I) (w : ↥S → A) : I → A :=
  fun i => if h : i ∈ S then w ⟨i, h⟩ else c

theorem anchor_extend (c : A) (u : I → A) (S T : Finset I) (h : T ⊆ S) :
    anchor c (extend c S (fun i : ↥S => u i)) T = anchor c u T := by
  funext i
  by_cases hi : i ∈ T
  · simp [anchor, extend, hi, h hi]
  · simp [anchor, hi]

theorem anchor_inter (c : A) (u : I → A) (T : Finset I) (e : J ↪ I) :
    anchor c u T ∘ e = anchor c u (T ∩ support e) ∘ e := by
  funext j
  have hj : e j ∈ support e := (mem_support e (e j)).mpr ⟨j, rfl⟩
  simp [Function.comp_def, anchor, hj]

/-- Anchored component of a local occupation-shift row sum, on a canonical site subtype. -/
noncomputable def g (e : J ↪ I) (M : Matrix (J → A) (J → A) ℂ)
    (δ : A → ℤ) (c : A) (S : Finset I) (w : ↥S → A) : ℂ :=
  PC3778Mobius.component
    (fun T => shiftSum M δ (anchor c (extend c S w) T ∘ e)) S

theorem g_restrict (e : J ↪ I) (M : Matrix (J → A) (J → A) ℂ)
    (δ : A → ℤ) (c : A) (S : Finset I) (u : I → A) :
    g e M δ c S (fun i : ↥S => u i) =
      PC3778Mobius.component (fun T => shiftSum M δ (anchor c u T ∘ e)) S := by
  classical
  unfold g PC3778Mobius.component
  apply Finset.sum_congr rfl
  intro T hT
  dsimp only
  rw [anchor_extend c u S T (Finset.mem_powerset.mp hT)]

theorem g_zero_outside (e : J ↪ I) (M : Matrix (J → A) (J → A) ℂ)
    (δ : A → ℤ) (c : A) (S : Finset I) (w : ↥S → A)
    (h : ¬ S ⊆ support e) : g e M δ c S w = 0 := by
  unfold g
  apply PC3778Mobius.component_zero_of_not_subset _ S (support e) _ h
  intro T
  rw [anchor_inter c (extend c S w) T e]

/-- The sum of anchored components reconstructs every local shift row sum. -/
theorem g_reconstruct (e : J ↪ I) (M : Matrix (J → A) (J → A) ℂ)
    (δ : A → ℤ) (c : A) (u : I → A) :
    (∑ S ∈ (support e).powerset, g e M δ c S (fun i : ↥S => u i)) =
      shiftSum M δ (u ∘ e) := by
  classical
  simp_rw [g_restrict]
  rw [PC3778Mobius.reconstruct]
  congr 1
  funext j
  have hj : e j ∈ support e := (mem_support e (e j)).mpr ⟨j, rfl⟩
  simp [anchor, Function.comp_def, hj]

/-- Components cancel site-set by site-set whenever the global shift row sum is zero. -/
theorem g_cancel {T : Type*} [Fintype T] (e : T → J ↪ I)
    (M : T → Matrix (J → A) (J → A) ℂ) (δ : A → ℤ) (c : A)
    (h : ∀ u : I → A, ∑ j, shiftSum (M j) δ (u ∘ e j) = 0)
    (S : Finset I) (w : ↥S → A) :
    (∑ j ∈ Finset.univ.filter (fun j => S ⊆ support (e j)),
      g (e j) (M j) δ c S w) = 0 := by
  classical
  unfold g
  apply PC3778Mobius.local_components_cancel (fun j => support (e j))
  · intro j U
    rw [anchor_inter c (extend c S w) U (e j)]
  · intro U
    exact h (anchor c (extend c S w) U)

/-- A non-reference count in a word cannot increase when some coordinates are reset. -/
theorem intOcc_anchor_le (c a : A) (hca : c ≠ a) (w : I → A) (T : Finset I) :
    intOcc (anchor c w T) a ≤ intOcc w a := by
  classical
  unfold intOcc
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : i ∈ T
  · simp [anchor, hi]
  · simp [anchor, hi, hca]
    split <;> omega

theorem intOcc_const_zero (c a : A) (hca : c ≠ a) :
    intOcc (fun _ : I => c) a = 0 := by
  simp [intOcc, hca]

/-- An anchored local word is a patch of a constant word on its canonical subset. -/
theorem anchor_local_patch (e : J ↪ I) (S : Finset I) (h : S ⊆ support e)
    (c : A) (w : ↥S → A) (T : Finset I) (hT : T ⊆ S) :
    anchor c (extend c S w) T ∘ e =
      patch (subEmb e S h) (fun _ : J => c)
        (anchor c w (S.attach.filter (fun i => i.val ∈ T))) := by
  classical
  funext j
  by_cases hj : j ∈ Set.range (subEmb e S h)
  · obtain ⟨i, rfl⟩ := hj
    rw [patch_inside]
    simp [Function.comp_def, anchor, extend, i.property]
  · rw [patch_outside _ _ _ _ hj]
    change anchor c (extend c S w) T (e j) = c
    have ht : e j ∉ T := by
      intro he
      let i : ↥S := ⟨e j, hT he⟩
      have hh : subEmb e S h i = j := e.injective (subEmb_apply e S h i)
      exact hj ⟨i, hh⟩
    simp [anchor, ht]

theorem intOcc_anchor_local_le (e : J ↪ I) (S : Finset I) (h : S ⊆ support e)
    (c a : A) (hca : c ≠ a) (w : ↥S → A) (T : Finset I) (hT : T ⊆ S) :
    intOcc (anchor c (extend c S w) T ∘ e) a ≤ intOcc w a := by
  classical
  rw [anchor_local_patch e S h c w T hT]
  have hh := congrFun (intOcc_patch (subEmb e S h) (fun _ : J => c)
    (anchor c w (S.attach.filter (fun i => i.val ∈ T)))) a
  simp only [Pi.sub_apply, intOcc_const_zero c a hca, sub_zero] at hh
  have he : (fun _ : J => c) ∘ subEmb e S h = (fun _ : ↥S => c) := rfl
  rw [he, intOcc_const_zero c a hca, sub_zero] at hh
  rw [hh]
  exact intOcc_anchor_le c a hca w _

/-- If a proposed shift would demand a negative occupation at a non-reference
label, then the entire anchored component vanishes. -/
theorem g_zero_negative (e : J ↪ I) (S : Finset I) (h : S ⊆ support e)
    (M : Matrix (J → A) (J → A) ℂ) (δ : A → ℤ) (c a : A)
    (hca : c ≠ a) (w : ↥S → A) (hn : intOcc w a + δ a < 0) :
    g e M δ c S w = 0 := by
  classical
  unfold g PC3778Mobius.component
  apply Finset.sum_eq_zero
  intro T hT
  have hle := intOcc_anchor_local_le e S h c a hca w T (Finset.mem_powerset.mp hT)
  have hz : shiftSum M δ (anchor c (extend c S w) T ∘ e) = 0 := by
    apply shiftSum_no_input
    intro v hv
    have hv' := congrFun hv a
    change intOcc v a - intOcc (anchor c (extend c S w) T ∘ e) a = δ a at hv'
    have hp := intOcc_nonneg v a
    omega
  dsimp only
  rw [hz, mul_zero]

end PC3778Anchor

#print axioms PC3778Anchor.g_reconstruct
#print axioms PC3778Anchor.g_cancel
#print axioms PC3778Anchor.intOcc_anchor_local_le
#print axioms PC3778Anchor.g_zero_negative


-- Proof module: Feasible.lean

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
      first | exact Fintype.sum_sigma (fun z : Z => if z.1 = a then (1 : ℤ) else 0) | exact Fintype.sum_sigma' (fun z : Z => if z.1 = a then (1 : ℤ) else 0) | exact?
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


-- Proof module: Correction.lean

open scoped BigOperators
open PC3778Geometry PC3778Shift PC3778Anchor PC3778Feasible

namespace PC3778Correction

variable {I J A : Type*} [Fintype I] [Fintype J] [Fintype A]
  [DecidableEq I] [DecidableEq J] [DecidableEq A]

noncomputable def correction (e : J ↪ I) (M : Matrix (J → A) (J → A) ℂ)
    (δ : A → ℤ) (c : A) (S : Finset I) : Matrix (J → A) (J → A) ℂ := by
  classical
  exact if h : S ⊆ support e then
    emb (subEmb e S h) (PC3778Lift.lift intOcc δ (g e M δ c S))
  else 0

noncomputable def totalCorrection (e : J ↪ I) (M : Matrix (J → A) (J → A) ℂ)
    (δ : A → ℤ) (c : A) : Matrix (J → A) (J → A) ℂ :=
  ∑ S ∈ (support e).powerset, correction e M δ c S

theorem correction_global (e : J ↪ I) (M : Matrix (J → A) (J → A) ℂ)
    (δ : A → ℤ) (c : A) (S : Finset I) :
    emb e (correction e M δ c S) =
      if S ⊆ support e then
        emb (incl S) (PC3778Lift.lift intOcc δ (g e M δ c S))
      else 0 := by
  classical
  by_cases h : S ⊆ support e
  · rw [correction, dif_pos h, if_pos h, emb_trans, subEmb_trans]
  · rw [correction, dif_neg h, if_neg h, emb_zero]

theorem correction_shift (e : J ↪ I) (M : Matrix (J → A) (J → A) ℂ)
    (δ ε : A → ℤ) (hδ : ∑ a, δ a = 0) (c : A) (hc : 0 ≤ δ c)
    (S : Finset I) (hS : S ⊆ support e) (u : I → A) :
    shiftSum (correction e M δ c S) ε (u ∘ e) =
      if δ = ε then g e M δ c S (fun i : ↥S => u i) else 0 := by
  classical
  rw [correction, dif_pos hS, shiftSum_emb, shiftSum_eq_sector]
  have he : (u ∘ e) ∘ subEmb e S hS = (fun i : ↥S => u i) := by
    funext i
    simp [Function.comp_def]
  rw [he]
  by_cases h : δ = ε
  · subst ε
    rw [if_pos rfl]
    apply PC3778Lift.sector_lift_self
    intro w hw
    exact g_zero_empty_fiber e S hS M δ hδ c hc w hw
  · rw [if_neg h, PC3778Lift.sector_lift_other _ _ _ _ h]

theorem totalCorrection_shift (e : J ↪ I) (M : Matrix (J → A) (J → A) ℂ)
    (δ ε : A → ℤ) (hδ : ∑ a, δ a = 0) (c : A) (hc : 0 ≤ δ c)
    (u : I → A) :
    shiftSum (totalCorrection e M δ c) ε (u ∘ e) =
      if δ = ε then shiftSum M δ (u ∘ e) else 0 := by
  classical
  unfold totalCorrection
  rw [shiftSum_sum]
  have he : (∑ S ∈ (support e).powerset,
      shiftSum (correction e M δ c S) ε (u ∘ e)) =
      ∑ S ∈ (support e).powerset,
        if δ = ε then g e M δ c S (fun i : ↥S => u i) else 0 := by
    apply Finset.sum_congr rfl
    intro S hS
    exact correction_shift e M δ ε hδ c hc S (Finset.mem_powerset.mp hS) u
  rw [he]
  by_cases h : δ = ε
  · simp only [h, if_true]
    exact g_reconstruct e M ε c u
  · simp [h]

/-- Every fixed-shift family of corrections sums to zero after global embedding. -/
theorem totalCorrection_cancel {T : Type*} [Fintype T] (e : T → J ↪ I)
    (M : T → Matrix (J → A) (J → A) ℂ) (δ : A → ℤ) (c : A)
    (h : ∀ u : I → A, ∑ j, shiftSum (M j) δ (u ∘ e j) = 0) :
    (∑ j, emb (e j) (totalCorrection (e j) (M j) δ c)) = 0 := by
  classical
  let P : Finset (Finset I) := (Finset.univ : Finset I).powerset
  have hP (j : T) : (support (e j)).powerset =
      P.filter (fun S => S ⊆ support (e j)) := by
    ext S
    simp [P, Finset.mem_powerset]
  have hj (j : T) : emb (e j) (totalCorrection (e j) (M j) δ c) =
      ∑ S ∈ P, if S ⊆ support (e j) then
        emb (incl S) (PC3778Lift.lift intOcc δ (g (e j) (M j) δ c S)) else 0 := by
    unfold totalCorrection
    rw [emb_sum, hP, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro S _
    by_cases hs : S ⊆ support (e j) <;>
      simp [hs, correction_global]
  simp_rw [hj]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro S _
  rw [← Finset.sum_filter, ← emb_sum, ← PC3778Lift.lift_sum]
  have hz : (fun w : ↥S → A =>
      ∑ j ∈ Finset.univ.filter (fun j => S ⊆ support (e j)),
        g (e j) (M j) δ c S w) = fun _ => 0 := by
    funext w
    exact g_cancel e M δ c h S w
  rw [hz, PC3778Lift.lift_zero, emb_zero]

end PC3778Correction

#print axioms PC3778Correction.correction_shift
#print axioms PC3778Correction.totalCorrection_shift
#print axioms PC3778Correction.totalCorrection_cancel


-- Proof module: Decompose.lean

open scoped BigOperators
open PC3778Geometry PC3778Shift PC3778Anchor PC3778Correction

namespace PC3778Decompose

variable {I J A : Type*} [Fintype I] [Fintype J] [Fintype A]
  [DecidableEq I] [DecidableEq J] [DecidableEq A]

/-- The finite set of occupation differences of two local words. -/
noncomputable def shifts (J A : Type*) [Fintype J] [Fintype A] [DecidableEq J] [DecidableEq A] :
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


-- Proof module: Final.lean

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
  inj' := fun i j h => Fin.ext (congrArg (fun k : Fin s => k.val) h)

theorem block_comp {r s N : ℕ} (hrs : r ≤ s) (hsN : s ≤ N) (j : Fin N) :
    (offsetEmbedding hrs).trans (blockEmbedding hsN j) =
      blockEmbedding (hrs.trans hsN) j := by
  apply Function.Embedding.ext
  intro i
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
    rw [hM, shiftSum_sum (Finset.univ : Finset (Fin N))] at hz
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

/-- Bounded-range right-projector decomposition for annihilators of all even occupations
of a designated label. The local factors may be non-Hermitian. -/
theorem evenOccupation_uniformLocalRightFactors :
    ∀ (d r : ℕ), 2 ≤ d → 0 < r →
      ∃ R : ℕ, 0 < R ∧
        ∀ (N : ℕ) (hrN : r ≤ N) (label : Fin d) (H : ChainMatrix N d),
          H.IsHermitian → IsRangeLocal hrN H →
          (∀ m ∈ evenOccupations N label, H.mulVec (dickeVector N m) = 0) →
          HasLocalRightFactors (Nat.min_le_right R N) (evenOccupations N label) H := PC3778Final.uniform_bound

#print axioms evenOccupation_uniformLocalRightFactors
