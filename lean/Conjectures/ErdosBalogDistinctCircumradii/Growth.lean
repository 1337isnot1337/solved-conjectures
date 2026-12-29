import Conjectures.ErdosBalogDistinctCircumradii.Consecutive
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Growth of value sets by counting consecutive values

This replaces the incidence bound on Cartesian products in the source by an elementary argument.
Let `φ` be continuous and take each value at most twice. Along consecutive elements `x < y` of a
finite set `T`, the values `φ x` and `φ y` are usually close in the order of a finite set `X`
containing them. If a bounded number of such value pairs determines the data, then `X` must be
much larger than `T`.
-/

namespace ErdosBalogDistinctCircumradii

open Finset

noncomputable section

/-- `φ` takes no value at three different points of `I`. -/
def TwoValued (I : Set ℝ) (φ : ℝ → ℝ) : Prop :=
  ∀ a ∈ I, ∀ b ∈ I, ∀ c ∈ I, a ≠ b → a ≠ c → b ≠ c → ¬ (φ a = φ b ∧ φ b = φ c)

open Classical in
/-- Elements of `X` met when moving from `a` to `b`, without `a`. -/
def between (X : Finset ℝ) (a b : ℝ) : Finset ℝ :=
  X.filter fun w => (a < w ∧ w ≤ b) ∨ (b ≤ w ∧ w < a)

theorem exists_value {φ : ℝ → ℝ} (hφ : Continuous φ) {x y w : ℝ} (hxy : x < y)
    (hw : (φ x < w ∧ w ≤ φ y) ∨ (φ y ≤ w ∧ w < φ x)) : ∃ t, x < t ∧ t ≤ y ∧ φ t = w := by
  have h : ∃ t ∈ Set.Icc x y, φ t = w := by
    rcases hw with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact intermediate_value_Icc hxy.le hφ.continuousOn ⟨h1.le, h2⟩
    · exact intermediate_value_Icc' hxy.le hφ.continuousOn ⟨h1, h2.le⟩
  obtain ⟨t, ⟨h1, h2⟩, ht⟩ := h
  refine ⟨t, lt_of_le_of_ne h1 ?_, h2, ht⟩
  rintro rfl
  rcases hw with ⟨h, -⟩ | ⟨-, h⟩
  · exact h.ne ht
  · exact h.ne' ht

theorem between_sum {I : Set ℝ} [hI : I.OrdConnected] {T : Finset ℝ} (hT : ∀ x ∈ T, x ∈ I)
    {φ : ℝ → ℝ} (hφ : Continuous φ) (h2 : TwoValued I φ) (X : Finset ℝ) :
    ∑ p ∈ consec T, (between X (φ p.1) (φ p.2)).card ≤ 2 * X.card := by
  classical
  simp only [between, card_filter]
  rw [sum_comm, mul_comm, ← smul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun w _ => ?_
  rw [← card_filter]
  by_contra hc
  push Not at hc
  obtain ⟨p, hp, q, hq, r, hr, hpq, hpr, hqr⟩ := two_lt_card.mp hc
  have key : ∀ p ∈ (consec T).filter (fun p => (φ p.1 < w ∧ w ≤ φ p.2) ∨ (φ p.2 ≤ w ∧ w < φ p.1)),
      ∃ t ∈ I, p ∈ consec T ∧ p.1 < t ∧ t ≤ p.2 ∧ φ t = w := by
    intro p hp
    obtain ⟨hpc, hw⟩ := mem_filter.mp hp
    obtain ⟨m1, m2, m3, -⟩ := mem_consec.mp hpc
    obtain ⟨t, t1, t2, t3⟩ := exists_value hφ m3 hw
    exact ⟨t, hI.out (hT _ m1) (hT _ m2) ⟨t1.le, t2⟩, hpc, t1, t2, t3⟩
  obtain ⟨a, aI, a0, a1, a2, a3⟩ := key p hp
  obtain ⟨b, bI, b0, b1, b2, b3⟩ := key q hq
  obtain ⟨c, cI, c0, c1, c2, c3⟩ := key r hr
  refine h2 a aI b bI c cI ?_ ?_ ?_ ⟨a3.trans b3.symm, b3.trans c3.symm⟩
  · rintro rfl; exact hpq (consec_unique a0 b0 a1 a2 b1 b2)
  · rintro rfl; exact hpr (consec_unique a0 c0 a1 a2 c1 c2)
  · rintro rfl; exact hqr (consec_unique b0 c0 b1 b2 c1 c2)

open Classical in
/-- Pairs of elements of `X` at most `q` steps apart. -/
def nearPairs (X : Finset ℝ) (q : ℕ) : Finset (ℝ × ℝ) :=
  (X ×ˢ X).filter fun p => (between X p.1 p.2).card ≤ q

theorem nearPairs_card (X : Finset ℝ) (q : ℕ) : (nearPairs X q).card ≤ X.card * (2 * q + 1) := by
  classical
  have hfib : ∀ a ∈ X, (X.filter fun b => (between X a b).card ≤ q).card ≤ 2 * q + 1 := by
    intro a _
    let U := X.filter fun b => (between X a b).card ≤ q ∧ a < b
    let D := X.filter fun b => (between X a b).card ≤ q ∧ b < a
    have hU : U.card ≤ q := by
      rcases U.eq_empty_or_nonempty with h | h
      · simp [h]
      · refine le_trans (card_le_card fun b hb => ?_) (mem_filter.mp (U.max'_mem h)).2.1
        exact mem_filter.mpr ⟨(mem_filter.mp hb).1,
          Or.inl ⟨(mem_filter.mp hb).2.2, U.le_max' b hb⟩⟩
    have hD : D.card ≤ q := by
      rcases D.eq_empty_or_nonempty with h | h
      · simp [h]
      · refine le_trans (card_le_card fun b hb => ?_) (mem_filter.mp (D.min'_mem h)).2.1
        exact mem_filter.mpr ⟨(mem_filter.mp hb).1,
          Or.inr ⟨D.min'_le b hb, (mem_filter.mp hb).2.2⟩⟩
    have hsub : (X.filter fun b => (between X a b).card ≤ q) ⊆ insert a (U ∪ D) := by
      intro b hb
      obtain ⟨h1, h2⟩ := mem_filter.mp hb
      rcases lt_trichotomy a b with h | h | h
      · simp [U, h1, h2, h]
      · simp [h]
      · simp [D, h1, h2, h]
    have := (card_le_card hsub).trans ((card_insert_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) 1))
    omega
  have : (nearPairs X q).card = ∑ a ∈ X, (X.filter fun b => (between X a b).card ≤ q).card := by
    simp only [nearPairs, card_filter, sum_product]
  rw [this]
  exact sum_le_card_nsmul _ _ _ hfib

theorem consec_left_unique {T : Finset ℝ} {p q : ℝ × ℝ} (hp : p ∈ consec T) (hq : q ∈ consec T)
    (h : p.1 = q.1) : p = q := by
  have hp' := (mem_consec.mp hp).2.2.1
  have hq' := (mem_consec.mp hq).2.2.1
  exact consec_unique hp hq (lt_min hp' (h ▸ hq')) (min_le_left _ _)
    (lt_min (h ▸ hp') hq') (min_le_right _ _)

theorem consec_right_unique {T : Finset ℝ} {p q : ℝ × ℝ} (hp : p ∈ consec T) (hq : q ∈ consec T)
    (h : p.2 = q.2) : p = q :=
  consec_unique hp hq (mem_consec.mp hp).2.2.1 le_rfl (h ▸ (mem_consec.mp hq).2.2.1) h.le

theorem few_far {I : Set ℝ} [I.OrdConnected] {T : Finset ℝ} (hT : ∀ x ∈ T, x ∈ I)
    {φ : ℝ → ℝ} (hφ : Continuous φ) (h2 : TwoValued I φ) (X : Finset ℝ) (q : ℕ) (e : ℝ)
    [DecidablePred fun p : ℝ × ℝ => q < (between X (φ p.1) (φ p.2)).card ∨ p.1 = e ∨ p.2 = e] :
    ((consec T).filter fun p => q < (between X (φ p.1) (φ p.2)).card ∨ p.1 = e ∨ p.2 = e).card ≤
      2 * X.card / (q + 1) + 2 := by
  classical
  let A := (consec T).filter fun p => q < (between X (φ p.1) (φ p.2)).card
  let B := (consec T).filter fun p => p.1 = e
  let C := (consec T).filter fun p => p.2 = e
  have hA : A.card ≤ 2 * X.card / (q + 1) := by
    rw [Nat.le_div_iff_mul_le (Nat.succ_pos q), ← smul_eq_mul]
    refine (card_nsmul_le_sum A _ _ fun p hp => (mem_filter.mp hp).2).trans ?_
    exact (sum_le_sum_of_subset (filter_subset _ _)).trans (between_sum hT hφ h2 X)
  have hB : B.card ≤ 1 := card_le_one.mpr fun p hp p' hp' =>
    consec_left_unique (mem_filter.mp hp).1 (mem_filter.mp hp').1
      ((mem_filter.mp hp).2.trans (mem_filter.mp hp').2.symm)
  have hC : C.card ≤ 1 := card_le_one.mpr fun p hp p' hp' =>
    consec_right_unique (mem_filter.mp hp).1 (mem_filter.mp hp').1
      ((mem_filter.mp hp).2.trans (mem_filter.mp hp').2.symm)
  have hsub : ((consec T).filter fun p => q < (between X (φ p.1) (φ p.2)).card ∨ p.1 = e ∨
      p.2 = e) ⊆ A ∪ (B ∪ C) := by
    intro p hp
    simp only [mem_filter, mem_union, A, B, C] at hp ⊢
    tauto
  have h1 := card_le_card hsub
  have h2 := card_union_le A (B ∪ C)
  have h3 := card_union_le B C
  omega

/-- The counting inequality with a free closeness parameter `q`. -/
theorem growth_count {ω : Type*} {k : ℕ} {I : Set ℝ} [I.OrdConnected] {T : Finset ℝ}
    (hT : ∀ x ∈ T, x ∈ I) (Ω : Finset ω) (E : Finset (ℝ × ℝ)) (hE : E ⊆ consec T)
    (Φ : ω → Fin k → ℝ → ℝ) (hΦ : ∀ a j, Continuous (Φ a j))
    (h2 : ∀ a ∈ Ω, ∀ j, TwoValued I (Φ a j)) (exc : ω → Fin k → ℝ) (X : Fin k → Finset ℝ) (K : ℕ)
    (hX : ∀ j, (X j).card ≤ K)
    (hmem : ∀ a ∈ Ω, ∀ j, ∀ x ∈ T, x ≠ exc a j → Φ a j x ∈ X j) (M : ℕ)
    (hfib : ∀ S ⊆ Ω ×ˢ E, (∀ s ∈ S, ∀ s' ∈ S, ∀ j, Φ s.1 j s.2.1 = Φ s'.1 j s'.2.1 ∧
      Φ s.1 j s.2.2 = Φ s'.1 j s'.2.2) → S.card ≤ M) (q : ℕ) :
    Ω.card * E.card ≤ M * (K * (2 * q + 1)) ^ k + Ω.card * (k * (2 * K / (q + 1) + 2)) := by
  classical
  let far : ω → ℝ × ℝ → Prop := fun a p => ∃ j, q < (between (X j) (Φ a j p.1) (Φ a j p.2)).card ∨
    p.1 = exc a j ∨ p.2 = exc a j
  let W := (Ω ×ˢ E).filter fun s => ¬ far s.1 s.2
  let Z := (Ω ×ˢ E).filter fun s => far s.1 s.2
  have hsplit : Z.card + W.card = Ω.card * E.card := by
    rw [← card_product]; exact card_filter_add_card_filter_not _
  have hZ : Z.card ≤ Ω.card * (k * (2 * K / (q + 1) + 2)) := by
    have : Z.card = ∑ a ∈ Ω, (E.filter fun p => far a p).card := by
      simp only [Z, card_filter, sum_product]
    rw [this]
    refine sum_le_card_nsmul _ _ _ fun a ha => ?_
    have hsub : (E.filter fun p => far a p) ⊆ univ.biUnion fun j => (consec T).filter fun p =>
        q < (between (X j) (Φ a j p.1) (Φ a j p.2)).card ∨ p.1 = exc a j ∨ p.2 = exc a j := by
      intro p hp
      obtain ⟨hpE, j, hj⟩ := mem_filter.mp hp
      exact mem_biUnion.mpr ⟨j, mem_univ j, mem_filter.mpr ⟨hE hpE, hj⟩⟩
    refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
    refine (sum_le_card_nsmul _ _ (2 * K / (q + 1) + 2) fun j _ => ?_).trans_eq (by simp)
    refine (few_far hT (hΦ a j) (h2 a ha j) (X j) q (exc a j)).trans ?_
    exact Nat.add_le_add_right (Nat.div_le_div_right (Nat.mul_le_mul_left 2 (hX j))) 2
  let g : ω × (ℝ × ℝ) → Fin k → ℝ × ℝ := fun s j => (Φ s.1 j s.2.1, Φ s.1 j s.2.2)
  have hW : W.card ≤ M * (K * (2 * q + 1)) ^ k := by
    have h1 : W.card ≤ M * (Fintype.piFinset fun j => nearPairs (X j) q).card := by
      refine card_le_mul_card_image_of_maps_to (f := g) ?_ M ?_
      · intro s hs
        obtain ⟨hs, hf⟩ := mem_filter.mp hs
        obtain ⟨h1, h2⟩ := mem_product.mp hs
        obtain ⟨m1, m2, -⟩ := mem_consec.mp (hE h2)
        simp only [far, not_exists, not_or, not_lt] at hf
        refine Fintype.mem_piFinset.mpr ?_
        intro j
        exact mem_filter.mpr ⟨mem_product.mpr ⟨hmem _ h1 j _ m1 (hf j).2.1,
          hmem _ h1 j _ m2 (hf j).2.2⟩, (hf j).1⟩
      · intro b _
        refine hfib _ (fun s hs => (mem_filter.mp (mem_filter.mp hs).1).1) ?_
        intro s hs s' hs' j
        have := congrFun ((mem_filter.mp hs).2.trans (mem_filter.mp hs').2.symm) j
        exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
    refine h1.trans (Nat.mul_le_mul_left _ ?_)
    rw [Fintype.card_piFinset]
    refine (prod_le_prod (g := fun _ => K * (2 * q + 1)) fun j _ => ?_).trans_eq (by simp)
    exact (nearPairs_card _ _).trans (Nat.mul_le_mul_right _ (hX j))
  omega

/-- The power form of the counting inequality. -/
theorem growth {ω : Type*} {k : ℕ} (hk : k ≤ 3) {I : Set ℝ} [I.OrdConnected] {T : Finset ℝ}
    (hT : ∀ x ∈ T, x ∈ I) (Ω : Finset ω) (E : Finset (ℝ × ℝ)) (hE : E ⊆ consec T)
    (Φ : ω → Fin k → ℝ → ℝ) (hΦ : ∀ a j, Continuous (Φ a j))
    (h2 : ∀ a ∈ Ω, ∀ j, TwoValued I (Φ a j)) (exc : ω → Fin k → ℝ) (X : Fin k → Finset ℝ) (K : ℕ)
    (hX : ∀ j, (X j).card ≤ K)
    (hmem : ∀ a ∈ Ω, ∀ j, ∀ x ∈ T, x ≠ exc a j → Φ a j x ∈ X j) (M : ℕ)
    (hfib : ∀ S ⊆ Ω ×ˢ E, (∀ s ∈ S, ∀ s' ∈ S, ∀ j, Φ s.1 j s.2.1 = Φ s'.1 j s'.2.1 ∧
      Φ s.1 j s.2.2 = Φ s'.1 j s'.2.2) → S.card ≤ M)
    (hET : T.card ≤ E.card + 3) (hs : 40 ≤ T.card) (hsK : T.card ≤ 4 * K) :
    Ω.card * T.card ^ (k + 1) ≤ 2 * M * (132 * K ^ 2) ^ k := by
  set s := T.card
  set q := 64 * K / s with hq
  have hs0 : 0 < s := by omega
  have h := growth_count hT Ω E hE Φ hΦ h2 exc X K hX hmem M hfib q
  have q1 : q * s ≤ 64 * K := Nat.div_mul_le_self _ _
  have q2 : 64 * K < (q + 1) * s := by
    have := Nat.lt_div_mul_add (a := 64 * K) hs0
    rw [← hq] at this; linarith
  have hd : 32 * (2 * K / (q + 1)) ≤ s := by
    have h1 : 2 * K / (q + 1) * (q + 1) ≤ 2 * K := Nat.div_mul_le_self _ _
    have h3 : (32 * (2 * K / (q + 1))) * (q + 1) < s * (q + 1) := by linarith
    exact (Nat.lt_of_mul_lt_mul_right h3).le
  have hbad : k * (2 * K / (q + 1) + 2) ≤ 3 * (2 * K / (q + 1) + 2) := Nat.mul_le_mul_right _ hk
  have hgood : s ≤ 2 * E.card - 2 * (k * (2 * K / (q + 1) + 2)) := by omega
  have h3 : Ω.card * s ≤ 2 * M * (K * (2 * q + 1)) ^ k := by
    set b := k * (2 * K / (q + 1) + 2)
    have h4 : s + 2 * b ≤ 2 * E.card := by omega
    have h5 := Nat.mul_le_mul_left Ω.card h4
    nlinarith
  have h6 : K * (2 * q + 1) * s ≤ 132 * K ^ 2 := by nlinarith
  calc Ω.card * s ^ (k + 1) = Ω.card * s * s ^ k := by ring
    _ ≤ 2 * M * (K * (2 * q + 1)) ^ k * s ^ k := Nat.mul_le_mul_right _ h3
    _ = 2 * M * (K * (2 * q + 1) * s) ^ k := by rw [mul_pow (K * (2 * q + 1)) s k]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h6 k)

end

end ErdosBalogDistinctCircumradii
