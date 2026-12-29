import Conjectures.PolynomialRemovalThresholdsDense.Box
import Mathlib.Combinatorics.SimpleGraph.Regularity.Lemma

/-!
# Clusters of a dense graph

A form of Szemerédi's regularity lemma for graphs of given minimum degree: after deleting a small
part of the vertices, the parts and their dense regular pairs form a weighted graph with nearly the
same minimum degree. Then positive proportions of the parts of a clique contain a positive proportion
of all cliques.
-/

namespace FoxWigdersonRemovalThresholds

open Finset SimpleGraph

/-- `n` as a real number, for the size of a finite set of vertices. -/
local notation "‖" s "‖" => ((Finset.card s : ℕ) : ℝ)

open Classical in
/-- For every subset `B'` of `B` of density at least `ε`, all but a proportion `ε` of the vertices of
`A` have at least `d |B'|` neighbours in `B'`. -/
def LowerReg {V : Type*} (G : SimpleGraph V) (ε d : ℝ) (A B : Finset V) : Prop :=
  ∀ B' ⊆ B, ε * ‖B‖ ≤ ‖B'‖ →
    ‖A.filter fun a => ‖B'.filter fun b => G.Adj a b‖ < d * ‖B'‖‖ ≤ ε * ‖A‖

open Classical in
theorem lowerReg_of_isUniform {V : Type*} {G : SimpleGraph V} {ε' ε d : ℝ} {A B : Finset V}
    (h : G.IsUniform ε' A B) (h1 : ε' ≤ ε) (h2 : ε' ≤ d) (hd : 2 * d ≤ G.edgeDensity A B) :
    LowerReg G ε d A B := by
  intro B' hB' hB
  by_contra! hcon
  set A' := A.filter fun a => ‖B'.filter fun b => G.Adj a b‖ < d * ‖B'‖ with hA'
  have h3 := h (filter_subset _ _ : A' ⊆ A) hB'
    (le_trans (by rw [mul_comm]; gcongr) hcon.le) (le_trans (by rw [mul_comm]; gcongr) hB)
  have h4 : d < G.edgeDensity A' B' := by
    have := (abs_lt.1 h3).1
    linarith
  have hA0 : (0 : ℝ) < ‖A'‖ := lt_of_le_of_lt
    (mul_nonneg (h.pos.le.trans h1) (Nat.cast_nonneg _)) hcon
  obtain ⟨a, ha⟩ := card_pos.1 (Nat.cast_pos.1 hA0)
  have hB0 : (0 : ℝ) < ‖B'‖ := by
    rcases (Nat.cast_nonneg (α := ℝ) B'.card).eq_or_lt with h0 | h0
    · have := (mem_filter.1 ha).2
      rw [← h0, mul_zero] at this
      exact absurd this (not_lt.2 (Nat.cast_nonneg _))
    · exact h0
  rw [edgeDensity_def] at h4
  push_cast at h4
  rw [lt_div_iff₀ (by positivity)] at h4
  have h5 : (‖G.interedges A' B'‖ : ℝ) = ∑ a ∈ A', ‖B'.filter fun b => G.Adj a b‖ := by
    rw [interedges_def, card_filter, sum_product]
    simp_rw [card_filter]
    push_cast
    rfl
  have h6 : ∑ a ∈ A', ‖B'.filter fun b => G.Adj a b‖ ≤ ∑ _a ∈ A', d * ‖B'‖ :=
    sum_le_sum fun a ha => (mem_filter.1 ha).2.le
  rw [sum_const, nsmul_eq_mul, ← h5] at h6
  linarith

open Classical in
/-- The regularity lemma for graphs of large minimum degree. -/
theorem exists_clusters {η d ε : ℝ} (hη : 0 < η) (hε : 0 < ε) (hd : 0 < d) (hd' : d ≤ η / 8) :
    ∃ M n₀ : ℕ, 0 < M ∧ ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (δ : ℝ),
      n₀ ≤ Fintype.card V → 0 < Fintype.card V → (∀ v, δ * Fintype.card V ≤ G.degree v) →
      ∃ (κ : Type) (_ : Fintype κ) (Q : κ → Finset V) (R : SimpleGraph κ), Fintype.card κ ≤ M ∧
        (∀ i j, i ≠ j → Disjoint (Q i) (Q j)) ∧
        (∀ i, (Fintype.card V : ℝ) ≤ 2 * M * ‖Q i‖) ∧
        (∀ i j, R.Adj i j → LowerReg G ε d (Q i) (Q j)) ∧
        (∀ i, (δ - η) * Fintype.card V ≤ ∑ j with R.Adj i j, ‖Q j‖) ∧
        (1 - η) * Fintype.card V ≤ ∑ j, ‖Q j‖ := by
  set e := η / 8 with he
  have he0 : 0 < e := by positivity
  let ε' := min (min ε d) (e ^ 2)
  have hε' : 0 < ε' := by positivity
  obtain ⟨l, hl⟩ := exists_nat_gt (2 / e)
  let M := SzemerediRegularity.bound ε' l
  refine ⟨M, max l M, SzemerediRegularity.bound_pos _ _, fun V _ G δ hn hV hδ => ?_⟩
  obtain ⟨P, hP, hlP, hPM, hU⟩ := szemeredi_regularity G hε' ((le_max_left _ _).trans hn)
  set n : ℝ := (Fintype.card V : ℝ) with hndef
  have hn0 : 0 < n := by rw [hndef]; exact_mod_cast hV
  set k := P.parts.card with hk
  have hk0 : 0 < k := by
    have : (0 : ℝ) < l := lt_trans (by positivity) hl
    exact (Nat.cast_pos.1 this).trans_le hlP
  have hkn : k ≤ Fintype.card V := hPM.trans ((le_max_right _ _).trans hn)
  have hk0' : (0 : ℝ) < k := by exact_mod_cast hk0
  have hkn' : (k : ℝ) ≤ n := by rw [hndef]; exact_mod_cast hkn
  -- sizes of parts
  have hup : ∀ A ∈ P.parts, ‖A‖ ≤ 2 * n / k := by
    intro A hA
    have h1 : ‖A‖ ≤ ((Fintype.card V / k : ℕ) : ℝ) + 1 := by
      exact_mod_cast hP.card_part_le_average_add_one hA
    have h2 : ((Fintype.card V / k : ℕ) : ℝ) ≤ n / k := Nat.cast_div_le
    have h3 : 1 ≤ n / k := (one_le_div hk0').2 hkn'
    have : 2 * n / k = n / k + n / k := by ring
    linarith
  have hlow : ∀ A ∈ P.parts, n ≤ 2 * k * ‖A‖ := by
    intro A hA
    have h1 : Fintype.card V / k ≤ A.card := hP.average_le_card_part hA
    have h2 : Fintype.card V < k * (Fintype.card V / k + 1) := Nat.lt_mul_div_succ _ hk0
    have h3 : 1 ≤ Fintype.card V / k := (Nat.one_le_div_iff hk0).2 hkn
    have h4 : Fintype.card V ≤ 2 * k * A.card := by nlinarith
    rw [hndef]
    exact_mod_cast h4
  have hkl : 2 * n / k ≤ e * n := by
    have h1 : 2 / e < k := hl.trans_le (by exact_mod_cast hlP)
    rw [div_lt_iff₀ he0] at h1
    rw [div_le_iff₀ hk0']
    nlinarith
  have hsumP : ∑ A ∈ P.parts, ‖A‖ = n := by
    have := P.sum_card_parts
    rw [hndef, ← card_univ]
    exact_mod_cast this
  -- parts with many irregular partners
  let irr : Finset V → Finset (Finset V) := fun A =>
    P.parts.filter fun B => A ≠ B ∧ ¬ G.IsUniform ε' A B
  let good : Finset V → Prop := fun A => ((irr A).card : ℝ) ≤ e * k
  have hbad : ((P.parts.filter fun A => ¬ good A).card : ℝ) ≤ e * k := by
    have h1 : ∑ A ∈ P.parts, ((irr A).card : ℝ) ≤ ((P.nonUniforms G ε').card : ℝ) := by
      have h0 : (P.parts.sigma irr).card ≤ (P.nonUniforms G ε').card := by
        refine card_le_card_of_injOn (fun x => (x.1, x.2)) (fun x hx => ?_) fun x _ y _ h => ?_
        · obtain ⟨h1, h2⟩ := mem_sigma.1 hx
          obtain ⟨h2, h3, h4⟩ := mem_filter.1 h2
          exact (Finpartition.mk_mem_nonUniforms P G).2 ⟨h1, h2, h3, h4⟩
        · exact Sigma.ext (Prod.ext_iff.1 h).1 (heq_of_eq (Prod.ext_iff.1 h).2)
      rw [card_sigma] at h0
      exact_mod_cast h0
    have h2 : ((P.nonUniforms G ε').card : ℝ) ≤ k ^ 2 * e ^ 2 := by
      refine (show _ ≤ _ from hU).trans ?_
      have h3 : ((P.parts.card * (P.parts.card - 1) : ℕ) : ℝ) ≤ k ^ 2 := by
        rw [sq]
        exact_mod_cast Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      exact mul_le_mul h3 (min_le_right _ _) hε'.le (by positivity)
    have h3 : ((P.parts.filter fun A => ¬ good A).card : ℝ) * (e * k) ≤ k ^ 2 * e ^ 2 := by
      rw [← nsmul_eq_mul]
      refine (card_nsmul_le_sum _ (fun A => ((irr A).card : ℝ)) _ fun A hA =>
        (not_le.1 (mem_filter.1 hA).2).le).trans (le_trans ?_ (h1.trans h2))
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.cast_nonneg _
    have h4 : 0 < e * k := by positivity
    nlinarith
  have hsize : ∀ S : Finset (Finset V), S ⊆ P.parts → (S.card : ℝ) ≤ e * k →
      ∑ A ∈ S, ‖A‖ ≤ 2 * e * n := by
    intro S hS hSc
    refine (sum_le_card_nsmul _ _ _ fun A hA => hup A (hS hA)).trans ?_
    rw [nsmul_eq_mul]
    calc _ ≤ e * k * (2 * n / k) := by gcongr
      _ = _ := by field_simp
  let R₀ : Finset V → Finset V → Prop := fun A B =>
    A ≠ B ∧ G.IsUniform ε' A B ∧ 2 * d ≤ G.edgeDensity A B
  let R : SimpleGraph (P.parts.filter good) :=
    { Adj := fun A B => R₀ A B
      symm := ⟨fun A B h => ⟨h.1.symm, h.2.1.symm, by rw [edgeDensity_comm]; exact h.2.2⟩⟩
      loopless := ⟨fun A h => h.1 rfl⟩ }
  refine ⟨P.parts.filter good, Finset.fintypeCoeSort _, fun A => A.1, R, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Fintype.card_coe]
    exact (card_filter_le _ _).trans hPM
  · exact fun A B hAB => P.disjoint (mem_filter.1 A.2).1 (mem_filter.1 B.2).1
      fun h => hAB (Subtype.ext h)
  · intro A
    refine (hlow A (mem_filter.1 A.2).1).trans ?_
    gcongr
  · intro A B hAB
    exact lowerReg_of_isUniform hAB.2.1 ((min_le_left _ _).trans (min_le_left _ _))
      ((min_le_left _ _).trans (min_le_right _ _)) hAB.2.2
  · rintro ⟨A, hA⟩
    obtain ⟨hA1, hA2⟩ := mem_filter.1 hA
    have hA0 : (0 : ℝ) < ‖A‖ := by
      exact_mod_cast (P.nonempty_of_mem_parts hA1).card_pos
    -- the edges at `A`
    have h1 : ∀ v : V, (G.degree v : ℝ) = ∑ B ∈ P.parts, ‖B.filter fun b => G.Adj v b‖ := by
      intro v
      rw [← card_neighborFinset_eq_degree]
      have h2 : G.neighborFinset v = P.parts.biUnion fun B => B.filter fun b => G.Adj v b := by
        ext b
        simp only [mem_neighborFinset, mem_biUnion, mem_filter]
        refine ⟨fun h => ?_, fun ⟨_, _, _, h⟩ => h⟩
        obtain ⟨B, hB, hb⟩ := P.exists_mem (mem_univ b)
        exact ⟨B, hB, hb, h⟩
      rw [h2, card_biUnion]
      · push_cast; rfl
      · intro B hB C hC hBC
        exact disjoint_filter_filter (P.disjoint hB hC hBC)
    have h2 : δ * n * ‖A‖ ≤ ∑ B ∈ P.parts, ‖G.interedges A B‖ := by
      have h3 : ∑ v ∈ A, (G.degree v : ℝ) = ∑ B ∈ P.parts, ‖G.interedges A B‖ := by
        simp_rw [h1]
        rw [sum_comm]
        refine sum_congr rfl fun B _ => ?_
        rw [interedges_def, card_filter, sum_product]
        simp_rw [card_filter]
        push_cast
        rfl
      rw [← h3, mul_comm, ← nsmul_eq_mul]
      exact card_nsmul_le_sum _ _ _ fun v _ => hδ v
    -- the contribution of one part
    have h3 : ∀ B ∈ P.parts, ‖G.interedges A B‖ ≤ ‖A‖ * ((if good B ∧ R₀ A B then ‖B‖ else 0) +
        ((if B = A then ‖B‖ else 0) + (if B ∈ irr A then ‖B‖ else 0) +
          (if ¬ good B then ‖B‖ else 0) + 2 * d * ‖B‖)) := by
      intro B hB
      have hB0 : (0 : ℝ) < ‖B‖ := by
        exact_mod_cast (P.nonempty_of_mem_parts hB).card_pos
      have h4 : ‖G.interedges A B‖ ≤ ‖A‖ * ‖B‖ := by
        exact_mod_cast G.card_interedges_le_mul A B
      have hx : ∀ p : Prop, [Decidable p] → (0 : ℝ) ≤ if p then ‖B‖ else 0 := by
        intro p _; split_ifs <;> positivity
      have hd0 : 0 ≤ 2 * d * ‖B‖ := by positivity
      by_cases hc : (good B ∧ R₀ A B) ∨ B = A ∨ B ∈ irr A ∨ ¬ good B
      · refine h4.trans (mul_le_mul_of_nonneg_left ?_ hA0.le)
        have a1 := hx (good B ∧ R₀ A B)
        have a2 := hx (B = A)
        have a3 := hx (B ∈ irr A)
        have a4 := hx (¬ good B)
        rcases hc with hc | hc | hc | hc
        · rw [ite_eq_left hc]; linarith
        · rw [ite_eq_left hc] at a2 ⊢; linarith
        · rw [ite_eq_left (c := B ∈ irr A) hc] at a3 ⊢; linarith
        · rw [ite_eq_left (c := ¬ good B) hc] at a4 ⊢; linarith
      · push Not at hc
        obtain ⟨c1, c2, c3, c4⟩ := hc
        have c5 : (G.edgeDensity A B : ℝ) < 2 * d := by
          by_contra! c6
          refine c1 c4 ⟨Ne.symm c2, ?_, c6⟩
          by_contra c7
          exact c3 (mem_filter.2 ⟨hB, Ne.symm c2, c7⟩)
        rw [edgeDensity_def] at c5
        push_cast at c5
        rw [div_lt_iff₀ (by positivity)] at c5
        have a1 := hx (good B ∧ R₀ A B)
        have a2 := hx (B = A)
        have a3 := hx (B ∈ irr A)
        have a4 := hx (¬ good B)
        refine c5.le.trans ?_
        calc 2 * d * (‖A‖ * ‖B‖) = ‖A‖ * (2 * d * ‖B‖) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hA0.le
    have h4 := h2.trans (sum_le_sum h3)
    rw [← mul_sum, sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum,
      hsumP, mul_comm (δ * n)] at h4
    have h5 := le_of_mul_le_mul_left h4 hA0
    have b1 : (∑ B ∈ P.parts, if B = A then ‖B‖ else 0) ≤ e * n := by
      rw [sum_ite_eq' P.parts A, ite_eq_left hA1]
      exact (hup A hA1).trans hkl
    have b2 : (∑ B ∈ P.parts, if B ∈ irr A then ‖B‖ else 0) ≤ 2 * e * n := by
      rw [← sum_filter]
      have : (P.parts.filter fun B => B ∈ irr A) ⊆ irr A := fun B hB => (mem_filter.1 hB).2
      refine hsize _ (filter_subset _ _) (le_trans ?_ hA2)
      exact_mod_cast card_le_card this
    have b3 : (∑ B ∈ P.parts, if ¬ good B then ‖B‖ else 0) ≤ 2 * e * n := by
      rw [← sum_filter]
      exact hsize _ (filter_subset _ _) hbad
    have b4 : (∑ B ∈ P.parts, if good B ∧ R₀ A B then ‖B‖ else 0) =
        ∑ B with R.Adj ⟨A, hA⟩ B, ‖B.1‖ := by
      rw [sum_filter]
      refine Eq.trans ?_ (sum_coe_sort (P.parts.filter good)
        fun B => if R₀ A B then ‖B‖ else 0).symm
      rw [sum_filter]
      exact sum_congr rfl fun B _ => ite_and _ _ _ _
    refine (le_trans ?_ b4.le).trans (le_of_eq (sum_congr (by ext; simp) fun _ _ => rfl))
    have b5 : 2 * d * n ≤ 2 * e * n := by gcongr
    have b6 : η * n = 8 * e * n := by rw [he]; ring
    have b7 : 0 < e * n := by positivity
    linarith [sub_mul δ η n]
  · have h1 := sum_filter_add_sum_filter_not P.parts good fun A => ‖A‖
    have h2 := hsize _ (filter_subset _ _) hbad
    rw [hsumP] at h1
    have h3 : ∑ A : (P.parts.filter good), ‖A.1‖ = ∑ A ∈ P.parts.filter good, ‖A‖ :=
      sum_coe_sort (P.parts.filter good) fun A => ‖A‖
    have b6 : η * n = 8 * e * n := by rw [he]; ring
    have b7 : 0 < e * n := by positivity
    rw [h3]
    linarith [sub_mul 1 η n]

end FoxWigdersonRemovalThresholds
