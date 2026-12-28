import Conjectures.ErdosMoserBilevelSubgraphs.Algorithm

/-!
# Theorem 4: the guarantees

With the parameters of Section 8 the blocks produced by the procedure of `Algorithm.lean` have
at least the guaranteed number of edges, in the sparse regime and at fixed density.
-/

namespace ErdosMoserBilevelSubgraphs

open Finset Real Filter
open scoped Topology

variable {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]

open scoped Classical in
/-- The Section 4 summation for a packing whose classes satisfy the density bound. -/
private theorem sparse_total {V : Type*} [Fintype V] {G : SimpleGraph V} {h : ℝ}
    (hl : Large h) (hm : (G.edgeFinset.card : ℝ) = exp h ^ 2)
    (hn : (Fintype.card V : ℝ) ≤ 11 * exp h * h)
    {T L : ℕ} (hT : 2 * h ≤ T ∧ (T : ℝ) ≤ 3 * h) (hL : (L : ℝ) ≤ h ^ 7)
    {Res : Finset V} (hRes : (Res.card : ℝ) ≤ T * L + 1)
    {β : Blocks V} (hv : Packing G Res L T 1 β)
    (hR : ((roots β).card : ℝ) ≤ 200 * exp h / h ^ 3)
    (hbd : ∀ i j, i ≤ j → i < T → (cls Res β i).Nonempty → i + 1 ≤ (cls Res β j).card →
      (adjCount G (cls Res β i) (cls Res β j) : ℝ) ≤
        (((L : ℝ) / (cls Res β i).card) ^ (((i : ℝ) + 1)⁻¹) + (i : ℝ) / (cls Res β j).card)
          * ((cls Res β i).card * (cls Res β j).card)) :
    cst * exp h * (h - 6000 - 30 * log h) ≤ total β := by
  classical
  set X := exp h with hXdef
  set D := D5 h with hDdef
  set r := rp h with hrdef
  have h0 := hl.pos
  have hbig := hl.big
  have h1h : (1 : ℝ) ≤ h := le_trans (by norm_num) hbig
  have hlog := hl.log_le
  have hlog1 := hl.one_le_log
  have hX0 : 0 < X := exp_pos h
  have hD : 0.98 * h ≤ D ∧ D ≤ h := by
    unfold D D5
    constructor <;> linarith
  have hD0 : 0 < D := lt_of_lt_of_le (by positivity) hD.1
  have hr := hl.r_bounds
  have hr100 : (100 : ℝ) ≤ r := by exact_mod_cast hr.1
  have hXpow : ∀ (k : ℕ) (C : ℝ), k ≤ 12 → C ≤ 10 ^ 12 → C * h ^ k ≤ X :=
    fun k C hk hC => hl.pow_le hk hC
  have hc := cst_bounds
  have hα := alpha_pos
  have hαb := alpha_bounds
  set B := total β with hBdef
  set n := Fintype.card V with hndef
  let v : ℕ → ℝ := fun i => ((cls Res β i).card : ℝ)
  set J := (range (T + 1)).filter (fun i => X / h ^ 5 ≤ v i) with hJdef
  set I := J.filter (fun i => r ≤ i) with hIdef
  have hJr : ∀ i ∈ J, i ≤ T ∧ X / h ^ 5 ≤ v i := by
    intro i hi
    rw [hJdef, mem_filter, mem_range] at hi
    exact ⟨by omega, hi.2⟩
  have hIJ : ∀ i ∈ I, i ∈ J ∧ r ≤ i := fun i hi => mem_filter.1 hi
  have hv0 : ∀ i ∈ J, 0 < v i := fun i hi =>
    lt_of_lt_of_le (div_pos hX0 (pow_pos h0 5)) (hJr i hi).2
  set S := (range (T + 1)).filter (fun i => i ∉ J) with hSdef
  set Z := Res ∪ roots β ∪ S.biUnion (cls Res β) with hZdef
  set W := I.biUnion (cls Res β) with hWdef
  set Wlow := (J.filter (fun i => ¬ r ≤ i)).biUnion (cls Res β) with hWlow
  set WJ := J.biUnion (cls Res β) with hWJ
  have hdisjc : ∀ K : Finset ℕ, (K : Set ℕ).PairwiseDisjoint (cls Res β) :=
    fun K i _ j _ hij => disjoint_cls hv hij
  have hcover : (univ : Finset V) ⊆ Z ∪ WJ := by
    intro y _
    by_cases h1 : y ∈ Res
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ h1))
    by_cases h2 : y ∈ roots β
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _ h2))
    have h3 : y ∈ elig Res β := by
      rw [elig, Finset.mem_sdiff, mem_union]
      exact ⟨mem_univ _, not_or.2 ⟨h1, h2⟩⟩
    rw [← biUnion_cls hv le_rfl, mem_biUnion] at h3
    obtain ⟨i, hi, hyi⟩ := h3
    by_cases hiJ : i ∈ J
    · exact mem_union_right _ (mem_biUnion.2 ⟨i, hiJ, hyi⟩)
    exact mem_union_left _ (mem_union_right _ (mem_biUnion.2
      ⟨i, mem_filter.2 ⟨hi, hiJ⟩, hyi⟩))
  have hsumJ : ∑ i ∈ J, v i ≤ n := by
    have h1 : (∑ i ∈ J, (cls Res β i).card) = WJ.card := by
      rw [hWJ, card_biUnion (hdisjc J)]
    have h2 : WJ.card ≤ n := card_le_univ WJ
    simp only [v]
    exact_mod_cast h1 ▸ h2
  let u : ℕ → ℝ := fun i => ((i : ℝ) + 1) / D
  have hu0 : ∀ i, 0 < u i := fun i => div_pos (by positivity) hD0
  let w : ℕ → ℝ := fun i => u i * v i / X
  have hw0 : ∀ i ∈ J, 0 ≤ w i := fun i hi =>
    div_nonneg (mul_nonneg (hu0 i).le (hv0 i hi).le) hX0.le
  set Wt := ∑ i ∈ I, w i with hWt
  have hWt0 : 0 ≤ Wt := sum_nonneg fun i hi => hw0 i (hIJ i hi).1
  have hWtup : Wt * (D * X) ≤ (1 + 1 / (r : ℝ)) * B := by
    have h1 : ∑ i ∈ I, ((i : ℝ) + 1) * v i ≤ (1 + 1 / (r : ℝ)) * B := by
      have h2 : ∑ i ∈ I, ((i : ℝ) + 1) * v i ≤ ∑ i ∈ I, (1 + 1 / (r : ℝ)) * ((i : ℝ) * v i) := by
        refine sum_le_sum fun i hi => ?_
        rw [← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (hv0 i (hIJ i hi).1).le
        have h3 : (r : ℝ) ≤ i := by exact_mod_cast (hIJ i hi).2
        have h4 : 1 ≤ 1 / (r : ℝ) * i := by
          rw [one_div_mul_eq_div, one_le_div (by linarith)]; exact h3
        linarith
      refine h2.trans ?_
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have h3 : B = ∑ i ∈ range (T + 1), i * (cls Res β i).card := total_eq_sum_cls hv le_rfl
      rw [h3]
      push_cast
      exact sum_le_sum_of_subset_of_nonneg ((filter_subset _ _).trans (filter_subset _ _))
        fun i _ _ => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have e : Wt * (D * X) = ∑ i ∈ I, ((i : ℝ) + 1) * v i := by
      rw [hWt, sum_mul]
      refine sum_congr rfl fun i _ => ?_
      simp only [w, u]
      field_simp
    rw [e]
    exact h1
  set err := 3 * h ^ 6 / X with herr
  have herr0 : 0 ≤ err := div_nonneg (mul_nonneg (by norm_num) (pow_nonneg h0.le 6)) hX0.le
  have herrh : err ≤ 1 / h ^ 4 := by
    rw [herr, div_le_div_iff₀ hX0 (pow_pos h0 4), one_mul]
    refine le_trans (le_of_eq ?_) (hXpow 10 3 (by norm_num) (by norm_num))
    ring
  have hdens : ∀ i ∈ J, ∀ j ∈ J, i ≤ j → i < T →
      (adjCount G (cls Res β i) (cls Res β j) : ℝ) ≤ (exp (-1 / u i) + err) * (v i * v j) := by
    intro i hi j hj hij hiT
    have hvi := (hJr i hi).2
    have hvj := (hJr j hj).2
    have hcard : i + 1 ≤ (cls Res β j).card := by
      have h1 : (T : ℝ) + 1 ≤ v j := by
        refine le_trans ?_ hvj
        rw [le_div_iff₀ (pow_pos h0 5)]
        have : (T : ℝ) + 1 ≤ 4 * h := by linarith [hT.2]
        refine (mul_le_mul_of_nonneg_right this (pow_nonneg h0.le 5)).trans ?_
        refine le_trans (le_of_eq ?_) (hXpow 6 4 (by norm_num) (by norm_num))
        ring
      have h2 : T + 1 ≤ (cls Res β j).card := by
        simp only [v] at h1; exact_mod_cast h1
      omega
    have hsp' := hbd i j hij hiT (card_pos.1 (Nat.cast_pos.1 (hv0 i hi))) hcard
    refine hsp'.trans (mul_le_mul_of_nonneg_right (add_le_add ?_ ?_)
      (mul_nonneg (hv0 i hi).le (hv0 j hj).le))
    swap
    · change (i : ℝ) / v j ≤ err
      rw [herr, div_le_div_iff₀ (hv0 j hj) hX0]
      have h1 : (i : ℝ) ≤ 3 * h := le_trans (by exact_mod_cast hiT.le) hT.2
      have h2 : X ≤ v j * h ^ 5 := by rwa [div_le_iff₀ (pow_pos h0 5)] at hvj
      refine (mul_le_mul h1 h2 hX0.le (mul_nonneg (by norm_num) h0.le)).trans_eq ?_
      ring
    change ((L : ℝ) / v i) ^ (((i : ℝ) + 1)⁻¹) ≤ exp (-1 / u i)
    have h1 : (L : ℝ) / v i ≤ exp (-D) := by
      have e : exp (-D) = h ^ 12 / X := by
        have e1 : -D = ((12 : ℕ) : ℝ) * log h - h := by
          unfold D D5; push_cast; ring
        rw [e1, exp_sub, exp_nat_mul, exp_log h0]
      rw [e, div_le_div_iff₀ (hv0 i hi) hX0]
      have h2 : X ≤ v i * h ^ 5 := by rwa [div_le_iff₀ (pow_pos h0 5)] at hvi
      refine (mul_le_mul hL h2 hX0.le (pow_nonneg h0.le 7)).trans_eq ?_
      ring
    refine (rpow_le_rpow (div_nonneg (Nat.cast_nonneg _) (hv0 i hi).le) h1
      (inv_nonneg.2 (by positivity))).trans_eq ?_
    rw [← exp_mul]
    congr 1
    have := hD0.ne'
    simp only [u]
    field_simp
  have huT : 2 ≤ u T := by
    simp only [u]
    rw [le_div_iff₀ hD0]
    linarith [hD.2, hT.1]
  have hpair : ∀ i ∈ J, ∀ j ∈ J, i ≤ j → (adjCount G (cls Res β i) (cls Res β j) : ℝ)
      ≤ X ^ 2 * (alpha * (w i * w j)) + err * (v i * v j) := by
    intro i hi j hj hij
    have hiT := (hJr i hi).1
    have hjT := (hJr j hj).1
    have hvv : 0 ≤ v i * v j := mul_nonneg (hv0 i hi).le (hv0 j hj).le
    have hmain : X ^ 2 * (alpha * (w i * w j)) = alpha * (u i * u j) * (v i * v j) := by
      have := hX0.ne'
      simp only [w]
      field_simp
    rw [hmain]
    by_cases hlt : i < T
    swap
    · have hi' : i = T := by omega
      have hj' : j = T := by omega
      have h1 : (adjCount G (cls Res β i) (cls Res β j) : ℝ) ≤ v i * v j := by
        simp only [v]; exact_mod_cast adjCount_le G _ _
      have h2 : 1 ≤ alpha * (u i * u j) := by
        rw [hi', hj']
        have h3 : 4 ≤ u T * u T := by
          have := mul_le_mul huT huT zero_le_two (hu0 T).le
          linarith
        have h4 := mul_le_mul hαb.1 h3 (by norm_num) hα.le
        linarith
      have := le_mul_of_one_le_left hvv h2
      have := mul_nonneg herr0 hvv
      linarith
    have huij : u i ≤ u j := by
      have : (i : ℝ) ≤ j := by exact_mod_cast hij
      exact div_le_div_of_nonneg_right (by linarith) hD0.le
    have h1 := hdens i hi j hj hij hlt
    have h2 : exp (-1 / u i) ≤ alpha * (u i * u j) := by
      have h3 := exp_neg_le_alpha_div (one_div_pos.2 (hu0 i))
      have e : alpha / (1 / u i) ^ 2 = alpha * (u i * u i) := by
        rw [div_pow, one_pow, div_div_eq_mul_div, div_one, sq]
      rw [neg_div]
      refine h3.trans (e.le.trans ?_)
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left huij (hu0 i).le) hα.le
    have h4 := mul_le_mul_of_nonneg_right h2 hvv
    linarith
  have hpair' : ∀ i ∈ J, ∀ j ∈ J, (adjCount G (cls Res β i) (cls Res β j) : ℝ)
      ≤ X ^ 2 * (alpha * (w i * w j)) + err * (v i * v j) := by
    intro i hi j hj
    rcases le_total i j with hij | hij
    · exact hpair i hi j hj hij
    · rw [adjCount_comm, mul_comm (w i), mul_comm (v i)]
      exact hpair j hj i hi hij
  have hlow : ∀ i ∈ J, i < r → ∀ j ∈ J, (adjCount G (cls Res β i) (cls Res β j) : ℝ)
      ≤ (1 / h ^ 5 + err) * (v i * v j) := by
    intro i hi hir j hj
    have hrT : (r : ℝ) ≤ T := by
      have := hr.2.2
      linarith [hT.1]
    have hrT' : r ≤ T := by exact_mod_cast hrT
    have hexpi : exp (-1 / u i) ≤ 1 / h ^ 5 := by
      have e : (1 : ℝ) / h ^ 5 = exp (-(5 * log h)) := by
        rw [exp_neg, show (5 : ℝ) * log h = ((5 : ℕ) : ℝ) * log h by norm_num, exp_nat_mul,
          exp_log h0, one_div]
      rw [e]
      refine exp_le_exp.2 ?_
      have h2 : (i : ℝ) + 1 ≤ r := by exact_mod_cast hir
      have h3 : 5 * log h * ((i : ℝ) + 1) ≤ D := by
        have h4 := mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ 5 * log h)
        linarith [hr.2.1, hD.1]
      have h5 : -1 / u i = -(D / ((i : ℝ) + 1)) := by
        simp only [u]
        rw [neg_div, one_div_div]
      rw [h5, neg_le_neg_iff, le_div_iff₀ (by positivity)]
      exact h3
    have hiT : i < T := lt_of_lt_of_le hir hrT'
    have hvv : 0 ≤ v i * v j := mul_nonneg (hv0 i hi).le (hv0 j hj).le
    rcases le_total i j with hij | hij
    · exact (hdens i hi j hj hij hiT).trans
        (mul_le_mul_of_nonneg_right (add_le_add hexpi le_rfl) hvv)
    -- the smaller label is `j`
    have hjr : j < T := lt_of_le_of_lt hij hiT
    have h1 := hdens j hj i hi hij hjr
    rw [adjCount_comm, mul_comm (v i)]
    refine h1.trans (mul_le_mul_of_nonneg_right (add_le_add ?_ le_rfl)
      (by rwa [mul_comm]))
    refine le_trans (exp_le_exp.2 ?_) hexpi
    have : u j ≤ u i := by
      have : (j : ℝ) ≤ i := by exact_mod_cast hij
      exact div_le_div_of_nonneg_right (by linarith) hD0.le
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact one_div_le_one_div_of_le (hu0 j) this
  have hZc : (Z.card : ℝ) ≤ 202 * X / h ^ 3 := by
    have h1 : Z.card ≤ Res.card + (roots β).card + ∑ i ∈ S, (cls Res β i).card :=
      (card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _) card_biUnion_le)
    have h3 : ∀ i ∈ S, v i ≤ X / h ^ 5 := by
      intro i hi
      rw [hSdef, mem_filter] at hi
      by_contra hcon
      exact hi.2 (mem_filter.2 ⟨hi.1, (not_le.1 hcon).le⟩)
    have h4 : ∑ i ∈ S, v i ≤ X / h ^ 3 := by
      refine (sum_le_card_nsmul _ _ _ h3).trans ?_
      rw [nsmul_eq_mul]
      have h5 : (S.card : ℝ) ≤ h ^ 2 := by
        have : S.card ≤ T + 1 := (card_filter_le _ _).trans (card_range _).le
        have : (S.card : ℝ) ≤ T + 1 := by exact_mod_cast this
        have h6 : 4 * h ≤ h ^ 2 := by
          rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) h0.le
        linarith [hT.2]
      refine (mul_le_mul_of_nonneg_right h5 (div_nonneg hX0.le (pow_nonneg h0.le 5))).trans_eq ?_
      field_simp
    have h6 : (T : ℝ) * L + 1 ≤ X / h ^ 3 := by
      rw [le_div_iff₀ (pow_pos h0 3)]
      have h7 : (T : ℝ) * L ≤ 3 * h * h ^ 7 :=
        mul_le_mul hT.2 hL (Nat.cast_nonneg _) (mul_nonneg (by norm_num) h0.le)
      have h8 : (1 : ℝ) ≤ h ^ 8 := one_le_pow₀ h1h
      have h9 : (T : ℝ) * L + 1 ≤ 4 * h ^ 8 := by
        have e : 3 * h * h ^ 7 = 3 * h ^ 8 := by ring
        linarith
      refine (mul_le_mul_of_nonneg_right h9 (pow_nonneg h0.le 3)).trans ?_
      refine le_trans (le_of_eq ?_) (hXpow 11 4 (by norm_num) (by norm_num))
      ring
    have h10 : (Z.card : ℝ) ≤ Res.card + (roots β).card + ∑ i ∈ S, v i := by
      simp only [v]; exact_mod_cast h1
    have e : 202 * X / h ^ 3 = X / h ^ 3 + 200 * X / h ^ 3 + X / h ^ 3 := by ring
    linarith
  have hdec : adjCount G univ univ
      ≤ 2 * (Z.card * n) + 2 * adjCount G Wlow WJ + adjCount G W W := by
    have h1 := adjCount_mono G hcover hcover
    have h2 := adjCount_union_le G Z WJ (Z ∪ WJ)
    have h4 : adjCount G Z (Z ∪ WJ) ≤ Z.card * n :=
      (adjCount_le G _ _).trans (Nat.mul_le_mul_left _ (card_le_univ _))
    have h5 := adjCount_union_le' G Z WJ WJ
    have h6 : adjCount G WJ Z ≤ Z.card * n := by
      rw [adjCount_comm]
      exact (adjCount_le G _ _).trans (Nat.mul_le_mul_left _ (card_le_univ _))
    have hsplit : WJ ⊆ Wlow ∪ W := by
      intro y hy
      obtain ⟨i, hi, hyi⟩ := mem_biUnion.1 hy
      by_cases hir : r ≤ i
      · exact mem_union_right _ (mem_biUnion.2 ⟨i, mem_filter.2 ⟨hi, hir⟩, hyi⟩)
      · exact mem_union_left _ (mem_biUnion.2 ⟨i, mem_filter.2 ⟨hi, hir⟩, hyi⟩)
    have h7 : adjCount G WJ WJ ≤ adjCount G Wlow WJ + adjCount G W WJ :=
      (adjCount_mono G hsplit Subset.rfl).trans (adjCount_union_le G _ _ _)
    have h8 : adjCount G W WJ ≤ adjCount G W Wlow + adjCount G W W :=
      (adjCount_mono G Subset.rfl hsplit).trans (adjCount_union_le' G _ _ _)
    have h9 : adjCount G W Wlow ≤ adjCount G Wlow WJ := by
      rw [adjCount_comm]
      refine adjCount_mono G Subset.rfl ?_
      exact biUnion_subset_biUnion_of_subset_left _ (filter_subset _ _)
    omega
  have hblocks : ∀ K K' : Finset ℕ, adjCount G (K.biUnion (cls Res β)) (K'.biUnion (cls Res β))
      = ∑ i ∈ K, ∑ j ∈ K', adjCount G (cls Res β i) (cls Res β j) := by
    intro K K'
    rw [adjCount_biUnion_left G _ _ _ (hdisjc K)]
    exact sum_congr rfl fun i _ => adjCount_biUnion_right G _ _ _ (hdisjc K')
  have hn2 : (n : ℝ) ^ 2 ≤ 121 * (X ^ 2 * h ^ 2) := by
    have := pow_le_pow_left₀ (Nat.cast_nonneg n) hn 2
    refine this.trans_eq ?_
    ring
  have hXh : 0 ≤ X ^ 2 := sq_nonneg X
  have hsmall2 : ∀ K K' : Finset ℕ, K ⊆ J → K' ⊆ J →
      ∑ i ∈ K, ∑ j ∈ K', v i * v j ≤ (n : ℝ) ^ 2 := by
    intro K K' hK hK'
    rw [← sum_mul_sum, sq]
    have h1 : ∑ i ∈ K, v i ≤ n :=
      (sum_le_sum_of_subset_of_nonneg hK fun i hi _ => (hv0 i hi).le).trans hsumJ
    have h2 : ∑ i ∈ K', v i ≤ n :=
      (sum_le_sum_of_subset_of_nonneg hK' fun i hi _ => (hv0 i hi).le).trans hsumJ
    exact mul_le_mul h1 h2 (sum_nonneg fun i hi => (hv0 i (hK' hi)).le) (Nat.cast_nonneg _)
  have herrn : err * (n : ℝ) ^ 2 ≤ 121 * X ^ 2 / h := by
    have h1 := mul_le_mul herrh hn2 (sq_nonneg _) (div_nonneg zero_le_one (pow_nonneg h0.le 4))
    refine h1.trans ?_
    have e : 1 / h ^ 4 * (121 * (X ^ 2 * h ^ 2)) = 121 * X ^ 2 / h ^ 2 := by field_simp
    rw [e]
    exact div_le_div_of_nonneg_left (mul_nonneg (by norm_num) hXh) h0
      (le_self_pow₀ h1h two_ne_zero)
  have hjunk : 2 * ((Z.card : ℝ) * n) + 2 * adjCount G Wlow WJ ≤ 5000 * X ^ 2 / h := by
    have h1 : (Z.card : ℝ) * n ≤ 2222 * X ^ 2 / h := by
      have h2 := mul_le_mul hZc hn (Nat.cast_nonneg _)
        (div_nonneg (mul_nonneg (by norm_num) hX0.le) (pow_nonneg h0.le 3))
      refine h2.trans ?_
      have e : 202 * X / h ^ 3 * (11 * X * h) = 2222 * X ^ 2 / h ^ 2 := by field_simp; ring
      rw [e]
      exact div_le_div_of_nonneg_left (mul_nonneg (by norm_num) hXh) h0
        (le_self_pow₀ h1h two_ne_zero)
    have h3 : (adjCount G Wlow WJ : ℝ) ≤ (1 / h ^ 5 + err) * (n : ℝ) ^ 2 := by
      rw [hWlow, hWJ, hblocks]
      push_cast
      have h4 : ∑ i ∈ J.filter (fun i => ¬ r ≤ i), ∑ j ∈ J,
          (adjCount G (cls Res β i) (cls Res β j) : ℝ)
          ≤ ∑ i ∈ J.filter (fun i => ¬ r ≤ i), ∑ j ∈ J, (1 / h ^ 5 + err) * (v i * v j) := by
        refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
        rw [mem_filter] at hi
        exact hlow i hi.1 (not_le.1 hi.2) j hj
      refine h4.trans ?_
      simp only [← mul_sum]
      refine mul_le_mul_of_nonneg_left ?_
        (add_nonneg (div_nonneg zero_le_one (pow_nonneg h0.le 5)) herr0)
      simp only [mul_sum]
      exact hsmall2 _ _ (filter_subset _ _) Subset.rfl
    have h5 : 1 / h ^ 5 * (n : ℝ) ^ 2 ≤ 121 * X ^ 2 / h := by
      have h6 := mul_le_mul_of_nonneg_left hn2
        (div_nonneg zero_le_one (pow_nonneg h0.le 5))
      refine h6.trans ?_
      have e : 1 / h ^ 5 * (121 * (X ^ 2 * h ^ 2)) = 121 * X ^ 2 / h ^ 3 := by field_simp
      rw [e]
      exact div_le_div_of_nonneg_left (mul_nonneg (by norm_num) hXh) h0
        (le_self_pow₀ h1h (by norm_num))
    have e : 5000 * X ^ 2 / h
        = 2 * (2222 * X ^ 2 / h) + 2 * (121 * X ^ 2 / h + 121 * X ^ 2 / h)
          + 72 * X ^ 2 / h := by ring
    have : 0 ≤ 72 * X ^ 2 / h := div_nonneg (mul_nonneg (by norm_num) hXh) h0.le
    linarith
  have hsum : 2 * X ^ 2 ≤ alpha * Wt ^ 2 * X ^ 2 + 6000 * X ^ 2 / h := by
    have h1 : (adjCount G univ univ : ℝ)
        ≤ 2 * ((Z.card : ℝ) * n) + 2 * adjCount G Wlow WJ + adjCount G W W := by
      exact_mod_cast hdec
    rw [adjCount_univ] at h1
    push_cast at h1
    rw [hm] at h1
    have h2 : (adjCount G W W : ℝ) ≤ X ^ 2 * (alpha * Wt ^ 2) + err * (n : ℝ) ^ 2 := by
      rw [hWdef, hblocks]
      push_cast
      have h3 : ∑ i ∈ I, ∑ j ∈ I, (adjCount G (cls Res β i) (cls Res β j) : ℝ)
          ≤ ∑ i ∈ I, ∑ j ∈ I, (X ^ 2 * (alpha * (w i * w j)) + err * (v i * v j)) :=
        sum_le_sum fun i hi => sum_le_sum fun j hj => hpair' i (hIJ i hi).1 j (hIJ j hj).1
      refine h3.trans ?_
      simp only [sum_add_distrib, ← mul_sum]
      refine add_le_add (le_of_eq ?_) (mul_le_mul_of_nonneg_left ?_ herr0)
      · rw [← sum_mul, ← hWt]
        ring
      · simp only [mul_sum]
        exact hsmall2 _ _ (filter_subset _ _) (filter_subset _ _)
    have e1 : 6000 * X ^ 2 / h = 5000 * X ^ 2 / h + 121 * X ^ 2 / h + 879 * X ^ 2 / h := by
      ring
    have : 0 ≤ 879 * X ^ 2 / h := div_nonneg (mul_nonneg (by norm_num) hXh) h0.le
    linarith
  have hWtlow : cst * (1 - 3000 / h) ≤ Wt := by
    have h1 : 2 - 6000 / h ≤ alpha * Wt ^ 2 := by
      have h2 : (2 - 6000 / h) * X ^ 2 ≤ alpha * Wt ^ 2 * X ^ 2 := by
        have e : (2 - 6000 / h) * X ^ 2 = 2 * X ^ 2 - 6000 * X ^ 2 / h := by ring
        linarith
      exact le_of_mul_le_mul_right h2 (pow_pos hX0 2)
    have h3 : 0 ≤ 1 - 3000 / h := by
      rw [sub_nonneg, div_le_one h0]; linarith
    have h4 : (cst * (1 - 3000 / h)) ^ 2 ≤ Wt ^ 2 := by
      have h5 : alpha * (cst * (1 - 3000 / h)) ^ 2 = 2 * (1 - 3000 / h) ^ 2 := by
        rw [mul_pow, ← mul_assoc, alpha_mul_cst_sq]
      have h6 : 2 * (1 - 3000 / h) ^ 2 ≤ 2 - 6000 / h := by
        have h7 : 0 ≤ 3000 / h := div_nonneg (by norm_num) h0.le
        have h8 := mul_nonneg h7 h3
        have e1 : (6000 : ℝ) / h = 2 * (3000 / h) := by ring
        have e2 : 2 * (1 - 3000 / h) ^ 2
            = 2 - 2 * (3000 / h) - 2 * (3000 / h * (1 - 3000 / h)) := by ring
        linarith
      exact le_of_mul_le_mul_left (by linarith) hα
    exact (sq_le_sq₀ (mul_nonneg cst_pos.le h3) hWt0).1 h4
  have hrinv : D / (r : ℝ) ≤ 12 * log h := by
    rw [div_le_iff₀ (by linarith)]
    have h1 : h / (12 * log h) ≤ r := by
      have h2 := Nat.sub_one_lt_floor (h / (6 * log h))
      have h3 : (r : ℝ) = (⌊h / (6 * log h)⌋₊ : ℝ) := rfl
      have h4 : 1 ≤ h / (12 * log h) := by
        rw [one_le_div (by linarith)]; linarith
      have e : h / (6 * log h) = 2 * (h / (12 * log h)) := by field_simp; ring
      linarith
    rw [div_le_iff₀ (by linarith)] at h1
    linarith [hD.2]
  have hfinal : cst * X * (D * (1 - 3000 / h)) ≤ (1 + 1 / (r : ℝ)) * B := by
    refine le_trans ?_ hWtup
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hWtlow (mul_nonneg hD0.le hX0.le))
    ring
  have hDfinal : (h - 6000 - 30 * log h) * (1 + 1 / (r : ℝ)) ≤ D * (1 - 3000 / h) := by
    have h1 : D * (3000 / h) ≤ 3000 := by
      have := mul_le_mul_of_nonneg_right hD.2 (div_nonneg (by norm_num : (0 : ℝ) ≤ 3000) h0.le)
      rwa [mul_div_cancel₀ _ h0.ne'] at this
    have h2 : h / (r : ℝ) ≤ 13 * log h := by
      have h3 : h = D + 12 * log h := by unfold D D5; ring
      have h4 : 12 * log h / (r : ℝ) ≤ log h := by
        rw [div_le_iff₀ (by linarith)]
        have := mul_le_mul_of_nonneg_left (by linarith : (12 : ℝ) ≤ r)
          (by linarith : (0 : ℝ) ≤ log h)
        linarith
      have e : h / (r : ℝ) = D / r + 12 * log h / r := by rw [← add_div, ← h3]
      linarith
    have e1 : (h - 6000 - 30 * log h) * (1 + 1 / (r : ℝ))
        = (h - 6000 - 30 * log h) + h / r - (6000 + 30 * log h) / r := by ring
    have e2 : D * (1 - 3000 / h) = D - D * (3000 / h) := by ring
    have h5 : 0 ≤ (6000 + 30 * log h) / (r : ℝ) :=
      div_nonneg (by linarith) (Nat.cast_nonneg _)
    have h6 : D = h - 12 * log h := rfl
    have h7 : h / (r : ℝ) ≤ 13 * log h := h2
    linarith
  have h1 := (mul_le_mul_of_nonneg_left hDfinal (mul_nonneg cst_pos.le hX0.le)).trans hfinal
  have h2 : (0 : ℝ) < 1 + 1 / (r : ℝ) := by
    have : 0 ≤ 1 / (r : ℝ) := div_nonneg zero_le_one (Nat.cast_nonneg _)
    linarith
  refine le_of_mul_le_mul_right ?_ h2
  refine le_trans (le_of_eq ?_) (h1.trans_eq (mul_comm _ _))
  ring

set_option maxHeartbeats 1000000 in
/-- **Theorem 4, sparse regime.** For all large `m`, on a graph with `m` edges and at most
`10 X b` vertices the procedure returns a reserve and a packing, after at most
`T N / (L - T²)` updates, and every size up to `c X (h - 6000 - 30 log h)` is then realized.
(With more than `10 X b` vertices and none isolated, a star forest suffices:
`hasBilevelSize_of_two_mul_le`.) -/
theorem sparse_guarantee : ∀ᶠ m : ℕ in atTop, ∀ (N : ℕ) (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj], Nat.card G.edgeSet = m →
      (N : ℝ) ≤ 10 * √m * harmonicCeil (ceilSqrt m) →
    let b := harmonicCeil (ceilSqrt m)
    let out := sparseAlgorithm G m
    Packing G out.1 (b ^ 6) (2 * b) 1 out.2 ∧
      (b ^ 6 - (2 * b) ^ 2) * out.2.card ≤ 2 * b * N ∧
      cst * √m * (log √m - 6000 - 30 * log (log √m)) ≤ total out.2 ∧
      ∀ k : ℕ, k ≤ total out.2 → HasBilevelSize G k := by
  filter_upwards [tendsto_log_sqrt_nat.eventually eventually_large, eventually_gt_atTop 0]
    with m hl hm0 N G _ hE hN
  intro b out
  classical
  set h := log √m with hh
  have hX0 : (0 : ℝ) < √m := sqrt_pos.2 (by exact_mod_cast hm0)
  have hexp : exp h = √m := exp_log hX0
  have h0 := hl.pos
  have h1h : (1 : ℝ) ≤ h := le_trans (by norm_num) hl.big
  have hceil : √(m : ℝ) ≤ ceilSqrt m ∧ (ceilSqrt m : ℝ) ≤ √m + 1 := by
    have h1 : (m.sqrt : ℝ) ≤ √m := Real.nat_sqrt_le_real_sqrt
    have h2 : √(m : ℝ) ≤ m.sqrt + 1 := Real.real_sqrt_le_nat_sqrt_succ
    unfold ceilSqrt
    split_ifs with hs
    · have e : √(m : ℝ) = m.sqrt := by
        conv_lhs => rw [← hs]
        push_cast
        exact sqrt_mul_self (Nat.cast_nonneg _)
      exact ⟨e.le, by rw [e]; linarith⟩
    · push_cast
      exact ⟨h2, by linarith⟩
  have hb1 : h ≤ b := log_le_harmonicCeil hX0 hceil.1
  have hb3 : (b : ℝ) ≤ h + 3 := by
    have h1 : (1 : ℝ) ≤ √m := by
      rw [← hexp]; exact one_le_exp h0.le
    have h2 : 1 ≤ ceilSqrt m := by
      have : (0 : ℝ) < ceilSqrt m := lt_of_lt_of_le hX0 hceil.1
      exact_mod_cast this
    exact harmonicCeil_le h1 h2 hceil.2
  have hbh : (b : ℝ) ≤ 10001 / 10000 * h := by linarith [hl.big]
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg _
  set T := 2 * b with hTdef
  set L := b ^ 6 with hLdef
  have hTc : (T : ℝ) = 2 * b := by rw [hTdef]; push_cast; ring
  have hLc : (L : ℝ) = (b : ℝ) ^ 6 := by rw [hLdef]; push_cast; ring
  have hT : 2 * h ≤ T ∧ (T : ℝ) ≤ 3 * h := by
    rw [hTc]; constructor <;> linarith
  have hLlow : h ^ 6 ≤ L := by rw [hLc]; exact pow_le_pow_left₀ h0.le hb1 6
  have hLup : (L : ℝ) ≤ 2 * h ^ 6 := by
    rw [hLc]
    refine (pow_le_pow_left₀ hb0 hbh 6).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg h0.le 6)
  have hL7 : (L : ℝ) ≤ h ^ 7 := by
    refine hLup.trans ?_
    have e : h ^ 7 = h * h ^ 6 := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (by linarith [hl.big]) (pow_nonneg h0.le 6)
  have hLT : h ^ 6 / 2 ≤ (L : ℝ) - (T : ℝ) ^ 2 := by
    have h1 : (T : ℝ) ^ 2 ≤ 9 * h ^ 2 := by
      have := pow_le_pow_left₀ (Nat.cast_nonneg T) hT.2 2
      linarith
    have h2 : 18 * h ^ 2 ≤ h ^ 6 := by
      have e : h ^ 6 = h ^ 4 * h ^ 2 := by ring
      rw [e]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      exact le_trans (by linarith [hl.big]) (le_self_pow₀ h1h (by norm_num))
    linarith
  have hTL : T ^ 2 < L := by
    have : (T : ℝ) ^ 2 < L := by
      have : 0 < h ^ 6 := pow_pos h0 6
      linarith
    exact_mod_cast this
  have hG : (G.edgeFinset.card : ℝ) = exp h ^ 2 := by
    rw [hexp, sq_sqrt (Nat.cast_nonneg _), SimpleGraph.edgeFinset_card,
      ← Nat.card_eq_fintype_card, hE]
  have hN11 : (N : ℝ) ≤ 11 * √m * h := by
    refine hN.trans ?_
    have := mul_le_mul_of_nonneg_left hbh (mul_nonneg (by norm_num : (0 : ℝ) ≤ 10) hX0.le)
    have := mul_nonneg hX0.le h0.le
    change 10 * √m * (b : ℝ) ≤ _
    linarith
  have hN' : (Fintype.card (Fin N) : ℝ) ≤ 11 * exp h * h := by
    rw [Fintype.card_fin, hexp]; exact hN11
  have hNne : Nonempty (Fin N) := by
    rcases isEmpty_or_nonempty (Fin N) with hW | hW
    swap
    · exact hW
    exfalso
    have : G.edgeFinset = ∅ := by
      ext e
      induction e using Sym2.ind with
      | _ a b => exact (hW.false a).elim
    rw [this, card_empty, Nat.cast_zero] at hG
    exact (pow_pos (exp_pos h) 2).ne hG
  have hstar : Fintype.card (Fin N) * (T * L) ≤ 2 * G.edgeFinset.card := by
    have h1 : (Fintype.card (Fin N) : ℝ) * (T * L) ≤ (11 * exp h * h) * (3 * h * (2 * h ^ 6)) :=
      mul_le_mul hN' (mul_le_mul hT.2 hLup (Nat.cast_nonneg _)
        (mul_nonneg (by norm_num) h0.le)) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (mul_nonneg (mul_nonneg (by norm_num) (exp_pos _).le) h0.le)
    have h2 : 33 * h ^ 8 ≤ exp h := hl.pow_le (by norm_num) (by norm_num)
    have h3 := mul_le_mul_of_nonneg_left h2 (exp_pos h).le
    have h4 : (Fintype.card (Fin N) : ℝ) * (T * L) ≤ 2 * G.edgeFinset.card := by
      rw [hG]
      have e : (11 * exp h * h) * (3 * h * (2 * h ^ 6)) = 2 * (exp h * (33 * h ^ 8)) := by ring
      have e2 : exp h * exp h = exp h ^ 2 := by ring
      linarith
    exact_mod_cast h4
  obtain ⟨x, hx⟩ : ∃ x : Fin N, T * L ≤ (univ.filter (G.Adj x)).card := by
    obtain ⟨x, Y, hY, hxY⟩ := exists_star G (t := T * L) (by convert hstar)
    refine ⟨x, hY ▸ card_le_card fun y hy => mem_filter.2 ⟨mem_univ _, hxY y hy⟩⟩
  obtain ⟨x, Y, hRes, hY, hxY⟩ := reserveStar_spec G ⟨x, hx⟩
  have hout : out = (reserveStar G (T * L), finalBlocks G (reserveStar G (T * L)) L T) := rfl
  set Res := reserveStar G (T * L) with hResdef
  rw [hout]
  dsimp only
  obtain ⟨hP, hcnt, -⟩ := finalBlocks_spec G Res L T hTL
  set β := finalBlocks G Res L T with hβ
  have hResc : (Res.card : ℝ) ≤ T * L + 1 := by
    have h1 : Res.card ≤ Y.card + 1 := by rw [hRes]; convert card_insert_le x Y
    rw [hY] at h1
    exact_mod_cast h1
  have hR : ((roots β).card : ℝ) ≤ 200 * exp h / h ^ 3 := by
    have h1 := card_roots_le G Res L T hP
    have h2 : ((L : ℝ) - (T : ℝ) ^ 2) * β.card ≤ T * N := by
      have := (Nat.cast_le (α := ℝ)).2 hcnt
      push_cast [Nat.cast_sub hTL.le] at this
      exact this
    have h3 : h ^ 6 / 2 * β.card ≤ 3 * h * (11 * exp h * h) := by
      refine (mul_le_mul_of_nonneg_right hLT (Nat.cast_nonneg _)).trans (h2.trans ?_)
      rw [hexp]
      exact mul_le_mul hT.2 hN11 (Nat.cast_nonneg _) (mul_nonneg (by norm_num) h0.le)
    have h4 : (β.card : ℝ) ≤ 66 * exp h / h ^ 4 := by
      rw [le_div_iff₀ (pow_pos h0 4)]
      have h5 : (β.card : ℝ) * h ^ 4 * h ^ 2 ≤ 66 * exp h * h ^ 2 := by
        have e : (β.card : ℝ) * h ^ 4 * h ^ 2 = 2 * (h ^ 6 / 2 * β.card) := by ring
        have e2 : 3 * h * (11 * exp h * h) = 33 * exp h * h ^ 2 := by ring
        linarith
      exact le_of_mul_le_mul_right h5 (pow_pos h0 2)
    have h6 : ((roots β).card : ℝ) ≤ T * β.card := by exact_mod_cast h1
    refine h6.trans ((mul_le_mul hT.2 h4 (Nat.cast_nonneg _)
      (mul_nonneg (by norm_num) h0.le)).trans ?_)
    have e : 3 * h * (66 * exp h / h ^ 4) = 198 * exp h / h ^ 3 := by field_simp; ring
    rw [e]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (exp_pos _).le)
      (pow_nonneg h0.le 3)
  have htot := sparse_total hl (by convert hG) hN' hT hL7 hResc hP hR
    (adjCount_le_finalBlocks G Res L T hTL)
  rw [hexp] at htot
  refine ⟨hP, hcnt, htot, fun k hk => ?_⟩
  exact hasBilevelSize_of_le_total hP (by convert hRes) hY.ge hxY hk

set_option maxHeartbeats 1000000 in
/-- **Theorem 4, fixed density.** On the limit of Theorem 3 the procedure returns a packing
after at most `T n / (L - T²)` updates, and every size up to `(F p - ε) n log n` is then
realized. -/
theorem dense_guarantee {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℕ × ℕ in densityFilter p, ∀ (G : SimpleGraph (Fin x.1)) [DecidableRel G.Adj],
      Nat.card G.edgeSet = x.2 →
      let b := harmonicCeil x.1
      let out := denseAlgorithm G
      Packing G out.1 (b ^ 6) (b ^ 2) 1 out.2 ∧
        (b ^ 6 - (b ^ 2) ^ 2) * out.2.card ≤ b ^ 2 * x.1 ∧
        (Fdens p - ε) * x.1 * log x.1 ≤ total out.2 ∧
        ∀ k : ℕ, k ≤ total out.2 → HasBilevelSize G k := by
  have hn : Tendsto (fun x : ℕ × ℕ => (x.1 : ℝ)) (densityFilter p) atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_densityFilter_fst p)
  have hh : Tendsto (fun x : ℕ × ℕ => log (x.1 : ℝ)) (densityFilter p) atTop :=
    tendsto_log_atTop.comp hn
  have hstar : ∀ᶠ h : ℝ in atTop, 8 / p * h ^ 8 ≤ exp h := eventually_pow_le_exp _ _
  filter_upwards [density_total hp0 hp1 hε, hh.eventually hstar, hn.eventually_gt_atTop 0,
    (tendsto_densityFilter_dens p).eventually_const_le (half_lt_self hp0)]
    with x htot hpn hx1 hxd
  obtain ⟨hl, htot⟩ := htot
  set h := log (x.1 : ℝ) with hhdef
  set n := x.1 with hndef
  intro G _ hG b out
  classical
  have h0 := hl.pos
  have h1h : (1 : ℝ) ≤ h := le_trans (by norm_num) hl.big
  have hexp : exp h = (n : ℝ) := exp_log hx1
  have hE : G.edgeFinset.card = x.2 := by
    rw [SimpleGraph.edgeFinset_card, ← Nat.card_eq_fintype_card, hG]
  have hn0 : 0 < n := by exact_mod_cast hx1
  have : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩
  have hb1 : h ≤ b := log_le_harmonicCeil hx1 le_rfl
  have hb3 : (b : ℝ) ≤ h + 3 :=
    harmonicCeil_le (by exact_mod_cast hn0) hn0 (by linarith)
  have hbh : (b : ℝ) ≤ 10001 / 10000 * h := by linarith [hl.big]
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg _
  set T := b ^ 2 with hTdef
  set L := b ^ 6 with hLdef
  have hTc : (T : ℝ) = (b : ℝ) ^ 2 := by rw [hTdef]; push_cast; ring
  have hLc : (L : ℝ) = (b : ℝ) ^ 6 := by rw [hLdef]; push_cast; ring
  have hT : h ^ 2 ≤ T ∧ (T : ℝ) ≤ 2 * h ^ 2 := by
    rw [hTc]
    refine ⟨pow_le_pow_left₀ h0.le hb1 2, (pow_le_pow_left₀ hb0 hbh 2).trans ?_⟩
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg h)
  have hLlow : h ^ 6 ≤ L := by rw [hLc]; exact pow_le_pow_left₀ h0.le hb1 6
  have hLup : (L : ℝ) ≤ 2 * h ^ 6 := by
    rw [hLc]
    refine (pow_le_pow_left₀ hb0 hbh 6).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg h0.le 6)
  have hL7 : (L : ℝ) ≤ h ^ 7 := by
    refine hLup.trans ?_
    have e : h ^ 7 = h * h ^ 6 := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (by linarith [hl.big]) (pow_nonneg h0.le 6)
  have hLT : h ^ 6 / 2 ≤ (L : ℝ) - (T : ℝ) ^ 2 := by
    have h1 : (T : ℝ) ^ 2 ≤ 4 * h ^ 4 := by
      have := pow_le_pow_left₀ (Nat.cast_nonneg T) hT.2 2
      refine this.trans_eq ?_
      ring
    have h2 : 8 * h ^ 4 ≤ h ^ 6 := by
      have e : h ^ 6 = h ^ 2 * h ^ 4 := by ring
      rw [e]
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg h0.le 4)
      exact le_trans (by linarith [hl.big]) (le_self_pow₀ h1h two_ne_zero)
    linarith
  have hTL : T ^ 2 < L := by
    have : (T : ℝ) ^ 2 < L := by
      have : 0 < h ^ 6 := pow_pos h0 6
      linarith
    exact_mod_cast this
  have hstar' : Fintype.card (Fin n) * (T * L) ≤ 2 * G.edgeFinset.card := by
    rw [Fintype.card_fin, hE]
    have h1 : (n : ℝ) * (T * L) ≤ 2 * x.2 := by
      have h2 : (T : ℝ) * L ≤ 2 * h ^ 2 * (2 * h ^ 6) :=
        mul_le_mul hT.2 hLup (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (sq_nonneg h))
      have h3 : 4 * h ^ 8 ≤ p / 2 * n := by
        rw [← hexp]
        have := mul_le_mul_of_nonneg_left hpn (by linarith : (0 : ℝ) ≤ p / 2)
        have e : p / 2 * (8 / p * h ^ 8) = 4 * h ^ 8 := by
          have := hp0.ne'
          field_simp
          ring
        linarith
      have h4 : p / 2 * (n : ℝ) ^ 2 ≤ 2 * x.2 := by
        rwa [le_div_iff₀ (pow_pos hx1 2)] at hxd
      have h5 : (T : ℝ) * L ≤ p / 2 * n := by
        have e : 2 * h ^ 2 * (2 * h ^ 6) = 4 * h ^ 8 := by ring
        linarith
      refine (mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg n)).trans (le_trans ?_ h4)
      exact le_of_eq (by ring)
    exact_mod_cast h1
  obtain ⟨y, hy⟩ : ∃ y : Fin n, T * L ≤ (univ.filter (G.Adj y)).card := by
    obtain ⟨y, Y, hY, hyY⟩ := exists_star G (t := T * L) (by convert hstar')
    refine ⟨y, hY ▸ card_le_card fun z hz => mem_filter.2 ⟨mem_univ _, hyY z hz⟩⟩
  obtain ⟨y, Y, hRes, hY, hyY⟩ := reserveStar_spec G ⟨y, hy⟩
  have hout : out = (reserveStar G (T * L), finalBlocks G (reserveStar G (T * L)) L T) := rfl
  set Res := reserveStar G (T * L) with hResdef
  rw [hout]
  dsimp only
  obtain ⟨hP, hcnt, -⟩ := finalBlocks_spec G Res L T hTL
  set β := finalBlocks G Res L T with hβ
  have hResc : (Res.card : ℝ) ≤ T * L + 1 := by
    have h1 : Res.card ≤ Y.card + 1 := by rw [hRes]; convert card_insert_le y Y
    rw [hY] at h1
    exact_mod_cast h1
  have hR : ((roots β).card : ℝ) ≤ 8 * n / h ^ 2 := by
    have h1 := card_roots_le G Res L T hP
    have h2 : ((L : ℝ) - (T : ℝ) ^ 2) * β.card ≤ T * n := by
      have := (Nat.cast_le (α := ℝ)).2 hcnt
      push_cast [Nat.cast_sub hTL.le] at this
      exact this
    have h3 : h ^ 6 / 2 * β.card ≤ 2 * h ^ 2 * n :=
      (mul_le_mul_of_nonneg_right hLT (Nat.cast_nonneg _)).trans
        (h2.trans (mul_le_mul_of_nonneg_right hT.2 (Nat.cast_nonneg _)))
    have h4 : (β.card : ℝ) ≤ 4 * n / h ^ 4 := by
      rw [le_div_iff₀ (pow_pos h0 4)]
      have h5 : (β.card : ℝ) * h ^ 4 * h ^ 2 ≤ 4 * n * h ^ 2 := by
        have e : (β.card : ℝ) * h ^ 4 * h ^ 2 = 2 * (h ^ 6 / 2 * β.card) := by ring
        linarith
      exact le_of_mul_le_mul_right h5 (pow_pos h0 2)
    have h6 : ((roots β).card : ℝ) ≤ T * β.card := by exact_mod_cast h1
    refine h6.trans ((mul_le_mul hT.2 h4 (Nat.cast_nonneg _)
      (mul_nonneg (by norm_num) (sq_nonneg h))).trans ?_)
    refine le_of_eq ?_
    field_simp
    ring
  have hfin := htot G hG T L hT hL7 Res β hResc hP hR (adjCount_le_finalBlocks G Res L T hTL)
  refine ⟨hP, hcnt, hfin, fun k hk => ?_⟩
  exact hasBilevelSize_of_le_total hP (by convert hRes) hY.ge hyY hk

end ErdosMoserBilevelSubgraphs
