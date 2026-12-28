import Conjectures.ErdosMoserBilevelSubgraphs.Density

/-!
# Theorem 2: structure near the minimum

If the initial interval of attainable sizes ends at `(c + o(1)) X h`, then about `√2 e X`
vertices span all but `o(m)` edges, with density about `e^{-2}` between any two subsets.
-/

namespace ErdosMoserBilevelSubgraphs

open Finset Real Filter
open scoped Classical Topology

/-! ### The function `g` and its maximum -/

private theorem hasDerivAt_sq_exp (z : ℝ) :
    HasDerivAt (fun z => z ^ 2 * exp (-z)) (z * (2 - z) * exp (-z)) z := by
  have := (hasDerivAt_pow 2 z).mul (hasDerivAt_neg z).exp
  refine this.congr_deriv ?_
  push_cast
  ring

private theorem strictMonoOn_sq_exp :
    StrictMonoOn (fun z : ℝ => z ^ 2 * exp (-z)) (Set.Icc 0 2) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (by fun_prop) fun z hz => ?_
  rw [interior_Icc] at hz
  rw [(hasDerivAt_sq_exp z).deriv]
  exact mul_pos (mul_pos hz.1 (by linarith [hz.2])) (exp_pos _)

private theorem strictAntiOn_sq_exp :
    StrictAntiOn (fun z : ℝ => z ^ 2 * exp (-z)) (Set.Ici 2) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici _) (by fun_prop) fun z hz => ?_
  rw [interior_Ici] at hz
  have hz' : (2 : ℝ) < z := hz
  rw [(hasDerivAt_sq_exp z).deriv]
  exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith) (by linarith)) (exp_pos _)

/-- Away from `1/z = 1/2` the function `z² e^{-z}` stays below its maximum. -/
private theorem sq_exp_gap {ρ : ℝ} (hρ : 0 < ρ) (hρ4 : ρ ≤ 1 / 4) :
    ∃ M < alpha, ∀ u : ℝ, 0 < u → ρ < |u - 1 / 2| → (1 / u) ^ 2 * exp (-(1 / u)) ≤ M := by
  set z1 := 1 / (1 / 2 + ρ) with hz1
  set z2 := 1 / (1 / 2 - ρ) with hz2
  have hz10 : 0 < z1 := one_div_pos.2 (by linarith)
  have hz12 : z1 < 2 := by rw [hz1, div_lt_iff₀ (by linarith)]; linarith
  have hz22 : 2 < z2 := by rw [hz2, lt_div_iff₀ (by linarith)]; linarith
  have h2 : (2 : ℝ) ^ 2 * exp (-2) = alpha := by unfold alpha; norm_num
  refine ⟨max (z1 ^ 2 * exp (-z1)) (z2 ^ 2 * exp (-z2)), max_lt ?_ ?_, fun u hu hgap => ?_⟩
  · rw [← h2]
    exact strictMonoOn_sq_exp ⟨hz10.le, hz12.le⟩ ⟨by norm_num, le_rfl⟩ hz12
  · rw [← h2]
    exact strictAntiOn_sq_exp (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hz22.le) hz22
  rcases lt_abs.1 hgap with h | h
  · refine le_max_of_le_left ?_
    have h1 : 1 / u ≤ z1 := one_div_le_one_div_of_le (by linarith) (by linarith)
    exact strictMonoOn_sq_exp.monotoneOn ⟨(one_div_pos.2 hu).le, h1.trans hz12.le⟩
      ⟨hz10.le, hz12.le⟩ h1
  · refine le_max_of_le_right ?_
    have h1 : z2 ≤ 1 / u := one_div_le_one_div_of_le hu (by linarith)
    exact strictAntiOn_sq_exp.antitoneOn (Set.mem_Ici.2 hz22.le)
      (Set.mem_Ici.2 (hz22.le.trans h1)) h1

/-- The maximum of `g(u, v) = exp(-1/min(u,v))/(uv)` is attained only near `u = v = 1/2`. -/
theorem g_gap {ρ : ℝ} (hρ : 0 < ρ) (hρ4 : ρ ≤ 1 / 4) :
    ∃ γ > 0, γ ≤ alpha - 1 / 4 ∧ ∀ u v : ℝ, 0 < u → 0 < v → ρ < |u - 1 / 2| →
      exp (-1 / min u v) / (u * v) ≤ alpha - γ := by
  obtain ⟨M, hM, hgap⟩ := sq_exp_gap (half_pos hρ) (by linarith)
  have hα := alpha_pos
  set N := alpha * ((1 + ρ) / (1 + 2 * ρ)) with hN
  have hNα : N < alpha := by
    refine mul_lt_of_lt_one_right hα ?_
    rw [div_lt_one (by positivity)]; linarith
  have h14 : (1 : ℝ) / 4 < alpha := lt_of_lt_of_le (by norm_num) alpha_bounds.1
  refine ⟨min (alpha - max M N) (alpha - 1 / 4), lt_min (sub_pos.2 (max_lt hM hNα))
    (sub_pos.2 h14), min_le_right _ _, fun u v hu hv hbad => ?_⟩
  suffices exp (-1 / min u v) / (u * v) ≤ max M N by
    have := min_le_left (alpha - max M N) (alpha - 1 / 4)
    linarith
  have hφ : ∀ w : ℝ, 0 < w → exp (-1 / w) / (w * w) = (1 / w) ^ 2 * exp (-(1 / w)) := by
    intro w hw
    rw [neg_div]
    field_simp
  rcases le_total u v with huv | huv
  · rw [min_eq_left huv]
    refine le_max_of_le_left ?_
    refine le_trans ?_ (hgap u hu (lt_of_le_of_lt (by linarith) hbad))
    rw [← hφ u hu]
    exact div_le_div_of_nonneg_left (exp_pos _).le (mul_pos hu hu)
      (mul_le_mul_of_nonneg_left huv hu.le)
  · rw [min_eq_right huv]
    have e : exp (-1 / v) / (u * v) = (1 / v) ^ 2 * exp (-(1 / v)) * (v / u) := by
      rw [← hφ v hv]
      field_simp
    have hvu : v / u ≤ 1 := (div_le_one hu).2 huv
    have hvu0 : 0 ≤ v / u := (div_pos hv hu).le
    by_cases hv' : ρ / 2 < |v - 1 / 2|
    · refine le_max_of_le_left ?_
      rw [e]
      exact (mul_le_of_le_one_right (by positivity) hvu).trans (hgap v hv hv')
    · refine le_max_of_le_right ?_
      push Not at hv'
      rw [abs_le] at hv'
      have hu' : 1 / 2 + ρ < u := by
        rcases lt_abs.1 hbad with h | h
        · linarith
        · linarith [hv'.1]
      have hle : v / u ≤ (1 + ρ) / (1 + 2 * ρ) := by
        rw [div_le_div_iff₀ hu (by positivity)]
        have h1 := mul_le_mul_of_nonneg_right (by linarith [hv'.2] : v ≤ (1 + ρ) / 2)
          (by positivity : (0 : ℝ) ≤ 1 + 2 * ρ)
        have h2 := mul_le_mul_of_nonneg_left
          (by linarith : (1 + 2 * ρ) / 2 ≤ u) (by positivity : (0 : ℝ) ≤ 1 + ρ)
        linarith
      rw [e]
      exact mul_le_mul (sq_mul_exp_neg_le (one_div_pos.2 hv).le) hle hvu0 hα.le

/-! ### The construction and the summation -/

set_option maxHeartbeats 1600000 in
/-- The summation of Section 6: all the facts about the retained classes, with explicit
errors. -/
private theorem structure_core {V : Type*} [Fintype V] {G : SimpleGraph V} {h δ η ρ γ β0 : ℝ}
    (hl : Large h) (hm : (G.edgeFinset.card : ℝ) = exp h ^ 2)
    (hn : (Fintype.card V : ℝ) ≤ 10 * exp h * h)
    (hδ1 : δ ≤ 1) (hη : 0 ≤ η) (hη1 : η ≤ 1 / 2)
    (hηh : 1000 / h ≤ η)
    (hDη : (1 + 1 / (rp h : ℝ)) * (cst + δ) * h ≤ (cst + 2 * δ) * D5 h)
    (hρ : 0 < ρ) (hρ4 : ρ ≤ 1 / 4) (hγ : 0 < γ) (hγ1 : γ ≤ alpha - 1 / 4)
    (hgap : ∀ u v : ℝ, 0 < u → 0 < v → ρ < |u - 1 / 2| →
      exp (-1 / min u v) / (u * v) ≤ alpha - γ)
    (hβ : (alpha * (cst + 2 * δ) ^ 2 - (2 - 2 * η)) / γ ≤ β0)
    (hβ1 : β0 ≤ 1 / 2)
    {x : V} {Y : Finset V} (hY : Y.card = Tp h * L5 h)
    {Res : Finset V} (hRes : Res = insert x Y)
    {β : Blocks V} (hv : Valid G Res (L5 h) (Tp h) 1 β)
    (hsp : ∀ i, 1 - 1 ≤ i → i < Tp h → Sparse G Res (L5 h) β i)
    (hB : (total β : ℝ) ≤ (cst + δ) * exp h * h) :
    ∃ C : Finset V,
      (cst * (1 - η) - 2 * β0) / (1 / 2 + ρ) * exp h ≤ C.card ∧
      (C.card : ℝ) ≤ (cst + 2 * δ) / (1 / 2 - ρ) * exp h ∧
      (2 - η - 2 * alpha * β0 - η) * exp h ^ 2 ≤ adjCount G C C ∧
      ∀ A ⊆ C, ∀ B ⊆ C, (adjCount G A B : ℝ)
        ≤ exp (-1 / (1 / 2 + ρ)) * ((A.card : ℝ) * B.card)
          + (η * exp h ^ 2 + exp h / h ^ 5 * C.card) := by
  set X := exp h with hXdef
  set T := Tp h with hTdef
  set L := L5 h with hLdef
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
  have hr1 : 1 ≤ r := le_trans (by norm_num) hr.1
  have hTb := hl.T_bounds
  have hT3 := hl.T_le
  have hLb : h ^ 5 ≤ L ∧ (L : ℝ) ≤ 2 * h ^ 5 := by
    refine ⟨Nat.le_ceil _, ?_⟩
    have := Nat.ceil_lt_add_one (a := h ^ 5) (by positivity)
    have : (1 : ℝ) ≤ h ^ 5 := one_le_pow₀ h1h
    unfold L L5; linarith
  have hh4 : 8 * h ≤ h ^ 5 := by
    have h1 : 8 ≤ h ^ 4 := le_trans (by linarith) (le_self_pow₀ h1h (by norm_num))
    have e : h ^ 5 = h ^ 4 * h := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right h1 h0.le
  have hLT : h ^ 5 / 2 ≤ (L : ℝ) - T := by linarith [hLb.1]
  have hTL : T < L := by
    have : (T : ℝ) < L := by
      have : 0 < h ^ 5 := by positivity
      linarith
    exact_mod_cast this
  have hXpow : ∀ (k : ℕ) (C : ℝ), k ≤ 12 → C ≤ 10 ^ 12 → C * h ^ k ≤ X :=
    fun k C hk hC => hl.pow_le hk hC
  have hc := cst_bounds
  have hα := alpha_pos
  have hαb := alpha_bounds
  set B := total β with hBdef
  set R := roots β with hRdef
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
    lt_of_lt_of_le (by positivity) (hJr i hi).2
  set S := (range (T + 1)).filter (fun i => i ∉ J) with hSdef
  set Z := Res ∪ R ∪ S.biUnion (cls Res β) with hZdef
  set W := I.biUnion (cls Res β) with hWdef
  set Wlow := (J.filter (fun i => ¬ r ≤ i)).biUnion (cls Res β) with hWlow
  set WJ := J.biUnion (cls Res β) with hWJ
  have hdisjc : ∀ K : Finset ℕ, (K : Set ℕ).PairwiseDisjoint (cls Res β) :=
    fun K i _ j _ hij => disjoint_cls hv.toPacking hij
  have hcover : (univ : Finset V) ⊆ Z ∪ WJ := by
    intro y _
    by_cases h1 : y ∈ Res
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ h1))
    by_cases h2 : y ∈ R
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _ h2))
    have h3 : y ∈ elig Res β := by
      rw [elig, Finset.mem_sdiff, mem_union]
      exact ⟨mem_univ _, not_or.2 ⟨h1, h2⟩⟩
    rw [← biUnion_cls hv.toPacking le_rfl, mem_biUnion] at h3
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
  have hsumJ0 : 0 ≤ ∑ i ∈ J, v i := sum_nonneg fun i hi => (hv0 i hi).le
  -- the weights
  let u : ℕ → ℝ := fun i => ((i : ℝ) + 1) / D
  have hu0 : ∀ i, 0 < u i := fun i => div_pos (by positivity) hD0
  let w : ℕ → ℝ := fun i => u i * v i / X
  have hw0 : ∀ i ∈ J, 0 ≤ w i := fun i hi =>
    div_nonneg (mul_nonneg (hu0 i).le (hv0 i hi).le) hX0.le
  set Wt := ∑ i ∈ I, w i with hWt
  have hWt0 : 0 ≤ Wt := sum_nonneg fun i hi => hw0 i (hIJ i hi).1
  have hWtup : Wt ≤ cst + 2 * δ := by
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
      have h3 : B = ∑ i ∈ range (T + 1), i * (cls Res β i).card := total_eq_sum_cls hv.toPacking le_rfl
      rw [h3]
      push_cast
      exact sum_le_sum_of_subset_of_nonneg ((filter_subset _ _).trans (filter_subset _ _))
        fun i _ _ => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have e : Wt = (∑ i ∈ I, ((i : ℝ) + 1) * v i) / (D * X) := by
      rw [hWt, sum_div]
      refine sum_congr rfl fun i _ => ?_
      simp only [w, u]
      field_simp
    rw [e, div_le_iff₀ (mul_pos hD0 hX0)]
    refine h1.trans ?_
    have h2 := mul_le_mul_of_nonneg_left hB (by positivity : (0 : ℝ) ≤ 1 + 1 / (r : ℝ))
    have h3 := mul_le_mul_of_nonneg_right hDη hX0.le
    linarith
  set err := 2 * h ^ 7 / X with herr
  have herr0 : 0 ≤ err := by positivity
  have herrh : err ≤ 1 / h ^ 4 := by
    rw [herr, div_le_div_iff₀ hX0 (by positivity), one_mul]
    refine le_trans (le_of_eq ?_) (hXpow 11 2 (by norm_num) (by norm_num))
    ring
  -- the two forms of the density bound
  have hdens : ∀ (i : ℕ), i < T → ∀ A B' : Finset V, A ⊆ below Res β i → B' ⊆ elig Res β →
      X / h ^ 5 ≤ (A.card : ℝ) → X / h ^ 5 ≤ (B'.card : ℝ) →
      (adjCount G A B' : ℝ) ≤ (exp (-1 / u i) + err) * ((A.card : ℝ) * B'.card) := by
    intro i hiT A B' hA hB' hAc hBc
    have hAcard : (0 : ℝ) < A.card := lt_of_lt_of_le (by positivity) hAc
    have hBcard : (0 : ℝ) < B'.card := lt_of_lt_of_le (by positivity) hBc
    have hTB : (T : ℝ) + 1 ≤ B'.card := by
      refine le_trans ?_ hBc
      rw [le_div_iff₀ (by positivity)]
      have : (T : ℝ) + 1 ≤ 4 * h := by linarith
      refine (mul_le_mul_of_nonneg_right this (by positivity)).trans ?_
      refine le_trans (le_of_eq ?_) (hXpow 6 4 (by norm_num) (by norm_num))
      ring
    have hcard : i + 1 ≤ B'.card := by
      have h1 : T + 1 ≤ B'.card := by exact_mod_cast hTB
      omega
    have hsp' := adjCount_le_of_sparse (hsp i (by omega) hiT) hA hB'
      (card_pos.1 (Nat.cast_pos.1 hAcard)) hcard
    refine hsp'.trans (mul_le_mul_of_nonneg_right (add_le_add ?_ ?_)
      (mul_nonneg hAcard.le hBcard.le))
    swap
    · rw [herr, div_le_div_iff₀ hBcard hX0]
      have h1 : (i : ℝ) ≤ 2 * h ^ 2 := by
        have h2 : (i : ℝ) ≤ T := by exact_mod_cast hiT.le
        have h3 : h ≤ h ^ 2 := le_self_pow₀ h1h two_ne_zero
        have h4 : 4 * h ≤ h ^ 2 := by
          rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) h0.le
        linarith
      have h2 : X ≤ B'.card * h ^ 5 := by rwa [div_le_iff₀ (by positivity)] at hBc
      refine (mul_le_mul h1 h2 hX0.le (by positivity)).trans_eq ?_
      ring
    have hL0 : (0 : ℝ) < L := lt_of_lt_of_le (by positivity) hLb.1
    have h1 : (L : ℝ) / A.card ≤ exp (-D) := by
      have e : exp (-D) = h ^ 12 / X := by
        have e1 : -D = ((12 : ℕ) : ℝ) * log h - h := by
          unfold D D5; push_cast; ring
        rw [e1, exp_sub, exp_nat_mul, exp_log h0]
      rw [e, div_le_div_iff₀ hAcard hX0]
      have h2 : X ≤ A.card * h ^ 5 := by rwa [div_le_iff₀ (by positivity)] at hAc
      have h3 : (L : ℝ) * X ≤ 2 * h ^ 5 * (A.card * h ^ 5) :=
        mul_le_mul hLb.2 h2 hX0.le (by positivity)
      have h4 : 2 * h ^ 10 ≤ h ^ 12 := by
        have e2 : h ^ 12 = h ^ 2 * h ^ 10 := by ring
        rw [e2]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact le_trans (by linarith) (le_self_pow₀ h1h two_ne_zero)
      have h5 := mul_le_mul_of_nonneg_right h4 hAcard.le
      have e3 : 2 * h ^ 5 * (A.card * h ^ 5) = 2 * h ^ 10 * A.card := by ring
      linarith
    refine (rpow_le_rpow (div_nonneg hL0.le hAcard.le) h1 (by positivity)).trans ?_
    rw [← exp_mul]
    have e : -D * ((i : ℝ) + 1)⁻¹ = -1 / u i := by
      have := hD0.ne'
      simp only [u]
      field_simp
    rw [e]
  -- the function g
  let g : ℕ → ℕ → ℝ := fun i j =>
    if i = T ∧ j = T then 1 / (u T * u T) else exp (-1 / min (u i) (u j)) / (u i * u j)
  have hgsymm : ∀ i j, g i j = g j i := by
    intro i j
    simp only [g, and_comm, min_comm, mul_comm (u i)]
  have huT : 2 ≤ u T := by
    simp only [u]
    rw [le_div_iff₀ hD0]
    linarith [hD.2, hTb.1]
  have hpair : ∀ i ∈ J, ∀ j ∈ J, i ≤ j → (adjCount G (cls Res β i) (cls Res β j) : ℝ)
      ≤ X ^ 2 * (w i * w j * g i j) + err * (v i * v j) := by
    intro i hi j hj hij
    obtain ⟨hiT, hvi⟩ := hJr i hi
    obtain ⟨hjT, hvj⟩ := hJr j hj
    have hvv : 0 ≤ v i * v j := mul_nonneg (hv0 i hi).le (hv0 j hj).le
    have hmain : ∀ z : ℝ, X ^ 2 * (w i * w j * (z / (u i * u j))) = z * (v i * v j) := by
      intro z
      have := (hu0 i).ne'
      have := (hu0 j).ne'
      have := hX0.ne'
      simp only [w]
      field_simp
    by_cases hTT : i = T ∧ j = T
    · have h1 : (adjCount G (cls Res β i) (cls Res β j) : ℝ) ≤ v i * v j := by
        simp only [v]; exact_mod_cast adjCount_le G _ _
      have h2 : X ^ 2 * (w i * w j * g i j) = v i * v j := by
        have := hmain 1
        rw [one_mul, hTT.1, hTT.2] at this
        simp only [g, ite_eq_left hTT]
        rw [hTT.1, hTT.2]
        exact this
      have := mul_nonneg herr0 hvv
      linarith
    have hlt : i < T := by
      rcases lt_or_ge i T with h | h
      · exact h
      · exact absurd ⟨le_antisymm hiT h, le_antisymm hjT (h.trans hij)⟩ hTT
    have huij : u i ≤ u j := by
      have : (i : ℝ) ≤ j := by exact_mod_cast hij
      exact div_le_div_of_nonneg_right (by linarith) hD0.le
    have h2 : X ^ 2 * (w i * w j * g i j) = exp (-1 / u i) * (v i * v j) := by
      simp only [g, ite_eq_right hTT, min_eq_left huij]
      exact hmain _
    have h1 := hdens i hlt (cls Res β i) (cls Res β j) (cls_subset_below le_rfl)
      (cls_subset_elig hv.toPacking j) hvi hvj
    rw [h2, ← add_mul]
    exact h1
  have hpair' : ∀ i ∈ J, ∀ j ∈ J, (adjCount G (cls Res β i) (cls Res β j) : ℝ)
      ≤ X ^ 2 * (w i * w j * g i j) + err * (v i * v j) := by
    intro i hi j hj
    rcases le_total i j with hij | hij
    · exact hpair i hi j hj hij
    · rw [adjCount_comm, hgsymm, mul_comm (w i), mul_comm (v i)]
      exact hpair j hj i hi hij
  -- pairs meeting a class below `r`
  have hlow : ∀ i ∈ J, i < r → ∀ j ∈ J, (adjCount G (cls Res β i) (cls Res β j) : ℝ)
      ≤ (1 / h ^ 5 + err) * (v i * v j) := by
    intro i hi hir j hj
    obtain ⟨-, hvi⟩ := hJr i hi
    obtain ⟨-, hvj⟩ := hJr j hj
    have hiT : i < T := lt_of_lt_of_le hir hl.r_le_T
    have h1 := hdens i hiT (cls Res β i) (cls Res β j) (cls_subset_below le_rfl)
      (cls_subset_elig hv.toPacking j) hvi hvj
    refine h1.trans (mul_le_mul_of_nonneg_right (add_le_add ?_ le_rfl)
      (mul_nonneg (hv0 i hi).le (hv0 j hj).le))
    have e : (1 : ℝ) / h ^ 5 = exp (-(5 * log h)) := by
      rw [exp_neg, show (5 : ℝ) * log h = ((5 : ℕ) : ℝ) * log h by norm_num, exp_nat_mul,
        exp_log h0, one_div]
    rw [e]
    refine exp_le_exp.2 ?_
    have h2 : (i : ℝ) + 1 ≤ r := by exact_mod_cast hir
    have h3 : 5 * log h * ((i : ℝ) + 1) ≤ D := by
      have h4 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 5 * log h)
      linarith [hr.2.1, hD.1]
    have h5 : -1 / u i = -(D / ((i : ℝ) + 1)) := by
      simp only [u]
      rw [neg_div, one_div_div]
    rw [h5, neg_le_neg_iff, le_div_iff₀ (by positivity)]
    exact h3
  -- the discarded pairs
  have hRc : (R.card : ℝ) ≤ 6 * X / h ^ 4 := by
    have h1 : ((L : ℝ) - T) * R.card ≤ B := by
      have := hv.count
      rw [← Nat.cast_sub hTL.le]
      exact_mod_cast this
    have h2 : (B : ℝ) ≤ 3 * X * h := by
      refine hB.trans ?_
      have h3 := mul_le_mul_of_nonneg_right (by linarith [hc.2] : cst + δ ≤ 3)
        (mul_nonneg hX0.le h0.le)
      linarith
    have h6 : h ^ 5 / 2 * R.card ≤ 3 * X * h :=
      (mul_le_mul_of_nonneg_right hLT (Nat.cast_nonneg _)).trans (h1.trans h2)
    rw [le_div_iff₀ (by positivity)]
    have h7 : (R.card : ℝ) * h ^ 4 * h ≤ 6 * X * h := by
      have e : (R.card : ℝ) * h ^ 4 * h = 2 * (h ^ 5 / 2 * R.card) := by ring
      linarith
    exact le_of_mul_le_mul_right h7 h0
  have hZc : (Z.card : ℝ) ≤ 5 * X / h ^ 3 := by
    have h1 : Z.card ≤ Res.card + R.card + ∑ i ∈ S, (cls Res β i).card :=
      (card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _) card_biUnion_le)
    have h2 : (Res.card : ℝ) ≤ T * L + 1 := by
      have h3 : Res.card ≤ Y.card + 1 := by rw [hRes]; convert card_insert_le x Y
      rw [hY] at h3
      exact_mod_cast h3
    have h3 : ∀ i ∈ S, v i ≤ X / h ^ 5 := by
      intro i hi
      rw [hSdef, mem_filter] at hi
      by_contra hcon
      exact hi.2 (mem_filter.2 ⟨hi.1, (not_le.1 hcon).le⟩)
    have h4 : ∑ i ∈ S, v i ≤ 4 * X / h ^ 4 := by
      refine (sum_le_card_nsmul _ _ _ h3).trans ?_
      rw [nsmul_eq_mul]
      have h5 : (S.card : ℝ) ≤ 4 * h := by
        have : S.card ≤ T + 1 := (card_filter_le _ _).trans (card_range _).le
        have : (S.card : ℝ) ≤ T + 1 := by exact_mod_cast this
        linarith
      refine (mul_le_mul_of_nonneg_right h5 (by positivity)).trans_eq ?_
      field_simp
    have h6 : (T : ℝ) * L + 1 ≤ X / h ^ 4 := by
      rw [le_div_iff₀ (by positivity)]
      have h7 : (T : ℝ) * L ≤ 3 * h * (2 * h ^ 5) :=
        mul_le_mul hT3 hLb.2 (Nat.cast_nonneg _) (by positivity)
      have h8 : (1 : ℝ) ≤ h ^ 6 := one_le_pow₀ h1h
      have h9 : (T : ℝ) * L + 1 ≤ 7 * h ^ 6 := by
        have e : 3 * h * (2 * h ^ 5) = 6 * h ^ 6 := by ring
        linarith
      refine (mul_le_mul_of_nonneg_right h9 (by positivity)).trans ?_
      refine le_trans (le_of_eq ?_) (hXpow 10 7 (by norm_num) (by norm_num))
      ring
    have h10 : (Z.card : ℝ) ≤ Res.card + R.card + ∑ i ∈ S, v i := by
      simp only [v]; exact_mod_cast h1
    have h11 : 11 * X / h ^ 4 ≤ 5 * X / h ^ 3 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h12 := mul_le_mul_of_nonneg_left (by linarith : 11 ≤ 5 * h)
        (mul_nonneg hX0.le (pow_nonneg h0.le 3))
      nlinarith
    have e : 11 * X / h ^ 4 = X / h ^ 4 + 6 * X / h ^ 4 + 4 * X / h ^ 4 := by ring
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
  have hn2 : (n : ℝ) ^ 2 ≤ 100 * (X ^ 2 * h ^ 2) := by
    have := pow_le_pow_left₀ (Nat.cast_nonneg n) hn 2
    nlinarith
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
  have herrn : err * (n : ℝ) ^ 2 ≤ 100 * X ^ 2 / h := by
    have h1 := mul_le_mul herrh hn2 (sq_nonneg _) (by positivity)
    refine h1.trans ?_
    have e : 1 / h ^ 4 * (100 * (X ^ 2 * h ^ 2)) = 100 * X ^ 2 / h ^ 2 := by field_simp
    rw [e]
    exact div_le_div_of_nonneg_left (by positivity) h0 (le_self_pow₀ h1h two_ne_zero)
  have hjunk : 2 * ((Z.card : ℝ) * n) + 2 * adjCount G Wlow WJ ≤ 700 * X ^ 2 / h := by
    have h1 : (Z.card : ℝ) * n ≤ 50 * X ^ 2 / h := by
      have h2 := mul_le_mul hZc hn (Nat.cast_nonneg _) (by positivity)
      refine h2.trans ?_
      have e : 5 * X / h ^ 3 * (10 * X * h) = 50 * X ^ 2 / h ^ 2 := by field_simp; ring
      rw [e]
      exact div_le_div_of_nonneg_left (by positivity) h0 (le_self_pow₀ h1h two_ne_zero)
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
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      simp only [mul_sum]
      exact hsmall2 _ _ (filter_subset _ _) Subset.rfl
    have h5 : 1 / h ^ 5 * (n : ℝ) ^ 2 ≤ 100 * X ^ 2 / h := by
      have h6 := mul_le_mul_of_nonneg_left hn2 (by positivity : 0 ≤ 1 / h ^ 5)
      refine h6.trans ?_
      have e : 1 / h ^ 5 * (100 * (X ^ 2 * h ^ 2)) = 100 * X ^ 2 / h ^ 3 := by field_simp
      rw [e]
      exact div_le_div_of_nonneg_left (by positivity) h0 (le_self_pow₀ h1h (by norm_num))
    have e : 700 * X ^ 2 / h
        = 2 * (50 * X ^ 2 / h) + 2 * (100 * X ^ 2 / h + 100 * X ^ 2 / h)
          + 200 * X ^ 2 / h := by ring
    have : 0 ≤ 200 * X ^ 2 / h := by positivity
    linarith
  have hηX : 1000 * X ^ 2 / h ≤ η * X ^ 2 := by
    have := mul_le_mul_of_nonneg_right hηh hXh
    refine le_trans (le_of_eq ?_) this
    ring
  have hWW : (2 - η) * X ^ 2 ≤ adjCount G W W := by
    have h1 : (adjCount G univ univ : ℝ)
        ≤ 2 * ((Z.card : ℝ) * n) + 2 * adjCount G Wlow WJ + adjCount G W W := by
      exact_mod_cast hdec
    rw [adjCount_univ] at h1
    push_cast at h1
    rw [hm] at h1
    have h2 : 700 * X ^ 2 / h ≤ 1000 * X ^ 2 / h :=
      div_le_div_of_nonneg_right (by linarith) h0.le
    linarith
  have hsumg : 2 - 2 * η ≤ ∑ i ∈ I, ∑ j ∈ I, w i * w j * g i j := by
    have h1 : (adjCount G W W : ℝ)
        ≤ X ^ 2 * (∑ i ∈ I, ∑ j ∈ I, w i * w j * g i j) + err * (n : ℝ) ^ 2 := by
      rw [hWdef, hblocks]
      push_cast
      have h2 : ∑ i ∈ I, ∑ j ∈ I, (adjCount G (cls Res β i) (cls Res β j) : ℝ)
          ≤ ∑ i ∈ I, ∑ j ∈ I, (X ^ 2 * (w i * w j * g i j) + err * (v i * v j)) :=
        sum_le_sum fun i hi => sum_le_sum fun j hj => hpair' i (hIJ i hi).1 j (hIJ j hj).1
      refine h2.trans ?_
      simp only [sum_add_distrib, ← mul_sum]
      refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ herr0)
      simp only [mul_sum]
      exact hsmall2 _ _ (filter_subset _ _) (filter_subset _ _)
    have h3 : (2 - 2 * η) * X ^ 2 ≤ (∑ i ∈ I, ∑ j ∈ I, w i * w j * g i j) * X ^ 2 := by
      have h4 : 100 * X ^ 2 / h ≤ 1000 * X ^ 2 / h :=
        div_le_div_of_nonneg_right (by linarith) h0.le
      linarith
    exact le_of_mul_le_mul_right h3 (pow_pos hX0 2)
  have hgle : ∀ i ∈ I, ∀ j ∈ I, g i j ≤ alpha := by
    intro i _ j _
    by_cases hTT : i = T ∧ j = T
    · simp only [g, ite_eq_left hTT]
      have h1 : 4 ≤ u T * u T := by
        have := mul_le_mul huT huT zero_le_two (hu0 T).le
        linarith
      have h2 : 1 / (u T * u T) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) h1
      linarith [hαb.1]
    · simp only [g, ite_eq_right hTT]
      have hm0 : 0 < min (u i) (u j) := lt_min (hu0 i) (hu0 j)
      have h1 : min (u i) (u j) * min (u i) (u j) ≤ u i * u j :=
        mul_le_mul (min_le_left _ _) (min_le_right _ _) hm0.le (hu0 i).le
      refine (div_le_div_of_nonneg_left (exp_pos _).le (mul_pos hm0 hm0) h1).trans ?_
      have h2 := sq_mul_exp_neg_le (one_div_pos.2 hm0).le
      refine le_trans (le_of_eq ?_) h2
      rw [neg_div]
      field_simp
  set bad := I.filter (fun i => ρ < |u i - 1 / 2|) with hbad
  set good := I.filter (fun i => ¬ ρ < |u i - 1 / 2|) with hgood
  have hgbad : ∀ i ∈ bad, ∀ j ∈ I, g i j ≤ alpha - γ := by
    intro i hi j _
    rw [hbad, mem_filter] at hi
    by_cases hTT : i = T ∧ j = T
    · simp only [g, ite_eq_left hTT]
      have h1 : 4 ≤ u T * u T := by
        have := mul_le_mul huT huT zero_le_two (hu0 T).le
        linarith
      have h2 : 1 / (u T * u T) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) h1
      linarith
    · simp only [g, ite_eq_right hTT]
      exact hgap _ _ (hu0 i) (hu0 j) hi.2
  set Wb := ∑ i ∈ bad, w i with hWb
  have hwI : ∀ i ∈ I, 0 ≤ w i := fun i hi => hw0 i (hIJ i hi).1
  have hWb0 : 0 ≤ Wb := sum_nonneg fun i hi => hwI i (mem_filter.1 hi).1
  have hsumgle : ∑ i ∈ I, ∑ j ∈ I, w i * w j * g i j ≤ alpha * Wt ^ 2 - γ * (Wb * Wt) := by
    have h1 : ∀ i ∈ I, ∑ j ∈ I, w i * w j * g i j
        ≤ alpha * w i * Wt - (if ρ < |u i - 1 / 2| then γ * w i * Wt else 0) := by
      intro i hi
      have hwi := hwI i hi
      split_ifs with hb
      · have h2 : ∑ j ∈ I, w i * w j * g i j ≤ ∑ j ∈ I, w i * w j * (alpha - γ) :=
          sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
            (hgbad i (mem_filter.2 ⟨hi, hb⟩) j hj) (mul_nonneg hwi (hwI j hj))
        refine h2.trans_eq ?_
        rw [← sum_mul, ← mul_sum, ← hWt]; ring
      · have h2 : ∑ j ∈ I, w i * w j * g i j ≤ ∑ j ∈ I, w i * w j * alpha :=
          sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
            (hgle i hi j hj) (mul_nonneg hwi (hwI j hj))
        refine h2.trans_eq ?_
        rw [← sum_mul, ← mul_sum, ← hWt]; ring
    refine (sum_le_sum h1).trans_eq ?_
    rw [sum_sub_distrib, ← sum_mul, ← mul_sum, ← hWt, ← sum_filter, ← hbad, ← sum_mul,
      ← mul_sum, ← hWb]
    ring
  have hWtlow : cst * (1 - η) ≤ Wt := by
    have h1 : 2 - 2 * η ≤ alpha * Wt ^ 2 := by
      have := mul_nonneg hγ.le (mul_nonneg hWb0 hWt0)
      linarith
    have h2 : (cst * (1 - η)) ^ 2 ≤ Wt ^ 2 := by
      have h3 : alpha * (cst * (1 - η)) ^ 2 = 2 * (1 - η) ^ 2 := by
        rw [mul_pow, ← mul_assoc, alpha_mul_cst_sq]
      have h4 : 2 * (1 - η) ^ 2 ≤ 2 - 2 * η := by
        have := mul_nonneg hη (by linarith : 0 ≤ 1 - η)
        nlinarith
      exact le_of_mul_le_mul_left (by linarith) hα
    exact (sq_le_sq₀ (mul_nonneg cst_pos.le (by linarith)) hWt0).1 h2
  have hWt1 : 1 / 2 ≤ Wt := by
    have h1 : 1 * (1 / 2) ≤ cst * (1 - η) :=
      mul_le_mul hc.1 (by linarith) (by norm_num) cst_pos.le
    linarith
  have hWbβ : Wb ≤ 2 * β0 := by
    have h1 : γ * (Wb * Wt) ≤ alpha * (cst + 2 * δ) ^ 2 - (2 - 2 * η) := by
      have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hWt0 hWtup 2) hα.le
      linarith
    have h3 : Wb * Wt ≤ β0 := by
      refine le_trans ?_ hβ
      rw [le_div_iff₀ hγ, mul_comm]
      exact h1
    have h4 := mul_le_mul_of_nonneg_left hWt1 hWb0
    linarith
  have hWbβ' : Wb * Wt ≤ β0 := by
    have h1 : γ * (Wb * Wt) ≤ alpha * (cst + 2 * δ) ^ 2 - (2 - 2 * η) := by
      have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hWt0 hWtup 2) hα.le
      linarith
    refine le_trans ?_ hβ
    rw [le_div_iff₀ hγ, mul_comm]
    exact h1
  -- the core set
  set C := good.biUnion (cls Res β) with hC
  have hgoodI : good ⊆ I := filter_subset _ _
  have hwgood : ∑ i ∈ good, w i = Wt - Wb := by
    rw [hWt, hWb, hgood, hbad, ← sum_filter_add_sum_filter_not I (fun i => ρ < |u i - 1 / 2|) w]
    ring
  have hCc : (C.card : ℝ) = ∑ i ∈ good, v i := by
    rw [hC, card_biUnion (hdisjc _)]
    push_cast
    rfl
  have hugood : ∀ i ∈ good, 1 / 2 - ρ ≤ u i ∧ u i ≤ 1 / 2 + ρ := by
    intro i hi
    rw [hgood, mem_filter, not_lt, abs_le] at hi
    exact ⟨by linarith [hi.2.1], by linarith [hi.2.2]⟩
  have hvw : ∀ i, u i * v i = w i * X := by
    intro i
    simp only [w]
    rw [div_mul_cancel₀ _ hX0.ne']
  have hClow : (cst * (1 - η) - 2 * β0) / (1 / 2 + ρ) * X ≤ C.card := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith), hCc]
    have h1 : (Wt - Wb) * X ≤ ∑ i ∈ good, v i * (1 / 2 + ρ) := by
      rw [← hwgood, sum_mul]
      refine sum_le_sum fun i hi => ?_
      rw [← hvw i, mul_comm (v i)]
      exact mul_le_mul_of_nonneg_right (hugood i hi).2 (hv0 i (hIJ i (hgoodI hi)).1).le
    rw [← sum_mul] at h1
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hX0.le) h1
    linarith
  have hCup : (C.card : ℝ) ≤ (cst + 2 * δ) / (1 / 2 - ρ) * X := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith), hCc]
    have h1 : ∑ i ∈ good, v i * (1 / 2 - ρ) ≤ (Wt - Wb) * X := by
      rw [← hwgood, sum_mul]
      refine sum_le_sum fun i hi => ?_
      rw [← hvw i, mul_comm (v i)]
      exact mul_le_mul_of_nonneg_right (hugood i hi).1 (hv0 i (hIJ i (hgoodI hi)).1).le
    rw [← sum_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) hX0.le)
  have hCC : (2 - η - 2 * alpha * β0 - η) * X ^ 2 ≤ adjCount G C C := by
    have hsplit : W ⊆ bad.biUnion (cls Res β) ∪ C := by
      intro y hy
      obtain ⟨i, hi, hyi⟩ := mem_biUnion.1 hy
      by_cases hb : ρ < |u i - 1 / 2|
      · exact mem_union_left _ (mem_biUnion.2 ⟨i, mem_filter.2 ⟨hi, hb⟩, hyi⟩)
      · exact mem_union_right _ (mem_biUnion.2 ⟨i, mem_filter.2 ⟨hi, hb⟩, hyi⟩)
    have h1 : adjCount G W W
        ≤ 2 * adjCount G (bad.biUnion (cls Res β)) W + adjCount G C C := by
      have h2 := (adjCount_mono G hsplit (Subset.refl W)).trans (adjCount_union_le G _ _ _)
      have h3 := (adjCount_mono G (Subset.refl C) hsplit).trans (adjCount_union_le' G _ _ _)
      have h4 : adjCount G C (bad.biUnion (cls Res β))
          ≤ adjCount G (bad.biUnion (cls Res β)) W := by
        rw [adjCount_comm]
        exact adjCount_mono G Subset.rfl (biUnion_subset_biUnion_of_subset_left _ hgoodI)
      omega
    have h5 : (adjCount G (bad.biUnion (cls Res β)) W : ℝ)
        ≤ X ^ 2 * (alpha * (Wb * Wt)) + err * (n : ℝ) ^ 2 := by
      rw [hWdef, hblocks]
      push_cast
      have h6 : ∑ i ∈ bad, ∑ j ∈ I, (adjCount G (cls Res β i) (cls Res β j) : ℝ)
          ≤ ∑ i ∈ bad, ∑ j ∈ I, (X ^ 2 * (alpha * (w i * w j)) + err * (v i * v j)) := by
        refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
        have hiI := (mem_filter.1 hi).1
        refine (hpair' i (hIJ i hiI).1 j (hIJ j hj).1).trans (add_le_add ?_ le_rfl)
        refine mul_le_mul_of_nonneg_left ?_ hXh
        rw [mul_comm alpha]
        exact mul_le_mul_of_nonneg_left (hgle i hiI j hj)
          (mul_nonneg (hwI i hiI) (hwI j hj))
      refine h6.trans ?_
      simp only [sum_add_distrib, ← mul_sum]
      refine add_le_add (le_of_eq ?_) (mul_le_mul_of_nonneg_left ?_ herr0)
      · rw [← sum_mul, ← hWb, ← hWt]
      · simp only [mul_sum]
        exact hsmall2 _ _ ((filter_subset _ _).trans (filter_subset _ _)) (filter_subset _ _)
    have h7 : (adjCount G W W : ℝ)
        ≤ 2 * adjCount G (bad.biUnion (cls Res β)) W + adjCount G C C := by exact_mod_cast h1
    have h8 : X ^ 2 * (alpha * (Wb * Wt)) ≤ X ^ 2 * (alpha * β0) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hWbβ' hα.le) hXh
    have h9 : 2 * (100 * X ^ 2 / h) ≤ η * X ^ 2 := by
      have h10 : 200 * X ^ 2 / h ≤ 1000 * X ^ 2 / h :=
        div_le_div_of_nonneg_right (by linarith) h0.le
      have e : 2 * (100 * X ^ 2 / h) = 200 * X ^ 2 / h := by ring
      linarith
    linarith
  refine ⟨C, hClow, hCup, hCC, fun A hA B' hB' => ?_⟩
  have hCne : good.Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro he
    have h1 := hwgood
    rw [he, sum_empty] at h1
    have h2 : 9 / 5 ≤ cst := by
      have h3 := alpha_mul_cst_sq
      have h4 := mul_le_mul_of_nonneg_right hαb.2 (sq_nonneg cst)
      nlinarith only [h3, h4, cst_pos]
    have h5 : 9 / 5 * (1 / 2) ≤ cst * (1 - η) :=
      mul_le_mul h2 (by linarith only [hη1]) (by norm_num) cst_pos.le
    have h6 : Wb = Wt := by linarith only [h1]
    have h7 : 9 / 10 * (9 / 10) ≤ Wt * Wt := by
      have : 9 / 10 ≤ Wt := by linarith only [h5, hWtlow]
      exact mul_le_mul this this (by norm_num) hWt0
    rw [h6] at hWbβ'
    linarith only [h7, hWbβ', hβ1]
  set j := good.max' hCne with hj
  have hjgood : j ∈ good := max'_mem _ _
  have hjI := hgoodI hjgood
  have hjT : j < T := by
    refine lt_of_le_of_ne (hJr j (hIJ j hjI).1).1 fun e => ?_
    have := (hugood j hjgood).2
    rw [e] at this
    linarith
  have hCbelow : C ⊆ below Res β j := by
    refine biUnion_subset.2 fun i hi => cls_subset_below (le_max' _ _ hi)
  have hCelig : C ⊆ elig Res β := biUnion_subset.2 fun i _ => cls_subset_elig hv.toPacking i
  have hAB0 : (0 : ℝ) ≤ (A.card : ℝ) * B'.card :=
    mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hsmallrect : 0 ≤ X / h ^ 5 * C.card :=
    mul_nonneg (div_nonneg hX0.le (pow_nonneg h0.le _)) (Nat.cast_nonneg _)
  have hmain0 : 0 ≤ exp (-1 / (1 / 2 + ρ)) * ((A.card : ℝ) * B'.card) :=
    mul_nonneg (exp_pos _).le hAB0
  have hηX0 : 0 ≤ η * X ^ 2 := mul_nonneg hη hXh
  have htriv : (adjCount G A B' : ℝ) ≤ (A.card : ℝ) * B'.card := by
    exact_mod_cast adjCount_le G A B'
  by_cases hAs : (A.card : ℝ) < X / h ^ 5
  · have h1 : (A.card : ℝ) * B'.card ≤ X / h ^ 5 * C.card :=
      mul_le_mul hAs.le (by exact_mod_cast card_le_card hB') (Nat.cast_nonneg _) (by positivity)
    linarith
  by_cases hBs : (B'.card : ℝ) < X / h ^ 5
  · have h1 : (A.card : ℝ) * B'.card ≤ C.card * (X / h ^ 5) :=
      mul_le_mul (by exact_mod_cast card_le_card hA) hBs.le (Nat.cast_nonneg _)
        (Nat.cast_nonneg _)
    linarith
  push Not at hAs hBs
  have h1 := hdens j hjT A B' (hA.trans hCbelow) (hB'.trans hCelig) hAs hBs
  have h2 : exp (-1 / u j) ≤ exp (-1 / (1 / 2 + ρ)) := by
    refine exp_le_exp.2 ?_
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact one_div_le_one_div_of_le (hu0 j) (hugood j hjgood).2
  have h3 : err * ((A.card : ℝ) * B'.card) ≤ η * X ^ 2 := by
    have h4 : (A.card : ℝ) * B'.card ≤ (n : ℝ) ^ 2 := by
      rw [sq]
      exact mul_le_mul (by exact_mod_cast card_le_univ A) (by exact_mod_cast card_le_univ B')
        (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    refine (mul_le_mul_of_nonneg_left h4 herr0).trans (herrn.trans ?_)
    have h5 : 100 * X ^ 2 / h ≤ 1000 * X ^ 2 / h :=
      div_le_div_of_nonneg_right (by linarith) h0.le
    linarith
  have h6 := mul_le_mul_of_nonneg_right h2 hAB0
  linarith

/-! ### Theorem 2 -/

/-- The errors of `structure_core` vanish as its parameters tend to zero. -/
private theorem exists_tau {ε : ℝ} (hε : 0 < ε) :
    ∃ τ > 0, τ ≤ 1 / 4 ∧ ∀ δ η ρ β : ℝ,
      0 ≤ δ → δ ≤ τ → 0 ≤ η → η ≤ τ → 0 ≤ ρ → ρ ≤ τ → 0 ≤ β → β ≤ τ →
      2 * cst - ε < (cst * (1 - η) - 2 * β) / (1 / 2 + ρ) ∧
      (cst + 2 * δ) / (1 / 2 - ρ) < 2 * cst + ε ∧
      2 - ε < 2 - η - 2 * alpha * β - η ∧
      (exp (-1 / (1 / 2 + ρ)) - exp (-2)) * ((cst + 2 * δ) / (1 / 2 - ρ)) ^ 2 + η < ε / 8 ∧
      exp (-2) * ((cst + 2 * δ) / (1 / 2 - ρ)) ^ 2 - (2 - η - 2 * alpha * β - η) < ε / 4 := by
  have h2 : exp (-2) * (2 * cst) ^ 2 = 2 := by
    have h := alpha_mul_cst_sq
    unfold alpha at h
    linear_combination h
  -- each quantity is continuous at the origin
  have key : ∀ f : ℝ × ℝ × ℝ × ℝ → ℝ, ContinuousAt f 0 → f 0 < 0 →
      ∀ᶠ q in 𝓝 (0 : ℝ × ℝ × ℝ × ℝ), f q < 0 := fun f hf h0 => hf.eventually_lt_const h0
  have d1 : (1 / 2 + (0 : ℝ × ℝ × ℝ × ℝ).2.2.1) ≠ 0 := by norm_num
  have d2 : (1 / 2 - (0 : ℝ × ℝ × ℝ × ℝ).2.2.1) ≠ 0 := by norm_num
  have c1 : ContinuousAt (fun q : ℝ × ℝ × ℝ × ℝ =>
      (cst + 2 * q.1) / (1 / 2 - q.2.2.1)) 0 :=
    ContinuousAt.div (by fun_prop) (by fun_prop) d2
  have c2 : ContinuousAt (fun q : ℝ × ℝ × ℝ × ℝ => exp (-1 / (1 / 2 + q.2.2.1))) 0 := by
    have h : ContinuousAt (fun q : ℝ × ℝ × ℝ × ℝ => -1 / (1 / 2 + q.2.2.1)) 0 :=
      ContinuousAt.div (by fun_prop) (by fun_prop) d1
    exact h.rexp
  have v0 : (cst + 2 * (0 : ℝ × ℝ × ℝ × ℝ).1) / (1 / 2 - (0 : ℝ × ℝ × ℝ × ℝ).2.2.1)
      = 2 * cst := by
    simp only [Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero, sub_zero]; ring
  have e1 := key (fun q => (2 * cst - ε) - (cst * (1 - q.2.1) - 2 * q.2.2.2) / (1 / 2 + q.2.2.1))
    (continuousAt_const.sub (ContinuousAt.div (by fun_prop) (by fun_prop) d1)) (by
      simp only [Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero, sub_zero, mul_one]
      have : cst / (1 / 2) = 2 * cst := by ring
      rw [this]; linarith)
  have e2 := key (fun q => (cst + 2 * q.1) / (1 / 2 - q.2.2.1) - (2 * cst + ε))
    (c1.sub continuousAt_const) (by rw [v0]; linarith)
  have e3 := key (fun q => (2 - ε) - (2 - q.2.1 - 2 * alpha * q.2.2.2 - q.2.1))
    (by fun_prop) (by simpa using hε)
  have e4 := key (fun q => (exp (-1 / (1 / 2 + q.2.2.1)) - exp (-2))
      * ((cst + 2 * q.1) / (1 / 2 - q.2.2.1)) ^ 2 + q.2.1 - ε / 8)
    ((((c2.sub continuousAt_const).mul (c1.pow 2)).add (by fun_prop)).sub continuousAt_const) (by
      have : exp (-1 / (1 / 2 + (0 : ℝ × ℝ × ℝ × ℝ).2.2.1)) = exp (-2) := by
        simp only [Prod.snd_zero, Prod.fst_zero, add_zero]; norm_num
      rw [this, sub_self, zero_mul, zero_add]
      simpa using hε)
  have e5 := key (fun q => exp (-2) * ((cst + 2 * q.1) / (1 / 2 - q.2.2.1)) ^ 2
      - (2 - q.2.1 - 2 * alpha * q.2.2.2 - q.2.1) - ε / 4)
    (((continuousAt_const.mul (c1.pow 2)).sub (by fun_prop)).sub continuousAt_const) (by
      rw [v0, h2]
      simp only [Prod.fst_zero, Prod.snd_zero, mul_zero, sub_zero]
      linarith)
  obtain ⟨τ, hτ, hall⟩ := Metric.eventually_nhds_iff.1
    (e1.and (e2.and (e3.and (e4.and e5))))
  refine ⟨min (τ / 2) (1 / 4), lt_min (by positivity) (by norm_num), min_le_right _ _,
    fun δ η ρ β hδ0 hδ hη0 hη hρ0 hρ hβ0 hβ => ?_⟩
  have hτ' : min (τ / 2) (1 / 4) < τ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hd : dist ((δ, η, ρ, β) : ℝ × ℝ × ℝ × ℝ) 0 < τ := by
    simp only [Prod.dist_eq, Prod.fst_zero, Prod.snd_zero, Real.dist_0_eq_abs, max_lt_iff]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [abs_of_nonneg (by assumption)] <;> linarith
  obtain ⟨h1, h3, h4, h5, h6⟩ := hall hd
  dsimp only at h1 h3 h4 h5 h6
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

private theorem tendsto_rp : Tendsto (fun h : ℝ => (rp h : ℝ)) atTop atTop := by
  have h1 : Tendsto (fun h : ℝ => log h / h) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · simpa using isLittleO_log_id_atTop.tendsto_div_nhds_zero
    · filter_upwards [eventually_gt_atTop 1] with h hh
      exact div_pos (log_pos hh) (by linarith)
  have h2 : Tendsto (fun h : ℝ => h / (6 * log h)) atTop atTop := by
    refine ((tendsto_inv_nhdsGT_zero.comp h1).atTop_div_const (by norm_num : (0 : ℝ) < 6)).congr
      fun h => ?_
    simp only [Function.comp, inv_div]
    rw [div_div, mul_comm]
  exact tendsto_natCast_atTop_atTop.comp (tendsto_nat_floor_atTop.comp h2)

private theorem eventually_params {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    ∀ᶠ h : ℝ in atTop, Large h ∧ 1000 / h ≤ η ∧
      (1 + 1 / (rp h : ℝ)) * (cst + δ) * h ≤ (cst + 2 * δ) * D5 h ∧
      2 * (cst + 2 * δ) + 1 ≤ h ∧ 2 ≤ δ * exp h * h := by
  have hlog : Tendsto (fun h : ℝ => log h / h) atTop (𝓝 0) := by
    simpa using isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hc := cst_pos
  have hlim : Tendsto (fun h : ℝ => (cst + 2 * δ) * (1 - 12 * (log h / h))
      - (1 + (rp h : ℝ)⁻¹) * (cst + δ)) atTop (𝓝 δ) := by
    have h1 := (tendsto_const_nhds (x := cst + 2 * δ)).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).sub (hlog.const_mul 12))
    have h2 := ((tendsto_const_nhds (x := (1 : ℝ))).add tendsto_rp.inv_tendsto_atTop).mul
      (tendsto_const_nhds (x := cst + δ))
    have h3 := h1.sub h2
    have e : (cst + 2 * δ) * (1 - 12 * 0) - (1 + 0) * (cst + δ) = δ := by ring
    rwa [e] at h3
  have hlarge : Tendsto (fun h : ℝ => δ * exp h * h) atTop atTop :=
    (tendsto_exp_atTop.const_mul_atTop hδ).atTop_mul_atTop₀ tendsto_id
  filter_upwards [eventually_large, eventually_ge_atTop (1000 / η), hlim.eventually_const_lt hδ,
    eventually_ge_atTop (2 * (cst + 2 * δ) + 1), hlarge.eventually_ge_atTop 2,
    eventually_gt_atTop 0] with h h1 h2 h3 h4 h5 h0
  refine ⟨h1, ?_, ?_, h4, h5⟩
  · rw [div_le_iff₀ h0]
    rw [div_le_iff₀ hη] at h2
    linarith
  have e : (cst + 2 * δ) * D5 h - (1 + 1 / (rp h : ℝ)) * (cst + δ) * h
      = ((cst + 2 * δ) * (1 - 12 * (log h / h)) - (1 + (rp h : ℝ)⁻¹) * (cst + δ)) * h := by
    unfold D5
    rw [one_div]
    field_simp
  have := mul_nonneg h3.le h0.le
  linarith

/-- **Theorem 2.** If the attainable sizes have an initial interval ending at
`(c + o(1)) X h`, with `c = e/√2`, `X = √m`, `h = log X`, then there is a set `C` of
`(√2 e + o(1)) X` vertices spanning all but `o(m)` edges, such that `E(A, B)` is
`e^{-2} |A| |B| + o(m)` for all `A, B ⊆ C`.  Here `adjCount G A B` counts ordered pairs, so
`adjCount G C C` is twice the number of edges inside `C`. -/
theorem theorem_two : ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ᶠ m : ℕ in atTop,
    ∀ (V : Type*) (G : SimpleGraph V), Finite V → Nat.card G.edgeSet = m →
      (initialInterval G : ℝ) ≤ (cst + δ) * √m * log √m →
      ∃ C : Finset V, |(C.card : ℝ) - √2 * exp 1 * √m| ≤ ε * √m ∧
        2 * (m : ℝ) - ε * m ≤ adjCount G C C ∧
        ∀ A ⊆ C, ∀ B ⊆ C,
          |(adjCount G A B : ℝ) - exp (-2) * ((A.card : ℝ) * B.card)| ≤ ε * m := by
  intro ε hε
  have h2c : √2 * exp 1 = 2 * cst := by
    unfold cst
    have h1 : √2 ^ 2 = (2 : ℝ) := sq_sqrt zero_le_two
    have h2 : (0 : ℝ) < √2 := sqrt_pos.2 two_pos
    field_simp
    linear_combination h1
  obtain ⟨τ, hτ, hτ4, herr⟩ := exists_tau hε
  obtain ⟨γ, hγ, hγ1, hgap⟩ := g_gap hτ hτ4
  set δ0 := min (τ / 2) (τ * γ / 10) with hδ0
  have hδ00 : 0 < δ0 := lt_min (by positivity) (by positivity)
  have hδτ : δ0 ≤ τ := le_trans (min_le_left _ _) (by linarith)
  have hδ1 : δ0 ≤ 1 := by linarith
  have hc := cst_bounds
  have hc0 := cst_pos
  have hα := alpha_pos
  have hαb := alpha_bounds
  have hβ : (alpha * (cst + 2 * δ0) ^ 2 - (2 - 2 * δ0)) / γ ≤ τ := by
    rw [div_le_iff₀ hγ]
    have e : alpha * (cst + 2 * δ0) ^ 2 - (2 - 2 * δ0)
        = alpha * (4 * cst * δ0 + 4 * δ0 ^ 2) + 2 * δ0 := by
      linear_combination alpha_mul_cst_sq
    have h1 : 4 * cst * δ0 + 4 * δ0 ^ 2 ≤ 12 * δ0 := by
      have h2 := mul_le_mul_of_nonneg_right hc.2 hδ00.le
      have h3 : δ0 ^ 2 ≤ δ0 * 1 := by
        rw [sq]; exact mul_le_mul_of_nonneg_left hδ1 hδ00.le
      linarith
    have h4 : alpha * (4 * cst * δ0 + 4 * δ0 ^ 2) ≤ 11 / 20 * (12 * δ0) :=
      mul_le_mul hαb.2 h1 (by positivity) (by norm_num)
    have h5 := min_le_right (τ / 2) (τ * γ / 10)
    rw [← hδ0] at h5
    linarith
  have hsmall : Tendsto (fun h : ℝ => (2 * cst + ε) * (h ^ 5)⁻¹) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop (α := ℝ) (n := 5) (by norm_num)).inv_tendsto_atTop.const_mul
      (2 * cst + ε)
    simpa using this
  refine ⟨δ0 / 2, by positivity, ?_⟩
  filter_upwards [tendsto_log_sqrt_nat.eventually
      ((eventually_params hδ00 hδ00).and
        (hsmall.eventually_le_const (show 0 < ε / 8 by positivity))),
    eventually_gt_atTop 0] with m hm hm0 V G hV hE hI
  obtain ⟨⟨hl, hηh, hDη, hhc, h1le⟩, h5⟩ := hm
  have := Fintype.ofFinite V
  set h := log √m with hh
  have hX0 : (0 : ℝ) < √m := sqrt_pos.2 (by exact_mod_cast hm0)
  have hexp : exp h = √m := exp_log hX0
  have h0 := hl.pos
  have hm2 : (m : ℝ) = exp h ^ 2 := by rw [hexp, sq_sqrt (Nat.cast_nonneg _)]
  set X := exp h with hXdef
  rw [← hexp] at hI ⊢
  have hXh : 0 ≤ X * h := mul_nonneg (exp_pos _).le h0.le
  -- the first missing size
  set k := initialInterval G + 1 with hk
  have hmiss : ¬ ∀ j ≤ k, HasBilevelSize G j := fun hall => by
    have := le_initialInterval G hall
    omega
  have hkub : (k : ℝ) ≤ (cst + δ0) * X * h := by
    have h1 : (k : ℝ) = initialInterval G + 1 := by rw [hk]; push_cast; ring
    linarith
  let W : Set V := {v | ∃ u, G.Adj v u}
  let H := G.induce W
  have hiso : ∀ v : W, ∃ u : W, H.Adj v u := by
    rintro ⟨v, u, hu⟩
    exact ⟨⟨u, v, hu.symm⟩, hu⟩
  have hEH : (H.edgeFinset.card : ℝ) = X ^ 2 := by
    rw [← hm2, ← hE, SimpleGraph.edgeFinset_card, ← Nat.card_eq_fintype_card,
      ← card_edgeSet_induce_nonisolated G]
  have hlift : ∀ j : ℕ, HasBilevelSize H j → HasBilevelSize G j := fun j hj =>
    HasBilevelSize.map (G := H) ⟨Subtype.val, fun h => h⟩ Subtype.val_injective hj
  have hn : (Fintype.card W : ℝ) ≤ 10 * X * h := by
    by_contra hcon
    push Not at hcon
    refine hmiss fun j hj => hlift j (hasBilevelSize_of_two_mul_le H hiso ?_)
    have h1 : (j : ℝ) ≤ k := by exact_mod_cast hj
    have h2 : (cst + δ0) * X * h ≤ 3 * (X * h) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (by linarith) hXh
    have : (2 : ℝ) * j ≤ Fintype.card W := by linarith
    exact_mod_cast this
  have hWne : Nonempty W := by
    rcases isEmpty_or_nonempty W with hW | hW
    swap
    · exact hW
    exfalso
    have : H.edgeFinset = ∅ := by
      ext e
      induction e using Sym2.ind with
      | _ a b => exact (hW.false a).elim
    rw [this, card_empty, Nat.cast_zero] at hEH
    exact (pow_pos (exp_pos h) 2).ne hEH
  have hstar : Fintype.card W * (Tp h * L5 h) ≤ 2 * H.edgeFinset.card := by
    have h1h : (1 : ℝ) ≤ h := le_trans (by norm_num) hl.big
    have hL : (L5 h : ℝ) ≤ 2 * h ^ 5 := by
      have := Nat.ceil_lt_add_one (a := h ^ 5) (by positivity)
      have : (1 : ℝ) ≤ h ^ 5 := one_le_pow₀ h1h
      unfold L5; linarith
    have h1 : (Fintype.card W : ℝ) * (Tp h * L5 h) ≤ (10 * X * h) * (3 * h * (2 * h ^ 5)) :=
      mul_le_mul hn (mul_le_mul hl.T_le hL (Nat.cast_nonneg _) (by positivity))
        (by positivity) (by positivity)
    have h2 : 30 * h ^ 7 ≤ X := hl.pow_le (by norm_num) (by norm_num)
    have h3 := mul_le_mul_of_nonneg_left h2 (exp_pos h).le
    have h4 : (Fintype.card W : ℝ) * (Tp h * L5 h) ≤ 2 * H.edgeFinset.card := by
      rw [hEH]
      have e : (10 * X * h) * (3 * h * (2 * h ^ 5)) = 2 * (X * (30 * h ^ 7)) := by ring
      have e2 : X * X = X ^ 2 := by ring
      linarith
    exact_mod_cast h4
  obtain ⟨x, Y, hY, hxY⟩ := exists_star H hstar
  have hT1 : 1 ≤ Tp h := by
    have : (1 : ℝ) ≤ Tp h := le_trans (by linarith [hl.big]) hl.T_bounds.1
    exact_mod_cast this
  have hTL : Tp h < L5 h := by
    have : (Tp h : ℝ) < L5 h := by
      have h1h : (1 : ℝ) ≤ h := le_trans (by norm_num) hl.big
      have h1 : 4 * h ≤ h ^ 5 := by
        have e : h ^ 5 = h ^ 4 * h := by ring
        rw [e]
        refine mul_le_mul_of_nonneg_right ?_ h0.le
        exact le_trans (by linarith [hl.big]) (le_self_pow₀ h1h (by norm_num))
      have h2 : h ^ 5 ≤ L5 h := Nat.le_ceil _
      linarith [hl.T_le]
    exact_mod_cast this
  obtain ⟨Res, hRes⟩ : ∃ R : Finset W, R = insert x Y := ⟨_, rfl⟩
  obtain ⟨β, hv, hsp⟩ := exists_descent H Res (L5 h) (Tp h) 1 le_rfl hT1 hTL
  have hB : (total β : ℝ) ≤ (cst + δ0) * X * h := by
    refine le_trans ?_ hkub
    have : total β ≤ k := by
      by_contra hcon
      exact hmiss fun j hj => hlift j (hasBilevelSize_of_le_total hv.toPacking (by convert hRes) hY.ge hxY
        (hj.trans (not_le.1 hcon).le))
    exact_mod_cast this
  have hηhalf : δ0 ≤ 1 / 2 := by linarith
  obtain ⟨C, hClow, hCup, hCC, hrect⟩ := structure_core (G := H) hl hEH hn hδ1 hδ00.le hηhalf
    hηh hDη hτ hτ4 hγ hγ1 hgap hβ (by linarith) hY (by convert hRes) hv hsp hB
  obtain ⟨e1, e2, e3, e4, e5⟩ := herr δ0 δ0 τ τ hδ00.le hδτ hδ00.le hδτ hτ.le le_rfl hτ.le le_rfl
  set K := (cst + 2 * δ0) / (1 / 2 - τ) with hKdef
  set f := exp (-1 / (1 / 2 + τ)) with hfdef
  have hX : (0 : ℝ) < X := exp_pos h
  have hK0 : 0 ≤ K := div_nonneg (by linarith) (by linarith)
  have hfge : exp (-2) ≤ f := by
    refine exp_le_exp.2 ?_
    rw [neg_div, neg_le_neg_iff, div_le_iff₀ (by linarith)]
    linarith
  have hsize : X / h ^ 5 * C.card ≤ ε / 8 * X ^ 2 := by
    have h1 : (C.card : ℝ) ≤ (2 * cst + ε) * X :=
      hCup.trans (mul_le_mul_of_nonneg_right e2.le hX.le)
    have h3 := mul_le_mul_of_nonneg_left h1 (div_nonneg hX.le (pow_nonneg h0.le 5))
    refine h3.trans ?_
    have e : X / h ^ 5 * ((2 * cst + ε) * X) = (2 * cst + ε) * (h ^ 5)⁻¹ * X ^ 2 := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right h5 (sq_nonneg X)
  have hAB : ∀ A ⊆ C, ∀ B ⊆ C, (adjCount H A B : ℝ)
      ≤ exp (-2) * ((A.card : ℝ) * B.card) + ε / 4 * X ^ 2 := by
    intro A hA B hB'
    have h1 := hrect A hA B hB'
    have h2 : (A.card : ℝ) * B.card ≤ (K * X) ^ 2 := by
      rw [sq]
      exact mul_le_mul (le_trans (by exact_mod_cast card_le_card hA) hCup)
        (le_trans (by exact_mod_cast card_le_card hB') hCup) (Nat.cast_nonneg _)
        (mul_nonneg hK0 hX.le)
    have h3 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 hfge)
    have h4 := mul_le_mul_of_nonneg_right e4.le (sq_nonneg X)
    have e : (f - exp (-2)) * (K * X) ^ 2 + δ0 * X ^ 2
        = ((f - exp (-2)) * K ^ 2 + δ0) * X ^ 2 := by ring
    linarith
  refine ⟨C.map (Function.Embedding.subtype _), ?_, ?_, ?_⟩
  · rw [card_map, h2c, abs_le]
    have h1 := mul_le_mul_of_nonneg_right e1.le hX.le
    have h3 := mul_le_mul_of_nonneg_right e2.le hX.le
    constructor <;> linarith
  all_goals
    have hmap : ∀ A B : Finset W, adjCount G (A.map (Function.Embedding.subtype _))
        (B.map (Function.Embedding.subtype _)) = adjCount H A B := by
      intro A B
      unfold adjCount
      rw [sum_map]
      refine sum_congr rfl fun a _ => ?_
      rw [filter_map, card_map]
      rfl
  · rw [hmap, hm2]
    have h1 := mul_le_mul_of_nonneg_right e3.le (sq_nonneg X)
    linarith
  intro A hA B hB'
  obtain ⟨A0, hA0, rfl⟩ := subset_map_iff.1 hA
  obtain ⟨B0, hB0, rfl⟩ := subset_map_iff.1 hB'
  rw [hmap, card_map, card_map, hm2, abs_le]
  have hup := hAB A0 hA0 B0 hB0
  refine ⟨?_, by
    have : 0 ≤ ε * X ^ 2 := mul_nonneg hε.le (sq_nonneg X)
    linarith⟩
  -- the lower bound comes from the three complementary rectangles
  set A1 := C \ A0 with hA1
  set B1 := C \ B0 with hB1
  have hsA : A0 ∪ A1 = C := union_sdiff_of_subset hA0
  have hsB : B0 ∪ B1 = C := union_sdiff_of_subset hB0
  have h1 : adjCount H C C = adjCount H A0 C + adjCount H A1 C := by
    conv_lhs => arg 2; rw [← hsA]
    convert adjCount_union_left H C (disjoint_sdiff : Disjoint A0 (C \ A0)) using 4
  have h3 : adjCount H A0 C = adjCount H A0 B0 + adjCount H A0 B1 := by
    conv_lhs => arg 3; rw [← hsB]
    convert adjCount_union_right H A0 (disjoint_sdiff : Disjoint B0 (C \ B0)) using 4
  have h4 := hAB A1 sdiff_subset C Subset.rfl
  have h6 := hAB A0 hA0 B1 sdiff_subset
  have hcA : (A1.card : ℝ) = C.card - A0.card := by
    rw [hA1, card_sdiff_of_subset hA0, Nat.cast_sub (card_le_card hA0)]
  have hcB : (B1.card : ℝ) = C.card - B0.card := by
    rw [hB1, card_sdiff_of_subset hB0, Nat.cast_sub (card_le_card hB0)]
  rw [hcA] at h4
  rw [hcB] at h6
  have h7 : (adjCount H C C : ℝ)
      = adjCount H A0 B0 + adjCount H A0 B1 + adjCount H A1 C := by
    rw [h1, h3]; push_cast; ring
  have h8 : exp (-2) * (C.card : ℝ) ^ 2 ≤ exp (-2) * (K * X) ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hCup 2) (exp_pos _).le
  have h9 := mul_le_mul_of_nonneg_right e5.le (sq_nonneg X)
  have e : (exp (-2) * K ^ 2 - (2 - δ0 - 2 * alpha * τ - δ0)) * X ^ 2
      = exp (-2) * (K * X) ^ 2 - (2 - δ0 - 2 * alpha * τ - δ0) * X ^ 2 := by ring
  have e' : exp (-2) * ((C.card - A0.card) * (C.card : ℝ))
      + exp (-2) * ((A0.card : ℝ) * (C.card - B0.card))
      = exp (-2) * (C.card : ℝ) ^ 2 - exp (-2) * ((A0.card : ℝ) * B0.card) := by ring
  linarith

/-- Theorem 2 under the stronger hypothesis on the largest attainable size `b(G)`. -/
theorem theorem_two_maxSize : ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ᶠ m : ℕ in atTop,
    ∀ (V : Type*) (G : SimpleGraph V), Finite V → Nat.card G.edgeSet = m →
      (maxSize G : ℝ) ≤ (cst + δ) * √m * log √m →
      ∃ C : Finset V, |(C.card : ℝ) - √2 * exp 1 * √m| ≤ ε * √m ∧
        2 * (m : ℝ) - ε * m ≤ adjCount G C C ∧
        ∀ A ⊆ C, ∀ B ⊆ C,
          |(adjCount G A B : ℝ) - exp (-2) * ((A.card : ℝ) * B.card)| ≤ ε * m := by
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := theorem_two.{u_1} ε hε
  refine ⟨δ, hδ, h.mono fun m hm V G hV hE hb => hm V G hV hE (le_trans ?_ hb)⟩
  exact_mod_cast initialInterval_le_maxSize G

end ErdosMoserBilevelSubgraphs
