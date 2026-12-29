import Conjectures.CantorMahlerKoksma.Finite

/-!
# Hausdorff dimension zero and full packing dimension

Long stretches of free digits give the point set the packing dimension of the digit set. Long
stretches of forced digits, which end at every stage, make its Hausdorff dimension small.
-/

namespace CantorMahlerKoksma

open Finset Filter Topology MeasureTheory
open scoped ENNReal NNReal

noncomputable section

/-! ### The upper bound for the packing dimension -/

theorem pre_congr {b : ℕ} {D D' : ℕ → ℕ} {n : ℕ} (he : ∀ i ∈ Icc 1 n, D i = D' i) :
    pre b D n = pre b D' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pre, pre, ih fun i hi => he i (by rw [mem_Icc] at hi ⊢; omega),
      he (n + 1) (by rw [mem_Icc]; omega)]

theorem packingPre_empty (d : ℝ) : packingPre d ∅ = 0 := by
  refine le_antisymm (iInf₂_le_of_le 1 one_pos (iSup₂_le fun s hs => ?_)) zero_le
  have : s = ∅ := eq_empty_of_forall_notMem fun p hp => (hs.1 p hp).1
  rw [this, sum_empty]

theorem packingPre_le {b c : ℕ} {A : Finset ℕ} (h : DigitCondition b A c) {d : ℝ}
    (hd : sdim b A ≤ d) : packingPre d (digitSet b A) ≤ ENNReal.ofReal (2 ^ d * b) := by
  classical
  have := mu_prob h
  have hb := h.two_le
  have hb1 : (1 : ℝ) < b := by exact_mod_cast hb
  have hb0 : (0 : ℝ) < b := by linarith
  have hs := sdim_pos h
  have hs1 := sdim_le_one h
  refine iInf₂_le_of_le 1 one_pos (iSup₂_le fun F hF => ?_)
  obtain ⟨hF1, hF2⟩ := hF
  obtain ⟨a0, ha0, -⟩ := h.one_mem
  have : Nonempty A := ⟨⟨a0, ha0⟩⟩
  -- a cylinder inside each ball
  have hcyl : ∀ p : ℝ × ℝ, p ∈ F → ∃ (N : ℕ) (w : ℕ → A), p.2 ^ d ≤ b * (b : ℝ) ^ (-(sdim b A * N)) ∧
      ∀ ω : ℕ → A, (∀ i ∈ Icc 1 N, ω i = w i) →
        val b (fun i => ((ω i : ℕ) : ℝ)) ∈ Metric.closedBall p.1 p.2 := by
    intro p hp
    obtain ⟨⟨a, ha, hx⟩, hr0, hr1⟩ := hF1 p hp
    obtain ⟨n, n1, n2⟩ := exists_nat_pow_near_of_lt_one hr0 hr1 (y := (b : ℝ)⁻¹) (by positivity)
      (inv_lt_one_of_one_lt₀ hb1)
    rw [inv_pow] at n1 n2
    refine ⟨n + 1, fun i => ⟨a i, ha i⟩, ?_, fun ω hω => ?_⟩
    · calc p.2 ^ d ≤ p.2 ^ sdim b A := Real.rpow_le_rpow_of_exponent_ge hr0 hr1 hd
        _ ≤ (((b : ℝ) ^ n)⁻¹) ^ sdim b A := by gcongr
        _ = (b : ℝ) ^ (sdim b A + -(sdim b A * (n + 1 : ℕ))) := by
            rw [← Real.rpow_natCast, ← Real.rpow_neg hb0.le, ← Real.rpow_mul hb0.le]
            congr 1; push_cast; ring
        _ ≤ (b : ℝ) ^ (1 + -(sdim b A * (n + 1 : ℕ))) :=
            Real.rpow_le_rpow_of_exponent_le hb1.le (by linarith)
        _ = _ := by rw [Real.rpow_add hb0, Real.rpow_one]
    · have hωb : ∀ i, (ω i : ℕ) < b := fun i => h.subset _ (ω i).2
      have hab : ∀ i, a i < b := fun i => h.subset _ (ha i)
      have hpre : pre b (fun i => (ω i : ℕ)) (n + 1) = pre b a (n + 1) :=
        pre_congr fun i hi => by rw [hω i hi]
      have hx' : p.1 = val b fun i => (a i : ℝ) := hx
      have e1 := val_eq_pre hb hωb (n + 1)
      have e2 := val_eq_pre hb hab (n + 1)
      have m1 := val_mem hb (D := fun i => (ω (i + (n + 1)) : ℕ)) fun i => hωb _
      have m2 := val_mem hb (D := fun i => a (i + (n + 1))) fun i => hab _
      rw [Metric.mem_closedBall, Real.dist_eq, hx', e1, e2, hpre, ← sub_div, abs_div,
        abs_of_pos (by positivity : (0 : ℝ) < (b : ℝ) ^ (n + 1)), add_sub_add_left_eq_sub]
      refine le_trans ?_ n1.le
      rw [inv_eq_one_div]
      gcongr
      exact abs_le.2 ⟨by linarith [m1.1, m2.2], by linarith [m1.2, m2.1]⟩
  choose! N w hw1 hw2 using hcyl
  let Z : ℝ × ℝ → Set (ℕ → A) := fun p => {ω | ∀ i ∈ Icc 1 (N p), ω i = w p i}
  have hZm : ∀ p, MeasurableSet (Z p) := fun p => by
    have : Z p = ⋂ i ∈ Icc 1 (N p), (fun ω : ℕ → A => ω i) ⁻¹' {w p i} := by ext ω; simp [Z]
    rw [this]
    exact Finset.measurableSet_biInter _ fun i _ => measurable_pi_apply i (measurableSet_singleton _)
  have hZd : (F : Set (ℝ × ℝ)).PairwiseDisjoint Z := fun p hp q hq hpq => by
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2
    exact Set.disjoint_left.1 (hF2 hp hq hpq) (hw2 p hp ω h1) (hw2 q hq ω h2)
  have hd0 : 0 ≤ d := hs.le.trans hd
  calc ∑ p ∈ F, ENNReal.ofReal ((2 * p.2) ^ d)
      ≤ ∑ p ∈ F, ENNReal.ofReal (2 ^ d * b) * mu A (Z p) := by
        refine sum_le_sum fun p hp => ?_
        have hr0 := (hF1 p hp).2.1
        rw [mu_box h, ← ENNReal.ofReal_mul (by positivity), Nat.card_Icc, Nat.add_sub_cancel,
          Real.mul_rpow (by norm_num) hr0.le, mul_assoc]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hw1 p hp) (by positivity))
    _ = ENNReal.ofReal (2 ^ d * b) * mu A (⋃ p ∈ F, Z p) := by
        rw [← mul_sum, measure_biUnion_finset hZd fun p _ => hZm p]
    _ ≤ ENNReal.ofReal (2 ^ d * b) * 1 := by gcongr; exact prob_le_one
    _ = _ := mul_one _

/-- The packing dimension of a subset of the digit set is at most `log |A| / log b`. -/
theorem packingDim_le {b c : ℕ} {A : Finset ℕ} (h : DigitCondition b A c) {E : Set ℝ}
    (hE : E ⊆ digitSet b A) : packingDim E ≤ ENNReal.ofReal (sdim b A) := by
  refine iSup₂_le fun d hd => ?_
  by_contra hcon
  have hd' : sdim b A ≤ d := by
    rw [not_le, ENNReal.ofReal, ENNReal.coe_lt_coe] at hcon
    exact (Real.le_coe_toNNReal _).trans (by exact_mod_cast hcon.le)
  let W : ℕ → Set ℝ := fun i => if i = 0 then digitSet b A else ∅
  have h1 : packingMeasure d E ≤ ∑' i, packingPre d (W i) :=
    iInf₂_le_of_le W (hE.trans (Set.subset_iUnion W 0)) le_rfl
  have h2 : ∑' i, packingPre d (W i) = packingPre d (digitSet b A) := by
    rw [tsum_eq_single 0 fun i hi => by simp only [W, ite_eq_right hi, packingPre_empty]]
    simp only [W, ite_true]
  rw [hd, h2, top_le_iff] at h1
  exact absurd h1 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (packingPre_le h hd'))

namespace Scheme

variable {b c : ℕ} {A : Finset ℕ} {U Λ s R : ℕ → ℝ}
  {G : ∀ k : ℕ+, Gadget b A c k (U k) (Λ k) (s k) (R k)} (P : Scheme b A c U Λ s R G)
  (h : DigitCondition b A c)
include h

theorem alphaS_congr {ω ω' : ℕ → A} {j : ℕ}
    (he : pre b (P.digits ω) (P.t j) = pre b (P.digits ω') (P.t j)) : P.alphaS ω j = P.alphaS ω' j := by
  have hs : P.startDig ω j = P.startDig ω' j := by
    funext i
    unfold startDig
    split_ifs with hi
    · rcases Nat.eq_zero_or_pos i with rfl | hi0
      · refine P.digits_fixed (fun hf => ?_) _ _
        have := P.tpos 0; have := hf.1; omega
      · exact pre_inj (P.digits_lt h ω) (P.digits_lt h ω') _ he i hi0 hi
    · rfl
  rw [alphaS, alphaS, hs]

/-- **Upper bound for the Hausdorff dimension** from one recurring degree. -/
theorem dimH_le (k : ℕ+) (hinf : {j | P.k j = k}.Infinite) (hx : Tendsto P.x atTop atTop) {d : ℝ≥0}
    (hd : U k < d * R k) : dimH (Set.range P.point) ≤ d := by
  have hb1 : (1 : ℝ) < b := by exact_mod_cast h.two_le
  have hb0 : (0 : ℝ) < b := by linarith
  obtain ⟨κ, -, x0, hα⟩ := dist_alpha (G := G) h k
  set l : Filter ℕ := atTop ⊓ 𝓟 {j | P.k j = k} with hl
  have hlne : l.NeBot := by
    rw [hl, inf_principal_neBot_iff]
    intro s hs
    obtain ⟨n, hn⟩ := mem_atTop_sets.1 hs
    obtain ⟨j, hj, hjn⟩ := hinf.exists_gt n
    exact ⟨j, hn j hjn.le, hj⟩
  have hlJ : ∀ᶠ j in l, P.k j = k := by
    rw [hl]; exact mem_inf_of_right (mem_principal_self _)
  have hlx : ∀ᶠ j in l, x0 ≤ P.x j := Filter.Eventually.filter_mono inf_le_left
    (hx.eventually_ge_atTop x0)
  let D : ℕ → ℝ := fun j => 2 * ((c + 1) / (b : ℝ) ^ (P.a j))
  let T : ∀ j, Fin (b ^ P.t j) → Set ℝ := fun j i =>
    {y | ∃ ω, y = P.point ω ∧ pre b (P.digits ω) (P.t j) = i}
  have hdiam : ∀ᶠ j in l, ∀ i, Metric.ediam (T j i) ≤ ENNReal.ofReal (D j) := by
    filter_upwards [hlJ, hlx] with j h1 h2 i
    refine Metric.ediam_le ?_
    rintro _ ⟨ω, rfl, e1⟩ _ ⟨ω', rfl, e2⟩
    rw [edist_dist, Real.dist_eq]
    refine ENNReal.ofReal_le_ofReal ?_
    have a1 := (hα P j h1 h2 ω).2.2
    have a2 := (hα P j h1 h2 ω').2.2
    rw [P.alphaS_congr h (e1.trans e2.symm)] at a1
    have := abs_sub_le (P.point ω) (P.alphaS ω' j) (P.point ω')
    rw [abs_sub_comm (P.alphaS ω' j)] at this
    simp only [D]; linarith
  have hcov : ∀ᶠ j in l, Set.range P.point ⊆ ⋃ i, T j i := by
    refine Eventually.of_forall fun j => ?_
    rintro _ ⟨ω, rfl⟩
    exact Set.mem_iUnion.2 ⟨⟨_, pre_lt (P.digits_lt h ω) _⟩, ω, rfl, rfl⟩
  have haT : Tendsto P.a atTop atTop := tendsto_atTop_mono (fun j => (P.t_strictMono.id_le j).trans
    (P.ta j).le) tendsto_id
  have hD0 : Tendsto (fun j => ENNReal.ofReal (D j)) l (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    refine ENNReal.tendsto_ofReal (Tendsto.mono_left ?_ inf_le_left)
    have h1 : Tendsto (fun j => (b : ℝ) ^ P.a j) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt hb1).comp haT
    simpa using (h1.const_div_atTop ((c : ℝ) + 1)).const_mul 2
  have hmeas := Measure.hausdorffMeasure_le_liminf_sum (d : ℝ) (Set.range P.point) _ hD0 T hdiam hcov
  -- the sums tend to zero
  set L := ((G k).L : ℝ) with hL
  set ε := d * R k - U k with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  set M : ℝ := (2 * (c + 1)) ^ (d : ℝ) with hM
  have hM0 : 0 ≤ M := by positivity
  have hsum : ∀ᶠ j in l, ∑ i, Metric.ediam (T j i) ^ (d : ℝ) ≤
      ENNReal.ofReal (M * (b : ℝ) ^ (-(ε / 2) * P.x j)) := by
    have hev := (eventually_sqrt (ε := ε / 2 / (d + 1)) (by positivity) (L + L)).filter_mono le_rfl
    have hev' : ∀ᶠ j in l, √(P.x j : ℝ) + (L + L) ≤ ε / 2 / (d + 1) * P.x j :=
      Filter.Eventually.filter_mono inf_le_left
        ((tendsto_natCast_atTop_atTop.comp hx).eventually hev)
    filter_upwards [hdiam, hlJ, hev'] with j h1 h2 h3
    have hD : 0 < D j := by positivity
    calc _ ≤ ∑ _i : Fin (b ^ P.t j), ENNReal.ofReal (D j) ^ (d : ℝ) :=
          sum_le_sum fun i _ => ENNReal.rpow_le_rpow (h1 i) d.2
      _ = ENNReal.ofReal ((b : ℝ) ^ P.t j * (D j) ^ (d : ℝ)) := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
            ENNReal.ofReal_rpow_of_pos hD, ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [ENNReal.ofReal_pow hb0.le, ENNReal.ofReal_natCast]; push_cast; rfl
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          have e1 : D j ^ (d : ℝ) = M * (b : ℝ) ^ (-(d * P.a j) : ℝ) := by
            have : D j = 2 * (c + 1) * (b : ℝ) ^ (-(P.a j) : ℝ) := by
              rw [Real.rpow_neg hb0.le, Real.rpow_natCast]; simp only [D]; ring
            rw [this, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hb0.le]
            congr 2; ring
          rw [e1, mul_left_comm, ← Real.rpow_natCast, ← Real.rpow_add hb0]
          refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hb1.le ?_) hM0
          have b1 := (abs_le.1 (P.tnear j)).2
          have b2 := (abs_le.1 (P.anear j)).1
          rw [h2] at b1 b2
          have hd0 : (0 : ℝ) ≤ d := d.2
          have hL0 : 0 ≤ L := by positivity
          have b3 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ d + 1)
          have b4 : ((d : ℝ) + 1) * (ε / 2 / (d + 1) * P.x j) = ε / 2 * P.x j := by field_simp
          rw [b4] at b3
          have b5 := mul_le_mul_of_nonneg_left b2 hd0
          have b6 := Real.sqrt_nonneg (P.x j : ℝ)
          have b7 : ε * P.x j = d * (R k * P.x j) - U k * P.x j := by rw [hε]; ring
          nlinarith
  have hlim : Tendsto (fun j => ENNReal.ofReal (M * (b : ℝ) ^ (-(ε / 2) * P.x j))) l (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    refine ENNReal.tendsto_ofReal (Tendsto.mono_left ?_ inf_le_left)
    have h1 : Tendsto (fun j => -(ε / 2) * (P.x j : ℝ)) atTop atBot :=
      (tendsto_natCast_atTop_atTop.comp hx).const_mul_atTop_of_neg (by linarith)
    simpa using ((tendsto_rpow_atBot_of_base_gt_one _ hb1).comp h1).const_mul M
  have hzero : Tendsto (fun j => ∑ i, Metric.ediam (T j i) ^ (d : ℝ)) l (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ => zero_le) hsum
  rw [hzero.liminf_eq, nonpos_iff_eq_zero] at hmeas
  exact dimH_le_of_hausdorffMeasure_ne_top (by rw [hmeas]; exact ENNReal.zero_ne_top)

/-- **Lower bound for the packing dimension** when the forced stretches are relatively short. -/
theorem le_packingDim (hat : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, (P.a j : ℝ) ≤ ε * P.t (j + 1))
    {E : Set ℝ} (hE : mu A {ω | P.point ω ∈ E} ≠ 0) : ENNReal.ofReal (sdim b A) ≤ packingDim E := by
  classical
  have := mu_prob h
  have hb1 : (1 : ℝ) < b := by exact_mod_cast h.two_le
  have hb0 : (0 : ℝ) < b := by linarith
  have hs := sdim_pos h
  set σ := sdim b A with hσ
  have mono : ∀ {r s : ℝ}, r ≤ s → (b : ℝ) ^ r ≤ (b : ℝ) ^ s := fun h =>
    Real.rpow_le_rpow_of_exponent_le hb1.le h
  refine ENNReal.le_of_forall_nnreal_lt fun d hd => ?_
  have hdσ : (d : ℝ) < σ := by
    rw [ENNReal.ofReal, ENNReal.coe_lt_coe] at hd; exact Real.lt_toNNReal_iff_coe_lt.1 hd
  refine le_iSup₂_of_le d ?_ le_rfl
  refine top_le_iff.1 (le_iInf₂ fun W hW => ?_)
  obtain ⟨i, hi⟩ : ∃ i, mu A {ω | P.point ω ∈ W i} ≠ 0 := by
    by_contra hcon
    push Not at hcon
    refine hE (measure_mono_null (fun ω hω => ?_) (measure_iUnion_null hcon))
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hW hω)
    exact Set.mem_iUnion.2 ⟨i, hi⟩
  refine le_trans ?_ (ENNReal.le_tsum i)
  refine le_iInf₂ fun δ hδ => ?_
  set S := W i with hS
  set q := (mu A).real {ω | P.point ω ∈ S} with hq
  have hq0 : 0 < q := ENNReal.toReal_pos hi (measure_ne_top _ _)
  refine top_le_iff.2 (ENNReal.eq_top_of_forall_nnreal_le fun M => ?_)
  -- choose a late stage
  have htT : Tendsto (fun j => P.t (j + 1) - 1) atTop atTop :=
    (tendsto_sub_atTop_nat 1).comp (P.t_strictMono.tendsto_atTop.comp (tendsto_add_atTop_nat 1))
  have hev1 : ∀ᶠ j in atTop, ((b : ℝ) ^ (P.t (j + 1) - 1))⁻¹ / 3 ≤ δ := by
    have h1 := (tendsto_pow_atTop_atTop_of_one_lt hb1).comp htT
    filter_upwards [h1.eventually_ge_atTop δ⁻¹] with j hj
    have h2 := inv_anti₀ (by positivity) hj
    rw [inv_inv] at h2
    have : 0 < ((b : ℝ) ^ (P.t (j + 1) - 1))⁻¹ := by positivity
    simp only [Function.comp_apply] at h2
    linarith
  set ε := (σ - d) / 2 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  set K := q / 2 * (2 / 3 : ℝ) ^ (d : ℝ) with hK
  have hK0 : 0 < K := by positivity
  have hev2 : ∀ᶠ j in atTop, (M : ℝ) ≤ K * (b : ℝ) ^ (ε * P.t (j + 1) - 2 * σ) := by
    have h1 : Tendsto (fun j => ε * (P.t (j + 1) : ℝ) - 2 * σ) atTop atTop :=
      tendsto_atTop_add_const_right _ _ ((tendsto_natCast_atTop_atTop.comp
        (P.t_strictMono.tendsto_atTop.comp (tendsto_add_atTop_nat 1))).const_mul_atTop hε0)
    exact (((tendsto_rpow_atTop_of_base_gt_one b hb1).comp h1).const_mul_atTop
      hK0).eventually_ge_atTop _
  obtain ⟨j, j1, j2, j3⟩ := (hev1.and (hev2.and (hat (ε / σ) (by positivity)))).exists
  have ht0 := P.tpos (j + 1)
  set n := P.t (j + 1) - 1 with hn
  set ρ := ((b : ℝ) ^ n)⁻¹ / 3 with hρ
  have hρ0 : 0 < ρ := by positivity
  set B := (range (b ^ n)).filter fun m => ∃ ω, P.point ω ∈ S ∧ pre b (P.digits ω) n = m with hB
  have hBq : q ≤ B.card * (b : ℝ) ^ (-(σ * (P.freeSet n).card)) := by
    have h1 : {ω | P.point ω ∈ S} ⊆ ⋃ m ∈ B, {ω | pre b (P.digits ω) n = m} := fun ω hω =>
      Set.mem_iUnion₂.2 ⟨_, mem_filter.2 ⟨mem_range.2 (pre_lt (P.digits_lt h ω) n), ω, hω, rfl⟩, rfl⟩
    calc q ≤ ∑ m ∈ B, (mu A).real {ω | pre b (P.digits ω) n = m} :=
          (measureReal_mono h1 (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le _ _)
      _ ≤ ∑ m ∈ B, (b : ℝ) ^ (-(σ * (P.freeSet n).card)) := sum_le_sum fun m _ =>
          ENNReal.toReal_le_of_le_ofReal (by positivity) (P.mass_prefix h n m)
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  -- numbers of one parity
  obtain ⟨B', hB'1, hB'2, hB'3⟩ : ∃ B' ⊆ B, B.card ≤ 2 * B'.card ∧
      ∀ m ∈ B', ∀ m' ∈ B', m < m' → m + 2 ≤ m' := by
    have h1 := card_filter_add_card_filter_not (s := B) fun m => m % 2 = 0
    rcases le_total (B.filter fun m => m % 2 = 0).card (B.filter fun m => ¬ m % 2 = 0).card with h2 | h2
    · refine ⟨B.filter fun m => ¬ m % 2 = 0, filter_subset _ _, by omega, fun m hm m' hm' hlt => ?_⟩
      have := (mem_filter.1 hm).2; have := (mem_filter.1 hm').2; omega
    · refine ⟨B.filter fun m => m % 2 = 0, filter_subset _ _, by omega, fun m hm m' hm' hlt => ?_⟩
      have := (mem_filter.1 hm).2; have := (mem_filter.1 hm').2; omega
  have hch : ∀ m, ∃ y : ℝ, m ∈ B → y ∈ S ∧ (m : ℝ) * (b ^ n : ℝ)⁻¹ ≤ y ∧
      y ≤ (m + 1) * (b ^ n : ℝ)⁻¹ := by
    intro m
    by_cases hm : m ∈ B
    · obtain ⟨ω, h1, h2⟩ := (mem_filter.1 hm).2
      have h3 := P.pre_bounds h ω n
      rw [h2] at h3
      refine ⟨P.point ω, fun _ => ⟨h1, ?_, ?_⟩⟩
      · rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]; exact h3.1
      · rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]; exact h3.2
    · exact ⟨0, fun h => absurd h hm⟩
  choose y hy using hch
  have hsep : ∀ m ∈ B', ∀ m' ∈ B', m < m' → 2 * ρ < y m' - y m := by
    intro m hm m' hm' hlt
    have h1 := (hy m (hB'1 hm)).2.2
    have h2 := (hy m' (hB'1 hm')).2.1
    have h3 : (m : ℝ) + 2 ≤ m' := by exact_mod_cast hB'3 m hm m' hm' hlt
    have h4 : 0 < ((b : ℝ) ^ n)⁻¹ := by positivity
    have h5 := mul_le_mul_of_nonneg_right h3 h4.le
    rw [hρ]; nlinarith
  have hinj : Set.InjOn (fun m => (y m, ρ)) B' := by
    intro m hm m' hm' he
    have he' : y m = y m' := congrArg Prod.fst he
    rcases lt_trichotomy m m' with h1 | h1 | h1
    · have := hsep m hm m' hm' h1; linarith
    · exact h1
    · have := hsep m' hm' m hm h1; linarith
  refine le_trans ?_ (le_iSup₂_of_le (B'.image fun m => (y m, ρ)) ⟨?_, ?_⟩ le_rfl)
  · rw [sum_image hinj]
    simp only [sum_const, nsmul_eq_mul]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal,
      ENNReal.coe_le_coe]
    refine NNReal.le_toNNReal_of_coe_le (j2.trans ?_)
    have h2 : (B.card : ℝ) ≤ 2 * B'.card := by exact_mod_cast hB'2
    have h3 : q / 2 * (b : ℝ) ^ (σ * (P.freeSet n).card) ≤ B'.card := by
      have h4 := mul_le_mul_of_nonneg_right hBq
        (by positivity : 0 ≤ (b : ℝ) ^ (σ * (P.freeSet n).card))
      rw [mul_assoc, ← Real.rpow_add hb0, neg_add_cancel, Real.rpow_zero, mul_one] at h4
      linarith
    have h5 : (2 * ρ) ^ (d : ℝ) = (2 / 3 : ℝ) ^ (d : ℝ) * (b : ℝ) ^ (-(d * n) : ℝ) := by
      have : 2 * ρ = 2 / 3 * (b : ℝ) ^ (-(n : ℝ)) := by
        rw [Real.rpow_neg hb0.le, Real.rpow_natCast, hρ]; ring
      rw [this, Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hb0.le]
      congr 2; ring
    have h6 := P.card_ge_block j n 0 (by omega) (by omega) (by omega)
    have h7 : (0 : ℝ) ≤ (P.freeSet 0).card := by positivity
    have h8 : (n : ℝ) = P.t (j + 1) - 1 := by rw [hn, Nat.cast_sub ht0]; simp
    have hd0 : (0 : ℝ) ≤ d := d.2
    calc K * (b : ℝ) ^ (ε * P.t (j + 1) - 2 * σ)
        ≤ K * (b : ℝ) ^ (σ * (P.freeSet n).card + -(d * n)) := by
          refine mul_le_mul_of_nonneg_left (mono ?_) hK0.le
          have g1 : σ * (n - P.a j - 1) ≤ σ * (P.freeSet n).card := by gcongr; linarith
          have g2 : σ * P.a j ≤ ε * P.t (j + 1) := by
            calc _ ≤ σ * (ε / σ * P.t (j + 1)) := by gcongr
              _ = _ := by field_simp
          rw [h8] at g1 ⊢
          have g3 : σ = d + 2 * ε := by rw [hε]; ring
          nlinarith
      _ = q / 2 * (b : ℝ) ^ (σ * (P.freeSet n).card) *
            ((2 / 3 : ℝ) ^ (d : ℝ) * (b : ℝ) ^ (-(d * n) : ℝ)) := by
          rw [Real.rpow_add hb0, hK]; ring
      _ ≤ _ := by rw [h5]; gcongr
  · intro p hp
    obtain ⟨m, hm, rfl⟩ := mem_image.1 hp
    exact ⟨(hy m (hB'1 hm)).1, hρ0, j1⟩
  · intro p hp p' hp' hne
    obtain ⟨m, hm, rfl⟩ := mem_image.1 hp
    obtain ⟨m', hm', rfl⟩ := mem_image.1 hp'
    refine Metric.closedBall_disjoint_closedBall ?_
    simp only [Real.dist_eq]
    rcases lt_trichotomy m m' with h1 | h1 | h1
    · have := hsep m hm m' hm' h1
      rw [abs_sub_comm]; linarith [le_abs_self (y m' - y m)]
    · exact absurd (by rw [h1]) hne
    · have := hsep m' hm' m hm h1
      linarith [le_abs_self (y m - y m')]

end Scheme

end

end CantorMahlerKoksma
