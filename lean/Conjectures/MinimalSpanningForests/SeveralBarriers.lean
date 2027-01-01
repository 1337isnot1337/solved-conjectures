import Conjectures.MinimalSpanningForests.Barrier
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Several barriers

Lemma 6 and Lemma 7 of the written proof.
-/

open MeasureTheory Set
open scoped ENNReal
open WiredMinimalSpanningForestEnds (Labels law openGraph)

namespace MinimalSpanningForests

variable {B : Type} [Group B] [Finite B] {p : ℝ}

/-- An exponential moment of the number of bad vertices in a finite set. -/
lemma lintegral_prod_wgt_le (hM : 200 ≤ Nat.card B) (h0 : 1 / 2 ≤ p) (h1 : p ≤ 1) (s : ℝ≥0∞)
    (X : Finset (Gam B)) :
    ∫⁻ ω, ∏ v ∈ X, wgt s {ω : Om B | good ω p v} ω ∂law (Gr B) ≤
      (s + eps (Nat.card B)) ^ X.card := by
  classical
  have e1 : ∀ ω : Om B, ∏ v ∈ X, wgt s {ω : Om B | good ω p v} ω ≤
      ∑ Y ∈ X.powerset, s ^ (X \ Y).card * {ω : Om B | ∀ v ∈ Y, ¬ good ω p v}.indicator 1 ω := by
    intro ω
    have h2 : ∀ v ∈ X, wgt s {ω : Om B | good ω p v} ω ≤
        {ω : Om B | ¬ good ω p v}.indicator 1 ω + s := by
      intro v _
      by_cases h : good ω p v <;> simp [wgt, h]
    refine (Finset.prod_le_prod h2).trans ?_
    rw [Finset.prod_add]
    refine Finset.sum_le_sum fun Y _ ↦ ?_
    rw [Finset.prod_const, mul_comm, ← indicator_biInter]
    refine mul_le_mul_right (le_of_eq ?_) _
    congr 1; ext ω; simp
  have hm : ∀ Y : Finset (Gam B), MeasurableSet {ω : Om B | ∀ v ∈ Y, ¬ good ω p v} := fun Y ↦ by
    have : {ω : Om B | ∀ v ∈ Y, ¬ good ω p v} = ⋂ v ∈ Y, {ω | ¬ good ω p v} := by ext; simp
    rw [this]; exact Finset.measurableSet_biInter _ fun v _ ↦ measurableSet_bad p v
  refine (lintegral_mono e1).trans ?_
  rw [lintegral_finsetSum _ fun Y _ ↦ (measurable_one.indicator (hm Y)).const_mul _, add_comm,
    ← Finset.sum_pow_mul_eq_add_pow]
  refine Finset.sum_le_sum fun Y hY ↦ ?_
  rw [lintegral_const_mul _ (measurable_one.indicator (hm Y)), lintegral_indicator_one (hm Y),
    Finset.card_sdiff_of_subset (Finset.mem_powerset.1 hY), mul_comm]
  exact mul_le_mul_left (law_bad_le hM h0 h1 Y) _

omit [Finite B] in
lemma ou_injective (x : Gam B) (d : Bool) : Function.Injective fun j : ℕ ↦ ou x d (j + 1) := by
  intro i j h
  have h := mv_inj.1 h
  rw [cc_pow_uu, cc_pow_uu, mul_right_inj] at h
  have h := gm_zpow_injective h
  cases d
  · change ((i + 1 : ℕ) : ℤ) = (j + 1 : ℕ) at h; omega
  · change -((i + 1 : ℕ) : ℤ) = -((j + 1 : ℕ) : ℤ) at h; omega

lemma lintegral_wgt_range_le (hM : 200 ≤ Nat.card B) (h0 : 1 / 2 ≤ p) (h1 : p ≤ 1) (s : ℝ≥0∞)
    (x : Gam B) (d : Bool) (n : ℕ) :
    ∫⁻ ω, ∏ j ∈ Finset.range n, wgt s {ω : Om B | good ω p (ou x d (j + 1))} ω ∂law (Gr B) ≤
      (s + eps (Nat.card B)) ^ n := by
  have := lintegral_prod_wgt_le hM h0 h1 s ((Finset.range n).map ⟨_, ou_injective x d⟩)
  rw [Finset.card_map, Finset.card_range] at this
  refine le_trans (le_of_eq (lintegral_congr fun ω ↦ ?_)) this
  rw [Finset.prod_map]; rfl

lemma rr_le {M : ℕ} (hM : 200 ≤ M) {p : ℝ} (h0 : 1 / 2 ≤ p) : rr M p ≤
    ENNReal.ofReal (51 / 100) := by
  rw [rr, qq, eps]
  refine (add_le_add_left (ENNReal.ofReal_le_ofReal (by linarith : 1 - p ≤ 1 / 2)) _).trans ?_
  rw [← ENNReal.ofReal_add (by norm_num) (epsR_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have := epsR_le hM
  norm_num at this ⊢; linarith

/-- A path of separating bridges that never turns has probability zero. -/
lemma law_TI (hM : 200 ≤ Nat.card B) (h0 : 1 / 2 ≤ p) (h1 : p ≤ 1) (x : Gam B) (d : Bool) :
    law (Gr B) (TI p x d) = 0 := by
  have hn : ∀ n : ℕ, law (Gr B) (TI p x d) ≤ (rr (Nat.card B) p + eps (Nat.card B)) ^ n := by
    intro n
    have hm : MeasurableSet (⋂ j ∈ Finset.range n, hh p x d (j + 1)) :=
      Finset.measurableSet_biInter _ fun _ _ ↦ measurableSet_hh p x d _
    have hsub : TI p x d ⊆ ⋂ j ∈ Finset.range n, hh p x d (j + 1) := fun ω h ↦
      mem_iInter₂.2 fun j _ ↦ mem_iInter.1 h j
    refine (measure_mono hsub).trans ?_
    rw [← lintegral_indicator_one hm]
    have := lintegral_hh_le hM h0 h1 x d n (Φ := fun _ ↦ 1) measurable_const fun _ _ _ _ _ ↦ rfl
    simp only [one_mul] at this
    simp only [indicator_biInter]
    exact this.trans (lintegral_wgt_range_le hM h0 h1 _ x d n)
  refine le_antisymm (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one ?_) hn) zero_le
  refine (add_le_add_left (rr_le hM h0) _).trans_lt ?_
  rw [eps, ← ENNReal.ofReal_add (by norm_num) (epsR_nonneg _), ← ENNReal.ofReal_one,
    ENNReal.ofReal_lt_ofReal_iff one_pos]
  have := epsR_le hM
  norm_num at this ⊢; linarith

/-- The bound for one directed bridge. -/
lemma lintegral_JJ_le (hM : 200 ≤ Nat.card B) (h0 : 1 / 2 ≤ p) (h1 : p ≤ 1) (x : Gam B)
    {Φ : Om B → ℝ≥0∞} (hΦ : Measurable Φ) (hd : DependsOn Φ (eT (Fresh x))ᶜ) :
    ∫⁻ ω, Φ ω * (JJ p x).indicator 1 ω ∂law (Gr B) ≤
      aa B p * ∫⁻ ω, Φ ω * SS p x ω ∂law (Gr B) := by
  classical
  have hT : ∀ d n, Measurable fun ω ↦ Φ ω * (TT p x d n).indicator 1 ω := fun d n ↦
    hΦ.mul (measurable_one.indicator (measurableSet_TT p x d n))
  have e1 : ∀ᵐ ω ∂law (Gr B), Φ ω * (JJ p x).indicator 1 ω ≤
      ∑' d, ∑' n, Φ ω * (TT p x d n).indicator 1 ω := by
    have h : ∀ d, ∀ᵐ ω ∂law (Gr B), ω ∉ TI p x d := fun d ↦ by
      rw [ae_iff]; simp only [not_not]; exact law_TI hM h0 h1 x d
    filter_upwards [ae_all_iff.2 h] with ω hω
    by_cases hJ : ω ∈ JJ p x
    · obtain ⟨d, hd⟩ := mem_iUnion.1 hJ
      obtain ⟨n, hn⟩ := mem_iUnion.1 (hd.resolve_left (hω d))
      refine le_trans ?_ (ENNReal.le_tsum d)
      refine le_trans ?_ (ENNReal.le_tsum n)
      rw [indicator_of_mem hJ, indicator_of_mem hn]
    · rw [indicator_of_notMem hJ, mul_zero]; exact zero_le
  refine (lintegral_mono_ae e1).trans ?_
  rw [lintegral_tsum fun d ↦ (Measurable.tsum fun n ↦ hT d n).aemeasurable]
  have e2 : ∫⁻ ω, Φ ω * SS p x ω ∂law (Gr B) = ∑' d, ∑' n : ℕ,
      ∫⁻ ω, Φ ω * ∏ j ∈ Finset.range (n + 1), ww p x d (j + 1) ω ∂law (Gr B) := by
    have hm : ∀ d (n : ℕ), Measurable fun ω ↦
        Φ ω * ∏ j ∈ Finset.range (n + 1), ww p x d (j + 1) ω := fun d n ↦
      hΦ.mul (Finset.measurable_prod _ fun _ _ ↦ measurable_ww p x d _)
    simp only [SS, ← ENNReal.tsum_mul_left]
    rw [lintegral_tsum fun d ↦ (Measurable.tsum fun n ↦ hm d n).aemeasurable]
    exact tsum_congr fun d ↦ lintegral_tsum fun n ↦ (hm d n).aemeasurable
  rw [e2, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun d ↦ ?_
  rw [lintegral_tsum fun n ↦ (hT d n).aemeasurable, ← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum fun n ↦ lintegral_TT_le hM h0 h1 x d n hΦ hd

omit [Finite B] in
/-- The edges that are used for `x` have no endpoint in a region that is disjoint from the one of
`x`. -/
lemma used_disjoint {x y : Gam B} (h : Disjoint (Fresh x) (Fresh y))
    (ho : ∀ d, mv x (uu d) ∉ Fresh y) (d : Bool) {n : ℕ} (hn : 0 < n) :
    Disjoint (FO x d ∪ FT x d n) (eT (Fresh y)) := by
  refine (FO_disjoint (ho d)).union_left (disjoint_left.2 ?_)
  rintro e (he | he) ⟨v, hv, hv'⟩
  · rw [mem_singleton_iff.1 he, bE_sb] at hv
    rcases Sym2.mem_iff.1 hv with rfl | rfl
    · exact ou_notMem x y d n (ho d) hv'
    · exact disjoint_left.1 h (inn_mem x d hn) hv'
  · exact disjoint_left.1 h (Reg_tn_subset x d hn (he v hv)) hv'

omit [Finite B] in
lemma JJ_dependsOn {x y : Gam B} (h : Disjoint (Fresh x) (Fresh y))
    (ho : ∀ d, mv x (uu d) ∉ Fresh y) : DependsOn (· ∈ JJ p x) (eT (Fresh y))ᶜ := by
  intro ω ω' hω
  have hhh : ∀ d j, ω ∈ hh p x d (j + 1) ↔ ω' ∈ hh p x d (j + 1) := fun d j ↦
    (dependsOn_of_disjoint (dependsOn_mono (hh_dependsOn p x d (j + 1))
      (union_subset_union_right _ (FF_subset_FT x d _)))
      (used_disjoint h ho d (Nat.succ_pos j)) hω).to_iff
  have hI : ∀ d n, ω ∈ II p (tn x d (n + 1)) ↔ ω' ∈ II p (tn x d (n + 1)) := fun d n ↦
    (dependsOn_of_disjoint (dependsOn_mono (II_dependsOn p _)
      (subset_union_right.trans subset_union_right))
      (used_disjoint h ho d (Nat.succ_pos n)) hω).to_iff
  refine propext ?_
  simp only [JJ, TI, TT, mem_iUnion, mem_union, mem_iInter, mem_inter_iff, hhh, hI]

/-- **Lemma 6.** The directed bridges `x i` have disjoint sets of fresh vertices, and these sets do
not contain the faces of the bridges. The event `A` does not depend on the edges that have an
endpoint in one of these sets. -/
theorem law_inter_II_le (hM : 200 ≤ Nat.card B) (h0 : 1 / 2 ≤ p) (h1 : p ≤ 1) {J : Type*}
    (s : Finset J) (x : J → Gam B)
    (hdis : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (Fresh (x i)) (Fresh (x j)))
    (hface : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → x i ∉ Fresh (x j) ∧ x i * brg ∉ Fresh (x j))
    {A : Set (Om B)} (hA : MeasurableSet A)
    (hAd : ∀ i ∈ s, DependsOn (· ∈ A) (eT (Fresh (x i)))ᶜ) :
    law (Gr B) (A ∩ ⋂ i ∈ s, II p (x i)) ≤
      aa B p ^ s.card * ∫⁻ ω in A, ∏ i ∈ s, SS p (x i) ω ∂law (Gr B) := by
  classical
  have ho : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ d, mv (x i) (uu d) ∉ Fresh (x j) := by
    intro i hi j hj hij d
    cases d
    · exact (hface i hi j hj hij).2
    · change mv (x i) 1 ∉ _; rw [mv_one]; exact (hface i hi j hj hij).1
  have e1 : law (Gr B) (A ∩ ⋂ i ∈ s, II p (x i)) ≤ law (Gr B) (A ∩ ⋂ i ∈ s, JJ p (x i)) := by
    refine measure_mono_ae ?_
    filter_upwards [ae_Un hM h0 h1, ae_Ex hM h0 h1] with ω hU hE h
    exact ⟨h.1, mem_iInter₂.2 fun i hi ↦ II_subset_JJ hU hE (mem_iInter₂.1 h.2 i hi)⟩
  have hm : MeasurableSet (A ∩ ⋂ i ∈ s, JJ p (x i)) :=
    hA.inter (Finset.measurableSet_biInter _ fun i _ ↦ measurableSet_JJ p (x i))
  refine e1.trans ?_
  rw [← lintegral_indicator_one hm, ← lintegral_indicator hA]
  have := lintegral_prod_le (fun _ : (Gr B).edgeSet ↦ (volume : Measure unitInterval)) s
    (h := fun i ↦ (JJ p (x i)).indicator 1) (w := fun i ↦ SS p (x i)) (F := fun i ↦ eT (Fresh (x i)))
    (c := aa B p) (fun i _ ↦ measurable_one.indicator (measurableSet_JJ p (x i)))
    (fun i _ ↦ measurable_SS p (x i))
    (fun i hi j hj hij ↦ dependsOn_indicator
      (JJ_dependsOn (hdis j hj i hi hij.symm) (ho j hj i hi hij.symm)))
    (fun i hi j hj hij ↦ dependsOn_of_disjoint (SS_dependsOn p (x j))
      ((FO_disjoint (ho j hj i hi hij.symm true)).union_left
        (FO_disjoint (ho j hj i hi hij.symm false))))
    (fun i _ Φ hΦ hd ↦ lintegral_JJ_le hM h0 h1 (x i) hΦ hd) (A.indicator 1)
    (measurable_one.indicator hA) fun i hi ↦ dependsOn_indicator (hAd i hi)
  refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_))
  · refine lintegral_congr fun ω ↦ ?_
    rw [inter_indicator_one, Pi.mul_apply, indicator_biInter]
  · congr 1
    refine lintegral_congr fun ω ↦ ?_
    by_cases h : ω ∈ A <;> simp [h]

/-! ## Moments -/

/-- Minkowski's inequality for series. -/
lemma lintegral_tsum_rpow_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {q : ℝ} (hq : 1 ≤ q)
    {f : ℕ → Ω → ℝ≥0∞} (hf : ∀ n, Measurable (f n)) :
    (∫⁻ ω, (∑' n, f n ω) ^ q ∂μ) ^ (1 / q) ≤ ∑' n, (∫⁻ ω, f n ω ^ q ∂μ) ^ (1 / q) := by
  have hq0 : 0 < q := by linarith
  have hs : ∀ n, Measurable fun ω ↦ ∑ i ∈ Finset.range n, f i ω := fun n ↦
    Finset.measurable_sum _ fun i _ ↦ hf i
  have hfin : ∀ n, (∫⁻ ω, (∑ i ∈ Finset.range n, f i ω) ^ q ∂μ) ^ (1 / q) ≤
      ∑ i ∈ Finset.range n, (∫⁻ ω, f i ω ^ q ∂μ) ^ (1 / q) := by
    intro n
    induction n with
    | zero => simp [ENNReal.zero_rpow_of_pos hq0, ENNReal.zero_rpow_of_pos (inv_pos.2 hq0)]
    | succ n ih =>
      simp_rw [Finset.sum_range_succ]
      refine (ENNReal.lintegral_Lp_add_le (hs n).aemeasurable (hf n).aemeasurable hq).trans ?_
      gcongr
  have hmono : Monotone fun n ω ↦ (∑ i ∈ Finset.range n, f i ω) ^ q := fun m n hmn ω ↦
    ENNReal.rpow_le_rpow (Finset.sum_le_sum_of_subset (Finset.range_mono hmn)) hq0.le
  have h1 : ∀ ω, (∑' n, f n ω) ^ q = ⨆ n, (∑ i ∈ Finset.range n, f i ω) ^ q := fun ω ↦ by
    rw [ENNReal.tsum_eq_iSup_nat]
    exact (ENNReal.orderIsoRpow q hq0).map_iSup _
  simp_rw [h1]
  rw [lintegral_iSup (fun n ↦ (hs n).pow_const q) hmono]
  have h2 := (ENNReal.orderIsoRpow (1 / q) (by positivity)).map_iSup
    fun n ↦ ∫⁻ ω, (∑ i ∈ Finset.range n, f i ω) ^ q ∂μ
  refine (le_of_eq h2).trans (iSup_le fun n ↦ (hfin n).trans (ENNReal.sum_le_tsum _))

lemma moment_aux {M : ℕ} (hM : 200 ≤ M) (h0 : 1 / 2 ≤ p) {q : ℝ} (hq : 1 ≤ q) (hq6 : q ≤ 6) :
    rr M p ^ q + eps M ≤ ENNReal.ofReal (52 / 100) ^ q := by
  have hq0 : 0 ≤ q := by linarith
  refine (add_le_add_left (ENNReal.rpow_le_rpow (rr_le hM h0) hq0) _).trans ?_
  rw [ENNReal.ofReal_rpow_of_pos (by norm_num), ENNReal.ofReal_rpow_of_pos (by norm_num), eps,
    ← ENNReal.ofReal_add (by positivity) (epsR_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have e : (52 / 100 : ℝ) ^ q = (51 / 100) ^ q * (52 / 51) ^ q := by
    rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
  have h2 : (52 / 51 : ℝ) ≤ (52 / 51) ^ q := by
    have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 52 / 51) hq
    rwa [Real.rpow_one] at this
  have h3 : (51 / 100 : ℝ) ^ 6 ≤ (51 / 100) ^ q := by
    have := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 51 / 100) (by norm_num) hq6
    exact_mod_cast this
  have h4 := epsR_le hM
  rw [e]
  have h5 : (51 / 100 : ℝ) ^ q * (52 / 51) ≤ (51 / 100) ^ q * (52 / 51) ^ q :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  norm_num at h3 h4
  linarith

/-- **Lemma 7**, the bound for the moments. -/
theorem SS_moment_le (hM : 200 ≤ Nat.card B) (h0 : 1 / 2 ≤ p) (h1 : p ≤ 1) (x : Gam B) {q : ℝ}
    (hq : 1 ≤ q) (hq6 : q ≤ 6) :
    (∫⁻ ω, SS p x ω ^ q ∂law (Gr B)) ^ (1 / q) ≤ ENNReal.ofReal (22 / 10) := by
  have hq0 : 0 < q := by linarith
  have hside : ∀ d, (∫⁻ ω, (∑' n : ℕ, ∏ j ∈ Finset.range (n + 1), ww p x d (j + 1) ω) ^ q
      ∂law (Gr B)) ^ (1 / q) ≤ ENNReal.ofReal (11 / 10) := by
    intro d
    refine (lintegral_tsum_rpow_le (law (Gr B)) hq fun n ↦
      Finset.measurable_prod _ fun _ _ ↦ measurable_ww p x d _).trans ?_
    have hterm : ∀ n : ℕ, (∫⁻ ω, (∏ j ∈ Finset.range (n + 1), ww p x d (j + 1) ω) ^ q
        ∂law (Gr B)) ^ (1 / q) ≤ ENNReal.ofReal ((52 / 100) ^ n * (52 / 100)) := by
      intro n
      have e : ∀ ω, (∏ j ∈ Finset.range (n + 1), ww p x d (j + 1) ω) ^ q =
          ∏ j ∈ Finset.range (n + 1),
            wgt (rr (Nat.card B) p ^ q) {ω : Om B | good ω p (ou x d (j + 1))} ω := by
        intro ω
        rw [← ENNReal.prod_rpow_of_nonneg hq0.le]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        unfold ww wgt
        split_ifs
        · rfl
        · exact ENNReal.one_rpow q
      simp_rw [e]
      refine (ENNReal.rpow_le_rpow ((lintegral_wgt_range_le hM h0 h1 _ x d _).trans
        (pow_le_pow_left' (moment_aux hM h0 hq hq6) _)) (by positivity)).trans ?_
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_left_comm,
        mul_one_div_cancel hq0.ne', mul_one, ENNReal.rpow_natCast, ← pow_succ,
        ENNReal.ofReal_pow (by norm_num)]
    refine (ENNReal.tsum_le_tsum hterm).trans ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity)
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _), tsum_mul_right,
      tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  have e : SS p x = (fun ω ↦ ∑' n : ℕ, ∏ j ∈ Finset.range (n + 1), ww p x false (j + 1) ω) +
      fun ω ↦ ∑' n : ℕ, ∏ j ∈ Finset.range (n + 1), ww p x true (j + 1) ω :=
    funext fun ω ↦ tsum_bool _
  have hm : ∀ d, Measurable fun ω ↦ ∑' n : ℕ, ∏ j ∈ Finset.range (n + 1), ww p x d (j + 1) ω :=
    fun d ↦ Measurable.tsum fun _ ↦ Finset.measurable_prod _ fun _ _ ↦ measurable_ww p x d _
  rw [e]
  refine (ENNReal.lintegral_Lp_add_le (hm false).aemeasurable (hm true).aemeasurable hq).trans ?_
  refine (add_le_add (hside false) (hside true)).trans ?_
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

/-- Three barriers together with an event of small probability. -/
theorem law_three_le (hM : 200 ≤ Nat.card B) (h0 : 1 / 2 ≤ p) (h1 : p ≤ 1) {J : Type*}
    (s : Finset J) (hs : s.card = 3) (x : J → Gam B)
    (hdis : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (Fresh (x i)) (Fresh (x j)))
    (hface : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → x i ∉ Fresh (x j) ∧ x i * brg ∉ Fresh (x j))
    {A : Set (Om B)} (hA : MeasurableSet A)
    (hAd : ∀ i ∈ s, DependsOn (· ∈ A) (eT (Fresh (x i)))ᶜ) :
    law (Gr B) (A ∩ ⋂ i ∈ s, II p (x i)) ≤
      11 * law (Gr B) A ^ (1 / 2 : ℝ) * aa B p ^ 3 := by
  refine (law_inter_II_le hM h0 h1 s x hdis hface hA hAd).trans ?_
  rw [hs, mul_comm]
  refine mul_le_mul_left ?_ _
  rw [← lintegral_indicator hA]
  have h := ENNReal.lintegral_mul_prod_norm_pow_le (μ := law (Gr B)) s (g := A.indicator 1)
    (f := fun i ω ↦ SS p (x i) ω ^ (6 : ℝ)) (measurable_one.indicator hA).aemeasurable
    (fun i _ ↦ ((measurable_SS p (x i)).pow_const _).aemeasurable) (1 / 2) (p := fun _ ↦ 1 / 6)
    (by rw [Finset.sum_const, hs]; norm_num) (by norm_num) fun _ _ ↦ by norm_num
  refine le_trans (le_of_eq ?_) (h.trans ?_)
  · refine lintegral_congr fun ω ↦ ?_
    have e : ∀ i, (SS p (x i) ω ^ (6 : ℝ)) ^ (1 / 6 : ℝ) = SS p (x i) ω := fun i ↦ by
      rw [← ENNReal.rpow_mul]; norm_num
    simp only [e]
    by_cases hω : ω ∈ A
    · simp [hω]
    · rw [indicator_of_notMem hω, indicator_of_notMem hω, ENNReal.zero_rpow_of_pos (by norm_num),
        zero_mul]
  · rw [lintegral_indicator_one hA, mul_comm]
    refine mul_le_mul_left ?_ _
    refine (Finset.prod_le_prod fun i _ ↦
      SS_moment_le hM h0 h1 (x i) (q := 6) (by norm_num) le_rfl).trans ?_
    rw [Finset.prod_const, hs, ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_ofNat 11]
    exact ENNReal.ofReal_le_ofReal (by norm_num)

/-- **Lemma 7**, the second claim. -/
theorem law_three_II_le (hM : 200 ≤ Nat.card B) (h0 : 1 / 2 ≤ p) (h1 : p ≤ 1) {J : Type*}
    (s : Finset J) (hs : s.card = 3) (x : J → Gam B)
    (hdis : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (Fresh (x i)) (Fresh (x j)))
    (hface : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → x i ∉ Fresh (x j) ∧ x i * brg ∉ Fresh (x j)) :
    law (Gr B) (⋂ i ∈ s, II p (x i)) ≤ 11 * aa B p ^ 3 := by
  have := law_three_le hM h0 h1 s hs x hdis hface (A := univ) .univ fun _ _ _ _ _ ↦ rfl
  rwa [univ_inter, measure_univ, ENNReal.one_rpow, mul_one] at this

end MinimalSpanningForests
