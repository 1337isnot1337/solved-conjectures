import Conjectures.TaylorSeriesCentre.FiniteSets
import Conjectures.TaylorSeriesCentre.StageChoice
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# Theorem 2: a bounded univalent function with a null set of centres

The function is `f(z) = z + ∑ h_j(z)` with the stages `h_j` of `StageChoice`. The real part of the
derivative of `∑ h_j` is at least `-1/2`, so `f` is univalent. The norms of the `h_j` at the centre
`0` have a finite sum. For almost every centre `a` the norm of `h_j ∘ φ_a` is at least `1/2` for all
large `j`, and these norms are carried by disjoint blocks of coefficients.
-/

namespace TaylorSeriesCentre

open MeasureTheory ComplexConjugate Filter Topology
open scoped Real ENNReal

noncomputable section

/-! ### Univalence -/

/-- A lower bound for the real part of the derivative bounds the difference quotients. -/
lemma re_diff_ge {g : ℂ → ℂ} {δ : ℝ} (hg : DifferentiableOn ℂ g disc)
    (hδ : ∀ z ∈ disc, -δ ≤ (deriv g z).re) {u v : ℂ} (hu : u ∈ disc) (hv : v ∈ disc) :
    -δ * ‖u - v‖ ^ 2 ≤ ((g u - g v) * conj (u - v)).re := by
  have hconv : Convex ℝ disc := by rw [disc_eq]; exact convex_ball _ _
  set p : ℝ → ℂ := fun t => v + t * (u - v) with hp
  have hpd : ∀ t ∈ Set.Icc (0 : ℝ) 1, p t ∈ disc := by
    intro t ht
    have := hconv hv hu (by linarith [ht.2] : 0 ≤ 1 - t) ht.1 (by ring)
    convert this using 1
    simp only [hp, Complex.real_smul]; push_cast; ring
  set φ : ℝ → ℝ := fun t => (g (p t) * conj (u - v)).re with hφ
  have hd : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt φ ((deriv g (p t)).re * ‖u - v‖ ^ 2) t := by
    intro t ht
    have h1 : HasDerivAt p (u - v) t := by
      have := (((hasDerivAt_id t).ofReal_comp).mul_const (u - v)).const_add v
      rw [Complex.ofReal_one, one_mul] at this
      exact this
    have h2 : HasDerivAt g (deriv g (p t)) (p t) :=
      ((hg _ (hpd t ht)).differentiableAt (isOpen_disc.mem_nhds (hpd t ht))).hasDerivAt
    have h3 := (h2.comp t h1).mul_const (conj (u - v))
    have h4 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h3
    have e : Complex.reCLM (deriv g (p t) * (u - v) * conj (u - v)) =
        (deriv g (p t)).re * ‖u - v‖ ^ 2 := by
      rw [mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.reCLM_apply,
        Complex.re_mul_ofReal]
    rw [e] at h4
    exact h4
  have h := (convex_Icc (0 : ℝ) 1).mul_sub_le_image_sub_of_le_deriv (f := φ) (C := -δ * ‖u - v‖ ^ 2)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (fun t ht => by
      rw [(hd t (interior_subset ht)).deriv]
      exact mul_le_mul_of_nonneg_right (hδ _ (hpd t (interior_subset ht))) (by positivity))
    0 (by simp) 1 (by simp) zero_le_one
  have e : φ 1 - φ 0 = ((g u - g v) * conj (u - v)).re := by
    simp only [hφ, hp]
    rw [← Complex.sub_re, ← sub_mul]
    simp
  rw [← e]; linarith

/-! ### Coefficients of sums -/

lemma differentiableOn_comp_mob {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g disc) {a : ℂ}
    (ha : a ∈ disc) : DifferentiableOn ℂ (fun z => g (mob a z)) disc :=
  hg.comp (differentiableOn_mob ha) fun _ hz => mob_mem_disc ha hz

lemma tc_add {g h : ℂ → ℂ} (hg : DifferentiableOn ℂ g disc) (hh : DifferentiableOn ℂ h disc)
    (n : ℕ) : tc (fun z => g z + h z) n = tc g n + tc h n := by
  rw [disc_eq] at hg hh
  refine tc_eq_of_hasSum one_pos (a := fun n => tc g n + tc h n) (fun z hz => ?_) n
  simpa only [add_mul] using (hasSum_tc hg hz).add (hasSum_tc hh hz)

lemma ut_add {g h : ℂ → ℂ} (hg : UT g) (hh : UT h) : UT fun z => g z + h z := by
  refine ⟨hg.1.fun_add hh.1, fun ρ hρ0 hρ => ?_⟩
  obtain ⟨C, q, hC, hq0, hq1, h1⟩ := hg.2 ρ hρ0 hρ
  obtain ⟨C', q', hC', hq0', hq1', h2⟩ := hh.2 ρ hρ0 hρ
  refine ⟨C + C', max q q', by positivity, le_max_of_le_left hq0, max_lt hq1 hq1',
    fun a ha n => ?_⟩
  have had : a ∈ disc := lt_of_le_of_lt ha hρ
  rw [tc_add (differentiableOn_comp_mob hg.1 had) (differentiableOn_comp_mob hh.1 had)]
  refine (norm_add_le _ _).trans ?_
  calc _ ≤ C * q ^ n + C' * q' ^ n := add_le_add (h1 a ha n) (h2 a ha n)
    _ ≤ C * max q q' ^ n + C' * max q q' ^ n := by
        gcongr
        · exact le_max_left _ _
        · exact le_max_right _ _
    _ = _ := by ring

lemma ut_summable {g : ℂ → ℂ} (hg : UT g) {a : ℂ} (ha : a ∈ disc) :
    Summable fun n => ‖tc (fun z => g (mob a z)) n‖ := by
  obtain ⟨C, q, -, hq0, hq1, h⟩ := hg.2 ‖a‖ (norm_nonneg _) ha
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (h a le_rfl)
    ((summable_geometric_of_lt_one hq0 hq1).mul_left C)

/-- The coefficients of a disc automorphism. -/
def mobCoeff (a : ℂ) : ℕ → ℂ
  | 0 => -a
  | n + 1 => (1 - ‖a‖ ^ 2 : ℝ) * conj a ^ n

lemma ut_id : UT fun z => z := by
  refine ⟨differentiableOn_id, fun ρ hρ0 hρ => ?_⟩
  set q := (1 + ρ) / 2 with hq
  have hq0 : 0 < q := by positivity
  refine ⟨2, q, by norm_num, hq0.le, by rw [hq]; linarith, fun a ha n => ?_⟩
  have had : a ∈ disc := lt_of_le_of_lt ha hρ
  have hp := one_sub_sq_pos had
  have h : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n => mobCoeff a n * z ^ n) (mob a z) := by
    intro z hz
    rw [← disc_eq] at hz
    have h1 : ‖conj a * z‖ < 1 := by
      rw [norm_mul, Complex.norm_conj]; exact mul_lt_one had (le_of_lt hz)
    have h2 := (hasSum_geometric_of_norm_lt_one h1).mul_left (((1 - ‖a‖ ^ 2 : ℝ) : ℂ) * z)
    rw [← hasSum_nat_add_iff' 1]
    convert h2 using 1
    · funext n; simp only [mobCoeff]; ring
    · have h3 := den_ne_zero had (le_of_lt hz)
      have haa : (a : ℂ) * conj a = (‖a‖ : ℂ) ^ 2 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
      have h4 : ∑ i ∈ Finset.range 1, mobCoeff a i * z ^ i = -a := by simp [mobCoeff]
      rw [h4, mob, ← div_eq_mul_inv, eq_div_iff h3, sub_mul, div_mul_cancel₀ _ h3]
      push_cast
      linear_combination -z * haa
  rw [tc_eq_of_hasSum one_pos h n]
  cases n with
  | zero => simp only [mobCoeff, norm_neg, pow_zero]; linarith
  | succ n =>
    have h1 : ‖((1 - ‖a‖ ^ 2 : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg hp.le]; nlinarith [norm_nonneg a]
    have h2 : ‖a‖ ≤ q := by rw [hq]; linarith
    simp only [mobCoeff]
    rw [norm_mul, norm_pow, Complex.norm_conj, pow_succ q]
    have h3 : 1 ≤ 2 * q := by rw [hq]; linarith
    calc _ ≤ 1 * q ^ n := by gcongr
      _ ≤ (2 * q) * q ^ n := by gcongr
      _ = _ := by ring

/-- The coefficients depend continuously on the function. -/
lemma tendsto_tc {G : ℕ → ℂ → ℂ} {f : ℂ → ℂ} (hG : ∀ J, DifferentiableOn ℂ (G J) disc)
    (hf : DifferentiableOn ℂ f disc) {τ : ℕ → ℝ} (hτ : Tendsto τ atTop (𝓝 0))
    (h : ∀ J, ∀ z ∈ disc, ‖G J z - f z‖ ≤ τ J) (n : ℕ) :
    Tendsto (fun J => tc (G J) n) atTop (𝓝 (tc f n)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (g := fun J => τ J / (1 / 2) ^ n) (fun J => ?_) ?_
  · have h1 : tc (G J) n = tc f n + tc (fun z => G J z - f z) n := by
      rw [← tc_add hf ((hG J).fun_sub hf)]
      congr 1; funext z; ring
    rw [h1, add_sub_cancel_left]
    have hd := (hG J).fun_sub hf
    rw [disc_eq] at hd
    exact norm_tc_le (R := 1) (by norm_num) (by norm_num) hd
      (fun z hz => h J z (by rw [mem_disc, hz]; norm_num)) n
  · simpa using hτ.div_const ((1 / 2 : ℝ) ^ n)

lemma sum_union_le {u : ℕ → ℝ} (hu : ∀ n, 0 ≤ u n) (S T : Finset ℕ) :
    ∑ n ∈ S ∪ T, u n ≤ ∑ n ∈ S, u n + ∑ n ∈ T, u n := by
  rw [← Finset.sum_union_inter]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun n _ => hu n)

/-! ### Theorem 2 -/

/-- The recursive choice of the stages `H j`, the partial sums `G j` and the indices `m j`. -/
lemma exists_sequences : ∃ (G H : ℕ → ℂ → ℂ) (m : ℕ → ℕ), (∀ z, G 0 z = z) ∧
    (∀ j z, G (j + 1) z = G j z + H j z) ∧ (∀ j, UT (G j)) ∧ (∀ j, UT (H j)) ∧
    (∀ j, m j ≤ m (j + 1)) ∧
    (∀ j : ℕ, ∀ a : ℂ, ‖a‖ ≤ 1 - 1 / ((j : ℝ) + 1) → ∀ N,
      ∑ n ∈ Finset.Ico (m j) N, ‖tc (fun z => G j (mob a z)) n‖ ≤ (1 / 2) ^ j) ∧
    (∀ j : ℕ, ∀ a : ℂ, ‖a‖ ≤ 1 - 1 / ((j : ℝ) + 1) →
      ∑ n ∈ Finset.range (m j), ‖tc (fun z => H j (mob a z)) n‖ ≤ (1 / 2) ^ j) ∧
    (∀ j, volume {a | a ∈ disc ∧ taylorNorm (fun z => H j (mob a z)) <
      ENNReal.ofReal (1 / 2)} ≤ ENNReal.ofReal ((1 / 2) ^ j)) ∧
    (∀ j N, ∑ n ∈ Finset.range N, ‖tc (H j) n‖ ≤ 2 * (1.36 / √2) ^ j) ∧
    ∀ j, ∀ z ∈ disc, -((1 / 2) ^ j / 4) ≤ (deriv (H j) z).re := by
  choose Mf hf hM₀ hUT ha hb hc hnorm hder using
    fun (j : ℕ) (g : {g // UT g}) (M₀ : ℕ) => exists_step j g.2 M₀
  let St : ℕ → {g // UT g} × ℕ := fun j => Nat.rec (⟨fun z => z, ut_id⟩, 0)
    (fun j X => (⟨fun z => X.1.1 z + hf j X.1 X.2 z, ut_add X.1.2 (hUT j X.1 X.2)⟩,
      Mf j X.1 X.2)) j
  exact ⟨fun j => (St j).1.1, fun j => hf j (St j).1 (St j).2, fun j => (St (j + 1)).2,
    fun z => rfl, fun j z => rfl, fun j => (St j).1.2, fun j => hUT j _ _,
    fun j => hM₀ (j + 1) _ _, fun j => ha j (St j).1 (St j).2, fun j => hb j (St j).1 (St j).2,
    fun j => hc j (St j).1 (St j).2, fun j => hnorm j (St j).1 (St j).2,
    fun j => hder j (St j).1 (St j).2⟩

/-- **Theorem 2.** There is a bounded univalent function `f` in the disc such that `0 ∈ W_f` and
`W_f` has area `0`. -/
theorem exists_univalent_centers_null :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f disc ∧ Set.InjOn f disc ∧
      (∃ B : ℝ, ∀ z ∈ disc, ‖f z‖ ≤ B) ∧ 0 ∈ centers f ∧ volume (centers f) = 0 := by
  obtain ⟨G, H, m, hG0, hGs, hGU, hHU, hmm, hA, hB, hC, hN, hD⟩ := exists_sequences
  -- the bounds at the centre `0`
  set r := 1.36 / √2 with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by
    rw [hr, div_lt_one (by positivity)]
    exact Real.lt_sqrt_of_sq_lt (by norm_num)
  have hrs : Summable fun j => 2 * r ^ j := (summable_geometric_of_lt_one hr0 hr1).mul_left 2
  have hHs : ∀ j, Summable fun n => ‖tc (H j) n‖ := fun j =>
    summable_of_sum_range_le (fun _ => norm_nonneg _) (hN j)
  have hHt : ∀ j, ∑' n, ‖tc (H j) n‖ ≤ 2 * r ^ j := fun j =>
    Real.tsum_le_of_sum_range_le (fun _ => norm_nonneg _) (hN j)
  have hHsum : ∀ j, ∀ z ∈ disc, HasSum (fun n => tc (H j) n * z ^ n) (H j z) := by
    intro j z hz
    have := (hHU j).1
    rw [disc_eq] at this hz
    exact hasSum_tc this hz
  have hHb : ∀ j, ∀ z ∈ disc, ‖H j z‖ ≤ 2 * r ^ j := by
    intro j z hz
    refine le_trans ?_ (hHt j)
    rw [← (hHsum j z hz).tsum_eq]
    have h1 : ∀ n, ‖tc (H j) n * z ^ n‖ ≤ ‖tc (H j) n‖ := fun n => by
      rw [norm_mul, norm_pow]
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (le_of_lt hz))
    have h2 := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) h1 (hHs j)
    exact (norm_tsum_le_tsum_norm h2).trans (h2.tsum_le_tsum h1 (hHs j))
  have hHz : ∀ z ∈ disc, Summable fun j => H j z := fun z hz =>
    Summable.of_norm_bounded hrs fun j => hHb j z hz
  -- the function
  set P : ℂ → ℂ := fun z => ∑' j, H j z with hP
  set f : ℂ → ℂ := fun z => z + P z with hfdef
  have hPd : DifferentiableOn ℂ P disc :=
    Complex.differentiableOn_tsum_of_summable_norm hrs (fun j => (hHU j).1) isOpen_disc hHb
  have hfd : DifferentiableOn ℂ f disc := differentiableOn_id.fun_add hPd
  have hGsum : ∀ J z, G J z = z + ∑ j ∈ Finset.range J, H j z := by
    intro J z
    induction J with
    | zero => simp [hG0]
    | succ J ih => rw [hGs, ih, Finset.sum_range_succ]; ring
  have hfG : ∀ J, ∀ z ∈ disc, ‖G J z - f z‖ ≤ ∑' j, 2 * r ^ (j + J) := by
    intro J z hz
    have h1 : G J z - f z = -∑' j, H (j + J) z := by
      rw [hGsum, hfdef]; simp only [hP]
      rw [← (hHz z hz).sum_add_tsum_nat_add J]; ring
    rw [h1, norm_neg]
    exact tsum_of_norm_bounded ((summable_nat_add_iff J).2 hrs).hasSum fun j => hHb _ z hz
  have hτ : Tendsto (fun J => ∑' j, 2 * r ^ (j + J)) atTop (𝓝 0) :=
    tendsto_sum_nat_add fun j => 2 * r ^ j
  refine ⟨f, hfd, ?_, ?_, ?_, ?_⟩
  · -- univalence
    intro u hu v hv huv
    by_contra hne
    have hpos : 0 < ‖u - v‖ ^ 2 := by
      have := norm_pos_iff.2 (sub_ne_zero.2 hne); positivity
    have h1 : HasSum (fun j => ((H j u - H j v) * conj (u - v)).re)
        ((P u - P v) * conj (u - v)).re :=
      Complex.hasSum_re ((((hHz u hu).hasSum).sub ((hHz v hv).hasSum)).mul_right _)
    have h2 : HasSum (fun j : ℕ => -((1 / 2 : ℝ) ^ j / 4) * ‖u - v‖ ^ 2)
        (-(2 / 4) * ‖u - v‖ ^ 2) := ((hasSum_geometric_two.div_const 4).neg).mul_right _
    have h3 := hasSum_le (fun j => re_diff_ge (hHU j).1 (hD j) hu hv) h2 h1
    have h4 : (u - v) * conj (u - v) + (P u - P v) * conj (u - v) = 0 := by
      have : u + P u = v + P v := huv
      linear_combination conj (u - v) * this
    have h5 := congrArg Complex.re h4
    rw [Complex.add_re, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq,
      Complex.zero_re] at h5
    linarith
  · -- boundedness
    refine ⟨1 + ∑' j, 2 * r ^ j, fun z hz => (norm_add_le _ _).trans (add_le_add (le_of_lt hz) ?_)⟩
    exact tsum_of_norm_bounded hrs.hasSum fun j => hHb j z hz
  · -- the centre `0`
    refine centers_add (f := fun z => z) (g := P) ?_ ?_
    · refine ⟨zero_mem_disc, fun n => if n = 1 then 1 else 0, ?_, fun z _ => ?_⟩
      · exact summable_of_ne_finset_zero (s := {1}) fun n hn => by
          simp only [Finset.mem_singleton] at hn; simp [hn]
      · rw [mob_zero_left]
        have := hasSum_single (f := fun n : ℕ => (if n = 1 then (1 : ℂ) else 0) * z ^ n) 1
          fun n hn => by simp [hn]
        simpa using this
    · refine mem_centers_of_series (p := H) (b := fun j => tc (H j)) zero_mem_disc
        (fun j z hz => by rw [mob_zero_left]; exact hHsum j z hz) hHs ?_ fun _ _ => rfl
      exact Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => norm_nonneg _) hHt hrs
  · -- the area
    set Bad : ℕ → Set ℂ := fun j => {a | a ∈ disc ∧ taylorNorm (fun z => H j (mob a z)) <
      ENNReal.ofReal (1 / 2)} with hBad
    have hBC : volume (limsup Bad atTop) = 0 := by
      refine measure_limsup_atTop_eq_zero (ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hC))
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) summable_geometric_two]
      exact ENNReal.ofReal_ne_top
    refine measure_mono_null (fun a haW => ?_) hBC
    by_contra hlim
    have had : a ∈ disc := haW.1
    rw [mem_limsup_iff_frequently_mem, not_frequently] at hlim
    have hsum : Summable fun n => ‖tc (fun z => f (mob a z)) n‖ :=
      taylorNorm_ne_top_iff.1 ((mem_centers_iff hfd had).1 haW)
    -- abbreviations for the coefficients
    set β : (ℂ → ℂ) → ℕ → ℂ := fun g n => tc (fun z => g (mob a z)) n with hβ
    have hβG : ∀ j n, β (G (j + 1)) n = β (G j) n + β (H j) n := by
      intro j n
      simp only [hβ, hGs]
      exact tc_add (differentiableOn_comp_mob (hGU j).1 had) (differentiableOn_comp_mob (hHU j).1 had) n
    have hβlim : ∀ n, Tendsto (fun J => β (G J) n) atTop (𝓝 (β f n)) := fun n =>
      tendsto_tc (fun J => differentiableOn_comp_mob (hGU J).1 had)
        (differentiableOn_comp_mob hfd had) hτ (fun J z hz => hfG J _ (mob_mem_disc had hz)) n
    -- the large indices
    have hrad : ∀ᶠ j : ℕ in atTop, ‖a‖ ≤ 1 - 1 / ((j : ℝ) + 1) := by
      have : Tendsto (fun j : ℕ => 1 - 1 / ((j : ℝ) + 1)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
      rw [sub_zero] at this
      exact (this.eventually (lt_mem_nhds had)).mono fun _ h => h.le
    have hsmall : ∀ᶠ j : ℕ in atTop, (1 / 2 : ℝ) ^ j ≤ 1 / 24 :=
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).eventually
        (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 24))).mono fun _ h => h.le
    obtain ⟨J₀, hJ₀⟩ := eventually_atTop.1 (hrad.and (hsmall.and hlim))
    -- the block `j` of the coefficients of `f ∘ φ_a`
    have hblock : ∀ j, J₀ ≤ j → 1 / 4 ≤ ∑ n ∈ Finset.Ico (m j) (m (j + 1)), ‖β f n‖ := by
      intro j hj
      obtain ⟨g1, g2, g3⟩ := hJ₀ j hj
      obtain ⟨g1', -, -⟩ := hJ₀ (j + 1) (by omega)
      set I := Finset.Ico (m j) (m (j + 1)) with hI
      have hε : (0 : ℝ) < (1 / 2) ^ j := by positivity
      -- the main term
      have k1 : 1 / 2 ≤ ∑ n ∈ I, ‖β (H j) n‖ + 3 * (1 / 2) ^ j := by
        have hs := ut_summable (hHU j) had
        have k2 : 1 / 2 ≤ ∑' n, ‖β (H j) n‖ := by
          have : ENNReal.ofReal (1 / 2) ≤ taylorNorm fun z => H j (mob a z) := by
            by_contra h; exact g3 ⟨had, not_le.1 h⟩
          have e : taylorNorm (fun z => H j (mob a z)) = ENNReal.ofReal (∑' n, ‖β (H j) n‖) := by
            rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) hs]
            simp only [taylorNorm, ofReal_norm]
          rw [e] at this
          exact (ENNReal.ofReal_le_ofReal_iff (tsum_nonneg fun _ => norm_nonneg _)).1 this
        refine k2.trans (Real.tsum_le_of_sum_range_le (fun _ => norm_nonneg _) fun N => ?_)
        have k3 : ∑ n ∈ Finset.Ico (m (j + 1)) N, ‖β (H j) n‖ ≤ 2 * (1 / 2) ^ j := by
          have k4 : ∀ n, ‖β (H j) n‖ ≤ ‖β (G (j + 1)) n‖ + ‖β (G j) n‖ := fun n => by
            have : β (H j) n = β (G (j + 1)) n - β (G j) n := by rw [hβG]; ring
            rw [this]; exact norm_sub_le _ _
          refine (Finset.sum_le_sum fun n _ => k4 n).trans ?_
          rw [Finset.sum_add_distrib]
          have k5 := hA (j + 1) a g1' N
          have k6 : ∑ n ∈ Finset.Ico (m (j + 1)) N, ‖β (G j) n‖ ≤
              ∑ n ∈ Finset.Ico (m j) N, ‖β (G j) n‖ :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_left (hmm j))
              fun _ _ _ => norm_nonneg _
          have k7 := hA j a g1 N
          have k8 : (1 / 2 : ℝ) ^ (j + 1) ≤ (1 / 2) ^ j := by rw [pow_succ]; linarith
          linarith
        have k9 : Finset.range N ⊆ Finset.range (m j) ∪ I ∪ Finset.Ico (m (j + 1)) N := by
          intro n hn
          simp only [hI, Finset.mem_union, Finset.mem_range, Finset.mem_Ico] at hn ⊢
          omega
        calc ∑ n ∈ Finset.range N, ‖β (H j) n‖
            ≤ ∑ n ∈ Finset.range (m j) ∪ I ∪ Finset.Ico (m (j + 1)) N, ‖β (H j) n‖ :=
              Finset.sum_le_sum_of_subset_of_nonneg k9 fun _ _ _ => norm_nonneg _
          _ ≤ ∑ n ∈ Finset.range (m j), ‖β (H j) n‖ + ∑ n ∈ I, ‖β (H j) n‖ +
                ∑ n ∈ Finset.Ico (m (j + 1)) N, ‖β (H j) n‖ := by
              have u1 := sum_union_le (fun n => norm_nonneg (β (H j) n)) (Finset.range (m j)) I
              have u2 := sum_union_le (fun n => norm_nonneg (β (H j) n)) (Finset.range (m j) ∪ I)
                (Finset.Ico (m (j + 1)) N)
              linarith
          _ ≤ _ := by linarith [hB j a g1]
      -- the later stages
      have k2 : ∀ K, 1 / 2 - 4 * (1 / 2) ^ j - (1 / 2) ^ j * (1 - (1 / 2) ^ K) ≤
          ∑ n ∈ I, ‖β (G (j + 1 + K)) n‖ := by
        intro K
        induction K with
        | zero =>
          have k3 : ∑ n ∈ I, ‖β (H j) n‖ - ∑ n ∈ I, ‖β (G j) n‖ ≤
              ∑ n ∈ I, ‖β (G (j + 1)) n‖ := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_le_sum fun n _ => ?_
            rw [hβG, add_comm]
            exact norm_sub_le_norm_add _ _
          have k4 := hA j a g1 (m (j + 1))
          simp only [pow_zero, sub_self, mul_zero, sub_zero, add_zero]
          linarith
        | succ K ih =>
          obtain ⟨g4, -, -⟩ := hJ₀ (j + 1 + K) (by omega)
          have k3 : ∑ n ∈ I, ‖β (G (j + 1 + K)) n‖ - ∑ n ∈ I, ‖β (H (j + 1 + K)) n‖ ≤
              ∑ n ∈ I, ‖β (G (j + 1 + K + 1)) n‖ := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_le_sum fun n _ => ?_
            rw [hβG]
            exact norm_sub_le_norm_add _ _
          have k4 : ∑ n ∈ I, ‖β (H (j + 1 + K)) n‖ ≤ (1 / 2) ^ (j + 1 + K) := by
            refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => ?_)
              fun _ _ _ => norm_nonneg _) (hB (j + 1 + K) a g4)
            have : m (j + 1) ≤ m (j + 1 + K) := monotone_nat_of_le_succ hmm (by omega)
            rw [hI, Finset.mem_Ico] at hn
            exact Finset.mem_range.2 (by omega)
          have k5 : (1 / 2 : ℝ) ^ (j + 1 + K) = (1 / 2) ^ j * ((1 / 2) ^ K / 2) := by
            rw [pow_add, pow_add]; ring
          rw [k5] at k4
          rw [pow_succ, ← add_assoc]
          linarith
      have k3 : Tendsto (fun K => ∑ n ∈ I, ‖β (G (j + 1 + K)) n‖) atTop (𝓝 (∑ n ∈ I, ‖β f n‖)) := by
        refine tendsto_finsetSum _ fun n _ => ?_
        have := (hβlim n).norm.comp (tendsto_add_atTop_nat (j + 1))
        refine this.congr fun K => ?_
        simp only [Function.comp_apply, add_comm K]
      refine ge_of_tendsto' k3 fun K => le_trans ?_ (k2 K)
      have : (0 : ℝ) ≤ (1 / 2) ^ j * (1 / 2) ^ K := by positivity
      nlinarith
    -- the blocks are disjoint
    have hgrow : ∀ K : ℕ, (K : ℝ) / 4 ≤ ∑ n ∈ Finset.range (m (J₀ + K)), ‖β f n‖ := by
      intro K
      induction K with
      | zero => simp only [Nat.cast_zero, zero_div]; exact Finset.sum_nonneg fun _ _ => norm_nonneg _
      | succ K ih =>
        have h1 := hblock (J₀ + K) (by omega)
        have h2 := Finset.sum_range_add_sum_Ico (fun n => ‖β f n‖) (hmm (J₀ + K))
        rw [← add_assoc, ← h2]
        push_cast
        linarith
    obtain ⟨K, hK⟩ := exists_nat_gt (4 * ∑' n, ‖β f n‖)
    have := hsum.sum_le_tsum (Finset.range (m (J₀ + K))) fun _ _ => norm_nonneg _
    linarith [hgrow K]

end

end TaylorSeriesCentre
