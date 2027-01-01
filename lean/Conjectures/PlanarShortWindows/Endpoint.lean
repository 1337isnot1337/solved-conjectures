import Conjectures.PlanarShortWindows.Corollaries
import Conjectures.PlanarShortWindows.Joint3

/-! # Endpoint conventions

The results for the count that also includes time `n`. -/

open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology Real

namespace PlanarShortWindows

open Classical in
/-- The number of new sites when time `n` is also counted: `F + I_n` with `I_n = 1` if `S_n ∉ S[0, n-1]`. -/
noncomputable def Fi (n m : ℕ) (ω : Steps) : ℕ := F n m ω + if New n ω then 1 else 0

open Classical in
/-- `F + I_n` counts the discovery times `n ≤ j ≤ n + m`. -/
lemma Fi_times (n m : ℕ) (ω : Steps) : Fi n m ω = ((Finset.Icc n (n + m)).filter fun j => New j ω).card := by
  rw [Fi, F_times, ← Finset.Ioc_insert_left (Nat.le_add_right n m), Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rfl

/-- The window after time `n` contains `R - 1` sites different from `S_n`. -/
lemma R_sub_one (n m : ℕ) (ω : Steps) : (sites (n + 1) (n + m) ω \ {pos ω n}).card = R n m ω - 1 := by
  have h : sites (n + 1) (n + m) ω \ {pos ω n} = (sites n (n + m) ω).erase (pos ω n) := by
    ext y
    simp only [Finset.mem_sdiff, mem_sites, Finset.mem_singleton, Finset.mem_erase]
    constructor
    · rintro ⟨⟨k, h1, h2, h3⟩, h4⟩; exact ⟨h4, k, by omega, h2, h3⟩
    · rintro ⟨h4, k, h1, h2, h3⟩
      refine ⟨⟨k, ?_, h2, h3⟩, h4⟩
      rcases h1.eq_or_lt with h5 | h5
      · exact (h4 (by rw [← h3, h5])).elim
      · exact h5
  rw [h, Finset.card_erase_of_mem (mem_sites.2 ⟨n, le_rfl, by omega, rfl⟩), R]

open Classical in
/-- If the right endpoint `n + t` is excluded, the count is that of the window of length `t - 1`. -/
lemma F_open (n t : ℕ) (ω : Steps) :
    ((Finset.Ioo n (n + t)).filter fun j => New j ω).card = F n (t - 1) ω := by
  rw [F_times]; congr 2; ext j; simp only [Finset.mem_Ioo, Finset.mem_Ioc]; omega

lemma new_iff (n : ℕ) (ω : Steps) : New n ω ↔ loc n ω = 1 := by
  have h0 : n ∈ (Finset.range (n + 1)).filter fun i => pos ω i = pos ω n := by simp
  unfold loc
  rw [Finset.card_eq_one]
  constructor
  · intro h
    refine ⟨n, Finset.eq_singleton_iff_unique_mem.2 ⟨h0, fun i hi => ?_⟩⟩
    rw [Finset.mem_filter, Finset.mem_range] at hi
    by_contra h1
    exact h i (by omega) hi.2
  · rintro ⟨a, ha⟩ j hj h1
    have h2 : j ∈ (Finset.range (n + 1)).filter fun i => pos ω i = pos ω n :=
      Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), h1⟩
    rw [ha, Finset.mem_singleton] at h0 h2
    omega

lemma Fi_eq (n m : ℕ) (ω : Steps) : Fi n m ω = F n m ω + if loc n ω = 1 then 1 else 0 := by
  unfold Fi; simp only [new_iff]

lemma dep_Fi (n m : ℕ) : Dep (n + m) (Fi n m) := fun ω ω' h => by
  rw [Fi_eq, Fi_eq, dep_F n m ω ω' h, (dep_loc n).mono (Nat.le_add_right n m) ω ω' h]

lemma F_le_Fi (n m : ℕ) (ω : Steps) : F n m ω ≤ Fi n m ω := Nat.le_add_right _ _

lemma Fi_of_not {n : ℕ} (m : ℕ) {ω : Steps} (h : ¬ New n ω) : Fi n m ω = F n m ω := by
  rw [Fi, ite_eq_right h, add_zero]

lemma Fi_le_R (n m : ℕ) (ω : Steps) : Fi n m ω ≤ R n m ω := by
  by_cases h : New n ω
  · rw [Fi, ite_eq_left h]
    have h1 : F n m ω ≤ R n m ω - 1 := by
      rw [← R_sub_one]
      refine Finset.card_le_card (Finset.sdiff_subset_sdiff subset_rfl ?_)
      rw [Finset.singleton_subset_iff]; exact mem_sites.2 ⟨n, Nat.zero_le _, le_rfl, rfl⟩
    have := R_pos n m ω; omega
  · rw [Fi_of_not m h]; exact F_le_R n m ω

/-- Changing the convention costs at most `P(I_n = 1)`. -/
lemma Fi_change {A B : Set Steps} {n : ℕ} (h : ∀ ω, ¬ New n ω → ω ∈ A → ω ∈ B) : Pr A ≤ Pr B + bb n := by
  rw [← Pr_new]
  refine (Pr_mono fun ω hω => ?_).trans (Pr_union _ _)
  by_cases h1 : New n ω
  · exact Or.inr h1
  · exact Or.inl (h ω h1 hω)

variable {ι : Type*} {l : Filter ι} {n m : ι → ℕ}

/-- The hypotheses pass from window lengths `t` to `t - 1`. -/
lemma Win.pred (h : Win l n m) : Win l n fun i => m i - 1 := by
  refine ⟨h.n_top, (tendsto_sub_atTop_nat 1).comp h.m_top, ?_⟩
  refine squeeze_zero' (Eventually.of_forall fun i =>
    div_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)) ?_ h.small
  filter_upwards [h.m_top.eventually_ge_atTop 2] with i hi
  refine div_le_div_of_nonneg_right (Real.log_le_log ?_ ?_) (Real.log_natCast_nonneg _)
  · exact_mod_cast (by omega : 0 < m i - 1)
  · exact_mod_cast Nat.sub_le _ _

lemma bb_small (hn : Tendsto n l atTop) : Tendsto (fun i => bb (n i)) l (𝓝 0) := by
  have h1 := (bb_lim.comp hn).mul (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop.comp hn)).inv_tendsto_atTop
  rw [mul_zero] at h1
  refine h1.congr' ?_
  filter_upwards [(Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hn)).eventually_gt_atTop 0] with i hi
  have : 0 < Real.log (n i) := hi
  simp only [Function.comp_apply, Pi.inv_apply]; field_simp

/-- `P(I_n = 1) = o(log m / log n)`. -/
lemma bb_ratio (h : Win l n m) : Tendsto (fun i => bb (n i) / (Real.log (m i) / Real.log (n i))) l (𝓝 0) := by
  have h1 := (bb_lim.comp h.n_top).mul h.L_top.inv_tendsto_atTop
  rw [mul_zero] at h1
  refine h1.congr fun i => ?_
  simp only [Function.comp_apply, Pi.inv_apply]
  rw [div_div_eq_mul_div]; rfl

/-- A limit in probability survives the change of convention. -/
lemma Fi_zero (hn : Tendsto n l atTop) {A B : ι → Set Steps}
    (h : ∀ i ω, ¬ New (n i) ω → ω ∈ A i → ω ∈ B i) (hB : Tendsto (fun i => Pr (B i)) l (𝓝 0)) :
    Tendsto (fun i => Pr (A i)) l (𝓝 0) := by
  have h1 := hB.add (bb_small hn)
  rw [add_zero] at h1
  exact squeeze_zero (fun i => Pr_nonneg _) (fun i => Fi_change (h i)) h1

/-- Equation (1) for `F + I_n`. -/
theorem size_law_incl [l.IsCountablyGenerated] (hD : DPRZ) (h : Win l n m) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun i => Pr {ω | ε ≤ |Real.log (1 + Fi (n i) (m i) ω) / Real.log (m i) -
      max (1 - Real.log (n i) * En' (n i) ω / Real.log (m i) ^ 2) 0|}) l (𝓝 0) :=
  Fi_zero h.n_top (fun i ω h1 h2 => by rw [mem_ofPred_eq, Fi_of_not _ h1] at h2; exact h2) (size_law hD h hε)

/-- No discovery below the transition, for `F + I_n`. -/
theorem no_discovery_incl [l.IsCountablyGenerated] (hD : DPRZ) (h : Win l n m)
    (ha : Tendsto (fun i => Real.log (m i) ^ 2 / Real.log (n i)) l (𝓝 0)) :
    Tendsto (fun i => Pr {ω | Fi (n i) (m i) ω ≠ 0}) l (𝓝 0) :=
  Fi_zero h.n_top (fun i ω h1 h2 => by rw [mem_ofPred_eq, Fi_of_not _ h1] at h2; exact h2) (no_discovery hD h ha)

/-- The zero event at the transition, for `F + I_n`. -/
theorem critical_zero_incl [l.IsCountablyGenerated] (hD : DPRZ) (h : Win l n m) {a : ℝ} (ha0 : 0 < a)
    (ha : Tendsto (fun i => Real.log (m i) ^ 2 / Real.log (n i)) l (𝓝 a)) :
    Tendsto (fun i => Pr {ω | ¬ (Fi (n i) (m i) ω = 0 ↔ a < En' (n i) ω)}) l (𝓝 0) :=
  Fi_zero h.n_top (fun i ω h1 h2 => by rw [mem_ofPred_eq, Fi_of_not _ h1] at h2; exact h2) (critical_zero hD h ha0 ha)

/-- Discovery above the transition, for `F + I_n`. -/
theorem discovery_incl [l.IsCountablyGenerated] (hD : DPRZ) (h : Win l n m)
    (ha : Tendsto (fun i => Real.log (m i) ^ 2 / Real.log (n i)) l atTop) :
    Tendsto (fun i => Pr {ω | Fi (n i) (m i) ω = 0}) l (𝓝 0) :=
  Fi_zero h.n_top (fun i ω h1 h2 => by rw [mem_ofPred_eq, Fi_of_not _ h1] at h2; exact h2) (discovery hD h ha)

/-- Equation (2) for `F + I_n`. -/
theorem ratio_law_incl [l.IsCountablyGenerated] (h : Win l n m)
    (ha : Tendsto (fun i => Real.log (m i) ^ 2 / Real.log (n i)) l atTop) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun i => Pr {ω | ε ≤ |Real.log (m i) / Real.log (n i) *
      Real.log (R (n i) (m i) ω / max (Fi (n i) (m i) ω : ℝ) 1) - En' (n i) ω|}) l (𝓝 0) :=
  Fi_zero h.n_top (fun i ω h1 h2 => by rw [mem_ofPred_eq, Fi_of_not _ h1] at h2; exact h2) (ratio_law h ha hε)

/-- Equation (3) for `F + I_n`. -/
theorem curve_law_incl [l.IsCountablyGenerated] (hD : DPRZ) (hn : Tendsto n l atTop) {a b : ℝ} (ha : 0 < a) {ε : ℝ}
    (hε : 0 < ε) : Tendsto (fun i => Pr {ω | ∃ u ∈ Icc a b, ε ≤
      |Real.log (1 + Fi (n i) (win (n i) u) ω) / √(Real.log (n i)) - crv (En' (n i) ω) u|}) l (𝓝 0) :=
  Fi_zero hn (fun i ω h1 h2 => by
    obtain ⟨u, hu, h3⟩ := h2
    rw [Fi_of_not _ h1] at h3; exact ⟨u, hu, h3⟩) (curve_law hD hn ha hε)

/-- The count curve including time `n`, as a bounded function of `u`. -/
noncomputable def obsi (a b : ℝ) (n : ℕ) (ω : Steps) : UniformFun (Icc a b) ℝ :=
  UniformFun.ofFun fun u => Real.log (1 + Fi n (win n u) ω) / √(Real.log n)

/-- The limit law of the curve for `F + I_n`. -/
theorem curve_limit_incl [l.IsCountablyGenerated] (hD : DPRZ) (hn : Tendsto n l atTop) {a b : ℝ} (ha : 0 < a)
    (Ψ : BoundedContinuousFunction (UniformFun (Icc a b) ℝ) ℝ) :
    Tendsto (fun i => ∫ ω, Ψ (obsi a b (n i) ω) ∂W) l (𝓝 (∫ e, Ψ (lim a b e) ∂(expMeasure 1))) := by
  have h1 := curve_limit hD hn ha Ψ
  have h2 := (bb_small hn).const_mul (2 * ‖Ψ‖)
  rw [mul_zero] at h2
  have h3 : Tendsto (fun i => ∫ ω, Ψ (obsi a b (n i) ω) ∂W - ∫ ω, Ψ (obs a b (n i) ω) ∂W) l (𝓝 0) := by
    refine squeeze_zero_norm (fun i => ?_) h2
    have hd : Dep (n i + win (n i) b) (obsi a b (n i)) := fun ω ω' h => by
      unfold obsi
      congr 1; ext u
      rw [(dep_Fi (n i) (win (n i) u)).mono (Nat.add_le_add_left (win_mono _ u.2.2) _) ω ω' h]
    have hi1 : Integrable (fun ω => Ψ (obsi a b (n i) ω)) W := (hd.comp Ψ).integrable
    have hi2 : Integrable (fun ω => Ψ (obs a b (n i) ω)) W := ((dep_obs a b (n i)).comp Ψ).integrable
    have hN : MeasurableSet {ω | New (n i) ω} := (dep_new (n i)).measurableSet
    rw [← integral_sub hi1 hi2, ← Pr_new, mul_comm, Pr, ← smul_eq_mul, ← integral_indicator_const _ hN]
    refine norm_integral_le_of_norm_le ((integrable_const _).indicator hN) (ae_of_all _ fun ω => ?_)
    by_cases h : New (n i) ω
    · rw [indicator_of_mem (show ω ∈ {ω | New (n i) ω} from h)]
      refine (norm_sub_le _ _).trans ?_
      have h4 := Ψ.norm_coe_le_norm (obsi a b (n i) ω)
      have h5 := Ψ.norm_coe_le_norm (obs a b (n i) ω)
      linarith
    · rw [indicator_of_notMem (show ω ∉ {ω | New (n i) ω} from h)]
      have h4 : obsi a b (n i) ω = obs a b (n i) ω := by
        unfold obsi obs
        congr 1; ext u; rw [Fi_of_not _ h]
      rw [h4, sub_self, norm_zero]
  have h4 := h3.add h1
  rw [zero_add] at h4
  exact h4.congr fun i => sub_add_cancel _ _

/-- Equation (18) for `F + I_n`. -/
theorem fluctuations_incl [l.IsCountablyGenerated] (h : Win l n m)
    (hL : Tendsto (fun i => Real.log (n i) / Real.log (m i) ^ 2) l (𝓝 0)) :
    TendstoInDistribution (fun i ω => (En' (n i) ω, √(Real.log (m i) / Real.log (n i)) *
        (Real.log (R (n i) (m i) ω / max (Fi (n i) (m i) ω : ℝ) 1) - π * loc (n i) ω / Real.log (m i)))) l
      (fun q : ℝ × ℝ => (q.1, √(2 * q.1) * q.2)) (fun _ => W) ((expMeasure 1).prod (gaussianReal 0 1)) := by
  refine law_same (fluctuations h hL) (fun i => ?_) ?_
  · have := measurable_triple (n i) (m i) fun ρ f k => ((π * k / Real.log (n i) : ℝ),
      √(Real.log (m i) / Real.log (n i)) * (Real.log (ρ / max ((f + if k = 1 then 1 else 0 : ℕ) : ℝ) 1) -
        π * k / Real.log (m i)))
    simp only [← Fi_eq] at this; exact this
  · refine Fi_zero h.n_top (B := fun _ => ∅) (fun i ω h1 h2 => h2 ?_) (by simpa [Pr] using tendsto_const_nhds)
    rw [Fi_of_not _ h1]; rfl

/-! ### Relative estimates -/

/-- The smallest tail in (10) dominates `log m / log n`. -/
lemma denom_low (h : Win l n m) {t₀ : ℝ} (ht₀ : 0 < t₀) : ∀ᶠ i in l, ∀ t : ℝ, t₀ ≤ t →
    t₀ / 2 * (Real.log (m i) / Real.log (n i)) ≤
      1 - Real.exp (-(min t (Real.log (m i)) * Real.log (m i) / Real.log (n i))) := by
  have h1 := h.small.const_mul t₀
  rw [mul_zero] at h1
  filter_upwards [h1.eventually_lt_const one_pos, h.L_top.eventually_gt_atTop 0, h.H_top.eventually_gt_atTop 0,
    h.L_top.eventually_ge_atTop t₀] with i h2 h3 h4 h5 t ht
  set x := t₀ * (Real.log (m i) / Real.log (n i)) with hx
  have hx0 : 0 < x := by positivity
  have h6 := exp_frac hx0.le
  have h7 : x / 2 ≤ x / (1 + x) := div_le_div_of_nonneg_left hx0.le (by linarith) (by linarith)
  have h8 : x ≤ min t (Real.log (m i)) * Real.log (m i) / Real.log (n i) := by
    rw [hx, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (le_min ht h5) (by positivity)
  have h9 := Real.exp_le_exp.2 (neg_le_neg h8)
  have h10 : t₀ / 2 * (Real.log (m i) / Real.log (n i)) = x / 2 := by rw [hx]; ring
  linarith

/-- Equation (10) for `F + I_n`, uniformly in `t ≥ t₀`. -/
theorem tail_law_incl (hD : DPRZ) (h : Win l n m) {t₀ : ℝ} (ht₀ : 0 < t₀) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ t : ℝ, t₀ ≤ t →
      |Pr {ω | Real.exp (-t) ≤ (Fi (n i) (m i) ω : ℝ) / R (n i) (m i) ω} /
        (1 - Real.exp (-(min t (Real.log (m i)) * Real.log (m i) / Real.log (n i)))) - 1| ≤ ε := by
  filter_upwards [tail_law hD h ht₀ (half_pos hε), denom_low h ht₀,
    (bb_ratio h).eventually_lt_const (show 0 < ε / 2 * (t₀ / 2) by positivity),
    h.L_top.eventually_gt_atTop 0, h.H_top.eventually_gt_atTop 0] with i h1 h2 h3 h4 h5 t ht
  have h6 := h1 t ht
  have h7 := h2 t ht
  set D := 1 - Real.exp (-(min t (Real.log (m i)) * Real.log (m i) / Real.log (n i))) with hDd
  have hD0 : 0 < D := (by positivity : 0 < t₀ / 2 * (Real.log (m i) / Real.log (n i))).trans_le h7
  rw [div_lt_iff₀ (by positivity)] at h3
  have h8 : bb (n i) ≤ ε / 2 * D := by
    have := mul_le_mul_of_nonneg_left h7 (half_pos hε).le; linarith
  have h9 : Pr {ω | Real.exp (-t) ≤ (F (n i) (m i) ω : ℝ) / R (n i) (m i) ω} ≤
      Pr {ω | Real.exp (-t) ≤ (Fi (n i) (m i) ω : ℝ) / R (n i) (m i) ω} := Pr_mono fun ω hω =>
    le_trans (show Real.exp (-t) ≤ (F (n i) (m i) ω : ℝ) / R (n i) (m i) ω from hω)
      (div_le_div_of_nonneg_right (by exact_mod_cast F_le_Fi _ _ _) (Nat.cast_nonneg _))
  have h10 : Pr {ω | Real.exp (-t) ≤ (Fi (n i) (m i) ω : ℝ) / R (n i) (m i) ω} ≤
      Pr {ω | Real.exp (-t) ≤ (F (n i) (m i) ω : ℝ) / R (n i) (m i) ω} + bb (n i) := Fi_change fun ω h1 h2 => by
    rw [mem_ofPred_eq, Fi_of_not _ h1] at h2; exact h2
  rw [div_sub_one hD0.ne', abs_div, abs_of_pos hD0, div_le_iff₀ hD0, abs_le] at h6 ⊢
  constructor <;> linarith [h6.1, h6.2]

/-- `P(I_n = 1)` is negligible relative to `P(F > 0)`. -/
lemma bb_positive (hD : DPRZ) (h : Win l n m) :
    Tendsto (fun i => bb (n i) / Pr {ω | 0 < F (n i) (m i) ω}) l (𝓝 0) := by
  have h1 := (bb_ratio h).const_mul 4
  rw [mul_zero] at h1
  refine squeeze_zero' (Eventually.of_forall fun i => div_nonneg (bb_nonneg _) (Pr_nonneg _)) ?_ h1
  filter_upwards [(positive_law hD h).eventually_const_lt (show (1 / 2 : ℝ) < 1 by norm_num), denom_low h one_pos,
    h.L_top.eventually_ge_atTop 1, h.H_top.eventually_gt_atTop 0] with i h2 h3 h4 h5
  have h6 := h3 _ h4
  rw [min_self, ← pow_two] at h6
  have h7 : 0 < Real.log (m i) / Real.log (n i) := by positivity
  have h8 : 0 < 1 - Real.exp (-(Real.log (m i) ^ 2 / Real.log (n i))) := by linarith
  rw [lt_div_iff₀ h8] at h2
  have h9 : Real.log (m i) / Real.log (n i) / 4 ≤ Pr {ω | 0 < F (n i) (m i) ω} := by linarith
  refine (div_le_div_of_nonneg_left (bb_nonneg _) (by positivity) h9).trans (le_of_eq ?_)
  field_simp

/-- `P(F + I_n > 0) ~ P(F > 0)`. -/
lemma positive_ratio (hD : DPRZ) (h : Win l n m) :
    Tendsto (fun i => Pr {ω | 0 < Fi (n i) (m i) ω} / Pr {ω | 0 < F (n i) (m i) ω}) l (𝓝 1) := by
  have h1 := (bb_positive hD h).const_add 1
  rw [add_zero] at h1
  have hP : ∀ᶠ i in l, 0 < Pr {ω | 0 < F (n i) (m i) ω} := by
    filter_upwards [(positive_law hD h).eventually_const_lt (show (0 : ℝ) < 1 by norm_num)] with i hi
    exact (Pr_nonneg _).lt_of_ne fun h0 => by rw [← h0, zero_div] at hi; exact lt_irrefl _ hi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
  · filter_upwards [hP] with i hi
    rw [one_le_div hi]; exact Pr_mono fun ω hω => lt_of_lt_of_le hω (F_le_Fi _ _ _)
  · filter_upwards [hP] with i hi
    rw [one_add_div hi.ne']
    refine div_le_div_of_nonneg_right (Fi_change fun ω h1 h2 => ?_) hi.le
    rw [mem_ofPred_eq, Fi_of_not _ h1] at h2; exact h2

/-- Equation (11) for `F + I_n`. -/
theorem positive_law_incl (hD : DPRZ) (h : Win l n m) :
    Tendsto (fun i => Pr {ω | 0 < Fi (n i) (m i) ω} /
      (1 - Real.exp (-(Real.log (m i) ^ 2 / Real.log (n i))))) l (𝓝 1) := by
  have h1 := (positive_ratio hD h).mul (positive_law hD h)
  rw [one_mul] at h1
  refine h1.congr' ?_
  filter_upwards [(positive_law hD h).eventually_const_lt (show (0 : ℝ) < 1 by norm_num)] with i hi
  refine div_mul_div_cancel₀ fun h0 => ?_
  rw [h0, zero_div] at hi; exact lt_irrefl _ hi

/-- The conditional law for `F + I_n`. -/
theorem uniform_law_incl (hD : DPRZ) (h : Win l n m)
    (ha : Tendsto (fun i => Real.log (m i) ^ 2 / Real.log (n i)) l (𝓝 0)) (x : ℝ) :
    Tendsto (fun i => Pr {ω | 0 < Fi (n i) (m i) ω ∧ Real.log (Fi (n i) (m i) ω) / Real.log (m i) ≤ x} /
      Pr {ω | 0 < Fi (n i) (m i) ω}) l (𝓝 (max 0 (min x 1))) := by
  have h1 := uniform_law hD h ha x
  have h2 := bb_positive hD h
  have hP : ∀ᶠ i in l, 0 < Pr {ω | 0 < F (n i) (m i) ω} := by
    filter_upwards [(positive_law hD h).eventually_const_lt (show (0 : ℝ) < 1 by norm_num)] with i hi
    exact (Pr_nonneg _).lt_of_ne fun h0 => by rw [← h0, zero_div] at hi; exact lt_irrefl _ hi
  have h3 : Tendsto (fun i => Pr {ω | 0 < Fi (n i) (m i) ω ∧ Real.log (Fi (n i) (m i) ω) / Real.log (m i) ≤ x} /
      Pr {ω | 0 < F (n i) (m i) ω}) l (𝓝 (max 0 (min x 1))) := by
    have h4 := h1.sub h2
    have h5 := h1.add h2
    rw [sub_zero] at h4
    rw [add_zero] at h5
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h4 h5 ?_ ?_
    · filter_upwards [hP] with i hi
      rw [← sub_div]
      refine div_le_div_of_nonneg_right (sub_le_iff_le_add.2 (Fi_change fun ω h1 h2 => ?_)) hi.le
      rw [mem_ofPred_eq, Fi_of_not _ h1]; exact h2
    · filter_upwards [hP] with i hi
      rw [← add_div]
      refine div_le_div_of_nonneg_right (Fi_change fun ω h1 h2 => ?_) hi.le
      rw [mem_ofPred_eq, Fi_of_not _ h1] at h2; exact h2
  have h4 := h3.div (positive_ratio hD h) one_ne_zero
  rw [div_one] at h4
  refine h4.congr' ?_
  filter_upwards [hP] with i hi
  exact div_div_div_cancel_right₀ hi.ne' _ _

/-! ### Moments -/

lemma Fi_pow_le {n m : ℕ} {p : ℝ} (hp : 0 < p) (ω : Steps) :
    (Fi n m ω : ℝ) ^ p ≤ (F n m ω : ℝ) ^ p + if loc n ω = 1 then (R n m ω : ℝ) ^ p else 0 := by
  by_cases h : loc n ω = 1
  · rw [ite_eq_left h]
    have h1 : (Fi n m ω : ℝ) ^ p ≤ (R n m ω : ℝ) ^ p :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast Fi_le_R n m ω) hp.le
    have : 0 ≤ (F n m ω : ℝ) ^ p := by positivity
    linarith
  · rw [ite_eq_right h, add_zero, Fi_of_not _ ((new_iff n ω).not.2 h)]

lemma int_triple (n m : ℕ) (f : ℕ → ℕ → ℕ → ℝ) : Integrable (fun ω => f (R n m ω) (F n m ω) (loc n ω)) W := by
  have : Dep (n + m) fun ω => f (R n m ω) (F n m ω) (loc n ω) := fun ω ω' h => by
    beta_reduce
    rw [dep_R n m ω ω' h, dep_F n m ω ω' h, (dep_loc n).mono (Nat.le_add_right n m) ω ω' h]
  exact this.integrable

lemma int_Fi (n m : ℕ) (f : ℕ → ℕ → ℝ) : Integrable (fun ω => f (R n m ω) (Fi n m ω)) W := by
  have : Dep (n + m) fun ω => f (R n m ω) (Fi n m ω) := fun ω ω' h => by
    beta_reduce; rw [dep_R n m ω ω' h, dep_Fi n m ω ω' h]
  exact this.integrable

/-- `I_n` is independent of `R`. -/
lemma new_range (n m : ℕ) (p : ℝ) : ∫ ω, (if loc n ω = 1 then (R n m ω : ℝ) ^ p else 0) ∂W =
    bb n * ∫ η, ((rng m η).card : ℝ) ^ p ∂W := by
  rw [integral_pair n m fun ρ _ k => if k = 1 then (ρ : ℝ) ^ p else 0, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun η => ?_)
  have h1 : (fun ω => if ell n ω = 1 then ((rng m η).card : ℝ) ^ p else 0) =
      {ω | ell n ω = 1}.indicator fun _ => ((rng m η).card : ℝ) ^ p := by
    ext ω; simp [indicator_apply]
  beta_reduce
  rw [h1, integral_indicator_const _ ((dep_ell n).comp fun k => k = 1).measurableSet, smul_eq_mul]
  congr 1
  rw [← Pr_new, show {ω | New n ω} = {ω | loc n ω = 1} from Set.ext fun ω => new_iff n ω]
  exact (Pr_loc n fun k => k = 1).symm

/-- Equation (12), first part, for `F + I_n`. -/
theorem frac_moment_incl [l.IsCountablyGenerated] (hD : DPRZ) (h : Win l n m) {p : ℝ} (hp : 0 < p) :
    Tendsto (fun i => (∫ ω, ((Fi (n i) (m i) ω : ℝ) / R (n i) (m i) ω) ^ p ∂W) /
      (Real.log (m i) / (p * Real.log (n i)))) l (𝓝 1) := by
  have h1 := frac_moment hD h hp
  have h2 := h1.add ((bb_ratio h).const_mul p)
  rw [mul_zero, add_zero] at h2
  have hR : ∀ i ω, (0 : ℝ) < R (n i) (m i) ω := fun i ω => by exact_mod_cast R_pos _ _ _
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2 ?_ ?_
  · filter_upwards [h.L_top.eventually_gt_atTop 0, h.H_top.eventually_gt_atTop 0] with i h3 h4
    refine div_le_div_of_nonneg_right (integral_mono (int_triple (n i) (m i) fun ρ f _ => ((f : ℝ) / ρ) ^ p)
      (int_Fi (n i) (m i) fun ρ f => ((f : ℝ) / ρ) ^ p) fun ω => ?_) (by positivity)
    exact Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right (by exact_mod_cast F_le_Fi _ _ _) (hR i ω).le) hp.le
  · filter_upwards [h.L_top.eventually_gt_atTop 0, h.H_top.eventually_gt_atTop 0] with i h3 h4
    have h5 : ∫ ω, ((Fi (n i) (m i) ω : ℝ) / R (n i) (m i) ω) ^ p ∂W ≤
        ∫ ω, (((F (n i) (m i) ω : ℝ) / R (n i) (m i) ω) ^ p + if loc (n i) ω = 1 then (1 : ℝ) else 0) ∂W := by
      refine integral_mono (int_Fi (n i) (m i) fun ρ f => ((f : ℝ) / ρ) ^ p)
        (int_triple (n i) (m i) fun ρ f k => ((f : ℝ) / ρ) ^ p + if k = 1 then (1 : ℝ) else 0) fun ω => ?_
      have h6 := div_le_div_of_nonneg_right (Fi_pow_le (n := n i) (m := m i) hp ω)
        (show (0 : ℝ) ≤ (R (n i) (m i) ω : ℝ) ^ p by positivity)
      beta_reduce
      rw [Real.div_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), Real.div_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
      refine h6.trans (le_of_eq ?_)
      have h7 : (R (n i) (m i) ω : ℝ) ^ p ≠ 0 := (Real.rpow_pos_of_pos (hR i ω) p).ne'
      rw [add_div]
      split_ifs
      · rw [div_self h7]
      · rw [zero_div]
    rw [integral_add (int_triple (n i) (m i) fun ρ f _ => ((f : ℝ) / ρ) ^ p)
      (int_triple (n i) (m i) fun _ _ k => if k = 1 then (1 : ℝ) else 0)] at h5
    have h8 := new_range (n i) (m i) 0
    simp only [Real.rpow_zero, integral_const, probReal_univ, smul_eq_mul, mul_one] at h8
    rw [h8] at h5
    refine (div_le_div_of_nonneg_right h5 (by positivity)).trans (le_of_eq ?_)
    field_simp

/-- Equation (12), second part, for `F + I_n`. -/
theorem count_moment_incl [l.IsCountablyGenerated] (hD : DPRZ) (h : Win l n m) {p : ℝ} (hp : 0 < p) :
    Tendsto (fun i => (∫ ω, (Fi (n i) (m i) ω : ℝ) ^ p ∂W) /
      ((π * m i / Real.log (m i)) ^ p * (Real.log (m i) / (p * Real.log (n i))))) l (𝓝 1) := by
  have h1 := count_moment hD h hp
  have h2 := h1.add (((bb_ratio h).const_mul p).mul ((nrm_lim h.m_top hp).add_const 1))
  rw [mul_zero, zero_mul, add_zero] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2 ?_ ?_
  · filter_upwards [h.L_top.eventually_gt_atTop 0, h.H_top.eventually_gt_atTop 0] with i h3 h4
    refine div_le_div_of_nonneg_right (integral_mono (int_triple (n i) (m i) fun _ f _ => (f : ℝ) ^ p)
      (int_Fi (n i) (m i) fun _ f => (f : ℝ) ^ p) fun ω => ?_) (by positivity)
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast F_le_Fi _ _ _) hp.le
  · filter_upwards [h.L_top.eventually_gt_atTop 0, h.H_top.eventually_gt_atTop 0,
      h.m_top.eventually_gt_atTop 0] with i h3 h4 h5
    have hm0 : (0 : ℝ) < m i := by exact_mod_cast h5
    have h6 := integral_mono (int_Fi (n i) (m i) fun _ f => (f : ℝ) ^ p)
      (int_triple (n i) (m i) fun ρ f k => (f : ℝ) ^ p + if k = 1 then (ρ : ℝ) ^ p else 0) (Fi_pow_le hp)
    rw [integral_add (int_triple (n i) (m i) fun _ f _ => (f : ℝ) ^ p)
      (int_triple (n i) (m i) fun ρ _ k => if k = 1 then (ρ : ℝ) ^ p else 0), new_range] at h6
    set q := (π * m i / Real.log (m i)) ^ p with hq
    have hq0 : 0 < q := by positivity
    have h7 : ∫ η, ((rng (m i) η).card : ℝ) ^ p ∂W ≤
        q * (∫ η, |nrm (m i) (rng (m i) η) ^ p - 1| ∂W + 1) := by
      have h8 : ∫ η, |nrm (m i) (rng (m i) η) ^ p - 1| ∂W + 1 =
          ∫ η, (|nrm (m i) (rng (m i) η) ^ p - 1| + 1) ∂W := by
        rw [integral_add (int_rng (m i) fun V => |nrm (m i) V ^ p - 1|) (integrable_const _)]; simp
      rw [h8, ← integral_const_mul]
      refine integral_mono (int_rng (m i) fun V => (V.card : ℝ) ^ p)
        (int_rng (m i) fun V => q * (|nrm (m i) V ^ p - 1| + 1)) fun η => ?_
      have h9 : ((rng (m i) η).card : ℝ) ^ p = q * nrm (m i) (rng (m i) η) ^ p := by
        rw [hq, ← Real.mul_rpow (by positivity) (nrm_nonneg _ _)]
        congr 1; unfold nrm; field_simp
      beta_reduce
      rw [h9]
      exact mul_le_mul_of_nonneg_left (by linarith [le_abs_self (nrm (m i) (rng (m i) η) ^ p - 1)]) hq0.le
    have h10 := h6.trans (add_le_add_right (mul_le_mul_of_nonneg_left h7 (bb_nonneg (n i))) _)
    refine (div_le_div_of_nonneg_right h10 (by positivity)).trans (le_of_eq ?_)
    rw [add_div]; congr 1
    field_simp

end PlanarShortWindows
