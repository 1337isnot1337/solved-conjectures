import Conjectures.PartialCubeProfiles.Pois
import Conjectures.PartialCubeProfiles.Mom
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! # The spatial averages of all finite patterns of visit counts -/

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal Topology NNReal

namespace PartialCubeProfiles

variable {d : ℕ}

/-- The numbers of visits to the sites `z + x + u`, `u ∈ K`, at the times `i+1, …, i+N`. -/
def pcnt (K : Finset (Site d)) (z : Site d) (ω : Steps d) (i N : ℕ) (x : Site d) (u : K) : ℕ :=
  ((Finset.Ioc i (i + N)).filter fun j => pos ω j = z + x + u).card

/-- The product of the factors in terms of the counts. -/
lemma prod_pcnt {w : Site d → ℝ} {K : Finset (Site d)} (h : IsPat w K) (z : Site d) (ω : Steps d) (i N : ℕ) (x : Site d) :
    ∏ j ∈ Finset.Ioc i (i + N), w (pos ω j - z - x) = ∏ u : K, w u ^ pcnt K z ω i N x u := by
  classical
  have e2 : ∏ t ∈ Finset.Ioc i (i + N), w (pos ω t - z - x) = ∏ t ∈ (Finset.Ioc i (i + N)).filter (fun t => pos ω t - z - x ∈ K), w (pos ω t - z - x) := by
    rw [Finset.prod_filter]
    refine Finset.prod_congr rfl fun t _ => ?_
    split_ifs with hK
    · rfl
    · exact h.off _ hK
  rw [e2, ← Finset.prod_fiberwise_of_maps_to (t := K) (g := fun t => pos ω t - z - x) fun t ht => (Finset.mem_filter.1 ht).2, ← Finset.prod_coe_sort K]
  refine Finset.prod_congr rfl fun u _ => ?_
  have e0 : ∀ t, pos ω t - z - x = u ↔ pos ω t = z + x + u := fun t => by rw [sub_sub, sub_eq_iff_eq_add']
  have e3 : ((Finset.Ioc i (i + N)).filter fun t => pos ω t - z - x ∈ K).filter (fun t => pos ω t - z - x = u) = (Finset.Ioc i (i + N)).filter fun j => pos ω j = z + x + u := by
    ext t; simp only [Finset.mem_filter, e0]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, by rw [(e0 t).2 h.2]; exact u.2⟩, h.2⟩⟩
  rw [e3, Finset.prod_congr rfl (g := fun _ => w u) fun t ht => by rw [(e0 t).2 (Finset.mem_filter.1 ht).2], Finset.prod_const, pcnt]

/-- The pattern with the values `k u` on `K`. -/
noncomputable def kPat (K : Finset (Site d)) (k : K → ℕ) : Pat d := by
  classical
  exact Finsupp.onFinset K (fun u => if h : u ∈ K then (((k ⟨u, h⟩ : ℕ) : ℚ≥0) : WithTop ℚ≥0) else 0) fun u hu => by
    by_contra h; exact hu (by simp [h])

lemma kPat_supp (K : Finset (Site d)) (k : K → ℕ) : (kPat K k).support ⊆ K := by classical exact Finsupp.support_onFinset_subset

lemma kPat_wt (K : Finset (Site d)) (k : K → ℕ) (u : K) : wt (kPat K k) u = Real.exp (-(k u : ℝ)) := by
  simp only [wt, kPat, Finsupp.onFinset_apply, u.2, dite_true]
  change Real.exp (-(((k u : ℕ) : ℚ≥0) : ℝ)) = _
  simp

/-- Riemann sums over the scaled lattice. -/
lemma grid_lim {φ : Eu d → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Tendsto (fun r : ℝ => (∑' x : Site d, φ (r⁻¹ • emb x)) / r ^ d) atTop (𝓝 (∫ y, φ y)) := by
  obtain ⟨H₀, hH₀⟩ := hc.isCompact.isBounded.subset_ball 0
  set H := max H₀ 0
  have hH : 0 ≤ H := le_max_right _ _
  have hz : ∀ y, φ y ≠ 0 → ‖y‖ ≤ H := fun y hy => (mem_ball_zero_iff.1 (hH₀ (subset_tsupport _ hy))).le.trans (le_max_left _ _)
  set V := volume.real (Metric.ball (0 : Eu d) (d * (H + 1 + 1) + 1))
  have hV : 0 ≤ V := measureReal_nonneg
  rw [Metric.tendsto_nhds]
  intro ε hε
  have huc := Metric.uniformContinuous_iff.1 (hc.uniformContinuous_of_continuous hφ)
  obtain ⟨η, hη, hη2⟩ := huc (ε / (2 * (V + 1))) (by positivity)
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  filter_upwards [eventually_ge_atTop 1, eventually_gt_atTop ((d + 1) / η)] with r h1 h2
  have hr : 0 < r := by linarith
  set δ := r⁻¹
  have hδ : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := inv_le_one_of_one_le₀ h1
  set G := gridB d δ (H + 1)
  have e1 : ∫ y, φ y = ∑ β ∈ G, ∫ y in Box δ β, φ y := by
    rw [grid_sum hδ (hφ.integrable_of_hasCompactSupport hc).integrableOn]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_).symm
    by_contra hne
    exact hy (mem_biUnion (bxE_mem_gridB hδ hδ1 (hz y hne)) ((mem_Box hδ).2 rfl))
  have e2 : ∑' x : Site d, φ (δ • emb x) = ∑ x ∈ G, φ (δ • emb x) := tsum_eq_sum fun x hx => by
    by_contra hne
    have := bxE_mem_gridB hδ hδ1 (hz _ hne)
    rw [(mem_Box hδ).1 (corner_mem hδ x)] at this; exact hx this
  have hvol : ∀ β : Site d, volume.real (Box δ β) = δ ^ d := fun β => by rw [Measure.real, Box_vol hδ, ENNReal.toReal_ofReal (by positivity)]
  have e3 : ∀ β : Site d, |δ ^ d * φ (δ • emb β) - ∫ y in Box δ β, φ y| ≤ ε / (2 * (V + 1)) * δ ^ d := fun β => by
    have hf : volume (Box δ β) < ∞ := by rw [Box_vol hδ]; exact ENNReal.ofReal_lt_top
    have a1 : δ ^ d * φ (δ • emb β) = ∫ y in Box δ β, φ (δ • emb β) := by rw [setIntegral_const, hvol, smul_eq_mul]
    rw [a1, ← integral_sub (integrableOn_const hf.ne) (hφ.integrable_of_hasCompactSupport hc).integrableOn, ← Real.norm_eq_abs, ← hvol β]
    refine norm_setIntegral_le_of_norm_le_const hf fun y hy => ?_
    have a2 : dist (δ • emb β) y < η := by
      rw [dist_eq_norm]
      refine (norm_le_of_coord hδ.le fun i => Box_diam hy (corner_mem hδ β) i).trans_lt ?_
      rw [div_lt_iff₀ hη] at h2
      simp only [δ]; rw [← div_eq_mul_inv, div_lt_iff₀ hr]; linarith
    exact (hη2 a2).le
  have e4 : (G.card : ℝ) * δ ^ d ≤ V := by
    have a1 : IntegrableOn (fun _ : Eu d => (1 : ℝ)) (gridU d δ (H + 1)) := integrableOn_const (ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono (gridU_sub hδ hδ1 (by linarith))))
    have a2 := grid_sum hδ a1
    simp only [setIntegral_const, smul_eq_mul, mul_one, hvol, Finset.sum_const, nsmul_eq_mul] at a2
    rw [a2]
    exact measureReal_mono (gridU_sub hδ hδ1 (by linarith)) measure_ball_lt_top.ne
  rw [Real.dist_eq, e1, e2, div_eq_mul_inv, ← inv_pow, mul_comm, Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc _ ≤ ∑ β ∈ G, ε / (2 * (V + 1)) * δ ^ d := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun β _ => e3 β)
    _ = ε / (2 * (V + 1)) * (G.card * δ ^ d) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ ε / (2 * (V + 1)) * V := mul_le_mul_of_nonneg_left e4 (by positivity)
    _ < ε := by rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith

variable [NeZero d]

lemma ilc_meas (K : Finset (Site d)) : Measurable (ilc K) := by
  refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
  have e : (fun w => ilc K w A) = fun w => ENNReal.ofReal (Real.exp (-(w * (wlk K).real univ))) *
      ∑' n : ℕ, ENNReal.ofReal (w ^ n / n.factorial) * ((Measure.pi fun _ : Fin n => wlk K).map fun N => ∑ i, N i) A := by
    funext w; rw [ilc, Measure.smul_apply, Measure.sum_apply _ hA]; rfl
  rw [e]
  refine Measurable.mul (by fun_prop) (Measurable.tsum fun n => Measurable.mul_const (by fun_prop) _)

/-- The mean of a bounded function of the counts at the level `h(y)²`. -/
noncomputable def lev (K : Finset (Site d)) (h : Eu d → ℝ) (f : (K → ℕ) → ℝ) (y : Eu d) : ℝ := ∫ N, f N ∂(ilc K (h y ^ 2))

/-- The local laws as a kernel. -/
noncomputable def levK (K : Finset (Site d)) {h : Eu d → ℝ} (hm : Measurable h) : Kernel (Eu d) (K → ℕ) :=
  ⟨fun y => ilc K (h y ^ 2), (ilc_meas K).comp (hm.pow_const 2)⟩

instance (K : Finset (Site d)) {h : Eu d → ℝ} (hm : Measurable h) : IsMarkovKernel (levK K hm) := ⟨fun y => ilc_prob K (sq_nonneg (h y))⟩

lemma lev_meas (K : Finset (Site d)) {h : Eu d → ℝ} (hm : Measurable h) (f : (K → ℕ) → ℝ) : StronglyMeasurable (lev K h f) :=
  (Measurable.of_discrete (f := f)).stronglyMeasurable.integral_kernel (κ := levK K hm)

lemma lev_bdd (K : Finset (Site d)) (h : Eu d → ℝ) {f : (K → ℕ) → ℝ} {C : ℝ} (hf : ∀ N, |f N| ≤ C) (y : Eu d) : |lev K h f y| ≤ C := by
  have := ilc_prob K (sq_nonneg (h y))
  have h1 := int_bound (m := ilc K (h y ^ 2)) hf
  rwa [probReal_univ, mul_one] at h1

/-- The pattern limit for a nonnegative test. -/
lemma patt_nonneg (hd : 3 ≤ d) {ι : Type*} {L : Filter ι} {r : ι → ℝ} (hr : Tendsto r L atTop) {z : ι → Site d} {ω : ι → Steps d} {i N : ι → ℕ}
    {h : Eu d → ℝ} (hm : Measurable h) (hlim : Tendsto (fun a => gam (r a) (z a) (ω a) (i a) (N a)) L (𝓝 (prof h)))
    (K : Finset (Site d)) {f : (K → ℕ) → ℝ} {C : ℝ} (hf : ∀ N, |f N| ≤ C) {φ : Eu d → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ) (h0 : ∀ y, 0 ≤ φ y) :
    Tendsto (fun a => (∑' x : Site d, φ ((r a)⁻¹ • emb x) * f (pcnt K (z a) (ω a) (i a) (N a) x)) / r a ^ d) L (𝓝 (∫ y, φ y * lev K h f y)) := by
  obtain ⟨H, hH⟩ := hc.isCompact.isBounded.subset_ball 0
  let G : ι → Finset (Site d) := fun a => gridB d 1 (r a * H)
  have hG : ∀ a, 0 < r a → ∀ x ∉ G a, φ ((r a)⁻¹ • emb x) = 0 := fun a ha x hx => by
    by_contra hne
    have h1 := mem_ball_zero_iff.1 (hH (subset_tsupport _ hne))
    rw [norm_smul, norm_inv, Real.norm_of_nonneg ha.le, inv_mul_lt_iff₀ ha] at h1
    exact hx (mem_gridB_one h1.le)
  let m : ι → Measure (K → ℕ) := fun a => ∑ x ∈ G a, ENNReal.ofReal (φ ((r a)⁻¹ • emb x) / r a ^ d) • Measure.dirac (pcnt K (z a) (ω a) (i a) (N a) x)
  have hmf : ∀ a, IsFiniteMeasure (m a) := fun a => ⟨by
    simp only [m]; rw [Measure.finsetSum_apply]
    refine ENNReal.sum_lt_top.2 fun x _ => ?_
    rw [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]; exact ENNReal.ofReal_lt_top⟩
  have hmi : ∀ a, 0 < r a → ∀ g : (K → ℕ) → ℝ, ∫ n, g n ∂(m a) = (∑' x : Site d, φ ((r a)⁻¹ • emb x) * g (pcnt K (z a) (ω a) (i a) (N a) x)) / r a ^ d := fun a ha g => by
    simp only [m]
    rw [integral_finsetSum_measure fun x _ => (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top, tsum_eq_sum (s := G a) fun x hx => by rw [hG a ha x hx, zero_mul], Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (by have := h0 ((r a)⁻¹ • emb x); positivity), smul_eq_mul]; ring
  let μ : Measure (Eu d) := volume.withDensity fun y => ENNReal.ofReal (φ y)
  have hφi := hφ.integrable_of_hasCompactSupport hc (μ := volume)
  have hμf : IsFiniteMeasure μ := isFiniteMeasure_withDensity_ofReal hφi.2
  let m₀ : Measure (K → ℕ) := (μ ⊗ₘ levK K hm).map Prod.snd
  have hm₀ : IsFiniteMeasure m₀ := by simp only [m₀]; infer_instance
  have hm₀i : ∀ (g : (K → ℕ) → ℝ) (C : ℝ), (∀ n, |g n| ≤ C) → ∫ n, g n ∂m₀ = ∫ y, φ y * lev K h g y := fun g C hg => by
    have hgm : Measurable g := Measurable.of_discrete
    simp only [m₀]
    rw [integral_map measurable_snd.aemeasurable hgm.aestronglyMeasurable, Measure.integral_compProd (f := fun p : Eu d × (K → ℕ) => g p.2)
      ((integrable_const C).mono' (hgm.comp measurable_snd).aestronglyMeasurable (ae_of_all _ fun p => hg p.2))]
    simp only [μ]
    rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    beta_reduce
    rw [ENNReal.toReal_ofReal (h0 y), smul_eq_mul]; rfl
  rw [← hm₀i f C hf]
  refine (gen_lim m m₀ (fun k => ?_) hf).congr' ((hr.eventually_gt_atTop 0).mono fun a ha => hmi a ha f)
  have hg1 : ∀ n, |gen k n| ≤ 1 := fun n => by
    have h1 : 0 ≤ gen k n := Finset.prod_nonneg fun u _ => by positivity
    rw [abs_of_nonneg h1]
    exact Finset.prod_le_one₀ (fun u _ => by positivity) fun u _ => pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.2 (by simp))
  rw [hm₀i _ 1 hg1]
  have hp : IsPat (wt (kPat K k)) K := ⟨(wt_pat _).nonneg, (wt_pat _).le_one, fun u hu => (wt_pat _).off u fun h => hu (kPat_supp K k h)⟩
  have hgen : ∀ n : K → ℕ, gen k n = ∏ u : K, wt (kPat K k) u ^ n u := fun n => Finset.prod_congr rfl fun u _ => by rw [kPat_wt]
  have l1 := (grid_lim hφ hc).comp hr
  have l2 := (tendsto_pi_nhds.1 hlim) (some (kPat K k), ⟨φ, hφ, hc⟩)
  have hinti : Integrable fun y => φ y * (1 - Real.exp (-(cap (kPat K k) * h y ^ 2))) := by
    refine hφi.norm.mono' (hφ.measurable.mul (measurable_const.sub (Real.measurable_exp.comp ((hm.pow_const 2).const_mul _).neg))).aestronglyMeasurable (ae_of_all _ fun y => ?_)
    have h1 : 0 ≤ cap (kPat K k) * h y ^ 2 := mul_nonneg (cap_nonneg _) (sq_nonneg _)
    have h2 := Real.exp_le_one_iff.2 (neg_nonpos.2 h1)
    have h3 := Real.exp_pos (-(cap (kPat K k) * h y ^ 2))
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (by rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith)
  have e0 : ∫ y, φ y * lev K h (gen k) y = (∫ y, φ y) - prof h (some (kPat K k), ⟨φ, hφ, hc⟩) := by
    change _ = (∫ y, φ y) - ∫ y, φ y * (1 - Real.exp (-(cap (kPat K k) * h y ^ 2)))
    rw [← integral_sub hφi hinti]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    have h1 : lev K h (gen k) y = Real.exp (-(h y ^ 2 * cap (kPat K k))) := by
      rw [lev, ← ilc_laplace hd (kPat K k) (kPat_supp K k) (sq_nonneg (h y))]
      exact integral_congr_ae (ae_of_all _ hgen)
    beta_reduce
    rw [h1, mul_comm (h y ^ 2)]; ring
  rw [e0]
  refine (l1.sub l2).congr' ((hr.eventually_gt_atTop 0).mono fun a ha => ?_)
  refine Eq.trans ?_ (hmi a ha _).symm
  simp only [Function.comp, gam]
  rw [← sub_div]; congr 1
  have s1 : ∀ g : Site d → ℝ, ∑' x, φ ((r a)⁻¹ • emb x) * g x = ∑ x ∈ G a, φ ((r a)⁻¹ • emb x) * g x := fun g => tsum_eq_sum fun x hx => by rw [hG a ha x hx, zero_mul]
  have s0 : ∑' x, φ ((r a)⁻¹ • emb x) = ∑ x ∈ G a, φ ((r a)⁻¹ • emb x) := tsum_eq_sum fun x hx => hG a ha x hx
  rw [s0, s1, s1, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [hgen, prod_pcnt hp]; ring

/-- **The spatial averages of every finite pattern of counts.** If the statistics of intervals converge to those of the profile `h`, then the average over the
positions `x / r` with the weight `φ` of any bounded function `f` of the visit counts at the sites `z + x + u`, `u ∈ K`, converges to
`∫ φ(y) E f(N_y) dy`, where `N_y` has the law of the visits to `K` of random interlacements at level `h(y)²`. -/
theorem patt_lim (hd : 3 ≤ d) {ι : Type*} {L : Filter ι} {r : ι → ℝ} (hr : Tendsto r L atTop) {z : ι → Site d} {ω : ι → Steps d} {i N : ι → ℕ}
    {h : Eu d → ℝ} (hm : Measurable h) (hlim : Tendsto (fun a => gam (r a) (z a) (ω a) (i a) (N a)) L (𝓝 (prof h)))
    (K : Finset (Site d)) {f : (K → ℕ) → ℝ} {C : ℝ} (hf : ∀ N, |f N| ≤ C) {φ : Eu d → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Tendsto (fun a => (∑' x : Site d, φ ((r a)⁻¹ • emb x) * f (pcnt K (z a) (ω a) (i a) (N a) x)) / r a ^ d) L
      (𝓝 (∫ y, φ y * ∫ n, f n ∂(ilc K (h y ^ 2)))) := by
  have p1 : Continuous fun y => max (φ y) 0 := hφ.max continuous_const
  have p2 : Continuous fun y => max (-φ y) 0 := hφ.neg.max continuous_const
  have q1 : HasCompactSupport fun y => max (φ y) 0 := hc.comp_left (g := fun t => max t 0) (by simp)
  have q2 : HasCompactSupport fun y => max (-φ y) 0 := hc.comp_left (g := fun t => max (-t) 0) (by simp)
  have l := (patt_nonneg hd hr hm hlim K hf p1 q1 fun _ => le_max_right _ _).sub (patt_nonneg hd hr hm hlim K hf p2 q2 fun _ => le_max_right _ _)
  have e0 : ∀ t : ℝ, max t 0 - max (-t) 0 = t := fun t => by
    rcases le_total t 0 with ht | ht
    · rw [max_eq_right ht, max_eq_left (by linarith)]; ring
    · rw [max_eq_left ht, max_eq_right (by linarith)]; ring
  have hi : ∀ {ψ : Eu d → ℝ}, Continuous ψ → HasCompactSupport ψ → Integrable fun y => ψ y * lev K h f y := fun {ψ} h1 h2 =>
    (h1.integrable_of_hasCompactSupport h2).mul_bdd (c := C) (lev_meas K hm f).aestronglyMeasurable (ae_of_all _ (lev_bdd K h hf))
  have e1 : (∫ y, max (φ y) 0 * lev K h f y) - ∫ y, max (-φ y) 0 * lev K h f y = ∫ y, φ y * lev K h f y := by
    rw [← integral_sub (hi p1 q1) (hi p2 q2)]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    beta_reduce
    rw [← sub_mul, e0]
  rw [e1] at l
  refine l.congr' ((hr.eventually_gt_atTop 0).mono fun a ha => ?_)
  rw [← sub_div]; congr 1
  have hs : ∀ {ψ : Eu d → ℝ}, HasCompactSupport ψ → Summable fun x : Site d => ψ ((r a)⁻¹ • emb x) * f (pcnt K (z a) (ω a) (i a) (N a) x) := fun h => summ_sites ha h _
  rw [← (hs q1).tsum_sub (hs q2)]
  exact tsum_congr fun x => by rw [← sub_mul, e0]

end PartialCubeProfiles
