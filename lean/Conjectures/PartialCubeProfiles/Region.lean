import Conjectures.PartialCubeProfiles.Patt
import Conjectures.PartialCubeProfiles.Max
import Mathlib.Topology.UrysohnsLemma

/-! # Count patterns in bounded regions with null boundary -/

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal Topology NNReal

namespace PartialCubeProfiles

variable {d : ℕ}

/-- A bounded set with null boundary lies between two continuous functions with nearly the same integral. -/
lemma sandwich {S : Set (Eu d)} (hS : Bornology.IsBounded S) (hf : volume (frontier S) = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ ψ : Eu d → ℝ, Continuous φ ∧ HasCompactSupport φ ∧ Continuous ψ ∧ HasCompactSupport ψ ∧
      (∀ y, φ y ≤ S.indicator (fun _ => 1) y) ∧ (∀ y, S.indicator (fun _ => 1) y ≤ ψ y) ∧ ∫ y, (ψ y - φ y) ≤ 2 * ε := by
  have hc : IsCompact (closure S) := hS.isCompact_closure
  have e0 : ENNReal.ofReal ε ≠ 0 := by simpa using hε
  have hI : volume (interior S) ≠ ∞ := ne_top_of_le_ne_top (hc.measure_lt_top (μ := volume)).ne (measure_mono (interior_subset.trans subset_closure))
  obtain ⟨K, hK1, hK2, hK3⟩ := isOpen_interior.measurableSet.exists_isCompact_sdiff_lt hI e0
  obtain ⟨U, hU1, hU2, hU3⟩ := (closure S).exists_isOpen_lt_add (hc.measure_lt_top (μ := volume)).ne e0
  have hU4 : volume (U \ closure S) < ENNReal.ofReal ε := measure_sdiff_lt_of_lt_add isClosed_closure.nullMeasurableSet hU1 (hc.measure_lt_top (μ := volume)).ne hU3
  obtain ⟨φ, a1, a2, a3, a4⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen hK2 isOpen_interior hK1
  obtain ⟨ψ, b1, b2, b3, b4⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen hc hU2 hU1
  have z1 : ∀ y ∉ interior S, φ y = 0 := fun y hy => by by_contra h; exact hy (a3 (subset_tsupport _ h))
  have z2 : ∀ y ∉ U, ψ y = 0 := fun y hy => by by_contra h; exact hy (b3 (subset_tsupport _ h))
  refine ⟨φ, ψ, φ.continuous, a2, ψ.continuous, b2, fun y => ?_, fun y => ?_, ?_⟩
  · by_cases hy : y ∈ S
    · rw [indicator_of_mem hy]; exact (a4 y).2
    · rw [indicator_of_notMem hy, z1 y fun h => hy (interior_subset h)]
  · by_cases hy : y ∈ S
    · rw [indicator_of_mem hy, b1 (subset_closure hy)]; rfl
    · rw [indicator_of_notMem hy]; exact (b4 y).1
  · have hv : volume (U \ K) ≤ ENNReal.ofReal (2 * ε) := by
      have : U \ K ⊆ (U \ closure S) ∪ frontier S ∪ (interior S \ K) := fun y hy => by
        by_cases h1 : y ∈ closure S
        · by_cases h2 : y ∈ interior S
          · exact Or.inr ⟨h2, hy.2⟩
          · exact Or.inl (Or.inr ⟨h1, h2⟩)
        · exact Or.inl (Or.inl ⟨hy.1, h1⟩)
      calc _ ≤ volume (U \ closure S) + volume (frontier S) + volume (interior S \ K) :=
            (measure_mono this).trans ((measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _))
        _ ≤ ENNReal.ofReal ε + 0 + ENNReal.ofReal ε := by rw [hf]; gcongr
        _ = _ := by rw [add_zero, ← ENNReal.ofReal_add hε.le hε.le, two_mul]
    have hm : MeasurableSet (U \ K) := hU2.measurableSet.diff hK2.measurableSet
    have hle : ∀ y, ψ y - φ y ≤ (U \ K).indicator (fun _ => (1 : ℝ)) y := fun y => by
      by_cases hy : y ∈ U \ K
      · rw [indicator_of_mem hy]; linarith [(a4 y).1, (b4 y).2]
      · rw [indicator_of_notMem hy]
        by_cases hu : y ∈ U
        · have hk : y ∈ K := by by_contra h; exact hy ⟨hu, h⟩
          rw [a1 hk]; have := (b4 y).2; simp only [Pi.one_apply]; linarith
        · rw [z2 y hu]; linarith [(a4 y).1]
    have hfin : volume (U \ K) ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hv
    calc _ ≤ ∫ y, (U \ K).indicator (fun _ => (1 : ℝ)) y := integral_mono ((ψ.continuous.integrable_of_hasCompactSupport b2).sub (φ.continuous.integrable_of_hasCompactSupport a2))
          ((integrable_indicator_iff hm).2 (integrableOn_const hfin)) hle
      _ = volume.real (U \ K) := by rw [integral_indicator hm]; simp [Measure.real]
      _ ≤ 2 * ε := ENNReal.toReal_le_of_le_ofReal (by positivity) hv

variable [NeZero d]

/-- **All finite count patterns in a bounded region with null boundary**, inside or outside a cube. -/
theorem region_lim (hd : 3 ≤ d) {ι : Type*} {L : Filter ι} {r : ι → ℝ} (hr : Tendsto r L atTop) {z : ι → Site d} {ω : ι → Steps d} {i N : ι → ℕ}
    {h : Eu d → ℝ} (hm : Measurable h) (hlim : Tendsto (fun a => gam (r a) (z a) (ω a) (i a) (N a)) L (𝓝 (prof h)))
    (K : Finset (Site d)) {f : (K → ℕ) → ℝ} {C : ℝ} (hf : ∀ N, |f N| ≤ C) {S : Set (Eu d)} (hS : Bornology.IsBounded S) (hfr : volume (frontier S) = 0) :
    Tendsto (fun a => (∑' x : Site d, S.indicator (fun _ => 1) ((r a)⁻¹ • emb x) * f (pcnt K (z a) (ω a) (i a) (N a) x)) / r a ^ d) L
      (𝓝 (∫ y in S, ∫ n, f n ∂(ilc K (h y ^ 2)))) := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (hf 0)
  have hSm : NullMeasurableSet S := by
    have h1 : S =ᵐ[volume] interior S := by
      refine (ae_le_set.2 (measure_mono_null (fun y hy => ?_) hfr)).antisymm interior_subset.eventuallyLE
      exact ⟨subset_closure hy.1, hy.2⟩
    exact isOpen_interior.measurableSet.nullMeasurableSet.congr h1.symm
  have hSf : volume S ≠ ∞ := hS.measure_lt_top.ne
  have hl : AEStronglyMeasurable (lev K h f) volume := (lev_meas K hm f).aestronglyMeasurable
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨φ, ψ, p1, p2, q1, q2, hφ, hψ, hi⟩ := sandwich hS hfr (show 0 < ε / (8 * (C + 1)) by positivity)
  have l1 := patt_lim hd hr hm hlim K hf p1 p2
  have l2 := ((grid_lim q1 q2).comp hr).sub ((grid_lim p1 p2).comp hr)
  have iφ := p1.integrable_of_hasCompactSupport p2 (μ := volume)
  have iψ := q1.integrable_of_hasCompactSupport q2 (μ := volume)
  rw [← integral_sub iψ iφ] at l2
  have hb : C * (2 * (ε / (8 * (C + 1)))) ≤ ε / 4 := by
    rw [show C * (2 * (ε / (8 * (C + 1)))) = ε / 4 * (C / (C + 1)) by field_simp; ring]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (by linarith))
  have hb2 : C * (ε / (4 * (C + 1))) ≤ ε / 4 := by
    rw [show C * (ε / (4 * (C + 1))) = ε / 4 * (C / (C + 1)) by field_simp]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (by linarith))
  -- the error of the limit
  have e1 : |(∫ y in S, lev K h f y) - ∫ y, φ y * lev K h f y| ≤ ε / 4 := by
    have i1 : Integrable fun y => S.indicator (fun _ => (1 : ℝ)) y * lev K h f y :=
      ((integrable_indicator_iff₀ hSm).2 (integrableOn_const hSf)).mul_bdd (c := C) hl (ae_of_all _ (lev_bdd K h hf))
    have i2 : Integrable fun y => φ y * lev K h f y := iφ.mul_bdd (c := C) hl (ae_of_all _ (lev_bdd K h hf))
    have e2 : ∫ y in S, lev K h f y = ∫ y, S.indicator (fun _ => (1 : ℝ)) y * lev K h f y := by
      rw [← integral_indicator₀ hSm]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      by_cases hy : y ∈ S <;> simp [hy]
    rw [e2, ← integral_sub i1 i2, ← Real.norm_eq_abs]
    calc _ ≤ ∫ y, C * (ψ y - φ y) := by
          refine norm_integral_le_of_norm_le ((iψ.sub iφ).const_mul C) (ae_of_all _ fun y => ?_)
          rw [← sub_mul, norm_mul, mul_comm, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 (hφ y))]
          exact mul_le_mul (lev_bdd K h hf y) (by linarith [hψ y]) (sub_nonneg.2 (hφ y)) hC
      _ = C * ∫ y, (ψ y - φ y) := integral_const_mul _ _
      _ ≤ _ := (mul_le_mul_of_nonneg_left hi hC).trans hb
  have hi' : ∫ y, (ψ y - φ y) < ε / (4 * (C + 1)) + ε / (8 * (C + 1)) := by
    have : 2 * (ε / (8 * (C + 1))) = ε / (4 * (C + 1)) := by field_simp; ring
    have : 0 < ε / (8 * (C + 1)) := by positivity
    linarith
  have hb3 : C * (ε / (8 * (C + 1))) ≤ ε / 8 := by
    rw [show C * (ε / (8 * (C + 1))) = ε / 8 * (C / (C + 1)) by field_simp]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (by linarith))
  filter_upwards [hr.eventually_gt_atTop 0, Metric.tendsto_nhds.1 l1 (ε / 8) (by positivity), l2.eventually_lt_const hi'] with a ha a1 a2
  set c := fun x : Site d => f (pcnt K (z a) (ω a) (i a) (N a) x)
  have hc : ∀ x, |c x| ≤ C := fun x => hf _
  -- finite sums
  have s1 : Summable fun x : Site d => φ ((r a)⁻¹ • emb x) * c x := summ_sites ha p2 _
  have s2 : Summable fun x : Site d => ψ ((r a)⁻¹ • emb x) := by simpa using summ_sites ha q2 fun _ => 1
  have s3 : Summable fun x : Site d => φ ((r a)⁻¹ • emb x) := by simpa using summ_sites ha p2 fun _ => 1
  have s4 : Summable fun x : Site d => S.indicator (fun _ => (1 : ℝ)) ((r a)⁻¹ • emb x) * c x := by
    refine Summable.of_norm_bounded (s2.mul_right C) fun x => ?_
    have h0 : 0 ≤ S.indicator (fun _ => (1 : ℝ)) ((r a)⁻¹ • emb x) := indicator_nonneg (fun _ _ => zero_le_one) _
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h0]
    exact mul_le_mul (hψ _) (hc x) (abs_nonneg _) (h0.trans (hψ _))
  have e3 : |(∑' x : Site d, S.indicator (fun _ => 1) ((r a)⁻¹ • emb x) * c x) / r a ^ d - (∑' x : Site d, φ ((r a)⁻¹ • emb x) * c x) / r a ^ d| ≤
      C * ((∑' x : Site d, ψ ((r a)⁻¹ • emb x)) / r a ^ d - (∑' x : Site d, φ ((r a)⁻¹ • emb x)) / r a ^ d) := by
    rw [← sub_div, ← sub_div, abs_div, abs_of_pos (pow_pos ha d), mul_div_assoc', ← s4.tsum_sub s1, ← s2.tsum_sub s3, ← tsum_mul_left]
    refine div_le_div_of_nonneg_right ?_ (pow_pos ha d).le
    rw [← Real.norm_eq_abs]
    refine tsum_of_norm_bounded ((s2.sub s3).mul_left C).hasSum fun x => ?_
    rw [← sub_mul, norm_mul, mul_comm, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 (hφ _))]
    exact mul_le_mul (hc x) (by linarith [hψ ((r a)⁻¹ • emb x)]) (sub_nonneg.2 (hφ _)) hC
  have e4 : C * ((∑' x : Site d, ψ ((r a)⁻¹ • emb x)) / r a ^ d - (∑' x : Site d, φ ((r a)⁻¹ • emb x)) / r a ^ d) ≤ ε / 4 + ε / 8 :=
    (mul_le_mul_of_nonneg_left a2.le hC).trans (by rw [mul_add]; linarith)
  have e5 := abs_le.1 (e3.trans e4)
  have e6 := abs_le.1 e1
  rw [Real.dist_eq, abs_lt] at a1 ⊢
  change -(ε / 8) < _ - ∫ y, φ y * lev K h f y ∧ _ - ∫ y, φ y * lev K h f y < ε / 8 at a1
  change -ε < _ - ∫ y in S, lev K h f y ∧ _ - ∫ y in S, lev K h f y < ε
  constructor <;> linarith [a1.1, a1.2, e5.1, e5.2, e6.1, e6.2]

/-- At level `w` a given site is not visited with the probability `e^(-w/g)`. -/
lemma ilc_zero (hd : 3 ≤ d) {w : ℝ} (hw : 0 ≤ w) :
    ∫ n, (if n ⟨0, Finset.mem_singleton_self 0⟩ = 0 then (0 : ℝ) else 1) ∂(ilc ({0} : Finset (Site d)) w) = 1 - Real.exp (-(ks d * w)) := by
  have := ilc_prob ({0} : Finset (Site d)) hw
  have h1 := ilc_laplace hd (star d) (K := {0}) (by rw [star_support]) hw
  have h2 : ∀ n : ({0} : Finset (Site d)) → ℕ, ∏ u : ({0} : Finset (Site d)), wt (star d) u ^ n u = if n ⟨0, Finset.mem_singleton_self 0⟩ = 0 then (1 : ℝ) else 0 := fun n => by
    rw [Finset.prod_eq_single (⟨0, Finset.mem_singleton_self 0⟩ : ({0} : Finset (Site d))) (fun v _ hv => absurd (Subtype.ext (Finset.mem_singleton.1 v.2)) hv) fun h => absurd (Finset.mem_univ _) h]
    have : wt (star d) 0 = 0 := by rw [wt_star]; simp [offW]
    rw [this]; split_ifs with h
    · rw [h, pow_zero]
    · exact zero_pow h
  simp only [h2] at h1
  have h3 : ∀ n : ({0} : Finset (Site d)) → ℕ, (if n ⟨0, Finset.mem_singleton_self 0⟩ = 0 then (0 : ℝ) else 1) = 1 - if n ⟨0, Finset.mem_singleton_self 0⟩ = 0 then (1 : ℝ) else 0 := fun n => by
    split_ifs <;> norm_num
  simp only [h3]
  rw [integral_sub (integrable_const _) (bdd_int (C := 1) fun n => by split_ifs <;> norm_num), h1, integral_const, probReal_univ, one_smul]
  congr 3; rw [mul_comm]; rfl

/-- **Patterns around the largest cubes.** Almost surely, along every sequence of witnesses with `l / R_n → ρ(p,b)` and for every bounded
region `S` with null boundary at the scale of the cubes, the spatial average over `S` of every bounded function of the visit counts on a finite
set `K` converges to its average for random interlacements at the levels `H_(p,b)(y)²`. The fraction of the region that is visited converges
to the average of `1 - e^(-H_(p,b)²/g)`. -/
theorem largest_patterns (hd : 3 ≤ d) : ∀ᵐ ω ∂(W d), ∀ p : ℝ, 0 < p → p < 1 → ∀ b : ℝ≥0∞, 0 < b →
    ∀ {ι : Type} {L : Filter ι} {n l i j : ι → ℕ} {z : ι → Site d}, Tendsto n L atTop → (∀ᶠ a in L, Qual ω p b (n a) (l a) (z a) (i a) (j a)) →
      Tendsto (fun a => l a / rad d (n a)) L (𝓝 (rho d p b)) → ∀ S : Set (Eu d), Bornology.IsBounded S → volume (frontier S) = 0 →
        (∀ (K : Finset (Site d)) (f : (K → ℕ) → ℝ) (C : ℝ), (∀ N, |f N| ≤ C) →
          Tendsto (fun a => (∑' x : Site d, S.indicator (fun _ => 1) ((rad d (n a))⁻¹ • emb x) * f (pcnt K (z a) ω (i a - 1) (j a + 1 - i a) x)) / rad d (n a) ^ d) L
            (𝓝 (∫ y in S, ∫ N, f N ∂(ilc K (Hpb d p b y ^ 2))))) ∧
        (0 < volume S → Tendsto (fun a => ({x : Site d | (rad d (n a))⁻¹ • emb x ∈ S ∧ z a + x ∈ sites ω (i a) (j a)}.ncard : ℝ) /
          ({x : Site d | (rad d (n a))⁻¹ • emb x ∈ S}.ncard : ℝ)) L (𝓝 ((∫ y in S, (1 - Real.exp (-(Hpb d p b y ^ 2 / gg d)))) / volume.real S))) := by
  filter_upwards [largest_cubes hd] with ω hω p hp hp1 b hb ι L n l i j z hn hq hl S hS hfr
  have hlim := ((hω p hp hp1 b hb).2.2.2.2 hn hq hl).2
  have hr : Tendsto (fun a => rad d (n a)) L atTop := (rad_tendsto hd).comp hn
  have hH := (Hpb_spec hd hp hp1 hb).pr.meas
  have key := fun (K : Finset (Site d)) (f : (K → ℕ) → ℝ) (C : ℝ) (hf : ∀ N, |f N| ≤ C) => region_lim hd hr hH hlim K hf hS hfr
  refine ⟨key, fun hpos => ?_⟩
  have hfin : ∀ a, 0 < rad d (n a) → {x : Site d | (rad d (n a))⁻¹ • emb x ∈ S}.Finite := fun a ha => by
    obtain ⟨H, hH⟩ := hS.subset_ball 0
    refine (gridB d 1 (rad d (n a) * H)).finite_toSet.subset fun x hx => ?_
    have h1 := mem_ball_zero_iff.1 (hH hx)
    rw [norm_smul, norm_inv, Real.norm_of_nonneg ha.le, inv_mul_lt_iff₀ ha] at h1
    exact mem_gridB_one h1.le
  have t1 := key {0} (fun N => if N ⟨0, Finset.mem_singleton_self 0⟩ = 0 then (0 : ℝ) else 1) 1 fun N => by split_ifs <;> norm_num
  have t2 := key {0} (fun _ => 1) 1 fun N => by norm_num
  simp only [ilc_zero hd (sq_nonneg _)] at t1
  have hsum : ∀ A : Set (Site d), A.Finite → ∑' x : Site d, A.indicator (fun _ => (1 : ℝ)) x = A.ncard := fun A hA => by
    classical
    have e : ∑ x ∈ hA.toFinset, A.indicator (fun _ => (1 : ℝ)) x = ∑ x ∈ hA.toFinset, (1 : ℝ) := Finset.sum_congr rfl fun x hx => indicator_of_mem (by simpa using hx) _
    rw [tsum_eq_sum (s := hA.toFinset) fun x hx => indicator_of_notMem (by simpa using hx) _, e, Finset.sum_const, nsmul_eq_mul, mul_one, ncard_eq_toFinset_card A hA]
  have e0 : ∫ y in S, ∫ _N, (1 : ℝ) ∂(ilc ({0} : Finset (Site d)) (Hpb d p b y ^ 2)) = volume.real S := by
    have : ∀ y, ∫ _N, (1 : ℝ) ∂(ilc ({0} : Finset (Site d)) (Hpb d p b y ^ 2)) = 1 := fun y => by
      have := ilc_prob ({0} : Finset (Site d)) (sq_nonneg (Hpb d p b y)); simp
    simp only [this]; simp [Measure.real]
  rw [e0] at t2
  have hS0 : volume.real S ≠ 0 := (ENNReal.toReal_pos hpos.ne' hS.measure_lt_top.ne).ne'
  have t3 := t1.div t2 hS0
  have e1 : ∀ y, Real.exp (-(ks d * Hpb d p b y ^ 2)) = Real.exp (-(Hpb d p b y ^ 2 / gg d)) := fun y => by
    have h1 := ks_mul_gg hd
    have h2 : gg d ≠ 0 := fun h => by rw [h, mul_zero] at h1; exact zero_ne_one h1
    rw [show ks d = 1 / gg d by rw [eq_div_iff h2, h1]]; congr 2; ring
  simp only [e1] at t3
  refine t3.congr' ?_
  filter_upwards [hr.eventually_gt_atTop 0, hq] with a ha hqa
  have hA := hfin a ha
  have hB : {x : Site d | (rad d (n a))⁻¹ • emb x ∈ S ∧ z a + x ∈ sites ω (i a) (j a)}.Finite := hA.subset fun x hx => hx.1
  simp only [Pi.div_apply, mul_one]
  rw [div_div_div_cancel_right₀ (pow_pos ha d).ne', ← hsum _ hA, ← hsum _ hB]
  congr 1
  refine tsum_congr fun x => ?_
  have h1 := hqa.one_le
  have h2 := hqa.le
  have e2 : pcnt ({0} : Finset (Site d)) (z a) ω (i a - 1) (j a + 1 - i a) x ⟨0, Finset.mem_singleton_self 0⟩ = 0 ↔ z a + x ∉ sites ω (i a) (j a) := by
    rw [pcnt, Finset.card_eq_zero, Finset.filter_eq_empty_iff, sites, Finset.mem_image, show i a - 1 + (j a + 1 - i a) = j a by omega]
    simp only [add_zero, not_exists, not_and, Finset.mem_Ioc, Finset.mem_Icc]
    exact ⟨fun h t ht => h (by omega), fun h t ht => h t (by omega)⟩
  by_cases hx : (rad d (n a))⁻¹ • emb x ∈ S
  · by_cases hv : z a + x ∈ sites ω (i a) (j a)
    · simp [e2, hx, hv]
    · simp [e2, hx, hv]
  · simp [hx]

end PartialCubeProfiles
