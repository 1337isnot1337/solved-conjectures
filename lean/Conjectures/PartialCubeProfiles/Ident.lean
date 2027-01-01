import Conjectures.PartialCubeProfiles.Approx
import Mathlib.Analysis.Convex.Measure
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-! # Identification of pattern limits

If occupation measures converge vaguely to an absolutely continuous measure, and a functional is
described by the occupation of small cells through an exponential, then the functional converges. -/

open MeasureTheory Set Filter
open scoped ENNReal Topology NNReal

namespace PartialCubeProfiles

variable {d : ℕ}

/-- The cells of side `δ` in space. -/
def Box (δ : ℝ) (β : Site d) : Set (Eu d) := {x | ∀ i, (β i : ℝ) * δ ≤ x i ∧ x i < ((β i : ℝ) + 1) * δ}

/-- The index of the cell of a point. -/
noncomputable def bxE (δ : ℝ) (x : Eu d) : Site d := fun i => ⌊x i / δ⌋

lemma mem_Box {δ : ℝ} (hδ : 0 < δ) {β : Site d} {x : Eu d} : x ∈ Box δ β ↔ bxE δ x = β := by
  simp only [Box, mem_ofPred_eq, bxE, funext_iff]
  exact forall_congr' fun i => by rw [Int.floor_eq_iff, le_div_iff₀ hδ, div_lt_iff₀ hδ]

lemma Box_disj {δ : ℝ} (hδ : 0 < δ) {β β' : Site d} (h : β ≠ β') : Disjoint (Box δ β) (Box (d := d) δ β') :=
  Set.disjoint_left.2 fun _ h1 h2 => h (((mem_Box hδ).1 h1).symm.trans ((mem_Box hδ).1 h2))

lemma Box_eq (δ : ℝ) (β : Site d) : Box δ β =
    (WithLp.ofLp : Eu d → (Fin d → ℝ)) ⁻¹' (Set.univ.pi fun i => Ico ((β i : ℝ) * δ) (((β i : ℝ) + 1) * δ)) := by
  ext x; simp [Box, Set.mem_pi]

lemma Box_meas (δ : ℝ) (β : Site d) : MeasurableSet (Box δ β) := by
  rw [Box_eq]
  exact (PiLp.continuous_ofLp 2 _).measurable (MeasurableSet.univ_pi fun _ => measurableSet_Ico)

lemma Box_vol {δ : ℝ} (hδ : 0 < δ) (β : Site d) : volume (Box δ β) = ENNReal.ofReal (δ ^ d) := by
  rw [Box_eq, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
    (MeasurableSet.univ_pi fun _ => measurableSet_Ico).nullMeasurableSet, volume_pi_pi]
  simp only [Real.volume_Ico]
  rw [Finset.prod_congr rfl fun i _ => by rw [show ((β i : ℝ) + 1) * δ - (β i : ℝ) * δ = δ by ring]]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.ofReal_pow hδ.le]

lemma Box_convex (δ : ℝ) (β : Site d) : Convex ℝ (Box δ β) := by
  rw [Box_eq]
  exact (convex_pi fun i _ => convex_Ico _ _).linear_preimage (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toLinearMap

lemma norm_le_of_coord {x : Eu d} {a : ℝ} (ha : 0 ≤ a) (h : ∀ i, |x i| ≤ a) : ‖x‖ ≤ d * a := by
  have h1 : ‖x‖ ^ 2 ≤ d * a ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine (Finset.sum_le_sum (g := fun _ => a ^ 2) fun i _ => ?_).trans (by simp)
    exact pow_le_pow_left₀ (norm_nonneg _) (h i) 2
  refine abs_le_of_sq_le_sq' (h1.trans ?_) (by positivity) |>.2
  rw [mul_pow]; refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact_mod_cast Nat.le_self_pow two_ne_zero d

lemma coord_le_norm (x : Eu d) (i : Fin d) : |x i| ≤ ‖x‖ := PiLp.norm_apply_le x i

lemma Box_diam {δ : ℝ} {β : Site d} {x y : Eu d} (hx : x ∈ Box δ β) (hy : y ∈ Box δ β) (i : Fin d) :
    |(y - x) i| ≤ δ := by
  have h1 := hx i; have h2 := hy i
  rw [PiLp.sub_apply, abs_le]; constructor <;> linarith

/-- The indices of the cells near the origin. -/
noncomputable def gridB (d : ℕ) (δ H : ℝ) : Finset (Site d) := Fintype.piFinset fun _ => Finset.Icc (-⌊H / δ⌋) ⌊H / δ⌋

lemma mem_gridB {δ H : ℝ} (hδ : 0 < δ) {β : Site d} : β ∈ gridB d δ H ↔ ∀ i, |(β i : ℝ)| * δ ≤ H := by
  simp only [gridB, Fintype.mem_piFinset, Finset.mem_Icc]
  refine forall_congr' fun i => ?_
  rw [← abs_le, Int.le_floor, le_div_iff₀ hδ, Int.cast_abs]

lemma bxE_mem_gridB {δ H : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {x : Eu d} (hx : ‖x‖ ≤ H) : bxE δ x ∈ gridB d δ (H + 1) := by
  rw [mem_gridB hδ]; intro i
  have h1 := Int.floor_le (x i / δ)
  have h2 := Int.lt_floor_add_one (x i / δ)
  rw [le_div_iff₀ hδ] at h1
  rw [div_lt_iff₀ hδ] at h2
  have h3 := abs_le.1 ((coord_le_norm x i).trans hx)
  have h4 : |((⌊x i / δ⌋ : ℤ) : ℝ) * δ| ≤ H + 1 := by rw [abs_le]; constructor <;> linarith
  rwa [abs_mul, abs_of_pos hδ] at h4

/-- The union of the cells. -/
def gridU (d : ℕ) (δ H : ℝ) : Set (Eu d) := ⋃ β ∈ gridB d δ H, Box δ β

lemma gridU_sub {δ H : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hH : 0 ≤ H) : gridU d δ H ⊆ Metric.ball 0 (d * (H + 1) + 1) := by
  intro x hx
  simp only [gridU, mem_iUnion] at hx
  obtain ⟨β, hβ, hx⟩ := hx
  rw [mem_ball_zero_iff]
  refine (norm_le_of_coord (by positivity : 0 ≤ H + 1) fun i => ?_).trans_lt (by linarith)
  have h1 := (mem_gridB hδ).1 hβ i
  have h2 := hx i
  have h3 : |(β i : ℝ) * δ| ≤ H := by rwa [abs_mul, abs_of_pos hδ]
  have h4 := abs_le.1 h3
  rw [abs_le]; constructor <;> linarith

lemma grid_sum {μ : Measure (Eu d)} {δ H : ℝ} (hδ : 0 < δ) {f : Eu d → ℝ} (hf : IntegrableOn f (gridU d δ H) μ) :
    ∑ β ∈ gridB d δ H, ∫ x in Box δ β, f x ∂μ = ∫ x in gridU d δ H, f x ∂μ :=
  (integral_biUnion_finset _ (fun β _ => Box_meas δ β) (fun _ _ _ _ h => Box_disj hδ h)
    fun _ hβ => hf.mono_set (Set.subset_biUnion_of_mem (u := fun β => Box (d := d) δ β) hβ)).symm

/-- The average of a density over a cell. -/
noncomputable def av (δ : ℝ) (f : Eu d → ℝ) (β : Site d) : ℝ := (∫ x in Box δ β, f x) / δ ^ d

/-- The distance of a density to its averages over the cells. -/
noncomputable def gerr (δ H : ℝ) (f : Eu d → ℝ) : ℝ := ∑ β ∈ gridB d δ H, ∫ x in Box δ β, |f x - av δ f β|

lemma Box_sub {δ H : ℝ} {β : Site d} (hβ : β ∈ gridB d δ H) : Box δ β ⊆ gridU d δ H :=
  Set.subset_biUnion_of_mem (u := fun β => Box (d := d) δ β) hβ

lemma Box_real {δ : ℝ} (hδ : 0 < δ) (β : Site d) : volume.real (Box δ β) = δ ^ d := by
  rw [Measure.real, Box_vol hδ, ENNReal.toReal_ofReal (by positivity)]

lemma Box_fin {δ : ℝ} (hδ : 0 < δ) (β : Site d) : volume (Box δ β) ≠ ∞ := by rw [Box_vol hδ]; exact ENNReal.ofReal_ne_top

lemma av_sub {δ : ℝ} (f g : Eu d → ℝ) {β : Site d} (hf : IntegrableOn f (Box δ β)) (hg : IntegrableOn g (Box δ β)) :
    av δ f β - av δ g β = av δ (fun x => f x - g x) β := by
  rw [av, av, av, integral_sub hf hg, sub_div]

lemma abs_av_le {δ : ℝ} (hδ : 0 < δ) (f : Eu d → ℝ) (β : Site d) : |av δ f β| * δ ^ d ≤ ∫ x in Box δ β, |f x| := by
  rw [av, abs_div, abs_of_pos (pow_pos hδ d), div_mul_cancel₀ _ (pow_pos hδ d).ne']
  exact abs_integral_le_integral_abs

/-- The averages over small cells converge in the mean. -/
lemma gerr_lim {f : Eu d → ℝ} (hf : ∀ R, IntegrableOn f (Metric.ball 0 R)) {H : ℝ} (hH : 0 ≤ H) :
    Tendsto (fun δ => gerr δ H f) (𝓝[>] 0) (𝓝 0) := by
  set R := d * (H + 1) + 1 with hR
  set V := volume.real (Metric.ball (0 : Eu d) R) with hV
  have hV0 : 0 ≤ V := measureReal_nonneg
  have hF : Integrable (indicator (Metric.ball 0 R) f) :=
    (integrable_indicator_iff Metric.isOpen_ball.measurableSet).2 (hf R)
  refine Metric.tendsto_nhdsWithin_nhds.2 fun ε hε => ?_
  obtain ⟨g, hgc, hgε, hg, hgi⟩ := hF.exists_hasCompactSupport_integral_sub_le (ε := ε / 4) (by positivity)
  obtain ⟨δ₁, hδ₁, hu⟩ := Metric.uniformContinuous_iff.1 (hgc.uniformContinuous_of_continuous hg) (ε / (4 * (V + 1))) (by positivity)
  refine ⟨min 1 (δ₁ / (d + 1)), by positivity, fun δ hδ hδ2 => ?_⟩
  have hδ0 : 0 < δ := hδ
  rw [Real.dist_eq, sub_zero, abs_of_pos hδ0] at hδ2
  have hδ1 : δ ≤ 1 := (hδ2.trans_le (min_le_left _ _)).le
  have hδ3 : d * δ < δ₁ := by
    have := hδ2.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at this; linarith
  have hsub := gridU_sub (d := d) hδ0 hδ1 hH
  have hBsub : ∀ β ∈ gridB d δ H, Box δ β ⊆ Metric.ball 0 R := fun β hβ => (Box_sub hβ).trans hsub
  have hfi : ∀ β ∈ gridB d δ H, IntegrableOn f (Box δ β) := fun β hβ => (hf R).mono_set (hBsub β hβ)
  have key : ∀ β ∈ gridB d δ H, ∫ x in Box δ β, |f x - av δ f β| ≤
      2 * (∫ x in Box δ β, |f x - g x|) + ∫ x in Box δ β, ε / (4 * (V + 1)) := fun β hβ => by
    have i1 : IntegrableOn (fun x => |f x - g x|) (Box δ β) := ((hfi β hβ).sub hgi.integrableOn).abs
    have ic : ∀ c : ℝ, IntegrableOn (fun _ => c) (Box (d := d) δ β) := fun c => integrableOn_const (Box_fin hδ0 β)
    have h1 : ∀ x ∈ Box δ β, |f x - av δ f β| ≤ |f x - g x| + (ε / (4 * (V + 1)) + |av δ (fun x => f x - g x) β|) := by
      intro x hx
      have e : f x - av δ f β = (f x - g x) + ((g x - av δ g β) - av δ (fun x => f x - g x) β) := by
        rw [← av_sub f g (hfi β hβ) hgi.integrableOn]; ring
      have h2 : |g x - av δ g β| ≤ ε / (4 * (V + 1)) := by
        have e2 : g x - av δ g β = (∫ y in Box δ β, (g x - g y)) / δ ^ d := by
          rw [integral_sub (ic _) hgi.integrableOn, setIntegral_const, Box_real hδ0, smul_eq_mul, av]
          have := (pow_pos hδ0 d).ne'; field_simp
        rw [e2, abs_div, abs_of_pos (pow_pos hδ0 d), div_le_iff₀ (pow_pos hδ0 d), ← Real.norm_eq_abs]
        refine (norm_setIntegral_le_of_norm_le_const (C := ε / (4 * (V + 1))) (lt_top_iff_ne_top.2 (Box_fin hδ0 β)) fun y hy => ?_).trans
          (by rw [Box_real hδ0])
        have h3 := hu (a := x) (b := y) (by
          rw [dist_eq_norm]
          exact (norm_le_of_coord hδ0.le (Box_diam hy hx)).trans_lt hδ3)
        rw [Real.dist_eq] at h3; exact h3.le
      rw [e]
      exact (abs_add_le _ _).trans (add_le_add_right ((abs_sub _ _).trans (add_le_add_left h2 _)) _)
    have h4 : ∫ x in Box δ β, |f x - av δ f β| ≤ ∫ x in Box δ β, (|f x - g x| +
        (ε / (4 * (V + 1)) + |av δ (fun x => f x - g x) β|)) :=
      setIntegral_mono_on ((hfi β hβ).sub (ic _)).abs (i1.add (ic _)) (Box_meas δ β) h1
    refine h4.trans ?_
    rw [integral_add i1 (ic _), setIntegral_const, setIntegral_const, Box_real hδ0, smul_eq_mul, smul_eq_mul, mul_add,
      mul_comm (δ ^ d) |_|]
    have := abs_av_le hδ0 (fun x => f x - g x) β
    linarith
  have hfg : IntegrableOn (fun x => |f x - g x|) (Metric.ball 0 R) := ((hf R).sub hgi.integrableOn).abs
  have hcU : IntegrableOn (fun _ => ε / (4 * (V + 1))) (gridU d δ H) :=
    integrableOn_const ((measure_mono hsub).trans_lt measure_ball_lt_top).ne
  have h0 : 0 ≤ gerr δ H f := Finset.sum_nonneg fun β _ => integral_nonneg fun _ => abs_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]
  refine (Finset.sum_le_sum key).trans_lt ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, grid_sum hδ0 (hfg.mono_set hsub), grid_sum hδ0 hcU]
  have h1 : ∫ x in gridU d δ H, |f x - g x| ≤ ε / 4 := by
    calc _ ≤ ∫ x in Metric.ball 0 R, |f x - g x| :=
          setIntegral_mono_set hfg (ae_of_all _ fun _ => abs_nonneg _) hsub.eventuallyLE
      _ = ∫ x in Metric.ball 0 R, ‖indicator (Metric.ball 0 R) f x - g x‖ :=
          setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun x hx => by
            beta_reduce; rw [indicator_of_mem hx, Real.norm_eq_abs]
      _ ≤ ∫ x, ‖indicator (Metric.ball 0 R) f x - g x‖ :=
          setIntegral_le_integral (hF.sub hgi).norm (ae_of_all _ fun _ => norm_nonneg _)
      _ ≤ _ := hgε
  have h2 : ∫ _ in gridU d δ H, ε / (4 * (V + 1)) ≤ ε / 4 := by
    rw [setIntegral_const, smul_eq_mul]
    have : volume.real (gridU d δ H) ≤ V := measureReal_mono hsub measure_ball_lt_top.ne
    calc _ ≤ V * (ε / (4 * (V + 1))) := mul_le_mul_of_nonneg_right this (by positivity)
      _ ≤ _ := by rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  linarith

end PartialCubeProfiles
