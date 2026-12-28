import Conjectures.CroftRotation.Lift
import Mathlib.MeasureTheory.Measure.Haar.Disintegration
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Almost every great circle is transverse

For a fixed axis `p`, the end points `x` of arcs from `p` that meet a thick axis without
transversality form a null set (`null_bad`). It follows that the set of all copies is path
connected (`joined_copies`).
-/

namespace CroftRotation

open Topology Filter Set MeasureTheory
open scoped RealInnerProductSpace ENNReal NNReal

/-- A set of reals is null if it carries a function `a` with
`|t - s| ≤ K (|t - s| ^ 2 + |a t - a s| ^ 2)`. -/
lemma null_of_quadratic {A : Set ℝ} {a : ℝ → ℝ} {K : ℝ} (hK : 0 < K)
    (h : ∀ s ∈ A, ∀ t ∈ A, |t - s| ≤ K * (|t - s| ^ 2 + |a t - a s| ^ 2)) : volume A = 0 := by
  set δ := 1 / (2 * K) with hδ
  have hδ0 : 0 < δ := by positivity
  have hcover : A ⊆ ⋃ n : ℤ, A ∩ Icc (n * δ) ((n + 1) * δ) := by
    intro t ht
    refine mem_iUnion.2 ⟨⌊t / δ⌋, ht, ?_, ?_⟩
    · exact (le_div_iff₀ hδ0).1 (Int.floor_le _)
    · exact (div_le_iff₀ hδ0).1 (Int.lt_floor_add_one _).le
  refine measure_mono_null hcover (measure_iUnion_null fun n => ?_)
  set B := A ∩ Icc (n * δ) ((n + 1) * δ) with hB
  have hquad : ∀ s ∈ B, ∀ t ∈ B, |t - s| ≤ 2 * K * |a t - a s| ^ 2 := by
    intro s hs t ht
    have h1 := h s hs.1 t ht.1
    have h2 : |t - s| ≤ δ := abs_le.2 ⟨by linarith [hs.2.2, ht.2.1], by linarith [hs.2.1, ht.2.2]⟩
    have h3 : K * |t - s| ^ 2 ≤ |t - s| / 2 := by
      have : K * δ = 1 / 2 := by rw [hδ]; field_simp
      nlinarith [abs_nonneg (t - s), mul_le_mul_of_nonneg_left h2
        (mul_nonneg hK.le (abs_nonneg (t - s)))]
    linarith
  have hinj : InjOn a B := fun s hs t ht hst => by
    have := hquad s hs t ht
    rw [hst, sub_self, abs_zero] at this
    have h0 : |t - s| = 0 := le_antisymm (by simpa using this) (abs_nonneg _)
    linarith [abs_eq_zero.1 h0]
  set g := Function.invFunOn a B with hg
  have hgB : ∀ s ∈ B, g (a s) = s := fun s hs => hinj.leftInvOn_invFunOn hs
  have hholder : HolderOnWith (2 * K).toNNReal 2 g (a '' B) := by
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
    rw [hgB s hs, hgB t ht, edist_dist, edist_dist, Real.dist_eq, Real.dist_eq]
    have h1 := hquad t ht s hs
    calc ENNReal.ofReal |s - t| ≤ ENNReal.ofReal (2 * K * |a s - a t| ^ 2) :=
          ENNReal.ofReal_le_ofReal h1
      _ = _ := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (abs_nonneg _)]
          congr 1
          rw [show ((2 : ℝ≥0) : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]
  have himg : g '' (a '' B) = B := by
    rw [image_image]
    exact (image_congr hgB).trans (image_id' B)
  have hdim : dimH B < (1 : ℝ≥0) := by
    have h1 := hholder.dimH_image_le (by norm_num)
    rw [himg] at h1
    have h2 : dimH (a '' B) ≤ 1 := (dimH_mono (subset_univ _)).trans Real.dimH_univ.le
    calc dimH B ≤ dimH (a '' B) / (2 : ℝ≥0) := h1
      _ ≤ 1 / (2 : ℝ≥0) := ENNReal.div_le_div_right h2 _
      _ < (1 : ℝ≥0) := by
          rw [ENNReal.div_lt_iff (by simp) (by simp)]; norm_num
  have := hausdorffMeasure_of_dimH_lt hdim
  rwa [NNReal.coe_one, hausdorffMeasure_real] at this

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {h : E → ℝ} {F s : ℝ → ℝ} {L : ℝ}

/-- The points `x = β v - a p` for which the great half circle from `p` through `x` contains the
critical axis `v` and is orthogonal to a segment of admissible translations there. -/
def Bad (h : E → ℝ) (F : ℝ → ℝ) (p : E) : Set E :=
  {x | ∃ (β a : ℝ) (v w w' : E), 0 < β ∧ ‖v‖ = 1 ∧ ¬ IsFree h F v ∧ w ∈ slots h F v ∧
    w' ∈ slots h F v ∧ ⟪p, w' - w⟫ = 0 ∧ w' - w ≠ 0 ∧ x = β • v - a • p}

/-- The quantitative pieces of `Bad`. -/
def badData (h : E → ℝ) (F : ℝ → ℝ) (p f : E) (m : ℕ) : Set (ℝ × ℝ × E × E × E) :=
  {z | z.1 ∈ Icc (1 / ((m : ℝ) + 1)) (m + 1) ∧ z.2.1 ∈ Icc (-(m : ℝ)) m ∧
    ‖z.2.2.1‖ = 1 ∧ ¬ IsFree h F z.2.2.1 ∧ z.2.2.2.1 ∈ slots h F z.2.2.1 ∧
    z.2.2.2.2 ∈ slots h F z.2.2.1 ∧ ⟪p, z.2.2.2.2 - z.2.2.2.1⟫ = 0 ∧
    1 / ((m : ℝ) + 1) ≤ ⟪f, z.2.2.2.2 - z.2.2.2.1⟫}

variable [FiniteDimensional ℝ E] (S : Setup h F s L)
include S

lemma isCompact_badData (p f : E) (m : ℕ) : IsCompact (badData h F p f m) := by
  obtain ⟨M, hM⟩ := slots_bounded S
  have hK : IsCompact (Icc (1 / ((m : ℝ) + 1)) (m + 1) ×ˢ Icc (-(m : ℝ)) m ×ˢ
      Metric.closedBall (0 : E) 1 ×ˢ Metric.closedBall (0 : E) M ×ˢ Metric.closedBall (0 : E) M) :=
    isCompact_Icc.prod (isCompact_Icc.prod ((isCompact_closedBall _ _).prod
      ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))))
  refine hK.of_isClosed_subset ?_ fun z hz => ⟨hz.1, hz.2.1,
    mem_closedBall_zero_iff.2 hz.2.2.1.le, mem_closedBall_zero_iff.2 (hM _ _ hz.2.2.2.2.1),
    mem_closedBall_zero_iff.2 (hM _ _ hz.2.2.2.2.2.1)⟩
  have hG := isClosed_graph S
  have hc1 : IsClosed {z : ℝ × ℝ × E × E × E | ⟪p, z.2.2.2.2 - z.2.2.2.1⟫ = 0} :=
    isClosed_eq (by fun_prop) continuous_const
  have hc2 : IsClosed {z : ℝ × ℝ × E × E × E |
      1 / ((m : ℝ) + 1) ≤ ⟪f, z.2.2.2.2 - z.2.2.2.1⟫} :=
    isClosed_le continuous_const (by fun_prop)
  refine (isClosed_Icc.preimage continuous_fst).inter
    ((isClosed_Icc.preimage (by fun_prop)).inter ((isClosed_eq (by fun_prop) (by fun_prop)).inter
    (((isOpen_free S).isClosed_compl.preimage
      (f := fun z : ℝ × ℝ × E × E × E => z.2.2.1) (by fun_prop)).inter
    ((hG.preimage (f := fun z : ℝ × ℝ × E × E × E => (z.2.2.1, z.2.2.2.1)) (by fun_prop)).inter
    ((hG.preimage (f := fun z : ℝ × ℝ × E × E × E => (z.2.2.1, z.2.2.2.2)) (by fun_prop)).inter
    (hc1.inter hc2))))))

/-- Each line in the direction `f` meets a piece of the bad set in a null set. -/
lemma null_line {p : E} (hp : ‖p‖ = 1) (f y : E) (m : ℕ) :
    volume {t : ℝ | y + t • f ∈ (fun z : ℝ × ℝ × E × E × E => z.1 • z.2.2.1 - z.2.1 • p) ''
      badData h F p f m} = 0 := by
  set A := {t : ℝ | y + t • f ∈ (fun z : ℝ × ℝ × E × E × E => z.1 • z.2.2.1 - z.2.1 • p) ''
      badData h F p f m}
  have hch : ∀ t, ∃ (β a : ℝ) (v w w' : E), t ∈ A →
      (β, a, v, w, w') ∈ badData h F p f m ∧ β • v - a • p = y + t • f := by
    intro t
    by_cases ht : t ∈ A
    · obtain ⟨⟨β, a, v, w, w'⟩, h1, h2⟩ := ht
      exact ⟨β, a, v, w, w', fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, 0, 0, 0, 0, fun h' => absurd h' ht⟩
  choose β a v w w' hch using hch
  have hL := S.L_nonneg
  have hm : (0 : ℝ) < m + 1 := by positivity
  set C := L * ((m : ℝ) + 1) ^ 2 with hC
  have hC0 : 0 ≤ C := by positivity
  refine null_of_quadratic (a := a) (K := 2 * C * (‖f‖ ^ 2 + 1) + 1) (by positivity) ?_
  intro t₁ h₁ t₂ h₂
  obtain ⟨⟨⟨b1, b1'⟩, -, u1, c1, s1, s1', o1, f1⟩, e1⟩ := hch t₁ h₁
  obtain ⟨⟨⟨b2, b2'⟩, -, u2, c2, -, -, -, -⟩, e2⟩ := hch t₂ h₂
  simp only at b1 b1' u1 c1 s1 s1' o1 f1 b2 b2' u2 c2
  set e := w' t₁ - w t₁ with he
  have hβ1 : 0 < β t₁ := lt_of_lt_of_le (by positivity) b1
  have hβ2 : 0 < β t₂ := lt_of_lt_of_le (by positivity) b2
  have hs1' : w t₁ + (1 : ℝ) • e ∈ slots h F (v t₁) := by
    rw [one_smul, he, add_sub_cancel]; exact s1'
  have horth : ⟪v t₁, e⟫ = 0 := slots_orth S u1 c1 one_pos s1 hs1'
  have hbd := critical_bound S u2 c2 zero_le_one s1 hs1'
  -- the inner product of the second axis with the first segment
  have i1 : ⟪y, e⟫ + t₁ * ⟪f, e⟫ = 0 := by
    have := congrArg (fun z => ⟪z, e⟫) e1
    simp only [inner_sub_left, inner_add_left, real_inner_smul_left, horth, o1] at this
    linarith
  have i2 : β t₂ * ⟪v t₂, e⟫ = (t₂ - t₁) * ⟪f, e⟫ := by
    have := congrArg (fun z => ⟪z, e⟫) e2
    simp only [inner_sub_left, inner_add_left, real_inner_smul_left, o1] at this
    linarith
  have i3 : |t₂ - t₁| * (1 / ((m : ℝ) + 1)) ≤ β t₂ * |⟪v t₂, e⟫| := by
    have hf0 : 0 ≤ ⟪f, e⟫ := le_trans (by positivity) f1
    rw [show β t₂ * |⟪v t₂, e⟫| = |β t₂ * ⟪v t₂, e⟫| by rw [abs_mul, abs_of_pos hβ2], i2, abs_mul,
      abs_of_nonneg hf0]
    exact mul_le_mul_of_nonneg_left f1 (abs_nonneg _)
  -- the distance of the two axes
  set Δ := (t₂ - t₁) • f + (a t₂ - a t₁) • p with hΔ
  have j1 : β t₂ • v t₂ - β t₁ • v t₁ = Δ := by
    rw [sub_eq_iff_eq_add.1 e2, sub_eq_iff_eq_add.1 e1, hΔ]; module
  have j2 : β t₂ * (2 * (1 - ⟪v t₂, v t₁⟫)) * β t₁ ≤ ‖Δ‖ ^ 2 := by
    rw [← j1, norm_sub_sq_real, norm_smul, norm_smul, u1, u2, real_inner_smul_left,
      real_inner_smul_right, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    nlinarith [sq_nonneg (β t₂ - β t₁)]
  have j3 : ‖Δ‖ ≤ |t₂ - t₁| * ‖f‖ + |a t₂ - a t₁| := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, hp, mul_one, Real.norm_eq_abs, Real.norm_eq_abs]
  have j4 : ‖Δ‖ ^ 2 ≤ 2 * (‖f‖ ^ 2 + 1) * (|t₂ - t₁| ^ 2 + |a t₂ - a t₁| ^ 2) := by
    have := pow_le_pow_left₀ (norm_nonneg Δ) j3 2
    nlinarith [sq_nonneg (|t₂ - t₁| * ‖f‖ - |a t₂ - a t₁|), sq_nonneg (|t₂ - t₁|),
      sq_nonneg (‖f‖ * |a t₂ - a t₁|)]
  have k1 : |t₂ - t₁| * (1 / ((m : ℝ) + 1)) * (1 / ((m : ℝ) + 1)) ≤ L * ‖Δ‖ ^ 2 := by
    rw [one_mul] at hbd
    have q0 : 0 ≤ 1 - ⟪v t₂, v t₁⟫ := by
      have := real_inner_le_norm (v t₂) (v t₁)
      rw [u1, u2] at this; linarith
    calc |t₂ - t₁| * (1 / ((m : ℝ) + 1)) * (1 / ((m : ℝ) + 1))
        ≤ β t₂ * |⟪v t₂, e⟫| * β t₁ := mul_le_mul i3 b1 (by positivity) (by positivity)
      _ ≤ β t₂ * (2 * L * (1 - ⟪v t₂, v t₁⟫)) * β t₁ := by gcongr
      _ = L * (β t₂ * (2 * (1 - ⟪v t₂, v t₁⟫)) * β t₁) := by ring
      _ ≤ L * ‖Δ‖ ^ 2 := mul_le_mul_of_nonneg_left j2 hL
  have k2 : |t₂ - t₁| ≤ C * ‖Δ‖ ^ 2 := by
    have := mul_le_mul_of_nonneg_right k1 (sq_nonneg ((m : ℝ) + 1))
    have e3 : |t₂ - t₁| * (1 / ((m : ℝ) + 1)) * (1 / ((m : ℝ) + 1)) * ((m : ℝ) + 1) ^ 2 =
        |t₂ - t₁| := by field_simp
    rw [e3] at this
    calc _ ≤ _ := this
      _ = _ := by rw [hC]; ring
  have k3 := mul_le_mul_of_nonneg_left j4 hC0
  have k4 : 0 ≤ |t₂ - t₁| ^ 2 + |a t₂ - a t₁| ^ 2 := by positivity
  calc |t₂ - t₁| ≤ C * ‖Δ‖ ^ 2 := k2
    _ ≤ _ := k3
    _ ≤ _ := by nlinarith

lemma null_bad [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] {p : E}
    (hp : ‖p‖ = 1) : μ (Bad h F p) = 0 := by
  set G : ℝ × ℝ × E × E × E → E := fun z => z.1 • z.2.2.1 - z.2.1 • p with hG
  have hGc : Continuous G := by fun_prop
  have hsub : Bad h F p ⊆ ⋃ (n : ℕ), ⋃ (m : ℕ),
      G '' badData h F p (TopologicalSpace.denseSeq E n) m := by
    rintro x ⟨β, a, v, w, w', hβ, hv, hc, hw, hw', ho, hne, rfl⟩
    obtain ⟨n, hn⟩ : ∃ n, 0 < ⟪TopologicalSpace.denseSeq E n, w' - w⟫ := by
      have hopen : IsOpen {f : E | 0 < ⟪f, w' - w⟫} :=
        isOpen_lt continuous_const (by fun_prop)
      obtain ⟨_, hy, ⟨n, rfl⟩⟩ := (TopologicalSpace.denseRange_denseSeq E).inter_open_nonempty _
        hopen ⟨w' - w, real_inner_self_pos.2 hne⟩
      exact ⟨n, hy⟩
    set f := TopologicalSpace.denseSeq E n
    obtain ⟨m, hm⟩ := exists_nat_ge (max (max (1 / β) β) (max |a| (1 / ⟪f, w' - w⟫)))
    simp only [max_le_iff] at hm
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hm
    have hm0 : (0 : ℝ) < m + 1 := by positivity
    refine mem_iUnion.2 ⟨n, mem_iUnion.2 ⟨m, (β, a, v, w, w'), ⟨⟨?_, by simp only; linarith⟩,
      abs_le.1 h3, hv, hc, hw, hw', ho, ?_⟩, rfl⟩⟩
    · exact (one_div_le hm0 hβ).2 (by linarith)
    · exact (one_div_le hm0 hn).2 (by linarith)
  refine measure_mono_null hsub (measure_iUnion_null fun n => measure_iUnion_null fun m => ?_)
  set f := TopologicalSpace.denseSeq E n
  have hmeas : MeasurableSet (G '' badData h F p f m) :=
    ((isCompact_badData S p f m).image hGc).isClosed.measurableSet
  have := ae_mem_of_ae_add_linearMap_mem (LinearMap.toSpanSingleton ℝ E f) volume μ
    hmeas.compl fun y => by
      have h1 := null_line S hp f y m
      rw [ae_iff]
      convert h1 using 2
      ext t
      simp [hG]
  rw [ae_iff] at this
  simp only [mem_compl_iff, not_not] at this
  exact this

/-- Almost every arc from `p` is transverse at every thick axis, so its end can be reached. -/
lemma reach [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (hfin : 1 < Module.finrank ℝ E) {p wp : E} (hp : ‖p‖ = 1) (hwp : wp ∈ slots h F p) :
    ∀ᵐ x ∂μ, x ≠ 0 ∧ ∀ wx ∈ slots h F (‖x‖⁻¹ • x),
      JoinedIn (copies h F) (p, wp) (‖x‖⁻¹ • x, wx) := by
  have hp0 : p ≠ 0 := by rw [← norm_ne_zero_iff, hp]; norm_num
  have n1 : ∀ᵐ x ∂μ, x ∉ Submodule.span ℝ {p} := by
    have := Measure.addHaar_submodule μ (Submodule.span ℝ {p}) fun htop => by
      have h1 := finrank_span_singleton (K := ℝ) hp0
      rw [htop, finrank_top] at h1
      omega
    rw [ae_iff]; simpa using this
  have n2 : ∀ᵐ x ∂μ, x ∉ Bad h F p := by
    rw [ae_iff]; simpa using null_bad S μ hp
  have n3 : ∀ᵐ x ∂μ, IsThick h F p →
      ∃ w ∈ slots h F p, ∃ w' ∈ slots h F p, ⟪x, w' - w⟫ ≠ 0 := by
    by_cases hth : IsThick h F p
    · obtain ⟨w, hw, w', hw', hne⟩ := not_subsingleton_iff.1 hth.2
      have hne' : w' - w ≠ 0 := sub_ne_zero.2 hne.symm
      have := Measure.addHaar_submodule μ (Submodule.span ℝ {w' - w})ᗮ fun htop => by
        have h1 : w' - w ∈ (Submodule.span ℝ {w' - w})ᗮ := htop ▸ Submodule.mem_top
        rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at h1
        exact hne' (inner_self_eq_zero.1 h1)
      have h2 : ∀ᵐ x ∂μ, x ∉ (Submodule.span ℝ {w' - w})ᗮ := by
        rw [ae_iff]; simpa using this
      filter_upwards [h2] with x hx _
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at hx
      exact ⟨w, hw, w', hw', hx⟩
    · exact Eventually.of_forall fun x hx => absurd hx hth
  filter_upwards [n1, n2, n3] with x h1 h2 h3
  have hx0 : x ≠ 0 := fun h0 => h1 (h0 ▸ Submodule.zero_mem _)
  refine ⟨hx0, fun wx hwx => ?_⟩
  have hnx : 0 < ‖x‖ := norm_pos_iff.2 hx0
  set y := x - ⟪x, p⟫ • p with hy
  have hy0 : y ≠ 0 := fun h0 => h1 (by
    rw [sub_eq_zero.1 h0]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self p))
  have hny : 0 < ‖y‖ := norm_pos_iff.2 hy0
  have hpy : ⟪p, y⟫ = 0 := by
    rw [hy, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hp,
      real_inner_comm]; ring
  set ω := ‖y‖⁻¹ • y with hω
  have hω1 : ‖ω‖ = 1 := by rw [hω, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hny.ne']
  have hpω : ⟪p, ω⟫ = 0 := by rw [hω, real_inner_smul_right, hpy, mul_zero]
  have hyω : y = ‖y‖ • ω := by rw [hω, smul_smul, mul_inv_cancel₀ hny.ne', one_smul]
  have hxe : x = ⟪x, p⟫ • p + ‖y‖ • ω := by rw [← hyω, hy]; abel
  have hxn : ‖x‖ ^ 2 = ⟪x, p⟫ ^ 2 + ‖y‖ ^ 2 := by
    conv_lhs => rw [hxe]
    rw [norm_add_sq_real, norm_smul, norm_smul, hp, hω1, real_inner_smul_left,
      real_inner_smul_right, hpω]
    simp
  set γ : ℝ → E := fun t => Real.cos t • p + Real.sin t • ω with hγ
  set γ' : ℝ → E := fun t => -Real.sin t • p + Real.cos t • ω with hγ'
  have hγ1 : ∀ t, ‖γ t‖ = 1 := fun t => by
    have : ‖γ t‖ ^ 2 = 1 := by
      rw [hγ, norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
        hpω, hp, hω1]
      simp
    nlinarith [norm_nonneg (γ t)]
  have hγd : ∀ t, HasDerivAt γ (γ' t) t := fun t =>
    ((Real.hasDerivAt_cos t).smul_const p).add ((Real.hasDerivAt_sin t).smul_const ω)
  obtain ⟨t₀, ht0, htpi, hcos, hsin⟩ : ∃ t₀, 0 < t₀ ∧ t₀ < Real.pi ∧
      Real.cos t₀ = ⟪x, p⟫ / ‖x‖ ∧ Real.sin t₀ = ‖y‖ / ‖x‖ := by
    have hsq : (⟪x, p⟫ / ‖x‖) ^ 2 + (‖y‖ / ‖x‖) ^ 2 = 1 := by
      field_simp; linarith
    have hpos : 0 < ‖y‖ / ‖x‖ := by positivity
    refine ⟨Real.arccos (⟪x, p⟫ / ‖x‖), Real.arccos_pos.2 (by nlinarith), ?_,
      Real.cos_arccos (by nlinarith) (by nlinarith), ?_⟩
    · refine lt_of_le_of_ne (Real.arccos_le_pi _) fun h0 => ?_
      rw [Real.arccos_eq_pi] at h0; nlinarith
    · rw [Real.sin_arccos, show 1 - (⟪x, p⟫ / ‖x‖) ^ 2 = (‖y‖ / ‖x‖) ^ 2 by linarith,
        Real.sqrt_sq hpos.le]
  have hend : γ t₀ = ‖x‖⁻¹ • x := by
    have e1 : ‖x‖⁻¹ • x = ‖x‖⁻¹ • (⟪x, p⟫ • p + ‖y‖ • ω) := congrArg (‖x‖⁻¹ • ·) hxe
    rw [e1]
    simp only [hγ, hcos, hsin, div_eq_inv_mul, smul_add, smul_smul]
  have hstart : γ 0 = p := by simp [hγ]
  rw [← hend] at hwx ⊢
  have := arc_lift S hγ1 hγd ht0.le (wa := wp) (wb := wx) (fun t ht hth => ?_)
    (by rw [hstart]; exact hwp) hwx
  · rwa [hstart] at this
  rcases ht.1.eq_or_lt with h0 | h0
  · -- at the start the direction of the arc is generic
    subst h0
    rw [hstart] at hth ⊢
    obtain ⟨w, hw, w', hw', hne⟩ := h3 hth
    refine ⟨w, hw, w', hw', fun hz => hne ?_⟩
    have horth : ⟪p, w' - w⟫ = 0 := slots_orth S hp hth.1 one_pos hw
      (by rw [one_smul, add_sub_cancel]; exact hw')
    have hz' : ⟪ω, w' - w⟫ = 0 := by simpa [hγ'] using hz
    rw [hxe, inner_add_left, real_inner_smul_left, real_inner_smul_left, horth, hz']; ring
  · by_contra hcon
    push Not at hcon
    obtain ⟨w, hw, w', hw', hne⟩ := not_subsingleton_iff.1 hth.2
    have hz := hcon w hw w' hw'
    have horth : ⟪γ t, w' - w⟫ = 0 := slots_orth S (hγ1 t) hth.1 one_pos hw
      (by rw [one_smul, add_sub_cancel]; exact hw')
    have hst : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi h0 (ht.2.trans_lt htpi)
    have hpe : p = Real.cos t • γ t - Real.sin t • γ' t := by
      simp only [hγ, hγ']
      have : p = (Real.cos t ^ 2 + Real.sin t ^ 2) • p := by
        rw [Real.cos_sq_add_sin_sq, one_smul]
      conv_lhs => rw [this]
      module
    refine h2 ⟨‖y‖ / Real.sin t, ‖y‖ / Real.sin t * Real.cos t - ⟪x, p⟫, γ t, w, w', by positivity,
      hγ1 t, hth.1, hw, hw', ?_, sub_ne_zero.2 hne.symm, ?_⟩
    · rw [hpe, inner_sub_left, real_inner_smul_left, real_inner_smul_left, horth, hz]; ring
    · conv_lhs => rw [hxe]
      have : ‖y‖ • ω = (‖y‖ / Real.sin t * Real.sin t) • ω := by rw [div_mul_cancel₀ _ hst.ne']
      rw [this]
      simp only [hγ]
      module

/-- **The set of all copies is path connected.** -/
theorem joined_copies (hfin : 1 < Module.finrank ℝ E) {p q : E × E} (hp : p ∈ copies h F)
    (hq : q ∈ copies h F) : JoinedIn (copies h F) p q := by
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  obtain ⟨x, ⟨hx0, h1⟩, -, h2⟩ := ((reach S Measure.addHaar hfin hp.1 hp.2).and
    (reach S Measure.addHaar hfin hq.1 hq.2)).exists
  have hx1 : ‖‖x‖⁻¹ • x‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hx0)]
  obtain ⟨w, hw⟩ := S.nonempty _ hx1
  exact (h1 w hw).trans (h2 w hw).symm

end CroftRotation
