import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Smooth strictly convex norms with prescribed unit vectors

This file replaces the convex extension theorem of Azagra and Mudarra in the written proof.  From
a compact family of points `x i` with functionals `φ i` it constructs a norm, differentiable away
from zero and strictly convex, for which every `x i` is a unit vector supported by `φ i`.

The first step (`exists_smooth`) gives a differentiable norm `M`, the support function of the set
`body X ξ`.  That set is strictly convex, so the maximum defining `M z` has a unique maximizer.
The second step (`exists_smooth_strict`) uses the square root of `M z ^ 2 + l * ‖z‖ ^ 2`.
-/

namespace InfiniteMidpointSets

open Set Filter Topology
open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A support function of a compact set is differentiable at `z` if the maximizer at `z` is
unique. -/
lemma differentiableAt_of_unique {B : Set V} (hB : IsCompact B) {M : V → ℝ}
    (hatt : ∀ z, ∃ v ∈ B, ⟪v, z⟫ = M z) (hle : ∀ v ∈ B, ∀ z, ⟪v, z⟫ ≤ M z)
    {z a : V} (ha : a ∈ B) (haz : ⟪a, z⟫ = M z)
    (huniq : ∀ v ∈ B, ⟪v, z⟫ = M z → v = a) : DifferentiableAt ℝ M z := by
  refine HasFDerivAt.differentiableAt (f' := innerSL ℝ a) ?_
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro η hη
  obtain ⟨R, hR⟩ := hB.isBounded.exists_norm_le
  have hR0 : 0 ≤ R := (norm_nonneg a).trans (hR a ha)
  have key : ∃ g > 0, ∀ v ∈ B, η ≤ ‖v - a‖ → ⟪v, z⟫ ≤ M z - g := by
    have hC : IsCompact (B ∩ {v | η ≤ ‖v - a‖}) :=
      hB.inter_right (isClosed_le continuous_const (by fun_prop))
    rcases (B ∩ {v | η ≤ ‖v - a‖}).eq_empty_or_nonempty with h | h
    · refine ⟨1, one_pos, fun v hv hv' => ?_⟩
      have : v ∈ B ∩ {v | η ≤ ‖v - a‖} := ⟨hv, hv'⟩
      simp [h] at this
    · obtain ⟨v₀, hv₀, hmax⟩ := hC.exists_isMaxOn h
        (f := fun v => ⟪v, z⟫) (by fun_prop)
      refine ⟨M z - ⟪v₀, z⟫, ?_, fun v hv hv' => ?_⟩
      · refine sub_pos.2 (lt_of_le_of_ne (hle _ hv₀.1 z) fun h' => ?_)
        have h1 := hv₀.2
        rw [huniq _ hv₀.1 h'] at h1
        simp at h1
        linarith
      · have := hmax ⟨hv, hv'⟩
        simp only [mem_ofPred_eq] at this
        linarith
  obtain ⟨g, hg, hgB⟩ := key
  have hs : ∀ᶠ h : V in 𝓝 0, (2 * R + 1) * ‖h‖ < g := by
    have : Tendsto (fun h : V => (2 * R + 1) * ‖h‖) (𝓝 0) (𝓝 ((2 * R + 1) * ‖(0 : V)‖)) :=
      Continuous.tendsto (by fun_prop) 0
    rw [norm_zero, mul_zero] at this
    exact this.eventually (gt_mem_nhds hg)
  filter_upwards [hs] with h hh
  obtain ⟨v, hv, hvz⟩ := hatt (z + h)
  have h1 := hle a ha (z + h)
  have h2 := hle v hv z
  rw [inner_add_right] at h1 hvz
  have h3 : ⟪v, h⟫ ≤ R * ‖h‖ := (real_inner_le_norm _ _).trans (by gcongr; exact hR v hv)
  have h4 : -(R * ‖h‖) ≤ ⟪a, h⟫ := by
    have := abs_real_inner_le_norm a h
    have h5 : ‖a‖ * ‖h‖ ≤ R * ‖h‖ := by gcongr; exact hR a ha
    linarith [(abs_le.1 this).1]
  have h6 : ‖v - a‖ < η := by
    by_contra hcon
    have := hgB v hv (not_lt.1 hcon)
    nlinarith [norm_nonneg h]
  have h7 : ⟪v - a, h⟫ ≤ η * ‖h‖ := (real_inner_le_norm _ _).trans (by gcongr)
  rw [inner_sub_left] at h7
  rw [Real.norm_eq_abs, innerSL_apply_apply, abs_le]
  constructor <;> nlinarith [norm_nonneg h]

section Body

variable {ι : Type*} (X ξ : ι → V)

/-- The quadratic forms whose common unit ball is `body X ξ`.  For `e = 0` this is the square of
the functional `X j`. -/
noncomputable def form (j : ι) (e δ : ℝ) (v : V) : ℝ :=
  (1 - e * δ) * ⟪v, X j⟫ ^ 2 + e * ‖v - ⟪v, X j⟫ • ξ j‖ ^ 2

/-- The admissible parameters: those forms that are at most one at every point `ξ i`. -/
def params : Set (ι × ℝ × ℝ) :=
  {w | w.2.1 ∈ Icc (0 : ℝ) (1 / 2) ∧ w.2.2 ∈ Icc (0 : ℝ) (1 / 2) ∧
    ∀ i, form X ξ w.1 w.2.1 w.2.2 (ξ i) ≤ 1}

/-- The common unit ball of all admissible forms. -/
def body : Set V := {v | ∀ w ∈ params X ξ, form X ξ w.1 w.2.1 w.2.2 v ≤ 1}

variable {X ξ}

lemma form_smul (j : ι) (e δ r : ℝ) (v : V) :
    form X ξ j e δ (r • v) = r ^ 2 * form X ξ j e δ v := by
  have : r • v - ⟪r • v, X j⟫ • ξ j = r • (v - ⟪v, X j⟫ • ξ j) := by
    rw [real_inner_smul_left, smul_sub, smul_smul]
  rw [form, this, norm_smul, real_inner_smul_left, mul_pow, mul_pow, Real.norm_eq_abs, sq_abs,
    form]
  ring

lemma form_parallelogram (j : ι) (e δ : ℝ) (a b : V) :
    form X ξ j e δ (a + b) + form X ξ j e δ (a - b)
      = 2 * form X ξ j e δ a + 2 * form X ξ j e δ b := by
  have h1 : a + b - ⟪a + b, X j⟫ • ξ j
      = (a - ⟪a, X j⟫ • ξ j) + (b - ⟪b, X j⟫ • ξ j) := by
    rw [inner_add_left, add_smul]; abel
  have h2 : a - b - ⟪a - b, X j⟫ • ξ j
      = (a - ⟪a, X j⟫ • ξ j) - (b - ⟪b, X j⟫ • ξ j) := by
    rw [inner_sub_left, sub_smul]; abel
  have h3 := parallelogram_law_with_norm ℝ (a - ⟪a, X j⟫ • ξ j) (b - ⟪b, X j⟫ • ξ j)
  rw [form, form, h1, h2, inner_add_left, inner_sub_left, form, form]
  linear_combination e * h3

lemma form_nonneg {j : ι} {e δ : ℝ} (he : e ∈ Icc (0 : ℝ) (1 / 2)) (hδ : δ ∈ Icc (0 : ℝ) (1 / 2))
    (v : V) : 0 ≤ form X ξ j e δ v := by
  have : 0 ≤ 1 - e * δ := by nlinarith [he.1, he.2, hδ.1, hδ.2]
  have := he.1
  unfold form
  positivity

lemma eq_zero_of_form {j : ι} {e δ : ℝ} (he0 : 0 < e) (he : e ≤ 1 / 2)
    (hδ : δ ∈ Icc (0 : ℝ) (1 / 2)) {v : V} (hv : form X ξ j e δ v ≤ 0) : v = 0 := by
  have h1 : 1 / 2 ≤ 1 - e * δ := by nlinarith [hδ.1, hδ.2]
  unfold form at hv
  have h2 : ⟪v, X j⟫ ^ 2 = 0 := by
    nlinarith [sq_nonneg ⟪v, X j⟫, mul_nonneg he0.le (sq_nonneg ‖v - ⟪v, X j⟫ • ξ j‖)]
  have h3 : ‖v - ⟪v, X j⟫ • ξ j‖ ^ 2 = 0 := by
    rw [h2] at hv
    nlinarith [sq_nonneg ‖v - ⟪v, X j⟫ • ξ j‖]
  have h4 : ⟪v, X j⟫ = 0 := by simpa using h2
  simpa [h4] using h3

variable [TopologicalSpace ι]

lemma continuous_form (hX : Continuous X) (hξ : Continuous ξ) :
    Continuous fun p : (ι × ℝ × ℝ) × V => form X ξ p.1.1 p.1.2.1 p.1.2.2 p.2 := by
  unfold form
  fun_prop

lemma isCompact_params [CompactSpace ι] (hX : Continuous X) (hξ : Continuous ξ) :
    IsCompact (params X ξ) := by
  have h : IsCompact ((univ : Set ι) ×ˢ (Icc (0 : ℝ) (1 / 2) ×ˢ Icc (0 : ℝ) (1 / 2))) :=
    isCompact_univ.prod (isCompact_Icc.prod isCompact_Icc)
  refine h.of_isClosed_subset ?_ fun w hw => ⟨mem_univ _, hw.1, hw.2.1⟩
  have h1 : IsClosed {w : ι × ℝ × ℝ | ∀ i, form X ξ w.1 w.2.1 w.2.2 (ξ i) ≤ 1} := by
    rw [ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le
      ((continuous_form hX hξ).comp (continuous_id.prodMk continuous_const)) continuous_const
  exact (isClosed_Icc.preimage (by fun_prop : Continuous fun w : ι × ℝ × ℝ => w.2.1)).inter
    ((isClosed_Icc.preimage (by fun_prop : Continuous fun w : ι × ℝ × ℝ => w.2.2)).inter h1)

lemma isClosed_body (hX : Continuous X) (hξ : Continuous ξ) : IsClosed (body X ξ) := by
  have : body X ξ = ⋂ w ∈ params X ξ, {v | form X ξ w.1 w.2.1 w.2.2 v ≤ 1} := by
    ext v; simp [body]
  rw [this]
  exact isClosed_biInter fun w _ => isClosed_le
    ((continuous_form hX hξ).comp (continuous_const.prodMk continuous_id)) continuous_const

variable (h1 : ∀ i, ⟪ξ i, X i⟫ = 1) (h2 : ∀ i j, i ≠ j → |⟪ξ i, X j⟫| < 1)
include h1 h2

omit [TopologicalSpace ι] in
lemma sq_inner_le (i j : ι) : ⟪ξ i, X j⟫ ^ 2 ≤ 1 := by
  rcases eq_or_ne i j with rfl | h
  · simp [h1]
  · exact (sq_le_one_iff_abs_le_one _).2 (h2 i j h).le

omit [TopologicalSpace ι] in
lemma zero_mem_params (j : ι) : (j, (0 : ℝ), (0 : ℝ)) ∈ params X ξ := by
  refine ⟨by norm_num, by norm_num, fun i => ?_⟩
  simpa [form] using sq_inner_le h1 h2 i j

/-- For every index `j` and every positive `δ` some form with a positive `e` is admissible. -/
lemma exists_param [CompactSpace ι] (hξ : Continuous ξ) (j : ι) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) : ∃ e, 0 < e ∧ (j, e, δ) ∈ params X ξ := by
  set q : ι → ℝ := fun i => ‖ξ i - ⟪ξ i, X j⟫ • ξ j‖ ^ 2 with hq
  have hqc : Continuous q := by fun_prop
  obtain ⟨Q, hQ⟩ := (isCompact_range hqc).bddAbove
  have hQ' : ∀ i, q i ≤ Q := fun i => hQ (mem_range_self i)
  have hQ0 : 0 ≤ Q := (sq_nonneg _).trans (hQ' j)
  have hw : ∃ g, 0 < g ∧ ∀ i, δ * ⟪ξ i, X j⟫ ^ 2 ≤ q i → ⟪ξ i, X j⟫ ^ 2 ≤ 1 - g := by
    have hC : IsCompact {i | δ * ⟪ξ i, X j⟫ ^ 2 ≤ q i} :=
      (isClosed_le (by fun_prop) hqc).isCompact
    rcases {i | δ * ⟪ξ i, X j⟫ ^ 2 ≤ q i}.eq_empty_or_nonempty with h | h
    · refine ⟨1, one_pos, fun i hi => ?_⟩
      have : i ∈ {i | δ * ⟪ξ i, X j⟫ ^ 2 ≤ q i} := hi
      simp [h] at this
    · obtain ⟨i₀, hi₀, hmax⟩ := hC.exists_isMaxOn h
        (f := fun i => ⟪ξ i, X j⟫ ^ 2) (by fun_prop)
      have hne : i₀ ≠ j := by
        rintro rfl
        simp only [hq, mem_ofPred_eq, h1] at hi₀
        simp at hi₀
        linarith
      refine ⟨1 - ⟪ξ i₀, X j⟫ ^ 2, sub_pos.2 ((sq_lt_one_iff_abs_lt_one _).2 (h2 _ _ hne)),
        fun i hi => ?_⟩
      have := hmax hi
      simp only [mem_ofPred_eq] at this
      linarith
  obtain ⟨g, hg, hgi⟩ := hw
  have he : 0 < min (1 / 2) (g / (Q + 1)) := lt_min (by norm_num) (by positivity)
  refine ⟨min (1 / 2) (g / (Q + 1)), he, ⟨he.le, min_le_left _ _⟩, ⟨hδ0.le, hδ⟩, fun i => ?_⟩
  have heg : min (1 / 2) (g / (Q + 1)) * (Q + 1) ≤ g :=
    (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  set e := min (1 / 2) (g / (Q + 1))
  change (1 - e * δ) * ⟪ξ i, X j⟫ ^ 2 + e * q i ≤ 1
  have h3 := sq_inner_le h1 h2 i j
  rcases le_total (δ * ⟪ξ i, X j⟫ ^ 2) (q i) with h | h
  · have h4 := hgi i h
    have h5 : e * q i ≤ e * Q := by gcongr; exact hQ' i
    have h6 : 0 ≤ e * δ * ⟪ξ i, X j⟫ ^ 2 := by positivity
    nlinarith
  · have h5 : e * q i ≤ e * (δ * ⟪ξ i, X j⟫ ^ 2) := by gcongr
    nlinarith

omit [TopologicalSpace ι] in
lemma sq_inner_le_of_mem_body {v : V} (hv : v ∈ body X ξ) (j : ι) : ⟪v, X j⟫ ^ 2 ≤ 1 := by
  simpa [form] using hv _ (zero_mem_params h1 h2 j)

lemma isCompact_body [FiniteDimensional ℝ V] [CompactSpace ι] [Nonempty ι]
    (hX : Continuous X) (hξ : Continuous ξ) : IsCompact (body X ξ) := by
  obtain ⟨j⟩ := ‹Nonempty ι›
  obtain ⟨e, he, hp⟩ := exists_param h1 h2 hξ j (δ := 1 / 2) (by norm_num) le_rfl
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_body hX hξ) ?_
  refine isBounded_iff_forall_norm_le.2 ⟨(1 / e + 1) + ‖ξ j‖, fun v hv => ?_⟩
  have h3 := hv _ hp
  have h4 := sq_inner_le_of_mem_body h1 h2 hv j
  have h5 : (1 / 2 : ℝ) ≤ 1 - e * (1 / 2) := by have := hp.1.2; norm_num at this; linarith
  simp only [form] at h3
  set q := ‖v - ⟪v, X j⟫ • ξ j‖
  have h6 : e * q ^ 2 ≤ 1 := by nlinarith [sq_nonneg ⟪v, X j⟫]
  have h7 : q ≤ 1 / e + 1 := by
    have : q ^ 2 ≤ 1 / e := by rw [le_div_iff₀ he]; linarith
    nlinarith [sq_nonneg (q - 1)]
  have h8 : ‖v‖ ≤ q + ‖⟪v, X j⟫ • ξ j‖ := by
    simpa using norm_add_le (v - ⟪v, X j⟫ • ξ j) (⟪v, X j⟫ • ξ j)
  have h9 : ‖⟪v, X j⟫ • ξ j‖ ≤ ‖ξ j‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) ((sq_le_one_iff_abs_le_one _).1 h4)
  linarith

omit h1 h2 in
/-- The set `body X ξ` contains a ball around zero. -/
lemma exists_ball_subset_body [CompactSpace ι] (hX : Continuous X) (hξ : Continuous ξ) :
    ∃ r > 0, ∀ v : V, ‖v‖ ≤ r → v ∈ body X ξ := by
  obtain ⟨A, hA⟩ := (isCompact_range hX.norm).bddAbove
  obtain ⟨C, hC⟩ := (isCompact_range hξ.norm).bddAbove
  have hA' : ∀ i, ‖X i‖ ≤ |A| := fun i => (hA (mem_range_self i)).trans (le_abs_self A)
  have hC' : ∀ i, ‖ξ i‖ ≤ |C| := fun i => (hC (mem_range_self i)).trans (le_abs_self C)
  set D := |A| + (1 + |A| * |C|) + 1
  have hD : 0 < D := by positivity
  refine ⟨1 / D, by positivity, fun v hv w hw => ?_⟩
  have h3 : |⟪v, X w.1⟫| ≤ |A| * ‖v‖ := (abs_real_inner_le_norm _ _).trans (by
    rw [mul_comm]; gcongr; exact hA' _)
  have h4 : ‖v - ⟪v, X w.1⟫ • ξ w.1‖ ≤ (1 + |A| * |C|) * ‖v‖ := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    have : |⟪v, X w.1⟫| * ‖ξ w.1‖ ≤ |A| * ‖v‖ * |C| := by gcongr; exact hC' _
    linarith
  have hvD : D * ‖v‖ ≤ 1 := by rw [le_div_iff₀ hD] at hv; linarith
  have h5 : |⟪v, X w.1⟫| + ‖v - ⟪v, X w.1⟫ • ξ w.1‖ ≤ 1 := by
    have : D * ‖v‖ = |A| * ‖v‖ + (1 + |A| * |C|) * ‖v‖ + ‖v‖ := by ring
    linarith [norm_nonneg v]
  obtain ⟨he, hδ, -⟩ := hw
  unfold form
  rw [← sq_abs ⟪v, X w.1⟫]
  have h6 : 0 ≤ w.2.1 * w.2.2 := mul_nonneg he.1 hδ.1
  have h7 := abs_nonneg ⟪v, X w.1⟫
  have h8 := norm_nonneg (v - ⟪v, X w.1⟫ • ξ w.1)
  have h9 : w.2.1 * ‖v - ⟪v, X w.1⟫ • ξ w.1‖ ^ 2 ≤ 1 * ‖v - ⟪v, X w.1⟫ • ξ w.1‖ ^ 2 := by
    gcongr; linarith [he.2]
  nlinarith [mul_nonneg h6 (sq_nonneg |⟪v, X w.1⟫|), mul_nonneg h7 h8]

/-- The set `body X ξ` is strictly convex: the midpoint of two distinct points can be scaled up
a little without leaving the set. -/
lemma exists_scale_midpoint [CompactSpace ι] [Nonempty ι] (hX : Continuous X) (hξ : Continuous ξ)
    {a b : V} (ha : a ∈ body X ξ) (hb : b ∈ body X ξ) (hab : a ≠ b) :
    ∃ s : ℝ, 1 < s ∧ s • (a + b) ∈ {v | (1 / 2 : ℝ) • v ∈ body X ξ} := by
  have hne : (params X ξ).Nonempty :=
    ⟨_, zero_mem_params h1 h2 (Classical.arbitrary ι)⟩
  obtain ⟨w, hw, hmax⟩ := (isCompact_params hX hξ).exists_isMaxOn hne
    (f := fun w => form X ξ w.1 w.2.1 w.2.2 (a + b))
    ((continuous_form hX hξ).comp (continuous_id.prodMk continuous_const)).continuousOn
  have hlt : form X ξ w.1 w.2.1 w.2.2 (a + b) < 4 := by
    obtain ⟨j, e, δ⟩ := w
    have hp := form_parallelogram (X := X) (ξ := ξ) j e δ a b
    have h3 := ha _ hw
    have h4 := hb _ hw
    simp only at h3 h4 ⊢
    by_contra hcon
    rw [not_lt] at hcon
    have h5 : form X ξ j e δ (a - b) ≤ 0 := by linarith
    rcases hw.1.1.eq_or_lt with he | he
    · simp only at he
      subst he
      simp only [form, zero_mul, sub_zero, one_mul, add_zero] at h3 h4 h5 hcon
      have h6 : ⟪a - b, X j⟫ = 0 := by nlinarith [sq_nonneg ⟪a - b, X j⟫]
      rw [inner_sub_left, sub_eq_zero] at h6
      rw [inner_add_left, h6] at hcon
      have h7 : ⟪b, X j⟫ ^ 2 = 1 := by nlinarith
      have h8 : ∀ c ∈ body X ξ, ⟪c, X j⟫ ^ 2 = 1 → c = ⟪c, X j⟫ • ξ j := by
        intro c hc hc1
        by_contra hcne
        have hpos : 0 < ‖c - ⟪c, X j⟫ • ξ j‖ ^ 2 := by
          have := norm_pos_iff.2 (sub_ne_zero.2 hcne)
          positivity
        obtain ⟨e, he, hp⟩ := exists_param h1 h2 hξ j
          (δ := min (1 / 2) (‖c - ⟪c, X j⟫ • ξ j‖ ^ 2 / 2))
          (lt_min (by norm_num) (by positivity)) (min_le_left _ _)
        have h9 := hc _ hp
        simp only [form, hc1] at h9
        have h10 := min_le_right (1 / 2) (‖c - ⟪c, X j⟫ • ξ j‖ ^ 2 / 2)
        nlinarith
      refine hab ?_
      rw [h8 a ha (by rw [h6, h7]), h8 b hb h7, h6]
    · exact hab (sub_eq_zero.1 (eq_zero_of_form he hw.1.2 hw.2.1 h5))
  set m := form X ξ w.1 w.2.1 w.2.2 (a + b)
  have hm0 : 0 ≤ m := form_nonneg hw.1 hw.2.1 _
  refine ⟨1 + (4 - m) / 16, by linarith, fun u hu => ?_⟩
  have h3 := hmax hu
  simp only [mem_ofPred_eq] at h3
  rw [form_smul, form_smul]
  have h4 := form_nonneg (X := X) (ξ := ξ) (j := u.1) hu.1 hu.2.1 (a + b)
  have h5 : (1 + (4 - m) / 16) ^ 2 * form X ξ u.1 u.2.1 u.2.2 (a + b)
      ≤ (1 + (4 - m) / 16) ^ 2 * m := by gcongr
  have h6 : (1 + (4 - m) / 16) ^ 2 * m ≤ 4 := by
    nlinarith [mul_nonneg hm0 (sub_nonneg.2 hlt.le), sq_nonneg (4 - m),
      mul_nonneg (mul_nonneg hm0 (sub_nonneg.2 hlt.le)) hm0]
  nlinarith

/-- A compact family of points `X i` with functionals `ξ i` such that `⟪ξ i, X i⟫ = 1` and
`|⟪ξ i, X j⟫| < 1` for `i ≠ j` has a norm, differentiable away from zero, in which every `X i` is
a unit vector supported by `ξ i`. -/
theorem exists_smooth [FiniteDimensional ℝ V] [CompactSpace ι] [Nonempty ι]
    (hX : Continuous X) (hξ : Continuous ξ) :
    ∃ M : V → ℝ, (∀ z, 0 ≤ M z) ∧ (∀ z w, M (z + w) ≤ M z + M w) ∧
      (∀ (r : ℝ) z, M (r • z) = |r| * M z) ∧ (∀ z, z ≠ 0 → DifferentiableAt ℝ M z) ∧
      (∀ i, M (X i) = 1) ∧ ∀ i z, ⟪ξ i, z⟫ ≤ M z := by
  have hB := isCompact_body h1 h2 hX hξ
  obtain ⟨r, hr, hball⟩ := exists_ball_subset_body hX hξ
  have hne : (body X ξ).Nonempty := ⟨0, hball 0 (by simpa using hr.le)⟩
  have hex : ∀ z, ∃ v ∈ body X ξ, ∀ u ∈ body X ξ, ⟪u, z⟫ ≤ ⟪v, z⟫ := fun z =>
    hB.exists_isMaxOn hne (f := fun v => ⟪v, z⟫) (by fun_prop)
  choose F hF hFmax using hex
  have hneg : ∀ v ∈ body X ξ, -v ∈ body X ξ := fun v hv w hw => by
    have := form_smul (X := X) (ξ := ξ) w.1 w.2.1 w.2.2 (-1) v
    rw [neg_one_smul] at this
    rw [this]
    simpa using hv w hw
  have hmem : ∀ i, ξ i ∈ body X ξ := fun i w hw => hw.2.2 i
  have hhom : ∀ (r : ℝ) z, 0 ≤ r → ⟪F (r • z), r • z⟫ = r * ⟪F z, z⟫ := by
    intro r z hr
    refine le_antisymm ?_ ?_
    · rw [real_inner_smul_right]
      exact mul_le_mul_of_nonneg_left (hFmax _ _ (hF _)) hr
    · have := hFmax (r • z) _ (hF z)
      rwa [real_inner_smul_right] at this
  have hev : ∀ z, ⟪F (-z), -z⟫ = ⟪F z, z⟫ := by
    intro z
    refine le_antisymm ?_ ?_
    · have := hFmax z _ (hneg _ (hF (-z)))
      rwa [inner_neg_left, ← inner_neg_right] at this
    · have := hFmax (-z) _ (hneg _ (hF z))
      rwa [inner_neg_neg] at this
  have hpos : ∀ z, z ≠ 0 → 0 < ⟪F z, z⟫ := by
    intro z hz
    have hz' := norm_pos_iff.2 hz
    have := hFmax z ((r / ‖z‖) • z) (hball _ (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]; field_simp; exact le_rfl))
    refine lt_of_lt_of_le ?_ this
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
    positivity
  refine ⟨fun z => ⟪F z, z⟫, fun z => ?_, fun z w => ?_, fun r z => ?_, fun z hz => ?_,
    fun i => ?_, fun i z => hFmax z _ (hmem i)⟩
  · rcases eq_or_ne z 0 with rfl | hz
    · simp
    · exact (hpos z hz).le
  · simp only [inner_add_right]
    exact add_le_add (hFmax z _ (hF _)) (hFmax w _ (hF _))
  · rcases le_total 0 r with h | h
    · rw [abs_of_nonneg h]; exact hhom r z h
    · rw [abs_of_nonpos h, ← hhom (-r) z (by linarith), neg_smul]
      exact (hev _).symm
  · refine differentiableAt_of_unique hB (M := fun z => ⟪F z, z⟫) (fun z => ⟨F z, hF z, rfl⟩)
      (fun v hv z => hFmax z v hv) (hF z) rfl fun v hv hvz => ?_
    by_contra hcon
    obtain ⟨s, hs, hsm⟩ := exists_scale_midpoint h1 h2 hX hξ hv (hF z) hcon
    have := hFmax z _ hsm
    rw [real_inner_smul_left, real_inner_smul_left, inner_add_left, hvz] at this
    nlinarith [hpos z hz]
  · refine le_antisymm ?_ ?_
    · exact (abs_le.1 ((sq_le_one_iff_abs_le_one _).1
        (sq_inner_le_of_mem_body h1 h2 (hF (X i)) i))).2
    · rw [← h1 i]; exact hFmax _ _ (hmem i)

end Body

/-- The norm used in the construction: a compact family of points `x i` with functionals `φ i`
such that `⟪φ i, x i⟫ = 1`, with a quadratic gap at the other points of the family and their
negatives, has a norm that is differentiable away from zero and strictly convex, in which every
`x i` is a unit vector supported by `φ i`. -/
theorem exists_smooth_strict [FiniteDimensional ℝ V] {ι : Type*} [TopologicalSpace ι]
    [CompactSpace ι] [Nonempty ι] {x φ : ι → V} (hx : Continuous x) (hφ : Continuous φ)
    (h1 : ∀ i, ⟪φ i, x i⟫ = 1) {μ : ℝ} (hμ : 0 < μ)
    (h2 : ∀ i j, ⟪φ i, x j⟫ ≤ 1 - μ * ‖x i - x j‖ ^ 2)
    (h3 : ∀ i j, -1 + μ * ‖x i + x j‖ ^ 2 ≤ ⟪φ i, x j⟫)
    (hinj : ∀ i j, i ≠ j → x i ≠ x j ∧ x i ≠ -x j) :
    ∃ N : V → ℝ, (∀ z, z ≠ 0 → 0 < N z) ∧ (∀ z w, N (z + w) ≤ N z + N w) ∧
      (∀ (r : ℝ) z, N (r • z) = |r| * N z) ∧ (∀ z, z ≠ 0 → DifferentiableAt ℝ N z) ∧
      (∀ z w, N z = 1 → N w = 1 → z ≠ w → N (z + w) < 2) ∧
      (∀ i, N (x i) = 1) ∧ ∀ i z, ⟪φ i, z⟫ ≤ N z := by
  obtain ⟨R, hR⟩ := (isCompact_range hx.norm).bddAbove
  have hR' : ∀ i, ‖x i‖ ^ 2 ≤ R ^ 2 := fun i =>
    pow_le_pow_left₀ (norm_nonneg _) (hR (mem_range_self i)) 2
  obtain ⟨l, hl0, hlμ, hlR⟩ : ∃ l > 0, l ≤ μ / 4 ∧ l * R ^ 2 ≤ 1 / 4 := by
    refine ⟨min (μ / 4) (1 / (4 * (R ^ 2 + 1))), lt_min (by positivity) (by positivity),
      min_le_left _ _, ?_⟩
    have := (le_div_iff₀ (by positivity)).1 (min_le_right (μ / 4) (1 / (4 * (R ^ 2 + 1))))
    nlinarith [lt_min (show 0 < μ / 4 by positivity)
      (show 0 < 1 / (4 * (R ^ 2 + 1)) by positivity)]
  have hlx : ∀ i, l * ‖x i‖ ^ 2 ≤ 1 / 4 := fun i =>
    (mul_le_mul_of_nonneg_left (hR' i) hl0.le).trans hlR
  set s : ι → ℝ := fun i => √(1 - l * ‖x i‖ ^ 2) with hs
  have hs2 : ∀ i, s i ^ 2 = 1 - l * ‖x i‖ ^ 2 := fun i =>
    Real.sq_sqrt (by linarith [hlx i])
  have hs0 : ∀ i, 0 < s i := fun i => Real.sqrt_pos.2 (by linarith [hlx i])
  have hsc : Continuous s := by fun_prop
  -- the numerical estimate behind the strict inequality
  have key : ∀ y z : V, ∀ p : ℝ, l * ‖y‖ ^ 2 ≤ 1 / 4 → l * ‖z‖ ^ 2 ≤ 1 / 4 → y ≠ z →
      p ≤ 1 - μ * ‖y - z‖ ^ 2 → ∀ a > 0, ∀ b > 0, a ^ 2 = 1 - l * ‖y‖ ^ 2 →
      b ^ 2 = 1 - l * ‖z‖ ^ 2 → p - l * ⟪y, z⟫ < a * b := by
    intro y z p hy hz hyz hp a ha b hb ha2 hb2
    have hr : 0 < ‖y - z‖ ^ 2 := by
      have := norm_pos_iff.2 (sub_ne_zero.2 hyz)
      positivity
    have h4 := norm_sub_sq_real y z
    have h5 : l * (‖y‖ - ‖z‖) ^ 2 ≤ l * ‖y - z‖ ^ 2 := by
      have := abs_norm_sub_norm_le y z
      exact mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith [(abs_le.1 this).1])
        (abs_le.1 this).2) hl0.le
    have h6 : l * (‖y‖ + ‖z‖) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (‖y‖ - ‖z‖)]
    -- `a - b` is small
    have h7 : (a - b) ^ 2 ≤ l * ‖y - z‖ ^ 2 := by
      have h8 : (a - b) ^ 2 * (a + b) ^ 2
          = (l * (‖y‖ - ‖z‖) ^ 2) * (l * (‖y‖ + ‖z‖) ^ 2) := by
        have : (a - b) * (a + b) = -(l * ((‖y‖ - ‖z‖) * (‖y‖ + ‖z‖))) := by
          linear_combination ha2 - hb2
        calc _ = ((a - b) * (a + b)) ^ 2 := by ring
          _ = _ := by rw [this]; ring
      have h9 : 1 ≤ (a + b) ^ 2 := by nlinarith [mul_pos ha hb]
      have h10 : 0 ≤ l * (‖y‖ - ‖z‖) ^ 2 := by positivity
      nlinarith [sq_nonneg (a - b), mul_le_mul h5 h6 (by positivity) (by positivity)]
    nlinarith [mul_pos hμ hr, mul_le_mul_of_nonneg_right hlμ hr.le]
  obtain ⟨M, hM0, hMadd, hMsmul, hMd, hMx, hMξ⟩ := exists_smooth
    (X := fun i => (s i)⁻¹ • x i) (ξ := fun i => (s i)⁻¹ • (φ i - l • x i))
    (fun i => by
      have := hs0 i
      simp only [real_inner_smul_left, real_inner_smul_right, inner_sub_left, h1,
        real_inner_self_eq_norm_sq]
      rw [← hs2]; field_simp)
    (fun i j hij => by
      have hi := hs0 i
      have hj := hs0 j
      have e : ⟪(s i)⁻¹ • (φ i - l • x i), (s j)⁻¹ • x j⟫
          = (⟪φ i, x j⟫ - l * ⟪x i, x j⟫) / (s i * s j) := by
        simp only [real_inner_smul_left, real_inner_smul_right, inner_sub_left]
        field_simp
      rw [e, abs_div, abs_of_pos (mul_pos hi hj), div_lt_one (mul_pos hi hj), abs_lt]
      constructor
      · have := key (x i) (-x j) (-⟪φ i, x j⟫) (hlx i) (by rw [norm_neg]; exact hlx j)
          (hinj i j hij).2 (by rw [sub_neg_eq_add]; linarith [h3 i j]) _ hi _ hj (hs2 i)
          (by rw [norm_neg]; exact hs2 j)
        rw [inner_neg_right] at this
        linarith
      · exact key (x i) (x j) _ (hlx i) (hlx j) (hinj i j hij).1 (h2 i j) _ hi _ hj (hs2 i)
          (hs2 j))
    ((hsc.inv₀ fun i => (hs0 i).ne').smul hx)
    ((hsc.inv₀ fun i => (hs0 i).ne').smul (hφ.sub (hx.const_smul l)))
  have hMx' : ∀ i, M (x i) = s i := by
    intro i
    have h4 := hMx i
    simp only [hMsmul, abs_of_pos (inv_pos.2 (hs0 i))] at h4
    have := hs0 i
    field_simp at h4
    exact h4
  have hin : ∀ z, 0 ≤ M z ^ 2 + l * ‖z‖ ^ 2 := fun z => by positivity
  refine ⟨fun z => √(M z ^ 2 + l * ‖z‖ ^ 2), fun z hz => ?_, fun z w => ?_, fun r z => ?_,
    fun z hz => ?_, fun z w hz hw hzw => ?_, fun i => ?_, fun i z => ?_⟩
  · have := norm_pos_iff.2 hz
    exact Real.sqrt_pos.2 (by positivity)
  · have hzw := hMadd z w
    have h4 := norm_add_le z w
    have h5 := hM0 (z + w)
    have h6 := hM0 z
    have h7 := hM0 w
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h8 : M z * M w + l * (‖z‖ * ‖w‖)
        ≤ √(M z ^ 2 + l * ‖z‖ ^ 2) * √(M w ^ 2 + l * ‖w‖ ^ 2) := by
      rw [← Real.sqrt_mul (hin z)]
      refine Real.le_sqrt_of_sq_le ?_
      nlinarith [mul_nonneg hl0.le (sq_nonneg (M z * ‖w‖ - M w * ‖z‖))]
    have h9 : M (z + w) ^ 2 ≤ (M z + M w) ^ 2 := by gcongr
    have h10 : l * ‖z + w‖ ^ 2 ≤ l * (‖z‖ + ‖w‖) ^ 2 := by gcongr
    nlinarith [Real.sq_sqrt (hin z), Real.sq_sqrt (hin w)]
  · have : M (r • z) ^ 2 + l * ‖r • z‖ ^ 2 = |r| ^ 2 * (M z ^ 2 + l * ‖z‖ ^ 2) := by
      rw [hMsmul, norm_smul, Real.norm_eq_abs]; ring
    simp only [this]
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (abs_nonneg r)]
  · have hp := norm_pos_iff.2 hz
    refine DifferentiableAt.sqrt ?_ (by positivity)
    exact ((hMd z hz).pow 2).add ((differentiableAt_id.norm_sq ℝ).const_mul l)
  · simp only [Real.sqrt_eq_one] at hz hw
    have hp := norm_pos_iff.2 (sub_ne_zero.2 hzw)
    have h4 := parallelogram_law_with_norm ℝ z w
    have h5 : M (z + w) ^ 2 ≤ (M z + M w) ^ 2 := by
      have := hMadd z w
      have := hM0 (z + w)
      gcongr
    rw [Real.sqrt_lt' (by norm_num)]
    nlinarith [mul_pos hl0 (pow_pos hp 2), sq_nonneg (M z - M w)]
  · simp only [Real.sqrt_eq_one, hMx', hs2]
    ring
  · refine Real.le_sqrt_of_sq_le ?_
    have h4 := hMξ i z
    have h5 := hMξ i (-z)
    have h6 : M (-z) = M z := by simpa using hMsmul (-1) z
    have hi := hs0 i
    rw [h6, inner_neg_right] at h5
    have e : ⟪(s i)⁻¹ • (φ i - l • x i), z⟫ = (⟪φ i, z⟫ - l * ⟪x i, z⟫) / s i := by
      simp only [real_inner_smul_left, inner_sub_left]
      field_simp
    rw [e] at h4 h5
    have h7 : |⟪φ i, z⟫ - l * ⟪x i, z⟫| ≤ M z * s i := by
      rw [← neg_div, div_le_iff₀ hi] at h5
      rw [div_le_iff₀ hi] at h4
      exact abs_le.2 ⟨by linarith, h4⟩
    have h8 : |⟪φ i, z⟫| ≤ M z * s i + l * (‖x i‖ * ‖z‖) := by
      have h9 : |l * ⟪x i, z⟫| ≤ l * (‖x i‖ * ‖z‖) := by
        rw [abs_mul, abs_of_pos hl0]
        gcongr
        exact abs_real_inner_le_norm _ _
      have := abs_add_le (⟪φ i, z⟫ - l * ⟪x i, z⟫) (l * ⟪x i, z⟫)
      rw [sub_add_cancel] at this
      linarith
    have h10 : ⟪φ i, z⟫ ^ 2 ≤ (M z * s i + l * (‖x i‖ * ‖z‖)) ^ 2 := by
      rw [← sq_abs]; gcongr
    refine h10.trans ?_
    have h11 : (M z * s i + l * (‖x i‖ * ‖z‖)) ^ 2 + l * (M z * ‖x i‖ - s i * ‖z‖) ^ 2
        = (M z ^ 2 + l * ‖z‖ ^ 2) * (s i ^ 2 + l * ‖x i‖ ^ 2) := by ring
    rw [hs2] at h11
    nlinarith [mul_nonneg hl0.le (sq_nonneg (M z * ‖x i‖ - s i * ‖z‖))]

end InfiniteMidpointSets
