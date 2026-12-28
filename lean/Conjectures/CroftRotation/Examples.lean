import Conjectures.CroftRotation.Balls
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Convex.Slope

/-!
# Examples and a description of the class

Segments, hulls of two balls and prolate ellipsoids of revolution have the rotation property. A
compact convex set is the hull of a compact family of balls centred on the line `ℝ e` if and only
if its support function at a unit vector `z` is a convex function of `⟪z, e⟫`.
-/

namespace CroftRotation

open Topology Filter Set
open scoped RealInnerProductSpace

section General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A subgradient of a convex function on `[-1, 1]` at an interior point. -/
lemma exists_subgradient {F : ℝ → ℝ} (hF : ConvexOn ℝ (Icc (-1) 1) F) {c : ℝ}
    (hc : c ∈ Ioo (-1 : ℝ) 1) : ∃ t : ℝ, ∀ y ∈ Icc (-1 : ℝ) 1, F c + t * (y - c) ≤ F y := by
  set A := (fun x => (F c - F x) / (c - x)) '' Ico (-1) c with hA
  have hle : ∀ z ∈ Ioc c 1, ∀ a ∈ A, a ≤ (F z - F c) / (z - c) := by
    rintro z hz _ ⟨x, hx, rfl⟩
    exact hF.slope_mono_adjacent ⟨hx.1, (hx.2.trans hc.2).le⟩ ⟨(hc.1.trans hz.1).le, hz.2⟩
      hx.2 hz.1
  have hne : A.Nonempty := ⟨_, mem_image_of_mem _ ⟨le_rfl, hc.1⟩⟩
  have hbdd : BddAbove A := ⟨_, hle 1 ⟨hc.2, le_rfl⟩⟩
  refine ⟨sSup A, fun y hy => ?_⟩
  rcases lt_trichotomy y c with h | h | h
  · have h1 : (F c - F y) / (c - y) ≤ sSup A := le_csSup hbdd (mem_image_of_mem _ ⟨hy.1, h⟩)
    rw [div_le_iff₀ (by linarith)] at h1
    linarith
  · subst h; simp
  · have h1 : sSup A ≤ (F y - F c) / (y - c) := csSup_le hne (hle y ⟨h, hy.2⟩)
    rw [le_div_iff₀ (by linarith)] at h1
    linarith

/-- The support function of a hull of balls centred on `ℝ e`. -/
lemma supp_ballHull [FiniteDimensional ℝ E] {𝓑 : Set (E × ℝ)} (hB : IsCompact 𝓑) {e : E}
    {Q : Set (ℝ × ℝ)} (hQ : 𝓑 = (fun q : ℝ × ℝ => (q.1 • e, q.2)) '' Q)
    (hr : ∀ b ∈ 𝓑, 0 ≤ b.2) (hne : 𝓑.Nonempty) {F : ℝ → ℝ}
    (hF1 : ∀ c, ∀ q ∈ Q, q.2 + q.1 * c ≤ F c) (hF2 : ∀ c, ∃ q ∈ Q, q.2 + q.1 * c = F c) {z : E}
    (hz : ‖z‖ = 1) : supp (ballHull 𝓑) z = F ⟪z, e⟫ := by
  refine le_antisymm (supp_le (nonempty_ballHull hne hr) ?_) ?_
  · have hsub : ballHull 𝓑 ⊆ {x | ⟪x, z⟫ ≤ F ⟪z, e⟫} := by
      refine convexHull_min ?_ fun x hx y hy a b ha hb hab => ?_
      · intro x hx
        obtain ⟨b, hb, hx⟩ := mem_iUnion₂.1 hx
        rw [hQ] at hb
        obtain ⟨q, hq, rfl⟩ := hb
        rw [mem_closedBall_iff_norm] at hx
        have h1 := hF1 ⟪z, e⟫ q hq
        have h2 := real_inner_le_norm (x - q.1 • e) z
        rw [hz, mul_one, inner_sub_left, real_inner_smul_left, real_inner_comm] at h2
        change ⟪x, z⟫ ≤ _
        rw [real_inner_comm e z] at h1 ⊢
        simp only [real_inner_comm z] at h1 h2 hx ⊢
        linarith
      · have h1 : a * ⟪x, z⟫ + b * ⟪y, z⟫ ≤ a * F ⟪z, e⟫ + b * F ⟪z, e⟫ :=
          add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
        change ⟪a • x + b • y, z⟫ ≤ _
        rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
        rwa [← add_mul, hab, one_mul] at h1
    exact fun x hx => hsub hx
  · obtain ⟨q, hq, hqF⟩ := hF2 ⟪z, e⟫
    have hb : (q.1 • e, q.2) ∈ 𝓑 := hQ ▸ mem_image_of_mem _ hq
    have hmem : q.1 • e + q.2 • z ∈ ballHull 𝓑 := by
      refine subset_convexHull ℝ _ (mem_biUnion hb ?_)
      rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul, hz, mul_one, Real.norm_eq_abs,
        abs_of_nonneg (hr _ hb)]
    have := le_supp (isCompact_ballHull hB hr) hmem z
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      hz, real_inner_comm] at this
    linarith

/-- The point of the axis at the height of the supporting hyperplane orthogonal to the axis
satisfies the support inequalities. -/
lemma axis_bound {S : Set E} (hS : IsCompact S) (hne : S.Nonempty) {e : E} (he : ‖e‖ = 1)
    (hperp : ∃ n : E, ‖n‖ = 1 ∧ ⟪n, e⟫ = 0) {F : ℝ → ℝ}
    (hF : ∀ z, ‖z‖ = 1 → supp S z = F ⟪z, e⟫) {σ : ℝ} (hσ : σ ^ 2 = 1) {c : ℝ}
    (hc : c ∈ Icc (-1 : ℝ) 1) : F σ * (σ * c) ≤ F c := by
  obtain ⟨x, hx, hmax⟩ := hS.exists_isMaxOn hne (f := fun x => ⟪x, σ • e⟫) (by fun_prop)
  have hσe : ‖σ • e‖ = 1 := by
    have : ‖σ • e‖ ^ 2 = 1 := by rw [norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs, hσ]
    nlinarith [norm_nonneg (σ • e)]
  have hval : ⟪x, e⟫ = σ * F σ := by
    have h1 : supp S (σ • e) = ⟪x, σ • e⟫ :=
      le_antisymm (supp_le hne fun y hy => hmax hy) (le_supp hS hx _)
    rw [hF _ hσe, real_inner_smul_left, real_inner_self_eq_norm_sq, he, real_inner_smul_right]
      at h1
    norm_num at h1
    rw [h1, ← mul_assoc, ← sq, hσ, one_mul]
  obtain ⟨n, hn, hne', hxn⟩ : ∃ n : E, ‖n‖ = 1 ∧ ⟪n, e⟫ = 0 ∧ 0 ≤ ⟪x, n⟫ := by
    obtain ⟨n, h1, h2⟩ := hperp
    rcases le_total 0 ⟪x, n⟫ with h | h
    · exact ⟨n, h1, h2, h⟩
    · exact ⟨-n, by rwa [norm_neg], by rw [inner_neg_left, h2, neg_zero],
        by rw [inner_neg_right]; linarith⟩
  have hsq : 0 ≤ 1 - c ^ 2 := by nlinarith [hc.1, hc.2]
  set z := c • e + √(1 - c ^ 2) • n with hz
  have hen : ⟪e, n⟫ = 0 := by rw [real_inner_comm, hne']
  have hz1 : ‖z‖ = 1 := by
    have : ‖z‖ ^ 2 = 1 := by
      rw [hz, norm_add_sq_real, norm_smul, norm_smul, he, hn, real_inner_smul_left,
        real_inner_smul_right, hen, Real.norm_eq_abs, Real.norm_eq_abs, mul_one, mul_one, sq_abs,
        sq_abs, Real.sq_sqrt hsq]
      ring
    nlinarith [norm_nonneg z]
  have hzc : ⟪z, e⟫ = c := by
    rw [hz, inner_add_left, real_inner_smul_left, real_inner_smul_left, hne',
      real_inner_self_eq_norm_sq, he]; ring
  have h1 := le_supp hS hx z
  rw [hF z hz1, hzc, hz, inner_add_right, real_inner_smul_right, real_inner_smul_right, hval] at h1
  nlinarith [mul_nonneg (Real.sqrt_nonneg (1 - c ^ 2)) hxn]

/-- **Description of the class.** A nonempty compact convex set is the hull of a nonempty compact
family of balls centred on the line `ℝ e` if and only if its support function at a unit vector `z`
is a function of `⟪z, e⟫` that is convex on `[-1, 1]`. -/
theorem ballHull_iff [FiniteDimensional ℝ E] (hfin : 1 < Module.finrank ℝ E) {e : E}
    (he : ‖e‖ = 1) {S : Set E} (hS : IsCompact S) (hSc : Convex ℝ S) (hne : S.Nonempty) :
    (∃ 𝓑 : Set (E × ℝ), IsCompact 𝓑 ∧ 𝓑.Nonempty ∧ (∀ b ∈ 𝓑, 0 ≤ b.2) ∧
        (∀ b ∈ 𝓑, ∃ t : ℝ, b.1 = t • e) ∧ S = ballHull 𝓑) ↔
      ∃ F : ℝ → ℝ, ConvexOn ℝ (Icc (-1) 1) F ∧ ∀ z, ‖z‖ = 1 → supp S z = F ⟪z, e⟫ := by
  constructor
  · rintro ⟨𝓑, hB, hBne, hr, hl, rfl⟩
    set ψ : E × ℝ → ℝ × ℝ := fun b => (⟪b.1, e⟫, b.2) with hψ
    have hQ : 𝓑 = (fun q : ℝ × ℝ => (q.1 • e, q.2)) '' (ψ '' 𝓑) := by
      rw [image_image]
      refine ((image_congr fun b hb => ?_).trans (image_id' 𝓑)).symm
      obtain ⟨t, ht⟩ := hl b hb
      refine Prod.ext ?_ rfl
      simp only [hψ, ht, real_inner_smul_left, real_inner_self_eq_norm_sq, he, one_pow, mul_one]
    obtain ⟨F, s, L, h1, h2, h3, -⟩ := exists_max_function (hB.image (f := ψ) (by fun_prop))
      (hBne.image ψ)
    refine ⟨F, ⟨convex_Icc _ _, fun x _ y _ a b ha hb hab => ?_⟩, fun z hz =>
      supp_ballHull hB hQ hr hBne h1 (fun c => (h2 c).imp fun q hq => ⟨hq.1, hq.2.1⟩) hz⟩
    simp only [smul_eq_mul]
    have a1 := mul_le_mul_of_nonneg_left (h3 (a * x + b * y) x) ha
    have a2 := mul_le_mul_of_nonneg_left (h3 (a * x + b * y) y) hb
    obtain rfl : b = 1 - a := by linarith
    linarith
  · rintro ⟨F, hF, hsupp⟩
    obtain ⟨n, hn, hne'⟩ : ∃ n : E, ‖n‖ = 1 ∧ ⟪n, e⟫ = 0 := by
      have he0 : e ≠ 0 := by rw [← norm_ne_zero_iff, he]; norm_num
      have : (Submodule.span ℝ {e})ᗮ ≠ ⊥ := fun h0 => by
        rw [Submodule.orthogonal_eq_bot_iff] at h0
        have h1 := finrank_span_singleton (K := ℝ) he0
        rw [h0, finrank_top] at h1
        omega
      obtain ⟨m, hm, hm0⟩ := (Submodule.ne_bot_iff _).1 this
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at hm
      exact ⟨‖m‖⁻¹ • m, by rw [norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hm0)], by rw [real_inner_smul_left, hm, mul_zero]⟩
    have hb1 : ∀ c ∈ Icc (-1 : ℝ) 1, F 1 * c ≤ F c := fun c hc => by
      have := axis_bound hS hne he ⟨n, hn, hne'⟩ hsupp (σ := 1) (by norm_num) hc
      linarith
    have hb2 : ∀ c ∈ Icc (-1 : ℝ) 1, -F (-1) * c ≤ F c := fun c hc => by
      have := axis_bound hS hne he ⟨n, hn, hne'⟩ hsupp (σ := -1) (by norm_num) hc
      linarith
    -- the family of all balls centred on the line that satisfy the support inequalities
    set Q : Set (ℝ × ℝ) := {q | 0 ≤ q.2 ∧ ∀ c ∈ Icc (-1 : ℝ) 1, q.2 + q.1 * c ≤ F c} with hQdef
    have h1mem : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by constructor <;> norm_num
    have h2mem : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by constructor <;> norm_num
    have hQc : IsCompact Q := by
      refine (isCompact_Icc (a := ((-F (-1), 0) : ℝ × ℝ)) (b := (F 1, F 1 + F (-1)))
        ).of_isClosed_subset ?_ ?_
      · have e1 : Q = {q | 0 ≤ q.2} ∩ ⋂ c ∈ Icc (-1 : ℝ) 1, {q | q.2 + q.1 * c ≤ F c} := by
          ext q; simp [hQdef]
        rw [e1]
        exact (isClosed_le continuous_const continuous_snd).inter
          (isClosed_biInter fun c _ => isClosed_le (by fun_prop) continuous_const)
      · rintro ⟨t, r⟩ ⟨h0, h1⟩
        have a1 := h1 1 h1mem
        have a2 := h1 (-1) h2mem
        simp only at h0 a1 a2
        exact ⟨⟨by simp only; linarith, h0⟩, ⟨by simp only; linarith, by simp only; linarith⟩⟩
    have hattain : ∀ c ∈ Icc (-1 : ℝ) 1, ∃ q ∈ Q, q.2 + q.1 * c = F c := by
      intro c hc
      rcases hc.2.eq_or_lt with h | h
      · refine ⟨(F 1, 0), ⟨le_rfl, fun y hy => by simpa using hb1 y hy⟩, by simp [h]⟩
      rcases hc.1.eq_or_lt with h' | h'
      · refine ⟨(-F (-1), 0), ⟨le_rfl, fun y hy => by simpa using hb2 y hy⟩, by simp [← h']⟩
      obtain ⟨t, ht⟩ := exists_subgradient hF ⟨h', h⟩
      refine ⟨(t, F c - t * c), ⟨?_, fun y hy => ?_⟩, by simp only; ring⟩
      · have a1 := ht 1 h1mem
        have a2 := ht (-1) h2mem
        have a3 := hb1 c hc
        have a4 := hb2 c hc
        change 0 ≤ F c - t * c
        rcases le_total 0 c with h0 | h0
        · have := mul_le_mul_of_nonneg_right a1 h0
          have : 0 ≤ (1 - c) * (F c - t * c) := by nlinarith
          exact nonneg_of_mul_nonneg_right this (by linarith)
        · have := mul_le_mul_of_nonneg_right a2 (by linarith : 0 ≤ -c)
          have : 0 ≤ (1 + c) * (F c - t * c) := by nlinarith
          exact nonneg_of_mul_nonneg_right this (by linarith)
      · have := ht y hy
        simp only
        linarith
    set 𝓑 := (fun q : ℝ × ℝ => (q.1 • e, q.2)) '' Q with hBdef
    have hB : IsCompact 𝓑 := hQc.image (by fun_prop)
    have hr : ∀ b ∈ 𝓑, 0 ≤ b.2 := by rintro _ ⟨q, hq, rfl⟩; exact hq.1
    have hBne : 𝓑.Nonempty := by
      obtain ⟨q, hq, -⟩ := hattain 0 ⟨by norm_num, by norm_num⟩
      exact ⟨_, mem_image_of_mem _ hq⟩
    have hin : ∀ z : E, ‖z‖ = 1 → ⟪z, e⟫ ∈ Icc (-1 : ℝ) 1 := fun z hz => by
      have := abs_real_inner_le_norm z e
      rw [hz, he, one_mul] at this
      exact abs_le.1 this
    refine ⟨𝓑, hB, hBne, hr, by rintro _ ⟨q, -, rfl⟩; exact ⟨q.1, rfl⟩, ?_⟩
    refine Subset.antisymm (fun x hx => ?_) (convexHull_min (iUnion₂_subset ?_) hSc)
    · refine mem_of_supp (isCompact_ballHull hB hr) (convex_ballHull 𝓑)
        (nonempty_ballHull hBne hr) fun z hz => ?_
      obtain ⟨q, hq, hqF⟩ := hattain _ (hin z hz)
      have h1 := le_supp hS hx z
      rw [hsupp z hz, ← hqF] at h1
      have hmem : q.1 • e + q.2 • z ∈ ballHull 𝓑 := by
        refine subset_convexHull ℝ _ (mem_biUnion (mem_image_of_mem _ hq) ?_)
        rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul, hz, mul_one,
          Real.norm_eq_abs, abs_of_nonneg hq.1]
      have h2 := le_supp (isCompact_ballHull hB hr) hmem z
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
        hz, real_inner_comm] at h2
      linarith
    · rintro _ ⟨q, hq, rfl⟩ x hx
      refine mem_of_supp hS hSc hne fun z hz => ?_
      rw [mem_closedBall_iff_norm] at hx
      have h1 := hq.2 _ (hin z hz)
      have h2 := real_inner_le_norm (x - q.1 • e) z
      rw [hz, mul_one, inner_sub_left, real_inner_smul_left, real_inner_comm z e] at h2
      rw [hsupp z hz]
      simp only at hx
      linarith

/-- The map that stretches by `α` along `e` and by `β` orthogonally to `e`. -/
noncomputable def stretch (α β : ℝ) (e x : E) : E := β • x + ((α - β) * ⟪x, e⟫) • e

/-- The ellipsoid of revolution with semi-axis `α` along `e` and all other semi-axes `β`. -/
def ellipsoid (α β : ℝ) (e : E) : Set E :=
  {x | (⟪x, e⟫ / α) ^ 2 + (‖x - ⟪x, e⟫ • e‖ / β) ^ 2 ≤ 1}

lemma norm_sq_split {e : E} (he : ‖e‖ = 1) (x : E) :
    ‖x‖ ^ 2 = ⟪x, e⟫ ^ 2 + ‖x - ⟪x, e⟫ • e‖ ^ 2 := by
  rw [norm_sub_sq_real, norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs, real_inner_smul_right]
  ring

lemma ellipsoid_eq {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {e : E} (he : ‖e‖ = 1) :
    ellipsoid α β e = stretch α β e '' Metric.closedBall 0 1 := by
  have hst : ∀ y : E, ⟪stretch α β e y, e⟫ = α * ⟪y, e⟫ := fun y => by
    rw [stretch, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, he]; ring
  have hq : ∀ y : E, (⟪stretch α β e y, e⟫ / α) ^ 2 +
      (‖stretch α β e y - ⟪stretch α β e y, e⟫ • e‖ / β) ^ 2 = ‖y‖ ^ 2 := fun y => by
    have e1 : stretch α β e y - ⟪stretch α β e y, e⟫ • e = β • (y - ⟪y, e⟫ • e) := by
      rw [hst, stretch]; module
    rw [e1, hst, norm_smul, Real.norm_eq_abs, abs_of_pos hβ, mul_div_cancel_left₀ _ hα.ne',
      mul_div_cancel_left₀ _ hβ.ne', ← norm_sq_split he]
  ext x
  constructor
  · intro hx
    set y : E := β⁻¹ • x + ((α⁻¹ - β⁻¹) * ⟪x, e⟫) • e with hy
    have hxy : stretch α β e y = x := by
      have h1 : ⟪y, e⟫ = α⁻¹ * ⟪x, e⟫ := by
        rw [hy, inner_add_left, real_inner_smul_left, real_inner_smul_left,
          real_inner_self_eq_norm_sq, he]; ring
      rw [stretch, h1, hy, smul_add, smul_smul, smul_smul, mul_inv_cancel₀ hβ.ne', one_smul,
        add_assoc, ← add_smul]
      have : β * ((α⁻¹ - β⁻¹) * ⟪x, e⟫) + (α - β) * (α⁻¹ * ⟪x, e⟫) = 0 := by
        field_simp; ring
      rw [this, zero_smul, add_zero]
    refine ⟨y, ?_, hxy⟩
    have h2 := hq y
    rw [hxy] at h2
    have h3 : ‖y‖ ^ 2 ≤ 1 := h2 ▸ hx
    rw [mem_closedBall_zero_iff]
    nlinarith [norm_nonneg y]
  · rintro ⟨y, hy, rfl⟩
    rw [mem_closedBall_zero_iff] at hy
    change (_ : ℝ) ≤ 1
    rw [hq]
    nlinarith [norm_nonneg y]

lemma convex_ellipsoid {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {e : E} (he : ‖e‖ = 1) :
    Convex ℝ (ellipsoid α β e) := by
  rw [ellipsoid_eq hα hβ he]
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
  refine ⟨a • x + b • y, convex_closedBall _ _ hx hy ha hb hab, ?_⟩
  simp only [stretch, inner_add_left, real_inner_smul_left]
  module

lemma isCompact_ellipsoid [FiniteDimensional ℝ E] {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {e : E}
    (he : ‖e‖ = 1) : IsCompact (ellipsoid α β e) := by
  rw [ellipsoid_eq hα hβ he]
  exact (isCompact_closedBall _ _).image (by unfold stretch; fun_prop)

/-- The support function of an ellipsoid of revolution. -/
lemma supp_ellipsoid [FiniteDimensional ℝ E] {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {e : E}
    (he : ‖e‖ = 1) {z : E} (hz : ‖z‖ = 1) :
    supp (ellipsoid α β e) z = √(β ^ 2 + (α ^ 2 - β ^ 2) * ⟪z, e⟫ ^ 2) := by
  have hadj : ∀ x, ⟪stretch α β e x, z⟫ = ⟪x, stretch α β e z⟫ := fun x => by
    simp only [stretch, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_comm z e]
    ring
  have hn2 : ‖stretch α β e z‖ ^ 2 = β ^ 2 + (α ^ 2 - β ^ 2) * ⟪z, e⟫ ^ 2 := by
    rw [stretch, norm_add_sq_real, norm_smul, norm_smul, hz, he, real_inner_smul_left,
      real_inner_smul_right, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    ring
  rw [← hn2, Real.sqrt_sq (norm_nonneg _)]
  have hK := isCompact_ellipsoid hα hβ he
  rw [ellipsoid_eq hα hβ he] at hK ⊢
  refine le_antisymm (supp_le ⟨_, mem_image_of_mem _ (Metric.mem_closedBall_self zero_le_one)⟩ ?_)
    ?_
  · rintro _ ⟨x, hx, rfl⟩
    rw [mem_closedBall_zero_iff] at hx
    rw [hadj]
    exact (real_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hx)
  · rcases eq_or_ne (stretch α β e z) 0 with h0 | h0
    · have := le_supp hK (mem_image_of_mem _ (Metric.mem_closedBall_self zero_le_one)) z
      rw [hadj, inner_zero_left] at this
      rwa [h0, norm_zero]
    · have hn : ‖stretch α β e z‖ ≠ 0 := norm_ne_zero_iff.2 h0
      have hm : ‖stretch α β e z‖⁻¹ • stretch α β e z ∈ Metric.closedBall (0 : E) 1 := by
        rw [mem_closedBall_zero_iff, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
      have := le_supp hK (mem_image_of_mem _ hm) z
      rw [hadj, real_inner_smul_left, real_inner_self_eq_norm_sq] at this
      calc ‖stretch α β e z‖ = ‖stretch α β e z‖⁻¹ * ‖stretch α β e z‖ ^ 2 := by field_simp
        _ ≤ _ := this

lemma convexOn_sqrt (β k : ℝ) : ConvexOn ℝ (Icc (-1) 1) fun c : ℝ => √(β ^ 2 + k ^ 2 * c ^ 2) := by
  have e : ∀ c : ℝ, √(β ^ 2 + k ^ 2 * c ^ 2) = ‖(⟨β, k * c⟩ : ℂ)‖ := fun c => by
    rw [Complex.norm_def, Complex.normSq_mk]; congr 1; ring
  refine ⟨convex_Icc _ _, fun x _ y _ a b ha hb hab => ?_⟩
  simp only [e, smul_eq_mul]
  have h1 : (⟨β, k * (a * x + b * y)⟩ : ℂ) = a • (⟨β, k * x⟩ : ℂ) + b • (⟨β, k * y⟩ : ℂ) := by
    apply Complex.ext
    · simp [← add_mul, hab]
    · simp; ring
  rw [h1]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb]

end General

variable {d : ℕ}

/-- **Segments** can always be rotated. -/
theorem rotationProperty_segment (hd : 2 ≤ d) (x y : Space d) :
    RotationProperty (segment ℝ x y) := by
  have h := rotationProperty_ballHull hd (𝓑 := {(x, 0), (y, 0)}) (Set.toFinite _).isCompact
    ⟨_, mem_insert _ _⟩ (by rintro b (rfl | rfl) <;> simp) (by
      rw [image_pair]; exact collinear_pair ℝ x y)
  have e : ballHull ({(x, 0), (y, 0)} : Set (Space d × ℝ)) = segment ℝ x y := by
    rw [ballHull, biUnion_pair, Metric.closedBall_zero, Metric.closedBall_zero,
      singleton_union, convexHull_pair]
  rwa [e] at h

/-- The **hull of two balls** can always be rotated. This covers balls, sausages (equal radii) and
cones over a ball (one radius zero). -/
theorem rotationProperty_two_balls (hd : 2 ≤ d) (x y : Space d) {r s : ℝ} (hr : 0 ≤ r)
    (hs : 0 ≤ s) :
    RotationProperty (convexHull ℝ (Metric.closedBall x r ∪ Metric.closedBall y s)) := by
  have h := rotationProperty_ballHull hd (𝓑 := {(x, r), (y, s)}) (Set.toFinite _).isCompact
    ⟨_, mem_insert _ _⟩ (by rintro b (rfl | rfl) <;> assumption) (by
      rw [image_pair]; exact collinear_pair ℝ x y)
  rwa [ballHull, biUnion_pair] at h

/-- **Prolate ellipsoids of revolution** can always be rotated. -/
theorem rotationProperty_ellipsoid (hd : 2 ≤ d) {α β : ℝ} (hβ : 0 < β) (hαβ : β < α)
    {e : Space d} (he : ‖e‖ = 1) : RotationProperty (ellipsoid α β e) := by
  have hα : 0 < α := hβ.trans hαβ
  have hk : 0 ≤ α ^ 2 - β ^ 2 := by nlinarith
  obtain ⟨𝓑, h1, h2, h3, h4, h5⟩ := (ballHull_iff (by rw [finrank_euclideanSpace_fin]; exact hd) he
    (isCompact_ellipsoid hα hβ he) (convex_ellipsoid hα hβ he)
    ⟨0, by simp [ellipsoid]⟩).2 ⟨_, convexOn_sqrt β √(α ^ 2 - β ^ 2), fun z hz => by
      rw [supp_ellipsoid hα hβ he hz, Real.sq_sqrt hk]⟩
  rw [h5]
  refine rotationProperty_ballHull hd h1 h2 h3 ((collinear_iff_exists_forall_eq_smul_vadd _).2
    ⟨0, e, ?_⟩)
  rintro _ ⟨b, hb, rfl⟩
  obtain ⟨t, ht⟩ := h4 b hb
  exact ⟨t, by rw [ht, vadd_eq_add, add_zero]⟩

/-- **An answer to Janzer's Question 5.2.** For every `d ≥ 2` there is a compact convex set that
is neither a segment nor a ball and can always be rotated. -/
theorem exists_rotationProperty (hd : 2 ≤ d) : ∃ S : Set (Space d), IsConvexBody S ∧
    RotationProperty S ∧ (∀ x y, S ≠ segment ℝ x y) ∧ ∀ c R, S ≠ Metric.closedBall c R := by
  set e₁ : Space d := EuclideanSpace.single ⟨0, by omega⟩ 1 with he₁
  set e₂ : Space d := EuclideanSpace.single ⟨1, by omega⟩ 1 with he₂
  have n1 : ‖e₁‖ = 1 := by simp [he₁]
  have n2 : ‖e₂‖ = 1 := by simp [he₂]
  have o : ⟪e₁, e₂⟫ = 0 := by simp [he₁, he₂, EuclideanSpace.inner_single_left]
  set S := ballHull ({(0, 1), ((2 : ℝ) • e₁, 0)} : Set (Space d × ℝ)) with hS
  have hSe : S = convexHull ℝ (Metric.closedBall 0 1 ∪ Metric.closedBall ((2 : ℝ) • e₁) 0) := by
    rw [hS, ballHull, biUnion_pair]
  have hball : Metric.closedBall (0 : Space d) 1 ⊆ S := by
    rw [hSe]; exact subset_union_left.trans (subset_convexHull ℝ _)
  have hmem : ∀ x : Space d, ‖x‖ = 1 → x ∈ S := fun x hx =>
    hball (mem_closedBall_zero_iff.2 hx.le)
  have h2e : (2 : ℝ) • e₁ ∈ S := by
    rw [hSe]
    exact subset_convexHull ℝ _ (Or.inr (Metric.mem_closedBall_self le_rfl))
  have hstrip : ∀ σ : ℝ, |σ| = 1 → ∀ x ∈ S, ⟪x, σ • e₂⟫ ≤ 1 := by
    intro σ hσ x hx
    rw [hSe] at hx
    refine convexHull_min (t := {x | ⟪x, σ • e₂⟫ ≤ 1}) ?_ ?_ hx
    · rintro y (hy | hy)
      · rw [mem_closedBall_zero_iff] at hy
        refine (real_inner_le_norm _ _).trans ?_
        rwa [norm_smul, n2, Real.norm_eq_abs, hσ, mul_one, mul_one]
      · rw [Metric.closedBall_zero, mem_singleton_iff] at hy
        change ⟪y, σ • e₂⟫ ≤ 1
        rw [hy, real_inner_smul_left, real_inner_smul_right, o]
        norm_num
    · intro x hx y hy a b ha hb hab
      have h1 : a * ⟪x, σ • e₂⟫ + b * ⟪y, σ • e₂⟫ ≤ a * 1 + b * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
      change ⟪a • x + b • y, σ • e₂⟫ ≤ 1
      rw [inner_add_left, real_inner_smul_left x, real_inner_smul_left y]
      linarith
  refine ⟨S, ⟨isCompact_ballHull (Set.toFinite _).isCompact
    (by rintro b (rfl | rfl) <;> simp), convex_ballHull _, ⟨0, interior_mono hball ?_⟩⟩, ?_, ?_, ?_⟩
  · rw [interior_closedBall _ one_ne_zero]; exact Metric.mem_ball_self one_pos
  · rw [hSe]; exact rotationProperty_two_balls hd _ _ zero_le_one le_rfl
  · -- the points `e₁`, `-e₁`, `e₂` are not on a line
    intro x y h
    have hcol : Collinear ℝ (segment ℝ x y) := by
      refine (collinear_iff_of_mem (left_mem_segment ℝ x y)).2 ⟨y - x, fun p hp => ?_⟩
      rw [segment_eq_image'] at hp
      obtain ⟨t, -, rfl⟩ := hp
      exact ⟨t, by rw [vadd_eq_add, add_comm]⟩
    obtain ⟨v, hv⟩ := (collinear_iff_of_mem (h ▸ hball (Metric.mem_closedBall_self zero_le_one) :
      (0 : Space d) ∈ segment ℝ x y)).1 hcol
    obtain ⟨a, ha⟩ := hv e₁ (h ▸ hmem e₁ n1)
    obtain ⟨b, hb⟩ := hv e₂ (h ▸ hmem e₂ n2)
    rw [vadd_eq_add, add_zero] at ha hb
    rw [ha, hb, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq] at o
    have hab : a ≠ 0 ∧ b ≠ 0 ∧ ‖v‖ ≠ 0 := by
      refine ⟨?_, ?_, ?_⟩ <;> intro h0
      · rw [h0, zero_smul] at ha; rw [ha, norm_zero] at n1; norm_num at n1
      · rw [h0, zero_smul] at hb; rw [hb, norm_zero] at n2; norm_num at n2
      · rw [norm_eq_zero.1 h0, smul_zero] at ha; rw [ha, norm_zero] at n1; norm_num at n1
    exact absurd o (mul_ne_zero hab.1 (mul_ne_zero hab.2.1 (pow_ne_zero 2 hab.2.2)))
  · -- the width along `e₁` is at least `3`, the width along `e₂` is at most `2`
    intro c R h
    have a1 : ‖(2 : ℝ) • e₁ - c‖ ≤ R := mem_closedBall_iff_norm.1 (h ▸ h2e)
    have a2 : ‖-e₁ - c‖ ≤ R := mem_closedBall_iff_norm.1 (h ▸ hmem (-e₁) (by rw [norm_neg, n1]))
    have a3 : 3 ≤ 2 * R := by
      have : (3 : ℝ) • e₁ = ((2 : ℝ) • e₁ - c) - (-e₁ - c) := by module
      have h3 : ‖(3 : ℝ) • e₁‖ = 3 := by rw [norm_smul, n1]; norm_num
      rw [this] at h3
      linarith [norm_sub_le ((2 : ℝ) • e₁ - c) (-e₁ - c)]
    have hR : 0 ≤ R := by linarith
    have key : ∀ σ : ℝ, |σ| = 1 → σ * ⟪c, e₂⟫ + R ≤ 1 := fun σ hσ => by
      have hm : c + R • (σ • e₂) ∈ S := by
        rw [h, mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul, norm_smul, n2,
          Real.norm_eq_abs, Real.norm_eq_abs, hσ, abs_of_nonneg hR, mul_one, mul_one]
      have := hstrip σ hσ _ hm
      rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_smul, n2,
        Real.norm_eq_abs, hσ, real_inner_smul_right] at this
      linarith
    have k1 := key 1 (by simp)
    have k2 := key (-1) (by simp)
    linarith

end CroftRotation
