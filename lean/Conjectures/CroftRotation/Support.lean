import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.PartitionOfUnity
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Topology.EMetricSpace.Paracompact

/-!
# Free and critical axes

For a function `h` on the unit sphere and a convex function `F` on the line, `slots h F v` is the
set of translations `w` with `⟪w, u⟫ + F ⟪u, v⟫ ≤ h u` for all unit vectors `u`. When `h` is the
support function of a convex body `K` and `F` describes a hull of balls centred on a line, this is
the set of translations that put the copy with axis `v` into `K`. An axis is free if some
translation satisfies all inequalities strictly, and critical otherwise.

The main result is `critical_bound`: if a critical axis `x` and two points `w`, `w + ℓ e` of
`slots h F v` are given, then `ℓ |⟪x, e⟫| ≤ 2 L (1 - ⟪x, v⟫)`.
-/

namespace CroftRotation

open Topology Filter
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- In finite dimension the convex hull of a compact set is compact. -/
lemma isCompact_hull [FiniteDimensional ℝ E] {N : Set E} (hN : IsCompact N) :
    IsCompact (convexHull ℝ N) := by
  rcases N.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · simp
  set n := Module.finrank ℝ E + 1
  have hsimp : IsCompact {w : Fin n → ℝ | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1} := by
    refine (isCompact_univ_pi fun _ : Fin n =>
      isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset ?_ fun w hw i _ => ⟨hw.1 i, ?_⟩
    · exact (isClosed_le continuous_const continuous_id).inter
        (isClosed_eq (by fun_prop) continuous_const)
    · rw [← hw.2]
      exact Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)
  have hc : IsCompact ((fun p : (Fin n → ℝ) × (Fin n → E) => ∑ i, p.1 i • p.2 i) ''
      ({w : Fin n → ℝ | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1} ×ˢ Set.univ.pi fun _ => N)) :=
    (hsimp.prod (isCompact_univ_pi fun _ => hN)).image (by fun_prop)
  convert hc using 1
  refine Set.Subset.antisymm (fun x hx => ?_) ?_
  · obtain ⟨ι, _, z, w, hz, hind, hw, hw1, hx⟩ := eq_pos_convex_span_of_mem_convexHull hx
    have hcard : Fintype.card ι ≤ Fintype.card (Fin n) := by
      rw [Fintype.card_fin]
      exact hind.card_le_finrank_succ.trans (Nat.succ_le_succ (Submodule.finrank_le _))
    obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le hcard
    refine ⟨(Function.extend j w 0, Function.extend j z fun _ => z₀), ⟨⟨fun k => ?_, ?_⟩,
      fun k _ => ?_⟩, ?_⟩
    · by_cases hk : ∃ i, j i = k
      · obtain ⟨i, rfl⟩ := hk
        simpa [j.injective.extend_apply] using (hw i).le
      · simp [Function.extend_apply' _ _ _ hk]
    · rw [← hw1]
      exact (Fintype.sum_of_injective j j.injective _ _
        (fun k hk => by simp [Function.extend_apply' _ _ _ hk])
        fun i => (j.injective.extend_apply _ _ _).symm).symm
    · by_cases hk : ∃ i, j i = k
      · obtain ⟨i, rfl⟩ := hk
        simpa [j.injective.extend_apply] using hz ⟨i, rfl⟩
      · simpa [Function.extend_apply' _ _ _ hk] using hz₀
    · rw [← hx]
      exact (Fintype.sum_of_injective j j.injective _ _
        (fun k hk => by simp [Function.extend_apply' _ _ _ hk])
        fun i => by simp [j.injective.extend_apply]).symm
  · rintro _ ⟨⟨w, z⟩, ⟨⟨hw, hw1⟩, hz⟩, rfl⟩
    exact (convex_convexHull ℝ N).sum_mem (fun i _ => hw i) hw1
      fun i _ => subset_convexHull ℝ N (hz i (Set.mem_univ i))

/-- The admissible translations of the copy with axis `v`. -/
def slots (h : E → ℝ) (F : ℝ → ℝ) (v : E) : Set E :=
  {w | ∀ u : E, ‖u‖ = 1 → ⟪w, u⟫ + F ⟪u, v⟫ ≤ h u}

/-- An axis is free if some translation satisfies all constraints strictly. -/
def IsFree (h : E → ℝ) (F : ℝ → ℝ) (v : E) : Prop :=
  ∃ w : E, ∀ u : E, ‖u‖ = 1 → ⟪w, u⟫ + F ⟪u, v⟫ < h u

/-- The standing assumptions: `h` is continuous, `F` has a subgradient bounded by `L` at every
point, `F` is minimal at `0`, and `F` is not constant on `[-1, 1]`. -/
structure Setup (h : E → ℝ) (F s : ℝ → ℝ) (L : ℝ) : Prop where
  cont : Continuous h
  sub : ∀ c y, F c + s c * (y - c) ≤ F y
  bound : ∀ c, |s c| ≤ L
  min : ∀ c, F 0 ≤ F c
  ne : ∃ σ : ℝ, |σ| = 1 ∧ F 0 < F σ
  nonempty : ∀ v : E, ‖v‖ = 1 → (slots h F v).Nonempty

variable {h : E → ℝ} {F s : ℝ → ℝ} {L : ℝ}

lemma convex_slots (h : E → ℝ) (F : ℝ → ℝ) (v : E) : Convex ℝ (slots h F v) := by
  intro x hx y hy a b ha hb hab u hu
  have h1 := mul_le_mul_of_nonneg_left (hx u hu) ha
  have h2 := mul_le_mul_of_nonneg_left (hy u hu) hb
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have e : b = 1 - a := by linarith
  subst e
  linarith

section
variable (S : Setup h F s L)
include S

lemma Setup.L_nonneg : 0 ≤ L := (abs_nonneg _).trans (S.bound 0)

lemma Setup.le_add (x y : ℝ) : F x ≤ F y + L * |x - y| := by
  have h1 := S.sub x y
  have h2 : s x * (x - y) ≤ L * |x - y| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (S.bound x) (abs_nonneg _)
  linarith

lemma Setup.continuous : Continuous F := by
  refine (LipschitzWith.of_le_add_mul (K := L.toNNReal) fun x y => ?_).continuous
  rw [Real.coe_toNNReal _ S.L_nonneg, Real.dist_eq]
  exact S.le_add x y

/-- `F` does not increase when its argument is moved towards `0`. -/
lemma Setup.shrink {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (k : ℝ) : F (k * t) ≤ F k := by
  have a := mul_le_mul_of_nonneg_left (S.sub (k * t) k) h0
  have b := mul_le_mul_of_nonneg_left (S.sub (k * t) 0) (sub_nonneg.2 h1)
  have c := mul_le_mul_of_nonneg_left (S.min k) (sub_nonneg.2 h1)
  linarith

/-- The estimate (4): the midpoint of a segment in `slots h F v` has room along the segment. -/
lemma slots_mid {v e w : E} {ℓ : ℝ} (h1 : w ∈ slots h F v)
    (h2 : w + ℓ • e ∈ slots h F v) {u : E} (hu : ‖u‖ = 1) :
    ⟪w + (ℓ / 2) • e, u⟫ + F ⟪u, v⟫ + ℓ / 2 * |⟪e, u⟫| ≤ h u := by
  have a := h1 u hu
  have b := h2 u hu
  rw [inner_add_left, real_inner_smul_left] at b ⊢
  have _ := S.L_nonneg
  rcases abs_cases ⟪e, u⟫ with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith

end

section FiniteDimensional
variable [FiniteDimensional ℝ E] (S : Setup h F s L)
include S

/-- A strict translation for `v` is admissible for all nearby axes, which are free. -/
lemma free_local {v : E} (hv : IsFree h F v) :
    ∃ w, ∀ᶠ v' in 𝓝 v, w ∈ slots h F v' ∧ IsFree h F v' := by
  obtain ⟨w, hw⟩ := hv
  refine ⟨w, ?_⟩
  have := (isCompact_sphere (0 : E) 1).eventually_forall_of_forall_eventually (x₀ := v)
    (P := fun v' u => ⟪w, u⟫ + F ⟪u, v'⟫ < h u) fun u hu => by
      have hF := S.continuous
      have hh := S.cont
      exact (isOpen_lt (f := fun z : E × E => ⟪w, z.2⟫ + F ⟪z.2, z.1⟫) (g := fun z => h z.2)
        (by fun_prop) (by fun_prop)).mem_nhds (hw u (by simpa using hu))
  filter_upwards [this] with v' h'
  have h'' : ∀ u : E, ‖u‖ = 1 → ⟪w, u⟫ + F ⟪u, v'⟫ < h u := fun u hu => h' u (by simpa using hu)
  exact ⟨fun u hu => (h'' u hu).le, w, h''⟩

lemma isOpen_free : IsOpen {v | IsFree h F v} :=
  isOpen_iff_mem_nhds.2 fun _ hv =>
    let ⟨_, hw⟩ := free_local S hv
    hw.mono fun _ h => h.2

/-- All admissible translations lie in one ball. -/
lemma slots_bounded : ∃ M, ∀ v, ∀ w ∈ slots h F v, ‖w‖ ≤ M := by
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : E) 1).bddAbove_image S.cont.continuousOn
  refine ⟨max 0 (C - F 0), fun v w hw => ?_⟩
  rcases eq_or_ne w 0 with rfl | h0
  · simp
  · have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 h0
    have hu : ‖‖w‖⁻¹ • w‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
    have h1 := hw _ hu
    have h2 := hC (Set.mem_image_of_mem h (mem_sphere_zero_iff_norm.2 hu))
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq,
      show ‖w‖⁻¹ * ‖w‖ ^ 2 = ‖w‖ by field_simp] at h1
    exact le_max_of_le_right (by linarith [S.min ⟪‖w‖⁻¹ • w, v⟫])

omit [FiniteDimensional ℝ E] in
lemma isClosed_graph : IsClosed {p : E × E | p.2 ∈ slots h F p.1} := by
  have : {p : E × E | p.2 ∈ slots h F p.1} =
      ⋂ u : E, ⋂ _ : ‖u‖ = 1, {p | ⟪p.2, u⟫ + F ⟪u, p.1⟫ ≤ h u} := by
    ext p; simp [slots]
  rw [this]
  have hF := S.continuous
  exact isClosed_iInter fun u => isClosed_iInter fun _ =>
    isClosed_le (by fun_prop) continuous_const

/-- If only one translation is admissible at `v`, then the admissible translations of nearby axes
are close to it. -/
lemma slots_thin {v w : E} (hw : ∀ w' ∈ slots h F v, w' = w) {U : Set E} (hU : U ∈ 𝓝 w) :
    ∀ᶠ v' in 𝓝 v, ∀ w' ∈ slots h F v', w' ∈ U := by
  obtain ⟨M, hM⟩ := slots_bounded S
  have hK : IsCompact (Metric.closedBall (0 : E) M \ interior U) :=
    (isCompact_closedBall _ _).diff isOpen_interior
  have := hK.eventually_forall_of_forall_eventually (x₀ := v)
    (P := fun v' w' => w' ∉ slots h F v') fun w' hw' => by
      refine (isClosed_graph S).isOpen_compl.mem_nhds fun hmem => hw'.2 ?_
      rw [hw w' hmem]
      exact mem_interior_iff_mem_nhds.2 hU
  filter_upwards [this] with v' h' w' hmem
  by_contra hc
  exact h' w' ⟨mem_closedBall_zero_iff.2 (hM v' w' hmem), fun hi => hc (interior_subset hi)⟩ hmem

/-- The certificate of a critical axis `x`: a convex combination of unit vectors that vanishes and
at which the constraints of `x` are active. -/
lemma certificate {x : E} (hx : ‖x‖ = 1) (hc : ¬ IsFree h F x) :
    ∃ (ι : Type) (_ : Fintype ι) (lam : ι → ℝ) (u : ι → E), (∀ i, 0 ≤ lam i) ∧ ∑ i, lam i = 1 ∧
      (∀ i, ‖u i‖ = 1) ∧ ∑ i, lam i • u i = 0 ∧
      ∑ i, lam i * h (u i) = ∑ i, lam i * F ⟪u i, x⟫ := by
  obtain ⟨w, hw⟩ := S.nonempty x hx
  have hF := S.continuous
  have hh := S.cont
  set N : Set E := Metric.sphere 0 1 ∩ {u | ⟪w, u⟫ + F ⟪u, x⟫ = h u} with hN
  have hNc : IsCompact N := (isCompact_sphere _ _).inter_right
    (isClosed_eq (by fun_prop) (by fun_prop))
  have h0 : (0 : E) ∈ convexHull ℝ N := by
    by_contra h0
    obtain ⟨φ, t, ht0, ht⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ N)
      (isCompact_hull hNc).isClosed h0
    rw [map_zero] at ht0
    set z : E := -(InnerProductSpace.toDual ℝ E).symm φ with hz
    have hzφ : ∀ u, ⟪z, u⟫ = -φ u := fun u => by
      rw [hz, inner_neg_left, InnerProductSpace.toDual_symm_apply]
    set C : Set E := Metric.sphere 0 1 ∩ {u | 0 ≤ ⟪z, u⟫} with hCdef
    have hC : IsCompact C := (isCompact_sphere _ _).inter_right
      (isClosed_le continuous_const (by fun_prop))
    have hpos : ∀ u ∈ C, 0 < h u - (⟪w, u⟫ + F ⟪u, x⟫) := by
      intro u hu
      refine sub_pos.2 (lt_of_le_of_ne (hw u (by simpa using hu.1)) fun he => ?_)
      have h1 := ht u (subset_convexHull ℝ N ⟨hu.1, he⟩)
      have h2 : 0 ≤ ⟪z, u⟫ := hu.2
      rw [hzφ] at h2
      linarith
    obtain ⟨δ, hδ, hδC⟩ : ∃ δ > 0, ∀ u ∈ C, δ ≤ h u - (⟪w, u⟫ + F ⟪u, x⟫) := by
      rcases C.eq_empty_or_nonempty with he | hne
      · exact ⟨1, one_pos, by simp [he]⟩
      · obtain ⟨u₀, hu₀, hmin⟩ := hC.exists_isMinOn hne
          (f := fun u => h u - (⟪w, u⟫ + F ⟪u, x⟫)) (by fun_prop)
        exact ⟨_, hpos u₀ hu₀, fun u hu => hmin hu⟩
    refine hc ⟨w + (δ / (2 * (‖z‖ + 1))) • z, fun u hu => ?_⟩
    have hη : 0 < δ / (2 * (‖z‖ + 1)) := by positivity
    rw [inner_add_left, real_inner_smul_left]
    rcases lt_or_ge ⟪z, u⟫ 0 with hneg | hge
    · have := hw u hu
      nlinarith
    · have h1 := hδC u ⟨by simpa using hu, hge⟩
      have h2 := real_inner_le_norm z u
      rw [hu, mul_one] at h2
      have h3 : δ / (2 * (‖z‖ + 1)) * ⟪z, u⟫ ≤ δ / (2 * (‖z‖ + 1)) * (‖z‖ + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) hη.le
      have h4 : δ / (2 * (‖z‖ + 1)) * (‖z‖ + 1) = δ / 2 := by field_simp
      linarith
  obtain ⟨ι, _, lam, u, h1, h2, h3, h4⟩ := mem_convexHull_iff_exists_fintype.1 h0
  have hu1 : ∀ i, ‖u i‖ = 1 := fun i => by simpa using (h3 i).1
  refine ⟨ι, inferInstance, lam, u, h1, h2, hu1, h4, ?_⟩
  have h5 : ∑ i, lam i * ⟪w, u i⟫ = 0 := by
    have := congrArg (inner ℝ w) h4
    simpa [inner_sum, real_inner_smul_right] using this
  calc ∑ i, lam i * h (u i) = ∑ i, lam i * (⟪w, u i⟫ + F ⟪u i, x⟫) :=
        Finset.sum_congr rfl fun i _ => by rw [show _ = _ from (h3 i).2]
    _ = _ := by simp only [mul_add, Finset.sum_add_distrib, h5, zero_add]

/-- The estimate (5). -/
theorem critical_bound {v x e w : E} {ℓ : ℝ} (hx : ‖x‖ = 1)
    (hc : ¬ IsFree h F x) (hℓ : 0 ≤ ℓ) (h1 : w ∈ slots h F v) (h2 : w + ℓ • e ∈ slots h F v) :
    ℓ * |⟪x, e⟫| ≤ 2 * L * (1 - ⟪x, v⟫) := by
  obtain ⟨ι, _, lam, u, l0, l1, hu, hz, hT⟩ := certificate S hx hc
  have hinner : ∀ z : E, ∑ i, lam i * ⟪z, u i⟫ = 0 := fun z => by
    have := congrArg (inner ℝ z) hz
    simpa [inner_sum, real_inner_smul_right] using this
  set T : E → ℝ := fun y => ∑ i, lam i * F ⟪u i, y⟫ with hTdef
  set q : E := ∑ i, (lam i * s ⟪u i, x⟫) • u i with hq
  have hqi : ∀ y, ⟪q, y⟫ = ∑ i, lam i * (s ⟪u i, x⟫ * ⟪u i, y⟫) := fun y => by
    rw [hq, sum_inner]
    exact Finset.sum_congr rfl fun i _ => by rw [real_inner_smul_left, mul_assoc]
  have hsub : ∀ y, T x + ⟪q, y - x⟫ ≤ T y := fun y => by
    rw [hqi, hTdef, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← mul_add, inner_sub_right]
    exact mul_le_mul_of_nonneg_left (S.sub _ _) (l0 i)
  have hmax : ∀ y, ‖y‖ = 1 → T y ≤ T x := fun y hy => by
    obtain ⟨wy, hwy⟩ := S.nonempty y hy
    calc T y = ∑ i, lam i * (⟪wy, u i⟫ + F ⟪u i, y⟫) := by
          simp only [mul_add, Finset.sum_add_distrib, hinner, zero_add, hTdef]
      _ ≤ ∑ i, lam i * h (u i) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hwy _ (hu i)) (l0 i)
      _ = T x := hT
  have hqx : q = ‖q‖ • x := by
    rcases eq_or_ne q 0 with h0 | h0
    · rw [h0]; simp
    · have hn : ‖q‖ ≠ 0 := norm_ne_zero_iff.2 h0
      have hy : ‖‖q‖⁻¹ • q‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
      have a := hsub (‖q‖⁻¹ • q)
      have b := hmax _ hy
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
        show ‖q‖⁻¹ * ‖q‖ ^ 2 = ‖q‖ by field_simp] at a
      have c : ‖q - ‖q‖ • x‖ ^ 2 ≤ 0 := by
        rw [norm_sub_sq_real, norm_smul, hx, norm_norm, real_inner_smul_right]
        nlinarith [norm_nonneg q]
      exact sub_eq_zero.1 (norm_eq_zero.1 (by nlinarith [norm_nonneg (q - ‖q‖ • x)]))
  have hμ : 0 < ‖q‖ := by
    obtain ⟨j, hj⟩ : ∃ j, 0 < lam j := by
      by_contra hcon
      push Not at hcon
      have : ∑ i, lam i ≤ 0 := Finset.sum_nonpos fun i _ => hcon i
      linarith
    obtain ⟨σ, hσ, hFσ⟩ := S.ne
    have a := hmax (σ • u j) (by rw [norm_smul, hu, Real.norm_eq_abs, hσ, mul_one])
    have b : F 0 < T (σ • u j) := by
      have : ∑ i, lam i * F 0 < ∑ i, lam i * F ⟪u i, σ • u j⟫ := by
        refine Finset.sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (S.min _) (l0 i))
          ⟨j, Finset.mem_univ j, ?_⟩
        rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hu]
        simpa using mul_lt_mul_of_pos_left hFσ hj
      rwa [← Finset.sum_mul, l1, one_mul] at this
    have c := hsub 0
    have d : T 0 = F 0 := by
      simp only [hTdef, inner_zero_right, ← Finset.sum_mul, l1, one_mul]
    rw [d, zero_sub, inner_neg_right, hqx, real_inner_smul_left, real_inner_self_eq_norm_sq,
      hx] at c
    linarith
  set P := ∑ i, lam i * |⟪e, u i⟫| with hP
  have a1 : T v + ℓ / 2 * P ≤ T x := by
    calc T v + ℓ / 2 * P
        = ∑ i, lam i * (⟪w + (ℓ / 2) • e, u i⟫ + F ⟪u i, v⟫ + ℓ / 2 * |⟪e, u i⟫|) := by
          simp only [mul_add, Finset.sum_add_distrib, hinner, zero_add, hTdef, hP, Finset.mul_sum]
          congr 1
          exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ ∑ i, lam i * h (u i) := Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (slots_mid S h1 h2 (hu i)) (l0 i)
      _ = T x := hT
  have a2 := hsub v
  have a3 : ⟪q, v - x⟫ = ‖q‖ * (⟪x, v⟫ - 1) := by
    conv_lhs => rw [hqx]
    rw [real_inner_smul_left, inner_sub_right, real_inner_self_eq_norm_sq, hx]; ring
  have a4 : ‖q‖ * |⟪x, e⟫| ≤ L * P := by
    have : ‖q‖ * ⟪x, e⟫ = ⟪q, e⟫ := by
      conv_rhs => rw [hqx]
      rw [real_inner_smul_left]
    rw [← abs_of_pos hμ, ← abs_mul, this, hqi, hP, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul, abs_mul, abs_of_nonneg (l0 i), real_inner_comm e (u i)]
    calc lam i * (|s ⟪u i, x⟫| * |⟪e, u i⟫|) ≤ lam i * (L * |⟪e, u i⟫|) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (S.bound _) (abs_nonneg _)) (l0 i)
      _ = _ := by ring
  rw [a3] at a2
  have a5 : ℓ / 2 * P ≤ ‖q‖ * (1 - ⟪x, v⟫) := by linarith
  have a6 := mul_le_mul_of_nonneg_left a5 S.L_nonneg
  have a7 := mul_le_mul_of_nonneg_left a4 hℓ
  have a8 : ‖q‖ * (ℓ * |⟪x, e⟫|) ≤ ‖q‖ * (2 * L * (1 - ⟪x, v⟫)) := by linarith
  exact le_of_mul_le_mul_left a8 hμ

/-- The direction of a segment of admissible translations at a critical axis is orthogonal to the
axis. -/
lemma slots_orth {v e w : E} {ℓ : ℝ} (hv : ‖v‖ = 1) (hc : ¬ IsFree h F v) (hℓ : 0 < ℓ)
    (h1 : w ∈ slots h F v) (h2 : w + ℓ • e ∈ slots h F v) : ⟪v, e⟫ = 0 := by
  have := critical_bound S hv hc hℓ.le h1 h2
  rw [real_inner_self_eq_norm_sq, hv] at this
  have h3 : |⟪v, e⟫| ≤ 0 := by
    by_contra hcon
    push Not at hcon
    nlinarith [mul_pos hℓ hcon]
  exact abs_eq_zero.1 (le_antisymm h3 (abs_nonneg _))

/-- The spherical cap of free axes next to a thick axis. -/
lemma cap_free {v x e w : E} {ℓ : ℝ} (hx : ‖x‖ = 1) (hℓ : 0 ≤ ℓ)
    (h1 : w ∈ slots h F v) (h2 : w + ℓ • e ∈ slots h F v)
    (hcap : 2 * L < ⟪x, (2 * L) • v + ℓ • e⟫) : IsFree h F x := by
  by_contra hc
  have := critical_bound S hx hc hℓ h1 h2
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right] at hcap
  nlinarith [le_abs_self ⟪x, e⟫]

omit [FiniteDimensional ℝ E] in
/-- The estimate (6): the midpoint stays admissible while the axis turns towards `e`. -/
lemma leave {v e w : E} {ℓ : ℝ} (h1 : w ∈ slots h F v)
    (h2 : w + ℓ • e ∈ slots h F v) {t : ℝ} (hc : 0 ≤ Real.cos t) (hs : 0 ≤ Real.sin t)
    (ht : 2 * L * Real.sin t ≤ ℓ) :
    w + (ℓ / 2) • e ∈ slots h F (Real.cos t • v + Real.sin t • e) := by
  intro u hu
  have a := slots_mid S h1 h2 hu
  have b := S.le_add (⟪u, v⟫ * Real.cos t + Real.sin t * ⟪u, e⟫) (⟪u, v⟫ * Real.cos t)
  have c := S.shrink hc (Real.cos_le_one t) ⟪u, v⟫
  rw [add_sub_cancel_left, abs_mul, abs_of_nonneg hs] at b
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, mul_comm (Real.cos t)]
  have d : L * (Real.sin t * |⟪u, e⟫|) ≤ ℓ / 2 * |⟪u, e⟫| := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  rw [real_inner_comm u e] at a
  linarith

/-- A choice of admissible translations that is continuous at every free axis. -/
lemma exists_selection : ∃ g : E → E, (∀ v, ‖v‖ = 1 → g v ∈ slots h F v) ∧
    ∀ v, IsFree h F v → ContinuousAt g v := by
  classical
  set O : Set E := {v | IsFree h F v} with hO
  obtain ⟨g, hg⟩ := exists_continuous_forall_mem_convex_of_local_const (X := O)
    (t := fun v => slots h F v) (fun v => convex_slots h F v) fun v => by
      obtain ⟨w, hw⟩ := free_local S v.2
      exact ⟨w, (continuous_subtype_val.tendsto v).eventually (hw.mono fun _ h => h.1)⟩
  refine ⟨fun v => if hv : v ∈ O then g ⟨v, hv⟩ else
    if hn : (slots h F v).Nonempty then hn.some else 0, fun v hv => ?_, fun v hv => ?_⟩
  · by_cases hO' : v ∈ O
    · simp only [hO', dite_true]; exact hg ⟨v, hO'⟩
    · simp only [hO', dite_false, S.nonempty v hv, dite_true]
      exact (S.nonempty v hv).some_mem
  · refine ContinuousOn.continuousAt (s := O) ?_ ((isOpen_free S).mem_nhds hv)
    rw [continuousOn_iff_continuous_domRestrict]
    convert g.continuous using 1
    funext x
    simp [x.2]

end FiniteDimensional

end CroftRotation
