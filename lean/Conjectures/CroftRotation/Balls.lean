import Conjectures.CroftRotation.Generic
import Conjectures.CroftRotation.Rotations
import Mathlib.Topology.Order.Compact

/-!
# Hulls of balls centred on a line can always be rotated

The convex hull of a nonempty compact family of closed balls whose centres lie on one line has the
rotation property in every dimension `d ≥ 2` (`rotationProperty_ballHull`).
-/

namespace CroftRotation

open Topology Filter Set
open scoped RealInnerProductSpace

section Support

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The support function of a set. -/
noncomputable def supp (K : Set E) (u : E) : ℝ := sSup ((fun x => ⟪x, u⟫) '' K)

lemma le_supp {K : Set E} (hK : IsCompact K) {x : E} (hx : x ∈ K) (u : E) : ⟪x, u⟫ ≤ supp K u :=
  le_csSup (hK.image (by fun_prop)).bddAbove (mem_image_of_mem (fun x => ⟪x, u⟫) hx)

lemma supp_le {K : Set E} (hne : K.Nonempty) {u : E} {a : ℝ} (h : ∀ x ∈ K, ⟪x, u⟫ ≤ a) :
    supp K u ≤ a :=
  csSup_le (hne.image _) (forall_mem_image.2 h)

lemma continuous_supp {K : Set E} (hK : IsCompact K) : Continuous (supp K) :=
  hK.continuous_sSup (f := fun u x => ⟪x, u⟫) (by
    simp only [Function.HasUncurry.uncurry, id]; fun_prop)

/-- A point that satisfies all support inequalities in unit directions lies in the set. -/
lemma mem_of_supp [CompleteSpace E] {K : Set E} (hK : IsCompact K) (hc : Convex ℝ K)
    (hne : K.Nonempty) {x : E} (h : ∀ u, ‖u‖ = 1 → ⟪x, u⟫ ≤ supp K u) : x ∈ K := by
  by_contra hx
  obtain ⟨φ, t, h1, h2⟩ := geometric_hahn_banach_closed_point hc hK.isClosed hx
  set z : E := (InnerProductSpace.toDual ℝ E).symm φ with hz
  have hzφ : ∀ y, ⟪y, z⟫ = φ y := fun y => by
    rw [real_inner_comm, hz, InnerProductSpace.toDual_symm_apply]
  have hz0 : z ≠ 0 := fun h0 => by
    obtain ⟨y, hy⟩ := hne
    have a := h1 y hy
    rw [← hzφ, h0, inner_zero_right] at a
    rw [← hzφ, h0, inner_zero_right] at h2
    linarith
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have a := h (‖z‖⁻¹ • z) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne'])
  have b : supp K (‖z‖⁻¹ • z) ≤ ‖z‖⁻¹ * t := supp_le hne fun y hy => by
    rw [real_inner_smul_right, hzφ]
    exact mul_le_mul_of_nonneg_left (h1 y hy).le (by positivity)
  rw [real_inner_smul_right, hzφ] at a
  have : ‖z‖⁻¹ * t < ‖z‖⁻¹ * φ x := mul_lt_mul_of_pos_left h2 (by positivity)
  linarith

/-- The set of copies is path connected, also when `F` is constant on `[-1, 1]`. -/
theorem joined_copies' [FiniteDimensional ℝ E] {h : E → ℝ} {F s : ℝ → ℝ} {L : ℝ}
    (hcont : Continuous h) (hsub : ∀ c y, F c + s c * (y - c) ≤ F y) (hb : ∀ c, |s c| ≤ L)
    (hmin : ∀ c, F 0 ≤ F c) (hne : ∀ v : E, ‖v‖ = 1 → (slots h F v).Nonempty)
    (hfin : 1 < Module.finrank ℝ E) {p q : E × E} (hp : p ∈ copies h F) (hq : q ∈ copies h F) :
    JoinedIn (copies h F) p q := by
  by_cases hF : ∃ σ : ℝ, |σ| = 1 ∧ F 0 < F σ
  · exact joined_copies ⟨hcont, hsub, hb, hmin, hF, hne⟩ hfin hp hq
  push Not at hF
  have h1 := hF 1 (by simp)
  have h2 := hF (-1) (by simp)
  have hconst : ∀ c, |c| ≤ 1 → F c = F 0 := fun c hc => by
    obtain ⟨c1, c2⟩ := abs_le.1 hc
    have a := mul_le_mul_of_nonneg_left ((hsub c 1).trans h1) (by linarith : 0 ≤ 1 + c)
    have b := mul_le_mul_of_nonneg_left ((hsub c (-1)).trans h2) (by linarith : 0 ≤ 1 - c)
    exact le_antisymm (by linarith) (hmin c)
  have hslots : ∀ v v' : E, ‖v‖ = 1 → ‖v'‖ = 1 → ∀ w ∈ slots h F v, w ∈ slots h F v' := by
    intro v v' hv hv' w hw u hu
    have e : ∀ z : E, ‖z‖ = 1 → F ⟪u, z⟫ = F 0 := fun z hz => hconst _ (by
      have := abs_real_inner_le_norm u z
      rwa [hu, hz, one_mul] at this)
    have := hw u hu
    rwa [e v hv, ← e v' hv'] at this
  obtain ⟨v, w⟩ := p
  obtain ⟨v', w'⟩ := q
  have hw' := hslots v' v hq.1 hp.1 w' hq.2
  have j1 : JoinedIn (copies h F) (v, w) (v, w') :=
    (join_slots (v₀ := v) hp.1 (by simp : dist v v < 1) hp.2 hw').mono (near_subset _ _)
  have hs := isPathConnected_sphere (E := E)
    (by rw [← Module.finrank_eq_rank]; exact_mod_cast hfin) 0 zero_le_one
  obtain ⟨P, hP⟩ := hs.joinedIn v (by simpa using hp.1) v' (by simpa using hq.1)
  refine j1.trans ⟨P.prod (Path.refl w'), fun t => ?_⟩
  have h3 : ‖P t‖ = 1 := by simpa using hP t
  exact ⟨h3, hslots v (P t) hp.1 h3 w' hw'⟩

/-- The convex hull of a family of balls, given by their centres and radii. -/
def ballHull (𝓑 : Set (E × ℝ)) : Set E := convexHull ℝ (⋃ b ∈ 𝓑, Metric.closedBall b.1 b.2)

lemma convex_ballHull (𝓑 : Set (E × ℝ)) : Convex ℝ (ballHull 𝓑) := convex_convexHull ℝ _

lemma nonempty_ballHull {𝓑 : Set (E × ℝ)} (hne : 𝓑.Nonempty) (hr : ∀ b ∈ 𝓑, 0 ≤ b.2) :
    (ballHull 𝓑).Nonempty := by
  obtain ⟨b, hb⟩ := hne
  exact ⟨b.1, subset_convexHull ℝ _ (mem_biUnion hb (Metric.mem_closedBall_self (hr b hb)))⟩

/-- The hull of a compact family of balls is compact. -/
theorem isCompact_ballHull [FiniteDimensional ℝ E] {𝓑 : Set (E × ℝ)} (hB : IsCompact 𝓑)
    (hr : ∀ b ∈ 𝓑, 0 ≤ b.2) : IsCompact (ballHull 𝓑) := by
  have e : (⋃ b ∈ 𝓑, Metric.closedBall b.1 b.2) =
      (fun p : (E × ℝ) × E => p.1.1 + p.1.2 • p.2) '' (𝓑 ×ˢ Metric.closedBall 0 1) := by
    ext x
    simp only [mem_iUnion, mem_image, mem_prod, exists_prop]
    constructor
    · rintro ⟨b, hb, hx⟩
      rcases (hr b hb).eq_or_lt with h0 | h0
      · rw [← h0, Metric.closedBall_zero] at hx
        exact ⟨(b, 0), ⟨hb, by simp⟩, by simp [mem_singleton_iff.1 hx]⟩
      · refine ⟨(b, b.2⁻¹ • (x - b.1)), ⟨hb, ?_⟩, ?_⟩
        · rw [mem_closedBall_iff_norm] at hx
          rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos h0,
            inv_mul_le_iff₀ h0, mul_one]
          exact hx
        · simp only [smul_smul, mul_inv_cancel₀ h0.ne', one_smul]; abel
    · rintro ⟨⟨b, y⟩, ⟨hb, hy⟩, rfl⟩
      refine ⟨b, hb, ?_⟩
      rw [mem_closedBall_zero_iff] at hy
      rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (hr b hb)]
      exact mul_le_of_le_one_right (hr b hb) hy
  rw [ballHull, e]
  exact isCompact_hull ((hB.prod (isCompact_closedBall _ _)).image (by fun_prop))

/-- Coordinates for a family of balls centred on a line. -/
lemma line_coordinates [Nontrivial E] {𝓑 : Set (E × ℝ)} (hB : IsCompact 𝓑) (hne : 𝓑.Nonempty)
    (hl : Collinear ℝ (Prod.fst '' 𝓑)) :
    ∃ (p₀ u : E) (Q : Set (ℝ × ℝ)), ‖u‖ = 1 ∧ IsCompact Q ∧ Q.Nonempty ∧
      𝓑 = (fun q : ℝ × ℝ => (p₀ + q.1 • u, q.2)) '' Q := by
  obtain ⟨p₀, v, hv⟩ := (collinear_iff_exists_forall_eq_smul_vadd _).1 hl
  obtain ⟨u, hu, hvu⟩ : ∃ u : E, ‖u‖ = 1 ∧ ∃ c : ℝ, v = c • u := by
    rcases eq_or_ne v 0 with h0 | h0
    · obtain ⟨u, hu⟩ := exists_norm_eq E zero_le_one
      exact ⟨u, hu, 0, by rw [h0, zero_smul]⟩
    · have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 h0
      exact ⟨‖v‖⁻¹ • v, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn], ‖v‖,
        by rw [smul_smul, mul_inv_cancel₀ hn, one_smul]⟩
  obtain ⟨c, rfl⟩ := hvu
  -- the coordinate along the line is a continuous left inverse
  set ψ : E × ℝ → ℝ × ℝ := fun b => (⟪b.1 - p₀, u⟫, b.2) with hψ
  have hback : ∀ b ∈ 𝓑, (p₀ + (ψ b).1 • u, (ψ b).2) = b := by
    intro b hb
    obtain ⟨t, ht⟩ := hv b.1 (mem_image_of_mem _ hb)
    refine Prod.ext ?_ rfl
    simp only [hψ]
    rw [ht, vadd_eq_add, add_sub_cancel_right, smul_smul, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hu]
    module
  refine ⟨p₀, u, ψ '' 𝓑, hu, hB.image (by fun_prop), hne.image _, ?_⟩
  rw [image_image]
  exact ((image_congr hback).trans (image_id' 𝓑)).symm

/-- The maximum of the linear functions `c ↦ r + t c`, with a subgradient at every point. -/
lemma exists_max_function {Q : Set (ℝ × ℝ)} (hQ : IsCompact Q) (hne : Q.Nonempty) :
    ∃ (F s : ℝ → ℝ) (L : ℝ), (∀ c, ∀ q ∈ Q, q.2 + q.1 * c ≤ F c) ∧
      (∀ c, ∃ q ∈ Q, q.2 + q.1 * c = F c ∧ q.1 = s c) ∧
      (∀ c y, F c + s c * (y - c) ≤ F y) ∧ ∀ c, |s c| ≤ L := by
  have : ∀ c : ℝ, ∃ q ∈ Q, ∀ q' ∈ Q, q'.2 + q'.1 * c ≤ q.2 + q.1 * c := fun c =>
    hQ.exists_isMaxOn hne (f := fun q : ℝ × ℝ => q.2 + q.1 * c) (by fun_prop)
  choose q hq hmax using this
  obtain ⟨L, hL⟩ := (hQ.image (f := fun q : ℝ × ℝ => |q.1|)
    (continuous_abs.comp continuous_fst)).bddAbove
  refine ⟨fun c => (q c).2 + (q c).1 * c, fun c => (q c).1, L, hmax,
    fun c => ⟨q c, hq c, rfl, rfl⟩, fun c y => ?_, fun c => hL (mem_image_of_mem _ (hq c))⟩
  have := hmax y (q c) (hq c)
  simp only
  linarith

end Support

variable {d : ℕ}

lemma exists_rotation (hd : 2 ≤ d) {u v : Space d} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ∃ ρ : SO d, act ρ u = v := by
  have hs := isPathConnected_sphere (E := Space d)
    (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; exact_mod_cast hd) 0 zero_le_one
  obtain ⟨P, hP⟩ := hs.joinedIn u (by simpa using hu) v (by simpa using hv)
  obtain ⟨γ, -, -, h, -⟩ := exists_lift P.continuous fun t => by simpa using hP t
  exact ⟨γ 1, by simpa using h 1⟩

/-- A path of axes from `ρ₀ u` to `ρ₁ u` is followed by a path of rotations from `ρ₀` to `ρ₁`. -/
lemma exists_motion {v : unitInterval → Space d} (hv : Continuous v) (hv1 : ∀ t, ‖v t‖ = 1)
    (ρ₀ ρ₁ : SO d) (u : Space d) (h0 : v 0 = act ρ₀ u) (h1 : v 1 = act ρ₁ u) :
    ∃ Γ : unitInterval → SO d, Continuous Γ ∧ Γ 0 = ρ₀ ∧ Γ 1 = ρ₁ ∧ ∀ t, act (Γ t) u = v t := by
  obtain ⟨γ, g1, g2, g3, -⟩ := exists_lift hv hv1
  rw [h0] at g3
  have hfix : ∀ x ∈ Submodule.span ℝ {u}, act ((γ 1 * ρ₀)⁻¹ * ρ₁) x = x := by
    intro x hx
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
    rw [map_smul, act_mul, ← h1, ← g3 1, ← act_mul (γ 1), act_inv_act]
  obtain ⟨σ, s1, s2, s3, s4⟩ := stabilizer_path _ _ hfix
  refine ⟨fun t => γ t * ρ₀ * σ t, (g1.mul continuous_const).mul s1, ?_, ?_, fun t => ?_⟩
  · change γ 0 * ρ₀ * σ 0 = ρ₀
    rw [g2, s2, one_mul, mul_one]
  · change γ 1 * ρ₀ * σ 1 = ρ₁
    rw [s3, mul_inv_cancel_left]
  · rw [act_mul, s4 t u (Submodule.mem_span_singleton_self u), act_mul, g3]

/-- A copy of a hull of balls lies in `K` if and only if its translation is admissible for its
axis. -/
lemma copy_ballHull_subset {K : Set (Space d)} (hK : IsConvexBody K) {p₀ u : Space d}
    {Q : Set (ℝ × ℝ)} (hQr : ∀ q ∈ Q, 0 ≤ q.2) {F : ℝ → ℝ}
    (hF1 : ∀ c, ∀ q ∈ Q, q.2 + q.1 * c ≤ F c) (hF2 : ∀ c, ∃ q ∈ Q, q.2 + q.1 * c = F c)
    (ρ : SO d) (w : Space d) :
    copy (ballHull ((fun q : ℝ × ℝ => (p₀ + q.1 • u, q.2)) '' Q)) ρ w ⊆ K ↔
      w + act ρ p₀ ∈ slots (supp K) F (act ρ u) := by
  obtain ⟨hKc, hKv, hKi⟩ := hK
  have hKne : K.Nonempty := hKi.mono interior_subset
  constructor
  · intro h z hz
    obtain ⟨q, hq, hqF⟩ := hF2 ⟪z, act ρ u⟫
    have hz' : ‖act ρ⁻¹ z‖ = 1 := by rw [norm_act, hz]
    have hmem : p₀ + q.1 • u + q.2 • act ρ⁻¹ z ∈
        ballHull ((fun q : ℝ × ℝ => (p₀ + q.1 • u, q.2)) '' Q) := by
      refine subset_convexHull ℝ _ (mem_biUnion (mem_image_of_mem _ hq) ?_)
      rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul, hz', mul_one, Real.norm_eq_abs,
        abs_of_nonneg (hQr q hq)]
    have h1 := le_supp hKc (h (mem_image_of_mem (fun x => act ρ x + w) hmem)) z
    simp only [map_add, map_smul, act_act_inv, inner_add_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hz] at h1
    rw [← hqF, inner_add_left, real_inner_comm]
    rw [real_inner_comm] at h1
    simp only [real_inner_comm z] at h1 ⊢
    linarith
  · intro h
    have hconv : Convex ℝ {x | act ρ x + w ∈ K} := by
      intro x hx y hy a b ha hb hab
      have := hKv hx hy ha hb hab
      have e : a • (act ρ x + w) + b • (act ρ y + w) = act ρ (a • x + b • y) + w := by
        rw [map_add, map_smul, map_smul]
        have : w = (a + b) • w := by rw [hab, one_smul]
        conv_rhs => rw [this]
        module
      rwa [e] at this
    rw [copy, image_subset_iff]
    refine convexHull_min ?_ hconv
    rintro x hx
    obtain ⟨_, ⟨q, hq, rfl⟩, hx⟩ := mem_iUnion₂.1 hx
    refine mem_of_supp hKc hKv hKne fun z hz => ?_
    have h1 := h z hz
    have h2 := hF1 ⟪z, act ρ u⟫ q hq
    rw [mem_closedBall_iff_norm] at hx
    set y := x - (p₀ + q.1 • u) with hy
    have hxy : x = p₀ + q.1 • u + y := by rw [hy]; abel
    have h3 : ⟪act ρ y, z⟫ ≤ q.2 := by
      refine (real_inner_le_norm _ _).trans ?_
      rw [norm_act, hz, mul_one]; exact hx
    rw [hxy]
    simp only [map_add, map_smul, inner_add_left, real_inner_smul_left] at h1 ⊢
    rw [real_inner_comm (act ρ u) z] at h1 h2
    linarith

/-- **The convex hull of a compact family of balls centred on a line can always be rotated.** Here
`𝓑` is a nonempty compact set of pairs (centre, radius) with nonnegative radii and collinear
centres. -/
theorem rotationProperty_ballHull (hd : 2 ≤ d) {𝓑 : Set (Space d × ℝ)} (hB : IsCompact 𝓑)
    (hne : 𝓑.Nonempty) (hr : ∀ b ∈ 𝓑, 0 ≤ b.2) (hl : Collinear ℝ (Prod.fst '' 𝓑)) :
    RotationProperty (ballHull 𝓑) := by
  intro K hK hKak ρ₀ w₀ ρ₁ w₁ h₀ h₁
  have hfin : 1 < Module.finrank ℝ (Space d) := by rw [finrank_euclideanSpace_fin]; exact hd
  have : Nontrivial (Space d) := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨p₀, u, Q, hu, hQ, hQne, rfl⟩ := line_coordinates hB hne hl
  have hQr : ∀ q ∈ Q, 0 ≤ q.2 := fun q hq => hr _ (mem_image_of_mem _ hq)
  obtain ⟨F, s, L, hF1, hF2, hFs, hFL⟩ := exists_max_function hQ hQne
  have hiff := copy_ballHull_subset hK (p₀ := p₀) (u := u) hQr hF1
    fun c => (hF2 c).imp fun q hq => ⟨hq.1, hq.2.1⟩
  -- recentre so that `0` is a subgradient at `0`
  set a := s 0 with ha
  set F' : ℝ → ℝ := fun c => F c - a * c with hF'
  have hshift : ∀ v w : Space d, w + a • v ∈ slots (supp K) F' v ↔ w ∈ slots (supp K) F v := by
    intro v w
    refine forall₂_congr fun z _ => ?_
    simp only [hF', inner_add_left, real_inner_smul_left, real_inner_comm z v]
    constructor <;> intro h <;> linarith
  have hnonempty : ∀ v : Space d, ‖v‖ = 1 → (slots (supp K) F' v).Nonempty := by
    intro v hv
    obtain ⟨ρ, rfl⟩ := exists_rotation hd hu hv
    obtain ⟨w, hw⟩ := hKak ρ
    exact ⟨_, (hshift _ _).2 ((hiff ρ w).1 hw)⟩
  have hj := joined_copies' (h := supp K) (F := F') (s := fun c => s c - a) (L := L + |a|)
    (continuous_supp hK.1)
    (fun c y => by simp only [hF']; linarith [hFs c y])
    (fun c => (abs_sub _ _).trans (by linarith [hFL c]))
    (fun c => by simp only [hF']; linarith [hFs 0 c]) hnonempty hfin
    (p := (act ρ₀ u, w₀ + act ρ₀ p₀ + a • act ρ₀ u))
    (q := (act ρ₁ u, w₁ + act ρ₁ p₀ + a • act ρ₁ u))
    ⟨by rw [norm_act, hu], (hshift _ _).2 ((hiff ρ₀ w₀).1 h₀)⟩
    ⟨by rw [norm_act, hu], (hshift _ _).2 ((hiff ρ₁ w₁).1 h₁)⟩
  obtain ⟨P, hP⟩ := hj
  obtain ⟨Γ, hrot, r0, r1, hax⟩ := exists_motion (v := fun t => (P t).1)
    (continuous_fst.comp P.continuous) (fun t => (hP t).1) ρ₀ ρ₁ u (by simp only [P.source])
    (by simp only [P.target])
  refine ⟨Γ, fun t => (P t).2 - a • (P t).1 - act (Γ t) p₀, hrot, ?_, r0, ?_, r1, ?_, fun t => ?_⟩
  · exact ((continuous_snd.comp P.continuous).sub
      ((continuous_fst.comp P.continuous).const_smul a)).sub
      (continuous_act.comp (hrot.prodMk continuous_const))
  · simp only [r0, P.source]; abel
  · simp only [r1, P.target]; abel
  · rw [hiff, sub_add_cancel, hax, ← hshift, sub_add_cancel]
    exact (hP t).2

end CroftRotation
