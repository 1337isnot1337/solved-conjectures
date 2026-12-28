import Conjectures.CroftRotation.Glue
import Conjectures.CroftRotation.Support
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Order.ProjIcc

/-!
# Lifting a path of axes

A differentiable path of unit vectors that crosses every thick critical axis transversally lifts,
after a modification near these axes, to a path in the set `copies h F` of all admissible pairs
(axis, translation). This is `arc_lift`.
-/

namespace CroftRotation

open Topology Filter Set
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- All pairs of a unit axis and an admissible translation for it. -/
def copies (h : E → ℝ) (F : ℝ → ℝ) : Set (E × E) := {p | ‖p.1‖ = 1 ∧ p.2 ∈ slots h F p.1}

/-- A critical axis with more than one admissible translation. -/
def IsThick (h : E → ℝ) (F : ℝ → ℝ) (v : E) : Prop :=
  ¬ IsFree h F v ∧ ¬ (slots h F v).Subsingleton

variable {h : E → ℝ} {F s : ℝ → ℝ} {L : ℝ}

/-- The part of `copies h F` with axis within `ε` of `v₀`. -/
def near (h : E → ℝ) (F : ℝ → ℝ) (v₀ : E) (ε : ℝ) : Set (E × E) :=
  {p ∈ copies h F | dist p.1 v₀ < ε}

lemma near_subset (v₀ : E) (ε : ℝ) : near h F v₀ ε ⊆ copies h F := fun _ hp => hp.1

/-- Two translations of the same copy are joined by a segment. -/
lemma join_slots {v v₀ w w' : E} {ε : ℝ} (hv : ‖v‖ = 1) (hd : dist v v₀ < ε)
    (hw : w ∈ slots h F v) (hw' : w' ∈ slots h F v) : JoinedIn (near h F v₀ ε) (v, w) (v, w') := by
  refine JoinedIn.ofLine (f := fun t : ℝ => (v, (1 - t) • w + t • w')) (by fun_prop) (by simp)
    (by simp) ?_
  rintro _ ⟨t, ht, rfl⟩
  exact ⟨⟨hv, convex_slots h F v hw hw' (sub_nonneg.2 ht.2) ht.1 (by ring)⟩, hd⟩

/-- Two axes in a common cap of free axes are joined through this cap. -/
lemma join_cap {g : E → E} (hg : ∀ v, ‖v‖ = 1 → g v ∈ slots h F v)
    (hgc : ∀ v, IsFree h F v → ContinuousAt g v) {c v₀ a b : E} {κ δ : ℝ}
    (hκ : 0 ≤ κ) (hcap : ∀ x : E, ‖x‖ = 1 → κ < ⟪x, c⟫ → IsFree h F x) (hv₀ : ‖v₀‖ = 1)
    (hδ : δ ≤ 1 / 2) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (had : dist a v₀ < δ) (hbd : dist b v₀ < δ)
    (hac : κ < ⟪a, c⟫) (hbc : κ < ⟪b, c⟫) :
    JoinedIn (near h F v₀ (2 * δ)) (a, g a) (b, g b) := by
  set x : ℝ → E := fun t => (1 - t) • a + t • b with hx
  have hxd : ∀ t ∈ Icc (0 : ℝ) 1, dist (x t) v₀ < δ := fun t ht =>
    (convex_ball v₀ δ) had hbd (sub_nonneg.2 ht.2) ht.1 (by ring)
  have hx1 : ∀ t ∈ Icc (0 : ℝ) 1, ‖x t‖ ≤ 1 := fun t ht => by
    have := (convex_closedBall (0 : E) 1) (mem_closedBall_zero_iff.2 ha.le)
      (mem_closedBall_zero_iff.2 hb.le) (sub_nonneg.2 ht.2) ht.1 (by ring)
    exact mem_closedBall_zero_iff.1 this
  have hx2 : ∀ t ∈ Icc (0 : ℝ) 1, 1 - δ < ‖x t‖ := fun t ht => by
    have h1 := hxd t ht
    rw [dist_eq_norm] at h1
    have h2 := norm_sub_norm_le v₀ (x t)
    rw [hv₀, norm_sub_rev] at h2
    linarith
  have hx0 : ∀ t ∈ Icc (0 : ℝ) 1, 0 < ‖x t‖ := fun t ht => by linarith [hx2 t ht]
  have hxc : ∀ t ∈ Icc (0 : ℝ) 1, κ < ⟪x t, c⟫ := fun t ht => by
    simp only [hx, inner_add_left, real_inner_smul_left]
    rcases ht.1.eq_or_lt with h0 | h0
    · rw [← h0]; simpa using hac
    · nlinarith [mul_le_mul_of_nonneg_left hac.le (sub_nonneg.2 ht.2),
        mul_lt_mul_of_pos_left hbc h0]
  have hy1 : ∀ t ∈ Icc (0 : ℝ) 1, ‖‖x t‖⁻¹ • x t‖ = 1 := fun t ht => by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hx0 t ht).ne']
  have hyf : ∀ t ∈ Icc (0 : ℝ) 1, IsFree h F (‖x t‖⁻¹ • x t) := fun t ht => by
    refine hcap _ (hy1 t ht) ?_
    rw [real_inner_smul_left, lt_inv_mul_iff₀ (hx0 t ht)]
    nlinarith [hxc t ht, hx1 t ht]
  have hxcont : Continuous x := by fun_prop
  have hyc : ContinuousOn (fun t => ‖x t‖⁻¹ • x t) (Icc 0 1) :=
    (hxcont.norm.continuousOn.inv₀ fun t ht => (hx0 t ht).ne').smul hxcont.continuousOn
  refine JoinedIn.ofLine (f := fun t : ℝ => (‖x t‖⁻¹ • x t, g (‖x t‖⁻¹ • x t))) ?_
    (by simp [hx, ha]) (by simp [hx, hb]) ?_
  · exact hyc.prodMk fun t ht => ContinuousAt.comp_continuousWithinAt
      (f := fun t => ‖x t‖⁻¹ • x t) (hgc _ (hyf t ht)) (hyc t ht)
  · rintro _ ⟨t, ht, rfl⟩
    refine ⟨⟨hy1 t ht, hg _ (hy1 t ht)⟩, ?_⟩
    have h1 : dist (‖x t‖⁻¹ • x t) (x t) < δ := by
      have e : ‖x t‖⁻¹ • x t - x t = (‖x t‖⁻¹ - 1) • x t := by module
      have h3 : 0 ≤ ‖x t‖⁻¹ - 1 := sub_nonneg.2 ((one_le_inv₀ (hx0 t ht)).2 (hx1 t ht))
      rw [dist_eq_norm, e, norm_smul, Real.norm_eq_abs, abs_of_nonneg h3, sub_mul,
        inv_mul_cancel₀ (hx0 t ht).ne']
      linarith [hx2 t ht]
    calc dist (‖x t‖⁻¹ • x t) v₀ ≤ _ := dist_triangle _ (x t) _
      _ < 2 * δ := by linarith [hxd t ht]

variable [FiniteDimensional ℝ E] (S : Setup h F s L)
include S

/-- Leaving a thick axis along a curve that is transverse to the segment of translations. -/
lemma side {g : E → E} (hg : ∀ v, ‖v‖ = 1 → g v ∈ slots h F v)
    (hgc : ∀ v, IsFree h F v → ContinuousAt g v) {c : ℝ → E} {c' w w' w₀ : E}
    (hc1 : ∀ t, ‖c t‖ = 1) (hc : HasDerivAt c c' 0) (hcrit : ¬ IsFree h F (c 0))
    (hw : w ∈ slots h F (c 0)) (hw' : w' ∈ slots h F (c 0)) (htr : ⟪c', w' - w⟫ ≠ 0)
    (hw₀ : w₀ ∈ slots h F (c 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), IsFree h F (c ρ) ∧
      JoinedIn (near h F (c 0) ε) (c 0, w₀) (c ρ, g (c ρ)) := by
  wlog hpos : 0 < ⟪c', w' - w⟫ generalizing w w'
  · refine this hw' hw ?_ ?_ <;> rw [← neg_sub, inner_neg_right]
    · exact neg_ne_zero.2 htr
    · exact neg_pos.2 (lt_of_le_of_ne (not_lt.1 hpos) htr)
  set v₀ := c 0 with hv₀
  have hv1 : ‖v₀‖ = 1 := hc1 0
  have hne : w' - w ≠ 0 := fun h0 => htr (by rw [h0, inner_zero_right])
  set ℓ := ‖w' - w‖ with hℓ
  have hℓ0 : 0 < ℓ := norm_pos_iff.2 hne
  set e := ℓ⁻¹ • (w' - w) with he
  have he1 : ‖e‖ = 1 := by
    rw [he, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hℓ0, inv_mul_cancel₀ hℓ0.ne']
  have hℓe : ℓ • e = w' - w := by rw [he, smul_smul, mul_inv_cancel₀ hℓ0.ne', one_smul]
  have hwe : w + ℓ • e ∈ slots h F v₀ := by rw [hℓe, add_sub_cancel]; exact hw'
  have horth : ⟪v₀, e⟫ = 0 := slots_orth S hv1 hcrit hℓ0 hw hwe
  have hL := S.L_nonneg
  have hcap : ∀ x : E, ‖x‖ = 1 → 2 * L < ⟪x, (2 * L) • v₀ + ℓ • e⟫ → IsFree h F x :=
    fun x hx hx' => cap_free S hx hℓ0.le hw hwe hx'
  obtain ⟨δ, hδ0, hδ1, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ 2 * δ ≤ ε :=
    ⟨min (1 / 2) (ε / 2), by positivity, min_le_left _ _,
      by linarith [min_le_right (1 / 2) (ε / 2)]⟩
  -- the great circle through `v₀` in the direction `e`
  set a : ℝ → E := fun t => Real.cos t • v₀ + Real.sin t • e with ha
  have hac : Continuous a := by fun_prop
  have ha0 : a 0 = v₀ := by simp [ha]
  have ha1 : ∀ t, ‖a t‖ = 1 := fun t => by
    have : ‖a t‖ ^ 2 = 1 := by
      rw [ha, norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
        horth, hv1, he1]
      simp
    nlinarith [norm_nonneg (a t)]
  obtain ⟨η, hη, hη'⟩ : ∃ η > 0, ∀ t : ℝ, |t| < η → dist (a t) v₀ < δ ∧ 2 * L * Real.sin t < ℓ := by
    have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), dist (a t) v₀ < δ :=
      (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simp [ha0, hδ0])
    have h2 : ∀ᶠ t in 𝓝 (0 : ℝ), 2 * L * Real.sin t < ℓ :=
      (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simp [hℓ0])
    obtain ⟨η, hη, h⟩ := Metric.eventually_nhds_iff.1 (h1.and h2)
    exact ⟨η, hη, fun t ht => h (by simpa [Real.dist_eq] using ht)⟩
  obtain ⟨t₁, ht0, ht1, htη⟩ : ∃ t₁ : ℝ, 0 < t₁ ∧ t₁ ≤ 1 ∧ t₁ < η :=
    ⟨min 1 (η / 2), by positivity, min_le_left _ _, by linarith [min_le_right 1 (η / 2)]⟩
  have hpi := Real.pi_gt_three
  have hs1 : 0 < Real.sin t₁ := Real.sin_pos_of_pos_of_lt_pi ht0 (by linarith)
  have hc1' : 0 < Real.cos t₁ := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hcapa : 2 * L < ⟪a t₁, (2 * L) • v₀ + ℓ • e⟫ := by
    have e1 : ⟪a t₁, (2 * L) • v₀ + ℓ • e⟫ = 2 * L * Real.cos t₁ + ℓ * Real.sin t₁ := by
      have h' : ⟪e, v₀⟫ = 0 := by rw [real_inner_comm, horth]
      simp only [ha, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hv1, he1, horth, h']
      ring
    rw [e1]
    have h1 := mul_lt_mul_of_pos_right (hη' t₁ (by rwa [abs_of_pos ht0])).2 hs1
    have h2 : 2 * L * (1 - Real.cos t₁) ≤ 2 * L * Real.sin t₁ ^ 2 := by
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      nlinarith [Real.sin_sq_add_cos_sq t₁, Real.cos_le_one t₁]
    nlinarith
  -- the path from `v₀` to `a t₁`
  have hmono : ∀ {x y}, JoinedIn (near h F v₀ (2 * δ)) x y → JoinedIn (near h F v₀ ε) x y :=
    fun hj => hj.mono fun p hp => ⟨hp.1, hp.2.trans_le hδε⟩
  have hw₁ : w + (ℓ / 2) • e ∈ slots h F v₀ := by
    have := convex_slots h F v₀ hw hwe (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    convert this using 1
    module
  have j1 : JoinedIn (near h F v₀ ε) (v₀, w₀) (v₀, w + (ℓ / 2) • e) :=
    join_slots hv1 (by simpa using hε) hw₀ hw₁
  have hain : ∀ t ∈ Icc (0 : ℝ) 1, w + (ℓ / 2) • e ∈ slots h F (a (t * t₁)) ∧
      dist (a (t * t₁)) v₀ < δ := fun t ht => by
    have b1 : 0 ≤ t * t₁ := mul_nonneg ht.1 ht0.le
    have b2 : t * t₁ ≤ t₁ := mul_le_of_le_one_left ht0.le ht.2
    have b3 := hη' (t * t₁) (by rw [abs_of_nonneg b1]; linarith)
    exact ⟨leave S hw hwe (Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩)
      (Real.sin_nonneg_of_nonneg_of_le_pi b1 (by linarith)) b3.2.le, b3.1⟩
  have j2 : JoinedIn (near h F v₀ ε) (v₀, w + (ℓ / 2) • e) (a t₁, w + (ℓ / 2) • e) := by
    refine JoinedIn.ofLine (f := fun t : ℝ => (a (t * t₁), w + (ℓ / 2) • e)) (by fun_prop)
      (by simp [ha0]) (by simp) ?_
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨⟨ha1 _, (hain t ht).1⟩, by linarith [(hain t ht).2]⟩
  have hat := hain 1 ⟨zero_le_one, le_rfl⟩
  rw [one_mul] at hat
  have j3 : JoinedIn (near h F v₀ ε) (a t₁, w + (ℓ / 2) • e) (a t₁, g (a t₁)) :=
    join_slots (ha1 _) (by linarith [hat.2]) hat.1 (hg _ (ha1 _))
  -- the curve enters the cap
  have hd : HasDerivAt (fun t => ⟪c t, (2 * L) • v₀ + ℓ • e⟫) ⟪c', w' - w⟫ 0 := by
    have h1 := hc.inner ℝ (hasDerivAt_const (0 : ℝ) ((2 * L) • v₀ + ℓ • e))
    have h2 : ⟪c', v₀⟫ = 0 := by
      have h3 := hc.inner ℝ hc
      have h4 : (fun t => ⟪c t, c t⟫) = fun _ => (1 : ℝ) := by
        funext t; rw [real_inner_self_eq_norm_sq, hc1]; norm_num
      rw [h4] at h3
      have h5 := h3.unique (hasDerivAt_const (0 : ℝ) (1 : ℝ))
      rw [real_inner_comm c' (c 0)] at h5
      linarith
    convert h1 using 1
    rw [inner_zero_right, zero_add, inner_add_right, real_inner_smul_right, h2, hℓe]; ring
  have hval : ⟪c 0, (2 * L) • v₀ + ℓ • e⟫ = 2 * L := by
    rw [← hv₀, inner_add_right, real_inner_smul_right, real_inner_smul_right, horth,
      real_inner_self_eq_norm_sq, hv1]; ring
  have hev1 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), 2 * L < ⟪c ρ, (2 * L) • v₀ + ℓ • e⟫ := by
    have h1 := (hasDerivAt_iff_tendsto_slope.1 hd).eventually (lt_mem_nhds hpos)
    have h2 : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] 0 := nhdsWithin_mono _ fun x hx => ne_of_gt hx
    filter_upwards [h2 h1, self_mem_nhdsWithin] with ρ h3 h4
    have h5 : 0 < ρ := h4
    rw [slope_def_field, hval, sub_zero] at h3
    have := (div_pos_iff_of_pos_right h5).1 h3
    linarith
  have hev2 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), dist (c ρ) v₀ < δ :=
    nhdsWithin_le_nhds (hc.continuousAt.eventually (Metric.ball_mem_nhds _ hδ0))
  filter_upwards [hev1, hev2] with ρ h1 h2
  exact ⟨hcap _ (hc1 ρ) h1, j1.trans (j2.trans (j3.trans (hmono
    (join_cap hg hgc (by linarith) hcap hv1 hδ1 (ha1 _) (hc1 ρ) hat.2 h2 hcapa h1))))⟩

/-- The data for the gluing at one thick axis. -/
lemma piece {g : E → E} (hg : ∀ v, ‖v‖ = 1 → g v ∈ slots h F v)
    (hgc : ∀ v, IsFree h F v → ContinuousAt g v) {γ γ' : ℝ → E} (hγ : ∀ t, ‖γ t‖ = 1)
    (hd : ∀ t, HasDerivAt γ (γ' t) t) {a b t : ℝ} (hat : a < t) (htb : t < b)
    (hcrit : ¬ IsFree h F (γ t))
    (htr : ∃ w ∈ slots h F (γ t), ∃ w' ∈ slots h F (γ t), ⟪γ' t, w' - w⟫ ≠ 0) :
    ∃ (ρ : ℝ) (Ψ : ℝ → E × E), 0 < ρ ∧ Continuous Ψ ∧
      (∀ x, x = a ∨ x = b ∨ ¬ IsFree h F (γ x) → x ≠ t → 3 * ρ ≤ |x - t|) ∧
      (∀ x, |x - t| = ρ → Ψ x = (γ x, g (γ x))) ∧
      ∀ x, Ψ x ∈ copies h F ∧
        ∀ y, y = a ∨ y = b ∨ ¬ IsFree h F (γ y) → y ≠ t → dist (Ψ x).1 (γ t) < |y - t| := by
  obtain ⟨w, hw, w', hw', hne⟩ := htr
  have R := fun {ε : ℝ} (hε : 0 < ε) => side S hg hgc (c := fun x => γ (t + x)) (c' := γ' t)
    (w := w) (w' := w') (w₀ := g (γ t)) (fun x => hγ _)
    (HasDerivAt.comp_const_add t 0 (by simpa using hd t)) (by simpa using hcrit)
    (by simpa using hw) (by simpa using hw') hne (by simpa using hg _ (hγ t)) hε
  have Lf := fun {ε : ℝ} (hε : 0 < ε) => side S hg hgc (c := fun x => γ (t - x)) (c' := -γ' t)
    (w := w) (w' := w') (w₀ := g (γ t)) (fun x => hγ _)
    (HasDerivAt.comp_const_sub t 0 (by simpa using hd t)) (by simpa using hcrit) (by simpa using hw)
    (by simpa using hw') (by rw [inner_neg_left]; exact neg_ne_zero.2 hne)
    (by simpa using hg _ (hγ t)) hε
  simp only [add_zero, sub_zero] at R Lf
  obtain ⟨η, hη, hη'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 ((R one_pos).and (Lf one_pos))
  have hη0 : 0 < η := hη
  set D := min η (min (t - a) (b - t)) with hD
  have hD0 : 0 < D := lt_min hη0 (lt_min (by linarith) (by linarith))
  have hDx : ∀ x, x = a ∨ x = b ∨ ¬ IsFree h F (γ x) → x ≠ t → D ≤ |x - t| := by
    rintro x (rfl | rfl | hx) hxt
    · rw [abs_sub_comm]
      exact ((min_le_right _ _).trans (min_le_left _ _)).trans (le_abs_self _)
    · exact ((min_le_right _ _).trans (min_le_right _ _)).trans (le_abs_self _)
    · by_contra hlt
      push Not at hlt
      have hlt' := hlt.trans_le (min_le_left _ _)
      rcases lt_or_gt_of_ne hxt with h1 | h1
      · rw [abs_of_neg (by linarith)] at hlt'
        have := (hη' (⟨by linarith, by linarith⟩ : t - x ∈ Ioo 0 η)).2.1
        rw [sub_sub_cancel] at this
        exact hx this
      · rw [abs_of_pos (by linarith)] at hlt'
        have := (hη' (⟨by linarith, by linarith⟩ : x - t ∈ Ioo 0 η)).1.1
        rw [add_sub_cancel] at this
        exact hx this
  obtain ⟨ρ, ⟨h1, h2⟩, h4⟩ := (((R hD0).and (Lf hD0)).and
    (Ioo_mem_nhdsGT (show (0 : ℝ) < D / 3 by positivity))).exists
  have hj := h2.2.symm.trans h1.2
  have hρ : 0 < ρ := h4.1
  refine ⟨ρ, fun x => hj.somePath.extend ((x - (t - ρ)) / (2 * ρ)), hρ,
    hj.somePath.continuous_extend.comp (by fun_prop), fun x hx hxt => ?_, fun x hx => ?_,
    fun x => ?_⟩
  · linarith [hDx x hx hxt, h4.2]
  · rcases eq_or_eq_neg_of_abs_eq hx with h | h
    · have e : (x - (t - ρ)) / (2 * ρ) = 1 := by rw [div_eq_one_iff_eq (by positivity)]; linarith
      have e' : x = t + ρ := by linarith
      change hj.somePath.extend _ = _
      rw [e, Path.extend_one, e']
    · have e : x = t - ρ := by linarith
      change hj.somePath.extend _ = _
      rw [e, sub_self, zero_div, Path.extend_zero]
  · have hmem : hj.somePath.extend ((x - (t - ρ)) / (2 * ρ)) ∈ near h F (γ t) D := by
      rw [Path.extend]
      exact hj.somePath_mem _
    exact ⟨hmem.1, fun y hy hyt => hmem.2.trans_le (hDx y hy hyt)⟩

/-- Lifting an arc whose ends are not thick. -/
lemma arc_lift_interior {g : E → E} (hg : ∀ v, ‖v‖ = 1 → g v ∈ slots h F v)
    (hgc : ∀ v, IsFree h F v → ContinuousAt g v) {γ γ' : ℝ → E} (hγ : ∀ t, ‖γ t‖ = 1)
    (hd : ∀ t, HasDerivAt γ (γ' t) t) {a b : ℝ} (hab : a < b) (ha : ¬ IsThick h F (γ a))
    (hb : ¬ IsThick h F (γ b)) (htr : ∀ t ∈ Ioo a b, IsThick h F (γ t) →
      ∃ w ∈ slots h F (γ t), ∃ w' ∈ slots h F (γ t), ⟪γ' t, w' - w⟫ ≠ 0) :
    JoinedIn (copies h F) (γ a, g (γ a)) (γ b, g (γ b)) := by
  have hγc : Continuous γ := continuous_iff_continuousAt.2 fun t => (hd t).continuousAt
  set P : ℝ → ℝ := fun t => (projIcc a b hab.le t : ℝ) with hP
  have hPc : Continuous P := continuous_subtype_val.comp continuous_projIcc
  have hPin : ∀ t ∈ Icc a b, P t = t := fun t ht => by simp [hP, projIcc_of_mem hab.le ht]
  have hPmem : ∀ t, P t ∈ Icc a b := fun t => (projIcc a b hab.le t).2
  set T : Set ℝ := {t | t ∈ Ioo a b ∧ IsThick h F (γ t)} with hT
  set A : Set ℝ := {x | x = a ∨ x = b ∨ ¬ IsFree h F (γ x)} with hA
  have hAc : IsClosed A := by
    have e : A = {a} ∪ ({b} ∪ (γ ⁻¹' {v | IsFree h F v})ᶜ) := by ext x; simp [hA, or_left_comm]
    rw [e]
    exact isClosed_singleton.union (isClosed_singleton.union
      ((isOpen_free S).preimage hγc).isClosed_compl)
  have hTA : T ⊆ A := fun t ht => Or.inr (Or.inr ht.2.1)
  have hpiece : ∀ t, ∃ (ρ : ℝ) (Ψ : ℝ → E × E), t ∈ T → 0 < ρ ∧ Continuous Ψ ∧
      (∀ x, x = a ∨ x = b ∨ ¬ IsFree h F (γ x) → x ≠ t → 3 * ρ ≤ |x - t|) ∧
      (∀ x, |x - t| = ρ → Ψ x = (γ x, g (γ x))) ∧
      ∀ x, Ψ x ∈ copies h F ∧
        ∀ y, y = a ∨ y = b ∨ ¬ IsFree h F (γ y) → y ≠ t → dist (Ψ x).1 (γ t) < |y - t| := by
    intro t
    by_cases ht : t ∈ T
    · obtain ⟨ρ, Ψ, h⟩ := piece S hg hgc hγ hd ht.1.1 ht.1.2 ht.2.1 (htr t ht.1 ht.2)
      exact ⟨ρ, Ψ, fun _ => h⟩
    · exact ⟨0, fun _ => (0, 0), fun h => absurd h ht⟩
  choose ρ Ψ hΨ using hpiece
  set base : ℝ → E × E := fun t => (γ (P t), g (γ (P t))) with hbase
  -- the selection is continuous at axes that are not thick
  have hcont : ∀ v, ‖v‖ = 1 → ¬ IsThick h F v →
      ∀ U ∈ 𝓝 (v, g v), ∀ᶠ v' in 𝓝 v, ∀ w' ∈ slots h F v', IsFree h F v ∨ (v', w') ∈ U := by
    intro v hv hth U hU
    by_cases hf : IsFree h F v
    · exact Eventually.of_forall fun _ _ _ => Or.inl hf
    · have hsub : (slots h F v).Subsingleton := by
        by_contra hs; exact hth ⟨hf, hs⟩
      obtain ⟨U₁, hU₁, U₂, hU₂, hUU⟩ := mem_nhds_prod_iff.1 hU
      filter_upwards [hU₁, slots_thin S (fun w' hw' => hsub hw' (hg v hv)) hU₂] with v' h1 h2 w' hw'
      exact Or.inr (hUU ⟨h1, h2 w' hw'⟩)
  have hPT : ∀ t, t ∉ T → ¬ IsThick h F (γ (P t)) := by
    intro t ht hth
    have hm := hPmem t
    rcases hm.1.eq_or_lt with h1 | h1
    · rw [← h1] at hth; exact ha hth
    · rcases hm.2.eq_or_lt with h2 | h2
      · rw [h2] at hth; exact hb hth
      · have : P t = t := by
          have h3 : a < t := by
            by_contra hc
            push Not at hc
            simp [hP, projIcc_of_le_left hab.le hc] at h1
          have h4 : t < b := by
            by_contra hc
            push Not at hc
            simp [hP, projIcc_of_right_le hab.le hc] at h2
          exact hPin t ⟨h3.le, h4.le⟩
        rw [this] at h1 h2 hth
        exact ht ⟨⟨h1, h2⟩, hth⟩
  have hbasec : ∀ t, t ∉ T → ContinuousAt base t := by
    intro t ht
    have hc : ContinuousAt (fun t => γ (P t)) t := (hγc.comp hPc).continuousAt
    refine hc.prodMk ?_
    by_cases hf : IsFree h F (γ (P t))
    · exact (hgc _ hf).comp (f := fun t => γ (P t)) hc
    · intro U hU
      have h1 := hc.eventually (hcont _ (hγ _) (hPT t ht) (univ ×ˢ U)
        (prod_mem_nhds univ_mem hU))
      change ∀ᶠ x in 𝓝 t, g (γ (P x)) ∈ U
      filter_upwards [h1] with x hx
      exact ((hx _ (hg _ (hγ _))).resolve_left hf).2
  obtain ⟨Φ, hΦc, hΦout, hΦ⟩ := glue (base := base) (ρ := ρ) (Ψ := Ψ) hAc hTA
    (fun t ht => (hΨ t ht).1) (fun t ht x hx hxt => (hΨ t ht).2.2.1 x hx hxt) hbasec
    (fun t ht => (hΨ t ht).2.1)
    (fun t ht x hx => by
      have h1 := (hΨ t ht).2.2.1 a (Or.inl rfl) ht.1.1.ne
      have h2 := (hΨ t ht).2.2.1 b (Or.inr (Or.inl rfl)) ht.1.2.ne'
      rw [abs_of_neg (by linarith [ht.1.1])] at h1
      rw [abs_of_pos (by linarith [ht.1.2])] at h2
      have h3 := abs_le.1 hx.le
      have h0 := (hΨ t ht).1
      rw [(hΨ t ht).2.2.2.1 x hx, hbase]
      simp only [hPin x ⟨by linarith [h3.1], by linarith [h3.2]⟩])
    (fun x hx hxT U hU => by
      by_cases hxI : x ∈ Icc a b
      swap
      · -- outside the interval there are no thick axes
        have : ∃ δ > 0, ∀ t ∈ Icc a b, δ ≤ |t - x| := by
          rw [mem_Icc, not_and_or, not_le, not_le] at hxI
          rcases hxI with h1 | h1
          · exact ⟨a - x, by linarith, fun t ht => by
              rw [abs_of_pos (by linarith [ht.1])]; linarith [ht.1]⟩
          · exact ⟨x - b, by linarith, fun t ht => by
              rw [abs_of_neg (by linarith [ht.2])]; linarith [ht.2]⟩
        obtain ⟨δ, hδ, h1⟩ := this
        exact ⟨δ, hδ, fun t ht h2 => absurd (h1 t ⟨ht.1.1.le, ht.1.2.le⟩) (not_le.2 h2)⟩
      have hPx := hPin x hxI
      have hth := hPT x hxT
      rw [hPx] at hth
      simp only [hbase, hPx] at hU
      by_cases hf : IsFree h F (γ x)
      · obtain ⟨δ, hδ, h1⟩ := Metric.eventually_nhds_iff.1
          (hγc.continuousAt.eventually ((isOpen_free S).mem_nhds hf))
        exact ⟨δ, hδ, fun t ht h2 => absurd (h1 (by rwa [Real.dist_eq])) ht.2.1⟩
      · obtain ⟨η, hη, h1⟩ := Metric.eventually_nhds_iff.1 (hcont _ (hγ x) hth U hU)
        obtain ⟨δ, hδ, h2⟩ := Metric.continuousAt_iff.1 (hγc.continuousAt (x := x)) (η / 2)
          (half_pos hη)
        refine ⟨min δ (η / 2), lt_min hδ (half_pos hη), fun t ht h3 y _ => ?_⟩
        obtain ⟨h4, h5⟩ := (hΨ t ht).2.2.2.2 y
        have hxt : x ≠ t := fun h => hxT (h ▸ ht)
        have h6 := h5 x hx hxt
        rw [abs_sub_comm] at h6
        have h7 := h2 (x := t) (by rw [Real.dist_eq]; exact h3.trans_le (min_le_left _ _))
        have h8 : dist (Ψ t y).1 (γ x) < η := by
          have := dist_triangle (Ψ t y).1 (γ t) (γ x)
          linarith [h3.trans_le (min_le_right δ (η / 2))]
        exact (h1 h8 _ h4.2).resolve_left hf)
  have hΦG : ∀ x, Φ x ∈ copies h F := fun x => by
    rcases hΦ x with ⟨t, ht, -, h1⟩ | ⟨-, h1⟩
    · rw [h1]; exact ((hΨ t ht).2.2.2.2 x).1
    · rw [h1]; exact ⟨hγ _, hg _ (hγ _)⟩
  have hend : ∀ x, x = a ∨ x = b → Φ x = (γ x, g (γ x)) := fun x hx => by
    have hxA : x = a ∨ x = b ∨ ¬ IsFree h F (γ x) := hx.imp id Or.inl
    rw [hΦout x fun t ht => ?_, hbase]
    · simp only
      rw [hPin x (by rcases hx with rfl | rfl <;> simp [hab.le])]
    · have h1 := (hΨ t ht).2.2.1 x hxA
        (by rcases hx with rfl | rfl; exacts [ht.1.1.ne, ht.1.2.ne'])
      linarith [(hΨ t ht).1]
  refine JoinedIn.ofLine (f := fun t => Φ (a + t * (b - a)))
    (hΦc.comp (by fun_prop)).continuousOn ?_ ?_ (by rintro _ ⟨t, -, rfl⟩; exact hΦG _)
  · simp only [zero_mul, add_zero]; exact hend a (Or.inl rfl)
  · simp only [one_mul, add_sub_cancel]; exact hend b (Or.inr rfl)

/-- **Lifting an arc.** A differentiable path of unit vectors that is transverse at every thick
axis lifts to a path in `copies h F` between any two prescribed copies at its ends. -/
theorem arc_lift {γ γ' : ℝ → E} (hγ : ∀ t, ‖γ t‖ = 1) (hd : ∀ t, HasDerivAt γ (γ' t) t) {a b : ℝ}
    (hab : a ≤ b) (htr : ∀ t ∈ Icc a b, IsThick h F (γ t) →
      ∃ w ∈ slots h F (γ t), ∃ w' ∈ slots h F (γ t), ⟪γ' t, w' - w⟫ ≠ 0)
    {wa wb : E} (hwa : wa ∈ slots h F (γ a)) (hwb : wb ∈ slots h F (γ b)) :
    JoinedIn (copies h F) (γ a, wa) (γ b, wb) := by
  obtain ⟨g, hg, hgc⟩ := exists_selection S
  have hseg : ∀ t, ∀ w ∈ slots h F (γ t), ∀ w' ∈ slots h F (γ t),
      JoinedIn (copies h F) (γ t, w) (γ t, w') := fun t w hw w' hw' =>
    (join_slots (v₀ := γ t) (hγ t) (by simp : dist (γ t) (γ t) < 1) hw hw').mono (near_subset _ _)
  rcases hab.eq_or_lt with rfl | hab
  · exact hseg _ _ hwa _ hwb
  -- replace a thick end by a nearby free axis
  have hA : ∃ a' ∈ Ico a ((a + b) / 2), ¬ IsThick h F (γ a') ∧
      JoinedIn (copies h F) (γ a, wa) (γ a', g (γ a')) := by
    by_cases hth : IsThick h F (γ a)
    · obtain ⟨w, hw, w', hw', hne⟩ := htr a ⟨le_rfl, hab.le⟩ hth
      have := side S hg hgc (c := fun x => γ (a + x)) (c' := γ' a) (w := w) (w' := w') (w₀ := wa)
        (fun x => hγ _) (HasDerivAt.comp_const_add a 0 (by simpa using hd a))
        (by simpa using hth.1) (by simpa using hw) (by simpa using hw') hne
        (by simpa using hwa) one_pos
      obtain ⟨ρ, h1, h2⟩ := (this.and (Ioo_mem_nhdsGT
        (show (0 : ℝ) < (b - a) / 2 by linarith))).exists
      refine ⟨a + ρ, ⟨by linarith [h2.1], by linarith [h2.2]⟩, fun h => h.1 h1.1, ?_⟩
      simpa using h1.2.mono (near_subset _ _)
    · exact ⟨a, ⟨le_rfl, by linarith⟩, hth, hseg _ _ hwa _ (hg _ (hγ _))⟩
  have hB : ∃ b' ∈ Ioc ((a + b) / 2) b, ¬ IsThick h F (γ b') ∧
      JoinedIn (copies h F) (γ b, wb) (γ b', g (γ b')) := by
    by_cases hth : IsThick h F (γ b)
    · obtain ⟨w, hw, w', hw', hne⟩ := htr b ⟨hab.le, le_rfl⟩ hth
      have := side S hg hgc (c := fun x => γ (b - x)) (c' := -γ' b) (w := w) (w' := w') (w₀ := wb)
        (fun x => hγ _) (HasDerivAt.comp_const_sub b 0 (by simpa using hd b))
        (by simpa using hth.1) (by simpa using hw) (by simpa using hw')
        (by rw [inner_neg_left]; exact neg_ne_zero.2 hne)
        (by simpa using hwb) one_pos
      obtain ⟨ρ, h1, h2⟩ := (this.and (Ioo_mem_nhdsGT
        (show (0 : ℝ) < (b - a) / 2 by linarith))).exists
      refine ⟨b - ρ, ⟨by linarith [h2.2], by linarith [h2.1]⟩, fun h => h.1 h1.1, ?_⟩
      simpa using h1.2.mono (near_subset _ _)
    · exact ⟨b, ⟨by linarith, le_rfl⟩, hth, hseg _ _ hwb _ (hg _ (hγ _))⟩
  obtain ⟨a', ha', hta, ja⟩ := hA
  obtain ⟨b', hb', htb, jb⟩ := hB
  refine ja.trans (JoinedIn.trans ?_ jb.symm)
  exact arc_lift_interior S hg hgc hγ hd (ha'.2.trans hb'.1) hta htb fun t ht =>
    htr t ⟨ha'.1.trans ht.1.le, ht.2.le.trans hb'.2⟩

end CroftRotation
