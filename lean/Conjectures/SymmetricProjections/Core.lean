import Conjectures.SymmetricProjections.ConstMax
import Conjectures.SymmetricProjections.Smoothing

/-!
# Symmetric equators force a linear function

`Data.linear`: let `g` be an odd homogeneous function of class `C^{1,1}` on a space of dimension at
least 4. If the restriction of `g` to every hyperplane, minus a linear function, has an irreducible
group of symmetries, then `g` is linear. This is the main step of Theorem 1, and with a support
function in place of `g + r ‖·‖` it is the statement about convex bodies.
-/

set_option linter.unusedSectionVars false

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace

namespace SymmetricProjections

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

namespace Data

variable {g : E → ℝ} {q : E → E} {r : ℝ} (hd : Data g q r)
include hd

/-- The simplex at a touching point. -/
lemma touch_simplex (hE : 4 ≤ Module.finrank ℝ E) {u w : E} (hu : ‖u‖ = 1)
    (hH : Irr (Gam g u) u) (ht : Touch g q u w) :
    Finite (Gam g u) ∧ ∃ (n : ℕ) (x : Fin n → E) (s : ℝ), Simplex (Gam g u) u x s ∧
      (∀ i, MaxPt g u (x i)) ∧ ∃ e, ∀ i, Gf g u (x i) = e := by
  obtain ⟨hw0, huw, hw⟩ := ht
  obtain ⟨x₀, hx₀⟩ := hd.exists_maxPt (by omega) u
  obtain ⟨h1, n, x, s, h2, h3⟩ := exists_simplex hE hu hH hx₀.hx hx₀.hux (N := fun x => ⟪q x, u⟫)
    (hd.Cop_symm u) hw0 huw fun φ hφ => hw _ (hx₀.map hφ)
  refine ⟨h1, n, x, s, h2, fun i => ?_, Gf g u x₀, fun i => ?_⟩
  · obtain ⟨φ, hφ, h4⟩ := h3 i
    rw [h4]; exact hx₀.map hφ
  · obtain ⟨φ, hφ, h4⟩ := h3 i
    rw [h4]; exact hφ.2 _ hx₀.hux

/-- The operators `Cop q u` are scalar on `u^⊥`. -/
theorem all_scalar (hE : 4 ≤ Module.finrank ℝ E) (irr : ∀ u : E, ‖u‖ = 1 → Irr (Gam g u) u)
    {u₁ : E} (hu₁ : ‖u₁‖ = 1) : Scal (Cop q u₁) u₁ := by
  by_contra hns
  obtain ⟨ρ, hρ, hns'⟩ : ∃ ρ > 0, ∀ u : E, ‖u‖ = 1 → ‖u - u₁‖ < ρ → ¬ Scal (Cop q u) u := by
    by_contra! hcon
    exact hns (hd.scal_closed hu₁ hcon)
  -- touching points are dense near `u₁`
  have dense : ∀ u : E, ‖u‖ = 1 → ‖u - u₁‖ < ρ → ∀ δ > 0, ∃ u', ‖u'‖ = 1 ∧ ‖u' - u‖ < δ ∧
      ∃ w, Touch g q u' w := by
    intro u hu hu' δ hδ
    by_contra! hcon
    obtain ⟨ρ', hρ', e₀, h1⟩ := hd.exists_touch (by omega) hu hδ hcon
    exact hns' u hu hu' (hd.const_scalar (by omega) irr hu hρ' h1)
  -- a point with a finite group of minimal order
  let Pr : ℕ → Prop := fun n => ∃ u : E, ‖u‖ = 1 ∧ ‖u - u₁‖ < ρ ∧ Finite (Gam g u) ∧
    Nat.card (Gam g u) = n
  have hPr : ∃ n, Pr n := by
    obtain ⟨u, hu, hu', w, hw⟩ := dense u₁ hu₁ (by simpa using hρ) ρ hρ
    exact ⟨_, u, hu, hu', (hd.touch_simplex hE hu (irr u hu) hw).1, rfl⟩
  classical
  obtain ⟨u₀, hu₀, hu₀', hfin₀, hcard₀⟩ := Nat.find_spec hPr
  have hmin : ∀ u : E, ‖u‖ = 1 → ‖u - u₁‖ < ρ → Finite (Gam g u) →
      Nat.card (Gam g u₀) ≤ Nat.card (Gam g u) := by
    intro u hu hu' hf
    rw [hcard₀]
    exact Nat.find_min' hPr ⟨u, hu, hu', hf, rfl⟩
  obtain ⟨ρ₁, hρ₁, hnear⟩ := hd.gam_near u₀ one_pos
  set δ := min ρ₁ (ρ - ‖u₀ - u₁‖) / 2 with hδ
  have hδ0 : 0 < δ := by
    have : 0 < ρ - ‖u₀ - u₁‖ := by linarith
    positivity
  have hδ1 : 2 * δ ≤ ρ₁ := by
    have := min_le_left ρ₁ (ρ - ‖u₀ - u₁‖); rw [hδ]; linarith
  have hδ2 : 2 * δ ≤ ρ - ‖u₀ - u₁‖ := by
    have := min_le_right ρ₁ (ρ - ‖u₀ - u₁‖); rw [hδ]; linarith
  have hcard : ∀ u : E, ‖u‖ = 1 → ‖u - u₀‖ < 2 * δ →
      Finite (Gam g u) ∧ Nat.card (Gam g u) = Nat.card (Gam g u₀) := by
    intro u hu hu'
    obtain ⟨h1, h2, -⟩ := hnear u hu (hu'.trans_le hδ1)
    refine ⟨h1, le_antisymm h2 (hmin u hu ?_ h1)⟩
    have := norm_add_le (u - u₀) (u₀ - u₁)
    rw [sub_add_sub_cancel] at this
    linarith
  -- a touching point with a locally constant order of the group
  obtain ⟨u, hu, hu', w, hw⟩ := dense u₀ hu₀ hu₀' δ hδ0
  obtain ⟨hfin, n, x, s, hS, hx, e, he⟩ := hd.touch_simplex hE hu (irr u hu) hw
  have hlsc : ∀ φ ∈ Gam g u, ∀ ε > 0, ∃ ρ > 0, ∀ u', ‖u'‖ = 1 → ‖u' - u‖ < ρ →
      ∃ φ' ∈ Gam g u', dist φ' φ < ε := by
    intro φ hφ ε hε
    obtain ⟨ρ₂, hρ₂, h1⟩ := hd.gam_near u hε
    refine ⟨min ρ₂ δ, by positivity, fun u' hu'1 hu'2 => ?_⟩
    refine (h1 u' hu'1 (hu'2.trans_le (min_le_left _ _))).2.2 ?_ φ hφ
    have h2 := norm_add_le (u' - u) (u - u₀)
    rw [sub_add_sub_cancel] at h2
    have h3 := hu'2.trans_le (min_le_right _ _)
    rw [(hcard u' hu'1 (by linarith)).2, (hcard u hu (by linarith)).2]
  obtain ⟨b, hb, κ, hκ, hform⟩ := hd.exists_forms (by omega) hu hx he
  refine simplex_false hE hS (irr u hu) hb hκ (N := fun i => ⟪q (x i), u⟫) (C := Cop q u) hw.1
    (fun i => hw.2.2 _ (hx i)) fun v hv => ?_
  obtain ⟨M, hM, χ, hχ, hχinv, h1⟩ := hd.first_order hu hlsc v hv
  exact ⟨M, hM, fun i hi φ hφ hφi z => hform v hv M χ hM hχ hχinv h1 i hi φ hφ hφi z⟩

/-- If the operators are scalar, then the coordinate of the centroid is constant on the equator. -/
lemma cen_const (hE : 3 ≤ Module.finrank ℝ E)
    (hs : ∀ u : E, ‖u‖ = 1 → Scal (Cop q u) u) (x : E) {u u' : E} (hu : ‖u‖ = 1) (hu' : ‖u'‖ = 1)
    (hux : ⟪u, x⟫ = 0) (hux' : ⟪u', x⟫ = 0) : ⟪cen g u, x⟫ = ⟪cen g u', x⟫ := by
  -- along a great circle
  have circ : ∀ u v, ON u v → ⟪u, x⟫ = 0 → ⟪v, x⟫ = 0 → ∀ t,
      ⟪cen g (ut u v t), x⟫ = ⟪cen g u, x⟫ := by
    intro u v h hux hvx t
    have hrot : ∀ t, rot u v t x = x := fun t => by
      rw [rot_orth h t hux, hvx]; simp
    have h1 : ∀ t, HasDerivAt (fun t => Phi g u v t x) 0 t := by
      intro t
      refine (hd.hasDerivAt_Phi h t hux).congr_deriv ?_
      have hut := ut_norm h t
      obtain ⟨l, hl⟩ := (scal_iff hE (hd.Cop_symm (ut u v t)) hut (hd.Cop_self hut)).1 (hs _ hut)
      have h2 : ⟪ut u v t, rot u v t v⟫ = 0 := by rw [← rot_u h, Q_inner, h.huv]
      rw [Dphi, hvx, hl _ h2, inner_smul_left, Q_inner, hvx]
      simp
    have h2 := is_const_of_deriv_eq_zero (fun s => (h1 s).differentiableAt)
      (fun s => (h1 s).deriv) t 0
    simp only [Phi, Gf, hrot, ut_zero] at h2
    linarith
  have gen : ∀ u u' : E, ‖u‖ = 1 → ‖u'‖ = 1 → ⟪u, x⟫ = 0 → ⟪u', x⟫ = 0 → P u u' ≠ 0 →
      ⟪cen g u, x⟫ = ⟪cen g u', x⟫ := by
    intro u u' hu hu' hux hux' h0
    have hON : ON u (‖P u u'‖⁻¹ • P u u') := ⟨hu, norm_normalize h0, by
      rw [inner_smul_right, inner_P hu, mul_zero]⟩
    have hvx : ⟪‖P u u'‖⁻¹ • P u u', x⟫ = 0 := by
      rw [inner_smul_left, inner_P_of_orth _ hux, hux', mul_zero]
    have h1 : ⟪u, u'⟫ ^ 2 + ‖P u u'‖ ^ 2 = 1 := by rw [P_norm_sq hu, hu']; ring
    obtain ⟨t, ht1, ht2⟩ : ∃ t, Real.cos t = ⟪u, u'⟫ ∧ Real.sin t = ‖P u u'‖ := by
      refine ⟨Real.arccos ⟪u, u'⟫, Real.cos_arccos ?_ ?_, ?_⟩
      · nlinarith [sq_nonneg ‖P u u'‖]
      · nlinarith [sq_nonneg ‖P u u'‖]
      · rw [Real.sin_arccos, show 1 - ⟪u, u'⟫ ^ 2 = ‖P u u'‖ ^ 2 by linarith,
          Real.sqrt_sq (norm_nonneg _)]
    rw [← circ u _ hON hux hvx t]
    congr 2
    rw [ut, ht1, ht2, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 h0), one_smul, P]
    abel
  by_cases h0 : P u u' = 0
  · obtain ⟨u₂, h1, h2, h3⟩ := exists_unit_orth hE u x
    have e1 : u' = ⟪u, u'⟫ • u := sub_eq_zero.1 h0
    have ne : ∀ {a : E}, ⟪a, u₂⟫ = 0 → P a u₂ ≠ 0 := fun {a} ha h4 => by
      rw [P_of_orth ha] at h4; rw [h4, norm_zero] at h1; norm_num at h1
    have h4 : ⟪u', u₂⟫ = 0 := by rw [e1, inner_smul_left, h2, mul_zero]
    have h5 : ⟪u₂, x⟫ = 0 := by rw [real_inner_comm]; exact h3
    rw [gen u u₂ hu h1 hux h5 (ne h2), gen u' u₂ hu' h1 hux' h5 (ne h4)]
  · exact gen u u' hu hu' hux hux' h0

/-- An odd homogeneous function of class `C^{1,1}` with irreducible symmetries on all equators is
linear. -/
theorem linear (hE : 4 ≤ Module.finrank ℝ E) (irr : ∀ u : E, ‖u‖ = 1 → Irr (Gam g u) u) :
    ∃ b : E, ∀ x, g x = ⟪b, x⟫ := by
  have hE3 : 3 ≤ Module.finrank ℝ E := by omega
  have hconst := hd.cen_const hE3 fun u hu => hd.all_scalar hE irr hu
  choose U hU1 hU2 _ using fun x : E => exists_unit_orth hE3 x x
  have hU2' : ∀ x, ⟪U x, x⟫ = 0 := fun x => by rw [real_inner_comm]; exact hU2 x
  let β : E →ₗ[ℝ] ℝ :=
    { toFun := fun x => ⟪cen g (U x), x⟫
      map_add' := fun x y => by
        obtain ⟨u, h1, h2, h3⟩ := exists_unit_orth hE3 x y
        have h2' : ⟪u, x⟫ = 0 := by rw [real_inner_comm]; exact h2
        have h3' : ⟪u, y⟫ = 0 := by rw [real_inner_comm]; exact h3
        rw [hconst (x + y) (hU1 _) h1 (hU2' _) (by rw [inner_add_right, h2', h3', add_zero]),
          hconst x (hU1 _) h1 (hU2' _) h2', hconst y (hU1 _) h1 (hU2' _) h3', inner_add_right]
      map_smul' := fun c x => by
        rw [hconst (c • x) (hU1 _) (hU1 x) (hU2' _) (by rw [inner_smul_right, hU2', mul_zero]),
          inner_smul_right]; rfl }
  set b : E := (InnerProductSpace.toDual ℝ E).symm β.toContinuousLinearMap with hb
  have hbx : ∀ x, ⟪b, x⟫ = β x := fun x => by
    rw [hb, InnerProductSpace.toDual_symm_apply]; rfl
  have hcen : ∀ u, ‖u‖ = 1 → ∀ x, ⟪u, x⟫ = 0 → ⟪cen g u, x⟫ = ⟪b, x⟫ := fun u hu x hx => by
    rw [hbx]; exact hconst x hu (hU1 x) hx (hU2' x)
  refine ⟨b, fun x => ?_⟩
  have hgc := hd.g_continuous
  have hm := mc_pos (E := E)
  have hzero : ∀ a x : E, (g x - ⟪b, x⟫) * ⟪x, a⟫ = 0 := by
    intro a
    refine radon_injective (by omega) (by fun_prop) (fun t x => ?_) fun u hu => ?_
    · rw [hd.hom, inner_smul_right, inner_smul_left, conj_trivial]; ring
    · have hP := continuous_P u
      have e1 : ∀ y, (g (P u y) - ⟪b, P u y⟫) * ⟪P u y, a⟫ =
          g (P u y) * ⟪P u y, P u a⟫ - ⟪y, P u b⟫ * ⟪y, P u a⟫ := by
        intro y
        rw [inner_P_of_orth y (inner_P hu a), inner_P_comm u y a, ← inner_P_comm u b y,
          real_inner_comm (P u b) y]
        ring
      simp_rw [e1]
      rw [integral_sub (bm_integrable (by fun_prop)) (bm_integrable (by fun_prop)), mc_spec]
      have h1 := hcen u hu (P u a) (inner_P hu a)
      rw [cen_inner hgc, inv_mul_eq_iff_eq_mul₀ hm.ne'] at h1
      rw [h1, inner_P_of_orth b (inner_P hu a), sub_self]
  rcases eq_or_ne x 0 with rfl | hx
  · rw [hd.g_zero, inner_zero_right]
  · have h1 := hzero x x
    rw [real_inner_self_eq_norm_sq] at h1
    exact sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_right (pow_ne_zero 2 (norm_ne_zero_iff.2 hx)))

end Data

end SymmetricProjections
