import Conjectures.TutteGrowth.Derivative
import Conjectures.TutteGrowth.Girth
import Conjectures.TutteGrowth.Field

/-!
# The slope of the normalized pressure

At a fixed field strictly between zero and one, the tree formula is
continuous in the root ratio. The same girth threshold works at every
vertex. In the signed case positivity is needed only at the chosen field
and follows here from the tree bound.
-/

namespace TutteGrowth
open Finset SimpleGraph
universe u

variable {w c z K : ℝ}

theorem Regime.tree_factor (p : Regime w c z K) {d : ℕ} (hd : 3 ≤ d) :
    0 < 1+c*treeValue w c z d d := by
  by_cases h : c < -1
  · have hh := pressure_factor_pos p.edge p.lower h p.field p.strict.le
      (show 2 ≤ d-1 by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ d)] at hh
    exact hh
  · have hb := p.tree_bounds d d
    have h' := mul_le_mul_of_nonneg_right (le_of_not_gt h) hb.1.le
    linarith only [h',hb.2,p.strict]

noncomputable def slope (c z x : ℝ) : ℝ := c/z * (x/(1+c*x))

lemma slope_near {x ε : ℝ} (h : 0 < 1+c*x) (hε : 0 < ε) (z : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y, |y-x| < δ →
      0 < 1+c*y ∧ |slope c z y - slope c z x| < ε := by
  have h1 : ContinuousAt (fun y ↦ 1+c*y) x := by fun_prop
  have h2 : ContinuousAt (slope c z) x := by
    unfold slope
    exact continuousAt_const.mul (continuousAt_id.div h1 h.ne')
  obtain ⟨a,ha,ha'⟩ := Metric.continuousAt_iff.mp h1 _ h
  obtain ⟨b,hb,hb'⟩ := Metric.continuousAt_iff.mp h2 _ hε
  refine ⟨min a b, lt_min ha hb, fun y hy ↦ ?_⟩
  rw [← Real.dist_eq] at hy
  have h3 := ha' (lt_min_iff.mp hy).1
  rw [Real.dist_eq] at h3
  exact ⟨by linarith only [(abs_lt.mp h3).1], by
    rw [← Real.dist_eq];exact hb' (lt_min_iff.mp hy).2⟩

lemma average_close {V : Type*} [Fintype V] [Nonempty V] {ε a : ℝ}
    {f : V → ℝ} (h : ∀ v, |f v-a| < ε) :
    |(∑ v, f v) / Fintype.card V - a| < ε := by
  have hn : 0 < (Fintype.card V : ℝ) := by positivity
  have he : (∑ v, f v) / Fintype.card V - a =
      (∑ v, (f v-a)) / Fintype.card V := by
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
    field_simp
  rw [he, abs_div,abs_of_pos hn,div_lt_iff₀ hn]
  apply lt_of_le_of_lt (abs_sum_le_sum_abs _ _)
  have e : (∑ _v : V, ε) = ε * Fintype.card V := by
    rw [sum_const,card_univ,nsmul_eq_mul,mul_comm]
  rw [← e]
  exact sum_lt_sum_of_nonempty univ_nonempty (fun v _ ↦ h v)

noncomputable def pressure {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w c u : ℝ) : ℝ := Real.log (Z w c ⊥ G.edgeFinset (fun _ ↦ u)) / Fintype.card V

theorem Regime.pressure_slope (p : Regime w c z K) (hc : c ≤ 1) {d : ℕ} (hd : 3 ≤ d)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj], G.Connected → G.IsRegularOfDegree d → (↑N : ℕ∞) < G.egirth →
      0 < Z w c ⊥ G.edgeFinset (fun _ ↦ z) ∧
      ∃ b : ℝ, HasDerivAt (pressure G w c) b z ∧
        |b - slope c z (treeValue w c z d d)| < ε := by
  obtain ⟨δ,hδ,H⟩ := slope_near (p.tree_factor hd) hε z
  obtain ⟨N,hN⟩ := p.regular_limit.{u} hc d hδ
  refine ⟨N,?_⟩
  intro V _ _ G _ conn reg hg
  let : Nonempty V := conn.nonempty
  let E := G.edgeFinset
  let ζ : V → ℝ := fun _ ↦ z
  have hr (v : V) := hN G conn reg hg v
  have hz (v : V) : Z w c ⊥ E ζ = W₀ w c ⊥ E ζ v * (1+c*rho w c ⊥ E ζ v) := by
    have hn : W₀ w c ⊥ E ζ v ≠ 0 := (hr v).1.ne'
    rw [Z_eq (v := v),rho]
    field_simp
  have hp : 0 < Z w c ⊥ E ζ := by
    obtain ⟨v⟩ := (inferInstance : Nonempty V)
    rw [hz v]
    exact mul_pos (hr v).1 (H _ (hr v).2).1
  refine ⟨hp,_,(log_Z_deriv ⊥ E w c p.field.ne' hp.ne').div_const (Fintype.card V : ℝ),?_⟩
  rw [mul_sum]
  apply average_close
  intro v
  have he : W₁ w c ⊥ E ζ v / Z w c ⊥ E ζ =
      rho w c ⊥ E ζ v / (1+c*rho w c ⊥ E ζ v) := by
    rw [hz v,div_mul_eq_div_div]
    rfl
  change |c/z * (W₁ w c ⊥ E ζ v / Z w c ⊥ E ζ) - _| < ε
  rw [he]
  exact (H _ (hr v).2).2

end TutteGrowth
