import Conjectures.GrinshpanSlitLimits
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Analytic Taylor coefficients and radial approximation

For functions holomorphic on the unit disk, local uniform convergence gives
convergence of each Taylor coefficient by Cauchy's estimate on the circle of
radius 1/2. The Leibniz rule identifies the formal polynomial evaluation with
the actual Taylor series of the composite function.
-/

namespace Grinshpan.Flow.Radial
open Finset PowerSeries Filter Metric
open scoped Topology
noncomputable section

/-- Taylor series at the origin, with the factorial in the denominator. -/
def taylor (f : ℂ → ℂ) : PowerSeries ℂ := mk fun j => iteratedDeriv j f 0 / j.factorial

theorem taylor_coeff (f : ℂ → ℂ) (j : ℕ) :
    coeff j (taylor f) = iteratedDeriv j f 0 / j.factorial := coeff_mk _ _

variable {f g : ℂ → ℂ} {F : ℕ → ℂ → ℂ}

private theorem taylor_const (c : ℂ) : taylor (fun _ => c) = C c := by
  ext j
  rw [taylor_coeff,iteratedDeriv_const,coeff_C]
  split <;> simp_all

private theorem taylor_add (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    taylor (f+g) = taylor f + taylor g := by
  ext j
  rw [map_add,taylor_coeff,taylor_coeff,taylor_coeff,
    iteratedDeriv_add hf.contDiffAt hg.contDiffAt,add_div]

private theorem taylor_mul (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    taylor (f*g) = taylor f * taylor g := by
  ext n
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,taylor_coeff,
    iteratedDeriv_mul hf.contDiffAt hg.contDiffAt,Finset.sum_div]
  refine sum_congr rfl fun i hi => ?_
  simp only [taylor_coeff]
  have he : (n.choose i:ℂ) * i.factorial * (n-i).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt_succ (mem_range.mp hi))
  have hn (m : ℕ) : (m.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  rw [div_mul_div_comm,div_eq_div_iff (hn n) (mul_ne_zero (hn i) (hn (n-i)))]
  linear_combination iteratedDeriv i f 0 * iteratedDeriv (n-i) g 0 * he

private theorem poly_eval (hf : AnalyticAt ℂ f 0) (q : Polynomial ℂ) :
    AnalyticAt ℂ (fun z => q.eval (f z)) 0 ∧
    taylor (fun z => q.eval (f z)) = q.eval₂ C (taylor f) := by
  induction q using Polynomial.induction_on with
  | C c =>
    simp only [Polynomial.eval_C,Polynomial.eval₂_C]
    exact ⟨analyticAt_const,taylor_const _⟩
  | add a b ha hb =>
    simp only [Polynomial.eval_add,Polynomial.eval₂_add]
    refine ⟨ha.1.add hb.1,?_⟩
    rw [← ha.2,← hb.2]
    exact taylor_add ha.1 hb.1
  | monomial n c ih =>
    rw [pow_succ,← mul_assoc]
    simp only [Polynomial.eval_mul_X,Polynomial.eval₂_mul_X]
    refine ⟨ih.1.mul hf,?_⟩
    rw [← ih.2]
    exact taylor_mul ih.1 hf

theorem taylor_comp (hf : AnalyticAt ℂ f 0) (q : Polynomial ℂ) :
    taylor (fun z => q.eval (f z)) = q.eval₂ C (taylor f) := (poly_eval hf q).2

private theorem origin (hf : DifferentiableOn ℂ f (ball 0 1)) : AnalyticAt ℂ f 0 :=
  hf.analyticAt (ball_mem_nhds 0 zero_lt_one)

theorem taylor_limit (hf : DifferentiableOn ℂ f (ball 0 1))
    (hF : ∀ i, DifferentiableOn ℂ (F i) (ball 0 1))
    (h : TendstoLocallyUniformlyOn F f atTop (ball 0 1)) (n : ℕ) :
    Tendsto (fun i => coeff n (taylor (F i))) atTop (𝓝 (coeff n (taylor f))) := by
  have hc : closedBall (0:ℂ) (1/2) ⊆ ball 0 1 := closedBall_subset_ball (by norm_num)
  have hu := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp h
    _ (sphere_subset_closedBall.trans hc) (isCompact_sphere _ _)
  simp only [taylor_coeff]
  apply Tendsto.div_const
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ := ε/2 * (1/2:ℝ)^n / n.factorial
  have hd : 0 < δ := by unfold δ; positivity
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu δ hd] with i hi
  rw [dist_comm,dist_eq_norm,← iteratedDeriv_sub (origin hf).contDiffAt
    (origin (hF i)).contDiffAt]
  have hb (z : ℂ) (hz : z ∈ sphere (0:ℂ) (1/2)) : ‖(f-F i) z‖ ≤ δ := by
    simpa only [Pi.sub_apply,dist_eq_norm] using (hi z hz).le
  apply lt_of_le_of_lt (Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n
    (by norm_num : (0:ℝ) < 1/2) ((hf.sub (hF i)).diffContOnCl_ball hc) hb)
  have he : (n.factorial:ℝ) * δ / (1/2:ℝ)^n = ε/2 := by
    unfold δ
    have hn : (n.factorial:ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    field_simp
  rw [he]
  linarith

/-- An analytic approximation with the indicated terminal direct maps.
Existence of such an approximation is the separate radial slit input. -/
structure SlitApproximation (G : ℕ → ℝ → PowerSeries ℂ) (d : ℕ → ℝ → ℂ)
    (F : ℕ → ℂ → ℂ) (f : ℂ → ℂ) : Prop where
  holomorphic : DifferentiableOn ℂ f (ball 0 1)
  terms : ∀ i, DifferentiableOn ℂ (F i) (ball 0 1)
  locally : TendstoLocallyUniformlyOn F f atTop (ball 0 1)
  direct : ∀ i, Direct (G i) (d i)
  terminal : ∀ i, taylor (F i) = reflect (G i 1)

variable {G : ℕ → ℝ → PowerSeries ℂ} {d : ℕ → ℝ → ℂ}

theorem SlitApproximation.approximates (h : SlitApproximation G d F f) :
    Approximates G d (taylor f) := by
  refine ⟨h.direct,fun j => ?_⟩
  simpa only [h.terminal] using taylor_limit h.holomorphic h.terms h.locally j

theorem SlitApproximation.inverse (h : SlitApproximation G d F f) :
    Major (rev (taylor f)) positiveInverse :=
  h.approximates.major

theorem SlitApproximation.source {p : ℕ} {l : ℂ} (h : SlitApproximation G d F f)
    (hp : 3 ≤ p) (hl : ‖l‖ = 1) :
    Source p l (sourceCoeff l (reflect (rev (taylor f))) p) (coeff 2 (taylor f) / 2) :=
  h.approximates.source hp hl

/-- Actual Taylor coefficients of the composite q ∘ f. The trajectory model
is assumed on the approximating maps. -/
theorem SlitApproximation.polynomial {P n : ℕ} (h : SlitApproximation G d F f)
    (hm : ∀ i, Model (row (taylor (F i)) (rev (taylor (F i)))))
    (q : Polynomial ℂ) (hq : q.natDegree ≤ P) (hn : P < n) :
    ‖iteratedDeriv n (fun z => q.eval (f z)) 0 / n.factorial‖ ≤
      ∑ k ∈ Icc 1 P, weight n P k * ‖iteratedDeriv k (fun z => q.eval (f z)) 0 / k.factorial‖ := by
  simp only [h.terminal] at hm
  have hb := h.approximates.polynomial hm q hq hn
  rw [← taylor_comp (origin h.holomorphic)] at hb
  simpa only [taylor_coeff] using hb

/-- Affine normalization is absorbed into the polynomial without increasing
its allowed degree. -/
theorem SlitApproximation.affine {P n : ℕ} (h : SlitApproximation G d F f)
    (hm : ∀ i, Model (row (taylor (F i)) (rev (taylor (F i)))))
    (a b : ℂ) (q : Polynomial ℂ) (hq : q.natDegree ≤ P) (hn : P < n) :
    ‖iteratedDeriv n (fun z => q.eval (a * f z + b)) 0 / n.factorial‖ ≤
      ∑ k ∈ Icc 1 P, weight n P k *
        ‖iteratedDeriv k (fun z => q.eval (a * f z + b)) 0 / k.factorial‖ := by
  let r : Polynomial ℂ := Polynomial.C a * Polynomial.X + Polynomial.C b
  have hr : r.natDegree ≤ 1 := by
    exact Polynomial.natDegree_add_le_of_degree_le
      ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le) (by simp)
  have hs : (q.comp r).natDegree ≤ P :=
    Polynomial.natDegree_comp_le.trans ((Nat.mul_le_mul hq hr).trans (by simp))
  simpa only [Polynomial.eval_comp,r,Polynomial.eval_add,Polynomial.eval_mul_X,
    Polynomial.eval_C] using h.polynomial hm (q.comp r) hs hn

end
end Grinshpan.Flow.Radial
