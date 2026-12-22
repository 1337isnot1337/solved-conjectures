import Conjectures.GrinshpanRadialInverse
import Conjectures.GrinshpanReversion
import Mathlib.RingTheory.PowerSeries.PiTopology

/-!
# Passage to coefficientwise limits of radial chains

The approximation hypothesis is convergence of the direct coefficients.
Normalized formal reversion preserves this convergence. This gives inverse
and source estimates at the limit. The polynomial inequality also passes
to the limit when the analytic model holds for each approximant.

The construction of approximants for a given univalent function and the
analytic model of their coefficient trajectories are separate inputs.
-/

namespace Grinshpan.Flow.Radial
open Finset PowerSeries MeasureTheory Filter
open scoped Topology PowerSeries.WithPiTopology
noncomputable section

private abbrev Formal := PowerSeries ℂ

/-- Reflection f(v) ↦ -f(-v), used to return from the direct chain to f. -/
def reflect (f : PowerSeries ℂ) := -rescale (-1) f

theorem coeff_reflect (f : Formal) (j : ℕ) :
    coeff j (reflect f) = -((-1:ℂ)^j * coeff j f) := by
  rw [reflect,map_neg,coeff_rescale]

private theorem power_reflect (f : Formal) (i n : ℕ) :
    coeff n (reflect f ^ i) = (-1:ℂ)^i * ((-1)^n * coeff n (f^i)) := by
  rw [reflect,neg_pow,← map_pow,← coeff_rescale,← coeff_C_mul]
  simp only [map_pow,map_neg,map_one]

private theorem reflect_twice (f : Formal) : reflect (reflect f) = f := by
  simp [reflect,rescale_rescale]

private theorem norm_reflect (f : Formal) (j : ℕ) :
    ‖coeff j (reflect f)‖ = ‖coeff j f‖ := by
  rw [coeff_reflect,norm_neg,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]

private theorem reflect_zero {f : Formal} (hf : constantCoeff f = 0) :
    constantCoeff (reflect f) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply,coeff_reflect,coeff_zero_eq_constantCoeff_apply,hf]
  simp

private theorem reflect_linear {f : Formal} (hf : coeff 1 f = 1) :
    coeff 1 (reflect f) = 1 := by rw [coeff_reflect,hf]; simp

theorem rev_reflect {f : Formal} (hf : constantCoeff f = 0) (h₁ : coeff 1 f = 1) :
    rev (reflect f) = reflect (rev f) := by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hs : ∑ i ∈ range n, coeff i (rev (reflect f)) * coeff n (reflect f ^ i) =
        -((-1:ℂ)^n * ∑ i ∈ range n, coeff i (rev f) * coeff n (f ^ i)) := by
      rw [mul_sum,← sum_neg_distrib]
      refine sum_congr rfl fun i hi => ?_
      rw [ih i (mem_range.mp hi),coeff_reflect,power_reflect]
      have he : (-1:ℂ)^i * (-1)^i = 1 := by rw [← mul_pow]; simp
      linear_combination -(coeff i (rev f) * (-1)^n * coeff n (f^i)) * he
    have hx : coeff n (X : Formal) = -((-1:ℂ)^n * coeff n X) := by
      rw [coeff_X]
      split <;> simp_all
    rw [← rev_coeff (reflect_zero hf) (reflect_linear h₁),hs,coeff_reflect,← rev_coeff hf h₁]
    linear_combination hx

variable {F : ℕ → Formal} {f : Formal}

private theorem toward (hf : Tendsto F atTop (𝓝 f)) (n : ℕ) :
    Tendsto (fun i => coeff n (F i)) atTop (𝓝 (coeff n f)) :=
  (WithPiTopology.tendsto_iff_coeff_tendsto ℂ _ _ _).mp hf n

private theorem normalized (hf : Tendsto F atTop (𝓝 f))
    (hz : ∀ i, constantCoeff (F i) = 0) (h₁ : ∀ i, coeff 1 (F i) = 1) :
    constantCoeff f = 0 ∧ coeff 1 f = 1 := by
  have h0 := toward hf 0
  have h1 := toward hf 1
  simp only [coeff_zero_eq_constantCoeff_apply,hz] at h0
  simp only [h₁] at h1
  exact ⟨tendsto_nhds_unique h0 tendsto_const_nhds,tendsto_nhds_unique h1 tendsto_const_nhds⟩

/-- Normalized series admit coefficientwise passage to the inverse. -/
theorem rev_limit (hf : Tendsto F atTop (𝓝 f))
    (hz : ∀ i, constantCoeff (F i) = 0) (h₁ : ∀ i, coeff 1 (F i) = 1) :
    Tendsto (fun i => rev (F i)) atTop (𝓝 (rev f)) := by
  obtain ⟨ha,hb⟩ := normalized hf hz h₁
  rw [WithPiTopology.tendsto_iff_coeff_tendsto]
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    simp_rw [← rev_coeff ha hb n,← fun i => rev_coeff (hz i) (h₁ i) n]
    apply tendsto_const_nhds.sub
    refine tendsto_finsetSum _ fun j hj => ?_
    exact (ih j (mem_range.mp hj)).mul (toward (hf.pow j) n)

private theorem reflect_limit (hf : Tendsto F atTop (𝓝 f)) :
    Tendsto (fun i => reflect (F i)) atTop (𝓝 (reflect f)) := by
  rw [WithPiTopology.tendsto_iff_coeff_tendsto]
  intro j
  simp only [coeff_reflect]
  exact (tendsto_const_nhds.mul (toward hf j)).neg

/-- Coefficientwise approximation by the terminal maps of direct chains,
after undoing their sign convention. -/
structure Approximates (G : ℕ → ℝ → PowerSeries ℂ) (d : ℕ → ℝ → ℂ)
    (f : PowerSeries ℂ) : Prop where
  direct : ∀ i, Direct (G i) (d i)
  terminal : ∀ n, Tendsto (fun i => coeff n (reflect (G i 1))) atTop (𝓝 (coeff n f))

variable {G : ℕ → ℝ → Formal} {d : ℕ → ℝ → ℂ}

theorem Approximates.converges (h : Approximates G d f) :
    Tendsto (fun i => reflect (G i 1)) atTop (𝓝 f) :=
  (WithPiTopology.tendsto_iff_coeff_tendsto ℂ _ _ _).mpr h.terminal

theorem Approximates.normalized (h : Approximates G d f) :
    constantCoeff f = 0 ∧ coeff 1 f = 1 :=
  Radial.normalized h.converges
    (fun i => reflect_zero ((h.direct i).const 1 ⟨zero_le_one,le_rfl⟩))
    (fun i => reflect_linear ((h.direct i).linear 1 ⟨zero_le_one,le_rfl⟩))

private theorem reflected (h : Approximates G d f) :
    Tendsto (fun i => G i 1) atTop (𝓝 (reflect f)) := by
  simpa only [reflect_twice] using reflect_limit h.converges

theorem Approximates.inverses (h : Approximates G d f) :
    Tendsto (fun i => rev (G i 1)) atTop (𝓝 (reflect (rev f))) := by
  rw [← rev_reflect h.normalized.1 h.normalized.2]
  exact rev_limit (reflected h) (fun i => (h.direct i).const 1 ⟨zero_le_one,le_rfl⟩)
    (fun i => (h.direct i).linear 1 ⟨zero_le_one,le_rfl⟩)

/-- Sharp inverse majorization for the unreflected limit. -/
theorem Approximates.major (h : Approximates G d f) : Major (rev f) positiveInverse := by
  intro n
  rw [← norm_reflect (rev f)]
  exact le_of_tendsto' (toward h.inverses n).norm (fun i => (h.direct i).major n)

private theorem source_cont {p : ℕ} {l : ℂ} (hf : Tendsto F atTop (𝓝 f)) :
    Tendsto (fun i => sourceCoeff l (F i) p) atTop (𝓝 (sourceCoeff l f p)) := by
  unfold sourceCoeff
  apply Tendsto.div_const
  exact tendsto_finsetSum _ fun k _ => tendsto_const_nhds.mul (toward (hf.pow (k+1)) p)

private theorem source_limit {p : ℕ} {l B A : ℂ} {b a : ℕ → ℂ}
    (hb : Tendsto b atTop (𝓝 B)) (ha : Tendsto a atTop (𝓝 A))
    (hs : ∀ i, Source p l (b i) (a i)) : Source p l B A := by
  have hd : Tendsto (fun i => distance l (a i)) atTop (𝓝 (distance l A)) := by
    unfold distance
    exact ((tendsto_const_nhds.sub ha).norm.pow 2).add
      (tendsto_const_nhds.mul (tendsto_const_nhds.sub (ha.norm.pow 2)))
  refine ⟨le_of_tendsto' hb.norm (fun i => (hs i).1),?_⟩
  exact le_of_tendsto_of_tendsto' ((hb.norm.pow 2).mul hd)
    (tendsto_const_nhds.mul (tendsto_const_nhds.sub (hb.norm.pow 2))) (fun i => (hs i).2)

/-- The source comparison with A equal to half the second direct coefficient. -/
theorem Approximates.source {p : ℕ} {l : ℂ} (h : Approximates G d f)
    (hp : 3 ≤ p) (hl : ‖l‖ = 1) :
    Source p l (sourceCoeff l (reflect (rev f)) p) (coeff 2 f / 2) := by
  have ha := (toward (reflected h) 2).neg.div_const (2:ℂ)
  rw [coeff_reflect] at ha
  norm_num at ha
  exact source_limit (source_cont h.inverses) ha (fun i => (h.direct i).source hp hl)

private theorem eval_limit (hf : Tendsto F atTop (𝓝 f)) (q : Polynomial ℂ) :
    Tendsto (fun i => q.eval₂ C (F i)) atTop (𝓝 (q.eval₂ C f)) := by
  simp_rw [poly_eq (q := q) le_rfl,initial]
  exact tendsto_finsetSum _ fun j _ => tendsto_const_nhds.mul (hf.pow j)

/-- The polynomial estimate is closed under coefficientwise limits. -/
theorem polynomial_limit {n P : ℕ} (hf : Tendsto F atTop (𝓝 f)) (q : Polynomial ℂ)
    (hb : ∀ i, ‖coeff n (q.eval₂ C (F i))‖ ≤
      ∑ k ∈ Icc 1 P, weight n P k * ‖coeff k (q.eval₂ C (F i))‖) :
    ‖coeff n (q.eval₂ C f)‖ ≤ ∑ k ∈ Icc 1 P, weight n P k * ‖coeff k (q.eval₂ C f)‖ := by
  have he := eval_limit hf q
  exact le_of_tendsto_of_tendsto' (toward he n).norm
    (tendsto_finsetSum _ fun k _ => tendsto_const_nhds.mul (toward he k).norm) hb

/-- The model is required only on the approximating direct maps. -/
theorem Approximates.polynomial {n P : ℕ} (h : Approximates G d f)
    (hm : ∀ i, Model (row (reflect (G i 1)) (rev (reflect (G i 1)))))
    (q : Polynomial ℂ) (hq : q.natDegree ≤ P) (hn : P < n) :
    ‖coeff n (q.eval₂ C f)‖ ≤ ∑ k ∈ Icc 1 P, weight n P k * ‖coeff k (q.eval₂ C f)‖ := by
  refine polynomial_limit h.converges q fun i => ?_
  have hz := reflect_zero ((h.direct i).const 1 ⟨zero_le_one,le_rfl⟩)
  have h₁ := reflect_linear ((h.direct i).linear 1 ⟨zero_le_one,le_rfl⟩)
  have hi := hm i
  rw [rev,dite_eq_left h₁] at hi
  exact normalized_bound hz h₁ hi q hq hn

end
end Grinshpan.Flow.Radial
