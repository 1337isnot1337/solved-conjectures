import Conjectures.GrinshpanCurveRegularity

/-!
# Taylor coefficients of a classical radial curve

Cauchy's estimate on the circle of radius 1/16 transfers the uniform
time estimates to every Taylor coefficient. The denominator-cleared
radial differential equation then passes to the formal power series
by the Leibniz rule. The positive numerator for W corresponds to the
negative driver in Direct.
-/

namespace Grinshpan.Flow.Radial.Curve
open Set Metric PowerSeries MeasureTheory Filter
open scoped Topology NNReal
noncomputable section

variable {W : ℝ → ℂ → ℂ} {d : ℝ → ℂ} {x : ℝ} {g f : ℂ → ℂ}

private theorem origin (hg : DifferentiableOn ℂ g (ball 0 1)) : AnalyticAt ℂ g 0 :=
  hg.analyticAt (ball_mem_nhds 0 zero_lt_one)

private theorem cauchy (hg : DifferentiableOn ℂ g (ball 0 1))
    (n : ℕ) {B : ℝ} (hb : ∀ z ∈ closedBall (0:ℂ) (1/16), ‖g z‖ ≤ B) :
    ‖coeff n (taylor g)‖ ≤ (16:ℝ)^n * B := by
  have hh := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n
    (by norm_num : (0:ℝ) < 1/16) (hg.diffContOnCl_ball small_disk)
    (fun z hz => hb z (sphere_subset_closedBall hz))
  have hn : (0:ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  rw [taylor_coeff,norm_div,Complex.norm_natCast,div_le_iff₀ hn]
  refine hh.trans_eq ?_
  rw [div_pow,one_pow,one_div,div_inv_eq_mul]
  ring

private theorem sub (hf : DifferentiableOn ℂ f (ball 0 1))
    (hg : DifferentiableOn ℂ g (ball 0 1)) :
    taylor (f-g) = taylor f - taylor g := by
  ext n
  rw [map_sub,taylor_coeff,taylor_coeff,taylor_coeff,
    iteratedDeriv_sub (origin hf).contDiffAt (origin hg).contDiffAt,sub_div]

theorem coefficient_ac (h : Curve W d) (n : ℕ) :
    AbsolutelyContinuousOnInterval (fun x => coeff n (taylor (W x))) 0 1 := by
  apply LipschitzOnWith.absolutelyContinuousOnInterval (K:=(16:ℝ≥0)^n)
  rw [Set.uIcc_of_le zero_le_one,lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  have hf := h.holomorphic x hx
  have hg := h.holomorphic y hy
  have hh := cauchy (hf.sub hg) n (B:=dist x y) (fun z hz => by
    simpa only [Pi.sub_apply,dist_eq_norm] using h.lip hy hx hz)
  rw [sub hf hg,map_sub] at hh
  rw [dist_eq_norm]
  push_cast
  exact hh

private theorem denominator (h : Curve W d) (hx : x ∈ Ico (0:ℝ) 1) (z : ℂ) (hz : z ∈ ball 0 1) :
    1 + d x * ((1-x:ℝ):ℂ) * W x z ≠ 0 := by
  intro he
  have hu := h.disk x hx z hz
  have hw : d x * ((1-x:ℝ):ℂ) * W x z = -1 := by linear_combination he
  rw [mul_assoc] at hw
  have hv := congrArg norm hw
  rw [norm_mul,h.unit x hx,one_mul,norm_neg,norm_one] at hv
  exact hu.ne hv

private theorem regular (h : Curve W d) (hx : x ∈ Ico (0:ℝ) 1) :
    DifferentiableOn ℂ (speed W d x) (ball 0 1) := by
  have hf := h.holomorphic x (Ico_subset_Icc_self hx)
  exact ((hf.pow 2).const_mul _).div ((differentiableOn_const _).add (hf.const_mul _))
    (h.denominator hx)

theorem coefficient_deriv (h : Curve W d) (hx : x ∈ Ioo (0:ℝ) 1) (n : ℕ) :
    HasDerivAt (fun t => coeff n (taylor (W t))) (coeff n (taylor (speed W d x))) x := by
  rw [hasDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε hε
  have hf := h.holomorphic x (Ioo_subset_Icc_self hx)
  have hv := h.regular (Ioo_subset_Ico_self hx)
  filter_upwards [h.first_order hx (by positivity : 0 < ε / 16^n),
    Icc_mem_nhds hx.1 hx.2] with y he hy
  have hg := h.holomorphic y hy
  have ha := hv.const_mul ((y-x:ℝ):ℂ)
  have hb := cauchy ((hg.sub hf).sub ha) n he
  rw [sub (hg.sub hf) ha,sub hg hf,map_sub,map_sub,taylor_coeff
    (fun z => ((y-x:ℝ):ℂ)*speed W d x z),iteratedDeriv_const_mul _ (origin hv).contDiffAt,
    mul_div_assoc,← taylor_coeff] at hb
  rw [Complex.real_smul,Real.norm_eq_abs]
  refine hb.trans_eq ?_
  field_simp

private theorem product (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    taylor (f*g) = taylor f * taylor g := by
  ext n
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,taylor_coeff,
    iteratedDeriv_mul hf.contDiffAt hg.contDiffAt,Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [taylor_coeff]
  have he : (n.choose i:ℂ) * i.factorial * (n-i).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  have hn (m : ℕ) : (m.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  rw [div_mul_div_comm,div_eq_div_iff (hn n) (mul_ne_zero (hn i) (hn (n-i)))]
  linear_combination iteratedDeriv i f 0 * iteratedDeriv (n-i) g 0 * he

private theorem germ (h : f =ᶠ[𝓝 0] g) : taylor f = taylor g := by
  ext n
  rw [taylor_coeff,taylor_coeff,h.iteratedDeriv_eq n]

private theorem equation (h : Curve W d) (hx : x ∈ Ioo (0:ℝ) 1) :
    (1+C (d x*((1-x:ℝ):ℂ)) * taylor (W x)) * taylor (speed W d x) =
      C (2*d x) * taylor (W x)^2 := by
  have hf := origin (h.holomorphic x (Ioo_subset_Icc_self hx))
  have hv := origin (h.regular (Ioo_subset_Ico_self hx))
  let u : ℂ := d x*((1-x:ℝ):ℂ)
  let L := fun z => 1 + u * W x z
  have ha : AnalyticAt ℂ L 0 := analyticAt_const.add (analyticAt_const.mul hf)
  have he : L * speed W d x =ᶠ[𝓝 0] (fun z => 2*d x * W x z ^ 2) := by
    filter_upwards [ball_mem_nhds (0:ℂ) zero_lt_one] with z hz
    exact mul_div_cancel₀ _ (h.denominator (Ioo_subset_Ico_self hx) z hz)
  have h₁ : taylor L = 1 + C u * taylor (W x) := by
    have hh := taylor_comp hf (1 + Polynomial.C u * Polynomial.X)
    rw [Polynomial.eval₂_add,Polynomial.eval₂_one,Polynomial.eval₂_mul_X,Polynomial.eval₂_C] at hh
    simp_rw [Polynomial.eval_add,Polynomial.eval_one,Polynomial.eval_mul_X,Polynomial.eval_C] at hh
    exact hh
  have h₂ : taylor (fun z => 2*d x * W x z ^ 2) = C (2*d x) * taylor (W x)^2 := by
    have hh := taylor_comp hf (Polynomial.C (2*d x) * Polynomial.X^2)
    rw [Polynomial.eval₂_mul,Polynomial.eval₂_pow,Polynomial.eval₂_X,Polynomial.eval₂_C] at hh
    simp_rw [Polynomial.eval_mul_X_pow,Polynomial.eval_C] at hh
    exact hh
  have hh := germ he
  rw [product ha hv,h₁,h₂] at hh
  exact hh

theorem direct (h : Curve W d) :
    Direct (fun x => taylor (W x)) (fun x => -d x) := by
  have hn : ∀ᵐ x ∂volume, x ≠ (1:ℝ) := by simp [ae_iff,measure_singleton]
  refine ⟨?_,?_,?_,h.coefficient_ac,?_,?_⟩
  · have he : W 0 =ᶠ[𝓝 0] (fun z => z) := by
      filter_upwards [ball_mem_nhds (0:ℂ) zero_lt_one] with z hz
      exact h.initial z hz
    rw [germ he]
    ext n
    rw [taylor_coeff,iteratedDeriv_fun_id_zero,coeff_X]
    split <;> simp_all
  · intro x hx
    rw [← coeff_zero_eq_constantCoeff_apply]
    simp [taylor_coeff,(h.normalized x hx).1]
  · intro x hx
    simp [taylor_coeff,(h.normalized x hx).2]
  · filter_upwards [hn] with x he hx
    rw [norm_neg]
    exact h.unit x ⟨hx.1.le,lt_of_le_of_ne hx.2 he⟩
  filter_upwards [hn] with x he hx
  have hx' : x ∈ Ioo (0:ℝ) 1 := ⟨hx.1,lt_of_le_of_ne hx.2 he⟩
  have hv : velocity (fun t => taylor (W t)) x = taylor (speed W d x) := by
    ext n
    rw [velocity,coeff_mk,(h.coefficient_deriv hx' n).deriv]
  rw [hv,neg_mul,map_neg,neg_mul,sub_neg_eq_add,mul_neg,map_neg,neg_mul,neg_neg]
  exact h.equation hx'

end
end Grinshpan.Flow.Radial.Curve
