import Conjectures.GrinshpanTaylor
import Conjectures.GrinshpanPolynomial

/-!
# Sharpness for the analytic Koebe function

The formal extremizers from Grinshpan.sharp also realize each coefficient
weight for an injective holomorphic map on the disk. The polynomial
chosen for column k gives equality simultaneously at all n > P.
-/

namespace Grinshpan.Flow.Radial
open Metric Filter PowerSeries
open scoped Topology
noncomputable section

def koebeMap (z : ℂ) := z / (1-z)^2

private theorem denominator {z : ℂ} (hz : z ∈ ball (0:ℂ) 1) : 1-z ≠ 0 := by
  intro he
  rw [← sub_eq_zero.mp he] at hz
  simp at hz

theorem koebeMap_holomorphic : DifferentiableOn ℂ koebeMap (ball 0 1) := by
  exact differentiableOn_id.div (((differentiableOn_const _).sub differentiableOn_id).pow 2)
    fun _ hz => pow_ne_zero _ (denominator hz)

theorem koebeMap_injective : Set.InjOn koebeMap (ball 0 1) := by
  intro z hz w hw he
  have hu := (div_eq_div_iff (pow_ne_zero 2 (denominator hz))
    (pow_ne_zero 2 (denominator hw))).mp he
  have hv : (z-w)*(1-z*w) = 0 := by linear_combination hu
  have hn : ‖z*w‖ < 1 := by
    rw [norm_mul]
    have hz' : ‖z‖ < 1 := by simpa using hz
    have hw' : ‖w‖ < 1 := by simpa using hw
    exact (mul_le_of_le_one_right (norm_nonneg _) hw'.le).trans_lt hz'
  exact sub_eq_zero.mp ((mul_eq_zero.mp hv).resolve_right
    (fun h => hn.ne (by rw [← sub_eq_zero.mp h,norm_one])))

private def geometric (z : ℂ) := (1-z)⁻¹

private theorem geometric_deriv (n : ℕ) {z : ℂ} (hz : z ∈ ball (0:ℂ) 1) :
    iteratedDeriv n geometric z = n.factorial * geometric z ^ (n+1) := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    have he : iteratedDeriv n geometric =ᶠ[𝓝 z]
        (fun w => (n.factorial:ℂ)*geometric w^(n+1)) := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      exact ih hw
    have hd : HasDerivAt geometric (geometric z ^ 2) z := by
      simpa [geometric,inv_pow] using!
        (((hasDerivAt_id' z).const_sub 1).inv (denominator hz))
    rw [iteratedDeriv_succ,he.deriv_eq]
    have hh := ((hd.pow (n+1)).const_mul (n.factorial:ℂ)).deriv
    rw [Nat.factorial_succ]
    push_cast at hh ⊢
    convert hh using 1
    ring

private theorem geometric_series : taylor geometric = mk 1 := by
  ext n
  have hn : (n.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  rw [taylor_coeff,coeff_mk,geometric_deriv n (mem_ball_self zero_lt_one)]
  simp [geometric,hn]

theorem koebeMap_taylor : taylor koebeMap = embed koebe := by
  have ha : AnalyticAt ℂ geometric 0 :=
    (analyticAt_const.sub analyticAt_id).inv (by simp)
  have hh := taylor_comp ha (Polynomial.X^2-Polynomial.X)
  rw [geometric_series,Polynomial.eval₂_sub,Polynomial.eval₂_pow,Polynomial.eval₂_X] at hh
  simp_rw [Polynomial.eval_sub,Polynomial.eval_pow,Polynomial.eval_X] at hh
  have he : koebeMap = (fun z => geometric z^2-geometric z) := by
    funext z
    by_cases hz : 1-z = 0
    · simp [geometric,koebeMap,hz]
    rw [koebeMap,geometric]
    field_simp
    ring
  have hx : embed X = X := by
    ext n
    rw [embed_coeff,coeff_X,coeff_X]
    split <;> simp
  have hu : embed (mk 1) = mk 1 := by
    ext n
    rw [embed_coeff,coeff_mk,coeff_mk]
    simp
  rw [he,hh,koebe,map_mul,map_pow,hx,hu]
  linear_combination (mk (1 : ℕ → ℂ)) * mk_one_mul_one_sub_eq_one ℂ

theorem koebeMap_sharp {P k : ℕ} (hk : 0 < k) (hp : k ≤ P) :
    ∃ q : Polynomial ℂ, q.natDegree ≤ P ∧
      (∀ i ≤ P, iteratedDeriv i (fun z => q.eval (koebeMap z)) 0 / i.factorial =
        if i = k then 1 else 0) ∧
      ∀ n, P < n → ‖iteratedDeriv n (fun z => q.eval (koebeMap z)) 0 / n.factorial‖ =
        weight n P k := by
  obtain ⟨q,hq,h₁,h₂⟩ := sharp hk hp
  have ht := taylor_comp (koebeMap_holomorphic.analyticAt
    (ball_mem_nhds 0 zero_lt_one)) q
  rw [koebeMap_taylor] at ht
  refine ⟨q,hq,?_,?_⟩
  · simpa only [← ht,taylor_coeff] using h₁
  simpa only [← ht,taylor_coeff] using h₂

end
end Grinshpan.Flow.Radial
