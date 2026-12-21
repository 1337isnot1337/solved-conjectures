import Conjectures.GrinshpanExhaustion
import Conjectures.GrinshpanImplicitFlow

/-!
# An analytic segment realizes the formal radial equation

Take a finite slit composition f with f′(0) = a > 0. Applying a further
elementary map with contraction (1−x)/a, then dividing by 1−x, gives
a segment from f/a to K(λf)/(aλ). The algebraic identity of the Koebe
map gives a normalized formal solution on the whole closed interval.
-/

namespace Grinshpan.Flow.Radial.Loewner
open Metric Set PowerSeries Filter
open scoped Topology
noncomputable section

variable {f g : ℂ → ℂ} {a b x : ℝ} {l : ℂ}

private theorem germ_eq (he : f =ᶠ[𝓝 0] g) : taylor f = taylor g := by
  ext n
  rw [taylor_coeff,taylor_coeff,he.iteratedDeriv_eq n]

private theorem product_eq (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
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

private theorem taylor_implicit (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) {v : ℂ}
    (he : f =ᶠ[𝓝 0] (fun z => g z * (1-v*f z)^2)) :
    taylor f = taylor g * (1-C v*taylor f)^2 := by
  let Q := fun z => (1-v*f z)^2
  have hq : AnalyticAt ℂ Q 0 := (analyticAt_const.sub (analyticAt_const.mul hf)).pow _
  have hh := taylor_comp hf ((1-Polynomial.C v * Polynomial.X)^2)
  simp only [Polynomial.eval_pow,Polynomial.eval_sub,Polynomial.eval_one,Polynomial.eval_mul_X,
    Polynomial.eval_C,Polynomial.eval₂_pow,Polynomial.eval₂_sub,Polynomial.eval₂_one,
    Polynomial.eval₂_mul_X,Polynomial.eval₂_C] at hh
  have hk : taylor f = taylor (g*Q) := germ_eq he
  exact hk.trans ((product_eq hg hq).trans (congrArg (taylor g * ·) hh))

def terminal (f : ℂ → ℂ) (a : ℝ) (l : ℂ) (z : ℂ) := koebeMap (l*f z) / ((a:ℂ)*l)

def segment (f : ℂ → ℂ) (a : ℝ) (l : ℂ) (x : ℝ) := fun z =>
  if x = 1 then terminal f a l z else elementary l ((1-x)/a) (f z) / ((1-x:ℝ):ℂ)

def path (f : ℂ → ℂ) (a : ℝ) (l : ℂ) (x : ℝ) := taylor (segment f a l x)

namespace SlitWord

theorem terminal_hol (h : SlitWord f a) (hl : ‖l‖ = 1) :
    DifferentiableOn ℂ (terminal f a l) (ball 0 1) := by
  have hm : MapsTo (fun z => l*f z) (ball 0 1) (ball 0 1) := fun _ hz => unit_mul hl (h.maps hz)
  exact (koebeMap_holomorphic.comp (h.disk.hol.const_mul l) hm).div_const _

theorem terminal_normal (h : SlitWord f a) (hl : ‖l‖ = 1) :
    terminal f a l 0 = 0 ∧ deriv (terminal f a l) 0 = 1 := by
  refine ⟨by simp [terminal,h.center,koebeMap],?_⟩
  have hk : HasDerivAt koebeMap 1 (l*f 0) := by
    rw [h.center,mul_zero]
    simpa using koebe_derivative (mem_ball_self zero_lt_one)
  have hd := (h.disk.hol.differentiableAt (ball_mem_nhds 0 zero_lt_one)).hasDerivAt
  have hn : (a:ℂ) ≠ 0 := by exact_mod_cast h.scale.1.ne'
  refine ((hk.comp 0 (hd.const_mul l)).div_const ((a:ℂ)*l)).deriv.trans ?_
  rw [h.linear,one_mul,mul_comm l,div_self (mul_ne_zero hn (unit_ne hl))]

private theorem ratio (h : SlitWord f a) (hx : x ∈ Ico (1-a) 1) :
    (1-x)/a ∈ Ioc (0:ℝ) 1 :=
  ⟨div_pos (sub_pos.mpr hx.2) h.scale.1,(div_le_one h.scale.1).mpr (by linarith [hx.1])⟩

theorem segment_hol (h : SlitWord f a) (hl : ‖l‖ = 1) (hx : x ∈ Icc (1-a) 1) :
    DifferentiableOn ℂ (segment f a l x) (ball 0 1) := by
  unfold segment
  rcases hx.2.eq_or_lt with he|he
  · simpa [he] using h.terminal_hol hl
  have hm := elementary_disk hl (h.ratio ⟨hx.1,he⟩)
  simp only [ite_eq_right he.ne]
  exact (hm.hol.comp h.disk.hol h.maps).div_const _

theorem segment_eq (h : SlitWord f a) (hl : ‖l‖ = 1) (hx : x ∈ Icc (1-a) 1)
    {z : ℂ} (hz : z ∈ ball (0:ℂ) 1) :
    segment f a l x z = terminal f a l z * (1-l*((1-x:ℝ):ℂ)*segment f a l x z)^2 := by
  rcases hx.2.eq_or_lt with he|he
  · simp [he,segment]
  let w := elementary l ((1-x)/a) (f z)
  obtain ⟨hw,hs⟩ := elementary_spec hl (h.ratio ⟨hx.1,he⟩) (h.maps hz)
  have hh : 1-l*w ≠ 0 := by
    intro hn
    have hu : l*w ∈ ball (0:ℂ) 1 := unit_mul hl hw
    rw [← sub_eq_zero.mp hn] at hu
    simp at hu
  change koebeMap (l*w) = _ at hs
  rw [koebeMap,Complex.ofReal_div,div_eq_iff (pow_ne_zero 2 hh)] at hs
  simp only [segment,ite_eq_right he.ne,terminal]
  have h₁ : (a:ℂ) ≠ 0 := by exact_mod_cast h.scale.1.ne'
  have h₂ : ((1-x:ℝ):ℂ) ≠ 0 := by exact_mod_cast (sub_pos.mpr he).ne'
  have h₃ := unit_ne hl
  change w / ((1-x:ℝ):ℂ) = _ * (1-l*((1-x:ℝ):ℂ) * (w / ((1-x:ℝ):ℂ)))^2
  rw [mul_assoc l,mul_div_cancel₀ _ h₂]
  field_simp at hs ⊢
  linear_combination hs

theorem implicit_flow (h : SlitWord f a) (hl : ‖l‖ = 1) :
    ImplicitFlow (taylor (terminal f a l)) l (path f a l) (1-a) 1 := by
  obtain ⟨h₀,h₁⟩ := h.terminal_normal hl
  constructor
  · rw [← coeff_zero_eq_constantCoeff_apply]
    simp [taylor_coeff,h₀]
  · simp [taylor_coeff,h₁]
  intro x hx
  apply taylor_implicit ((h.segment_hol hl hx).analyticAt (ball_mem_nhds 0 zero_lt_one))
    ((h.terminal_hol hl).analyticAt (ball_mem_nhds 0 zero_lt_one))
  filter_upwards [ball_mem_nhds (0:ℂ) zero_lt_one] with z hz
  exact h.segment_eq hl hx hz

theorem path_start (h : SlitWord f a) (hl : ‖l‖ = 1) :
    path f a l (1-a) = taylor (fun z => f z / (a:ℂ)) := by
  have hn : 1-a ≠ 1 := by linarith [h.scale.1]
  apply germ_eq
  filter_upwards [ball_mem_nhds (0:ℂ) zero_lt_one] with z hz
  rw [segment,ite_eq_right hn,sub_sub_cancel,div_self h.scale.1.ne',elementary_one hl (h.maps hz)]

theorem path_step (h : SlitWord f a) (hb : b ∈ Ioo (0:ℝ) 1) (l : ℂ) :
    path f a l (1-b*a) = taylor (fun z => elementary l b (f z) / ((b*a:ℝ):ℂ)) := by
  have hn : 1-b*a ≠ 1 := by linarith [mul_pos hb.1 h.scale.1]
  unfold path segment
  simp only [ite_eq_right hn,sub_sub_cancel,mul_div_cancel_right₀ _ h.scale.1.ne']

theorem path_end (f : ℂ → ℂ) (a : ℝ) (l : ℂ) :
    path f a l 1 = taylor (terminal f a l) := by unfold path segment; simp

end SlitWord
end
end Grinshpan.Flow.Radial.Loewner
