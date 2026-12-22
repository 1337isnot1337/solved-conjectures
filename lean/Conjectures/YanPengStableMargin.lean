import Conjectures.YanPengCoreLoss
import Conjectures.YanPengStableDelete

namespace YanPengSparsePerfection.Turan
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] {r t n q N : ℕ} {G H : Graph V} {U W Z : Finset V}
  {x : V} {F : Graph (Fin t)} {A b τ ζ d : ℝ}

structure Margin (r t : ℕ) (ζ τ b : ℝ) : Prop where
  positive : 0 < τ
  small : 2*τ ≤ ζ
  budget : dval r (t-1)-1/(t:ℝ)^2 ≤
    ((r-1).factorial:ℝ)*(r*level r (t-1)-2*τ)
  bpos : 0 < b
  size : b ≤ 1/8
  loss : 3*b ≤ τ
  slope : r*level r (t-1)-τ/2 < r*level r (t-1)*(1-2*b)^(r-1)

theorem level_nonneg (r q : ℕ) : 0 ≤ level r q := by
  unfold level dval
  positivity

theorem margin_exists (hr : 3 ≤ r) (ht : 2 ≤ t) (hz : 0 < ζ) :
    ∃ τ b, Margin r t ζ τ b := by
  let A := level r (t-1)
  let k := ((r-1).factorial:ℝ)
  have tp : (0:ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have kp : 0 < k := by unfold k; positivity
  let τ := min (ζ / 2) ((1/(t:ℝ)^2) / (2*k))
  have hp : 0 < τ := by unfold τ; positivity
  have hsmall : 2*τ ≤ ζ := by linarith [show τ ≤ ζ/2 from min_le_left _ _]
  have link : k*(r*A) = dval r (t-1) := by
    have fac : r.factorial = r * (r-1).factorial := by
      simpa [Nat.sub_add_cancel (by omega : 1 ≤ r)] using Nat.factorial_succ (r-1)
    have rp : 0 < (r:ℝ) := by exact_mod_cast (by omega : 0 < r)
    unfold A level
    rw [fac,Nat.cast_mul]
    change k * ((r:ℝ) * (dval r (t-1) / (r*k))) = _
    field_simp
  have small : τ*(2*k) ≤ 1/(t:ℝ)^2 :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  let f (x : ℝ) := -((r:ℝ)*A*(1-2*min x (1/8))^(r-1))
  have cont : Continuous f :=
    (continuous_const.mul ((continuous_const.sub
      (continuous_const.mul (continuous_id'.min continuous_const))).pow _)).neg
  have init : f 0 < -(r*A-τ/2) := by
    simp only [f,min_eq_left (by norm_num : (0:ℝ) ≤ 1/8),mul_zero,sub_zero,one_pow,mul_one]
    linarith
  obtain ⟨b,hb,h⟩ := small_positive cont init
  let b' := min b (min (1/8) (τ/3))
  have hb' : 0 < b' := by unfold b'; positivity
  obtain ⟨le,rem⟩ := le_min_iff.mp (show b' ≤ min b (min (1/8) (τ/3)) from le_rfl)
  obtain ⟨h8,h3⟩ := le_min_iff.mp rem
  refine ⟨τ,b',hp,hsmall,?_,hb',h8,by linarith,?_⟩
  · change dval r (t-1) - _ ≤ k*(r*A-2*τ)
    linarith only [link,small]
  have nonneg := level_nonneg r (t-1)
  have low : b' ≤ min b (1/8) := le_min le h8
  have e : min b (1/8) ≤ (1/8:ℝ) := min_le_right _ _
  have mono := pow_le_pow_left₀ (by linarith : 0 ≤ 1-2*min b (1/8))
    (by linarith : 1-2*min b (1/8) ≤ 1-2*b') (r-1)
  exact (neg_lt_neg_iff.mp h).trans_le (mul_le_mul_of_nonneg_left mono (by positivity))

end
end YanPengSparsePerfection.Turan
