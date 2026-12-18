import Conjectures.SumCurveSmooth

namespace SumCurve
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N D P M x y u v : ℕ} {C L c a : ℝ}
  {w f g : ℕ → ℝ} {A B : Finset ℤ}
theorem width (hn : Q ≤ n) (hq : 0 < Q) :
    ∃ m : ℕ, 0 < m ∧ (n+m:ℝ) ≤ overhead Q*n ∧ (n:ℝ) ≤ Q*m := by
  let m := n/Q+1
  have hm : m*Q ≤ 2*n := by
    unfold m
    rw [add_mul,one_mul]
    exact (Nat.add_le_add (Nat.div_mul_le_self n Q) hn).trans (by omega)
  have ht : n < Q*m := by
    have := Nat.mod_lt n hq
    have := Nat.mod_add_div n Q
    unfold m
    rw [mul_add,mul_one]
    omega
  refine ⟨m,Nat.succ_pos _,?_,by exact_mod_cast ht.le⟩
  have hh : (m:ℝ)*Q ≤ 2*n := by exact_mod_cast hm
  rw [overhead,add_mul,one_mul,div_mul_eq_mul_div]
  exact add_le_add le_rfl ((le_div_iff₀ (by positivity : 0 < (Q:ℝ))).mpr hh)

theorem Inside.envelope (ha : Inside n A) (hp : 0 < A.card)
    (hn : Q ≤ n) (hq : 0 < Q) :
    height * A.card^2 ≤ overhead Q * (2*n+Q*collisions A) := by
  obtain ⟨m,hm,hh,he⟩ := width hn hq
  apply (mul_le_mul_iff_left₀ (by positivity : 0 < (m:ℝ))).mp
  refine (ha.smooth hm hp).trans ((mul_le_mul_of_nonneg_right hh
    (add_nonneg (by positivity) ha.collision_pos)).trans ?_)
  have hq₀ := zero_le_one.trans (one_overhead Q)
  linarith only [mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right he ha.collision_pos) hq₀]

def defect (A : Finset ℤ) := collisions A / (A.card:ℝ)^2

theorem Inside.upper (h : Inside n A) (hp : 0 < A.card)
    (hn : Q ≤ n) (hq : 0 < Q) (ha : 0 < a) (hf : a ≤ A.card / Real.sqrt n) :
    height ≤ overhead Q * (2/a^2 + Q*defect A) := by
  have hx : 0 < n := hq.trans_le hn
  have hl := pow_le_pow_left₀ (mul_nonneg ha.le (Real.sqrt_nonneg _)) ((le_div_iff₀ (by positivity : 0 < Real.sqrt n)).mp hf) 2
  rw [mul_pow,Real.sq_sqrt (by positivity)] at hl
  have hu : (2*(n:ℝ)) ≤ 2/a^2*(A.card:ℝ)^2 := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith only [hl]
  apply (mul_le_mul_iff_left₀ (by positivity : 0 < (A.card:ℝ)^2)).mp
  refine (h.envelope hp hn hq).trans ?_
  rw [mul_assoc,add_mul,mul_assoc (Q:ℝ),defect,div_mul_cancel₀ _ (by positivity)]
  exact mul_le_mul_of_nonneg_left (add_le_add hu le_rfl) (zero_le_one.trans (one_overhead Q))

end
end SumCurve
