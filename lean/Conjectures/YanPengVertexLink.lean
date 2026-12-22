import Conjectures.YanPengCoreLink

/-! A large degree leaves few missing link sets among all sets
of size r−1, including noncrossing ones. -/

namespace YanPengSparsePerfection.Turan
open Finset
open scoped Classical
noncomputable section

variable {r q : ℕ} {V : Type} [DecidableEq V] {G : Graph V} {W : Finset V} {x : V}

private theorem level_error (hr : 3 ≤ r) (hq : r ≤ q) :
    1/((r-1).factorial:ℝ) - r*level r q ≤ (r:ℝ)^2/q/2 := by
  have pos : 0 < q := by omega
  have fac : (r.factorial:ℝ) = r*((r-1).factorial:ℝ) := by
    exact_mod_cast (show r.factorial = r*(r-1).factorial by
      conv => lhs; rw [show r = r-1+1 by omega,Nat.factorial_succ]
      rw [show r-1+1 = r by omega])
  have rpos : 0 < r := by omega
  have scale : (r:ℝ)*level r q = dval r q / (r-1).factorial := by
    rw [level,fac]
    field_simp
  rw [scale,← sub_div]
  have one : 1 ≤ ((r-1).factorial:ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos (r-1))
  refine (div_le_self (sub_nonneg.mpr (dval_le_one pos)) one).trans
    ((one_sub_dval_le hq pos).trans ?_)
  rw [div_right_comm]
  gcongr
  nlinarith [Nat.cast_nonneg (α:=ℝ) r]

theorem missed_bound (hr : 3 ≤ r) (hq : r ≤ q) (u : IsUniform r G)
    (onW : On G (insert x W))
    (high : ((r:ℝ)*level r q-(r:ℝ)^2/q/2)*(W.card:ℝ)^(r-1) ≤ degree G x) :
    (((powersetCard (r-1) W).filter fun s => insert x s ∉ G).card:ℝ) ≤
      (r:ℝ)^2/q*(W.card:ℝ)^(r-1) := by
  have cover : degree G x ≤
      ((powersetCard (r-1) W).filter fun s => insert x s ∈ G).card := by
    refine card_le_card_of_injOn (fun e : Finset V => e.erase x) ?_ (erase_star_inj x G)
    intro e he
    obtain ⟨mem,hx⟩ := mem_star.mp he
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨erase_star_on onW he,
      by rw [card_erase_of_mem hx,u _ mem]⟩,by rwa [insert_erase hx]⟩
  have add := card_filter_add_card_filter_not (s := powersetCard (r-1) W)
    (fun s => insert x s ∈ G)
  rw [card_powersetCard] at add
  have le := Nat.descFactorial_le_pow W.card (r-1)
  rw [Nat.descFactorial_eq_factorial_mul_choose] at le
  have cap : (W.card.choose (r-1):ℝ) ≤ 1/((r-1).factorial:ℝ)*(W.card:ℝ)^(r-1) := by
    rw [one_div,← div_eq_inv_mul,le_div_iff₀ (by positivity),mul_comm]
    exact_mod_cast le
  have total := congrArg (Nat.cast : ℕ → ℝ) add
  rw [Nat.cast_add] at total
  have err := mul_le_mul_of_nonneg_right (level_error hr hq)
    (show 0 ≤ (W.card:ℝ)^(r-1) by positivity)
  linarith only [total,cap,err,high.trans (Nat.cast_le.mpr cover)]

end
end YanPengSparsePerfection.Turan
