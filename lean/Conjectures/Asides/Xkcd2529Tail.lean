import Conjectures.Asides.Xkcd2529Binomial
import Conjectures.Asides.Xkcd2529Growth
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Tactic.FieldSimp

/-! # Two explicit lower-tail estimates -/

namespace MarbleWalk

noncomputable def lowerTail (N k t : ℕ) : ℝ := (C N k t : ℝ) / (space (N*k)).card

theorem lowerTail_nonneg (N k t : ℕ) : 0 ≤ lowerTail N k t :=
  div_nonneg (Nat.cast_nonneg _) (count_pos _).le

theorem lowerTail_le_one (N k t : ℕ) : lowerTail N k t ≤ 1 := by
  rw [lowerTail, div_le_one (count_pos _), C_eq]
  exact_mod_cast (Finset.card_filter_le (space (N*k)) (fun w => maximum N k w ≤ t))

private theorem half_sum (n : ℕ) : ∑ s ∈ Finset.range n, ((1:ℝ)/2)^s ≤ 2 := by
  rw [geom_sum_eq (by norm_num : (1:ℝ)/2 ≠ 1)]
  have h : 0 ≤ ((1:ℝ)/2)^n := by positivity
  rw [show (1:ℝ)/2 - 1 = -(1/2) by norm_num, div_neg_eq_neg_div, ← neg_div, div_le_iff₀ (by norm_num)]
  linarith

private theorem binomial_to_tail {b : ℕ} {p c : ℝ} (hc : 0 < c)
    (h : ∀ s : ℕ, p * b.choose s ≤ (6*c)^s) :
    p ≤ 2 / (1 + 1 / (12*c))^b := by
  let x := 1 / (12*c)
  have hx : 0 < x := by unfold x; positivity
  have e : (6*c)*x = (1:ℝ)/2 := by unfold x; field_simp; ring
  rw [le_div_iff₀ (by positivity), add_comm (1 : ℝ), add_pow, Finset.mul_sum]
  refine le_trans ?_ (half_sum (b+1))
  refine Finset.sum_le_sum fun s _ => ?_
  rw [one_pow,mul_one]
  calc
    _ = p * b.choose s * x^s := by dsimp [x]; ring
    _ ≤ (6*c)^s * x^s := mul_le_mul_of_nonneg_right (h _) (pow_nonneg hx.le _)
    _ = _ := by rw [← mul_pow,e]

theorem finite_tail {N t : ℕ} (hN : 0 < N) (ht : 0 < t) (k : ℕ) :
    lowerTail N k t ≤
      2 / (1 + 1 / (12 * ((space (2*(N*(t+1)+2))).card : ℝ)))^(groups k t) := by
  apply binomial_to_tail (count_pos _)
  intro s
  rw [lowerTail,div_mul_eq_mul_div,div_le_iff₀ (count_pos _),mul_comm _ (↑(space (N*k)).card : ℝ)]
  exact_mod_cast binomial_count hN ht k s

private theorem decay {b : ℕ} {c : ℝ} (hc : 1 ≤ c) :
    2 / (1 + 1 / (12*c))^b ≤ 2 * Real.exp (-(b : ℝ) / (24*c)) := by
  have hc' : 0 < c := by linarith
  let x := 1 / (12*c)
  have hx : 0 < x := by unfold x; positivity
  have hx' : x ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hlog : 1 / (24*c) ≤ Real.log (1+x) := by
    have e : 1 / (24*c) = x/2 := by unfold x; ring
    rw [e]
    apply le_trans _ (Real.one_sub_inv_le_log_of_pos (by positivity))
    rw [le_sub_comm,inv_eq_one_div,div_le_iff₀ (by positivity)]
    nlinarith
  rw [div_eq_mul_inv 2]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hp : 0 < 1 + x := by positivity
  change ((1+x)^b)⁻¹ ≤ _
  rw [← Real.exp_log (pow_pos hp b), ← Real.exp_neg, Real.log_pow, Real.exp_le_exp]
  convert neg_le_neg (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg b)) using 1
  ring

theorem exponential_lower_tail {N t : ℕ} (hN : 0 < N) (ht : 0 < t) (k : ℕ) :
    lowerTail N k t ≤ 2 * Real.exp (-(groups k t : ℝ) /
      (24 * ((space (2*(N*(t+1)+2))).card : ℝ))) :=
  (finite_tail hN ht k).trans (decay (by exact_mod_cast space_pos _))

/-- A simpler bound is convenient for taking limits. -/
theorem single_tail {N k : ℕ} (hN : 0 < N) (hk : 0 < k) (t : ℕ) :
    lowerTail N k t ≤
      34 * t * ((space (2*(N*(t+1)+2))).card : ℝ) / k := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  rw [lowerTail,div_le_div_iff₀ (count_pos _) hk', mul_comm _ ((space (N*k)).card : ℝ)]
  exact_mod_cast detour_count hN k t

theorem mean_ge_tail (N k t : ℕ) :
    ((t : ℝ)+1) * (1 - lowerTail N k t) ≤ mean N k := by
  let s := space (N*k)
  let m := maximum N k
  have e : (t+1) * s.card ≤ (∑ w ∈ s, m w) + (t+1) * C N k t := by
    have he : C N k t = ∑ w ∈ s, if m w ≤ t then 1 else 0 := by
      rw [C_eq, Finset.sum_boole, Nat.cast_id]
    rw [he, Finset.mul_sum, ← Finset.sum_add_distrib,mul_comm (t+1) s.card]
    calc
      _ = ∑ _ ∈ s, (t+1) := (Finset.sum_const_nat (fun _ _ => rfl)).symm
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro w _
        split <;> simp
        omega
  have h : ((t : ℝ)+1) * s.card ≤ (↑(∑ w ∈ s, m w) : ℝ) + ((t : ℝ)+1) * C N k t := by
    exact_mod_cast e
  have hc := count_pos (N*k)
  change ((t : ℝ)+1) * (1 - (C N k t : ℝ) / s.card) ≤
    (↑(∑ w ∈ s, m w) : ℝ) / s.card
  rw [mul_sub, mul_one, ← mul_div_assoc, sub_le_iff_le_add, ← add_div, le_div_iff₀ hc]
  exact h

end MarbleWalk
