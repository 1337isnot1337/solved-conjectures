import Conjectures.GrinshpanRanges

namespace Grinshpan
open Finset
noncomputable section

open PowerSeries
open scoped Classical

variable {P p j k l m n a b : ℕ}
  {f g u v : PowerSeries ℂ} {F G U V : PowerSeries ℝ}

variable {r : ℕ → PowerSeries ℂ} {i : ℕ}

theorem Input.term (h : Input r) (ho : ¬Outer p m)
    (ih : ∀ q < p, Major (r q) (target q)) (hi : i ≤ p) :
    ‖coeff m (factors r i * r (p-i))‖ ≤ coeff m (factors target i * target (p-i)) := by
  by_cases h0 : i = 0
  · rw [h0,factors_zero,factors_zero,zero_mul,zero_mul,map_zero,map_zero,norm_zero]
  have hi' : 0 < i := Nat.pos_of_ne_zero h0
  have hr := ih (p-i) (by omega)
  rcases le_or_gt 2 (p-i) with hl|hl
  · exact (energy (fun j => h.squares i j hi')).product (target_convex hl) hr m
  exact (h.removed _ _ (window ho hi hl)).local_bound.product hr

/-- The recurrence for the logarithmic derivative exposes just one
factor at each step. The remaining Koebe row is convex whenever its
index is at least two. -/
theorem Input.rows (h : Input r) (hr : r 0 = 1) (p : ℕ) :
    Major (r p) (target p) := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    by_cases hp : p = 0
    · rw [hp,hr,show target 0 = 1 by simp [target,row]]
      intro n
      rw [coeff_one,coeff_one]
      split <;> simp
    have hpos := Nat.pos_of_ne_zero hp
    intro m
    by_cases ho : Outer p m
    · exact h.small p m hpos ho
    have ht : ‖coeff m (C (p:ℂ) * r p)‖ ≤ coeff m (C (p:ℝ) * target p) := by
      rw [factorization r hr,factorization target (by simp [target,row]),map_sum,map_sum]
      exact norm_sum_le_of_le _ fun i hi => h.term ho ih (Nat.le_of_lt_succ (mem_range.mp hi))
    rw [coeff_C_mul,coeff_C_mul,norm_mul,Complex.norm_natCast] at ht
    exact le_of_mul_le_mul_left ht (by positivity)

theorem all_columns (hf : constantCoeff f = 0) (hg : constantCoeff g = 0)
    (hfg : ∀ n, coeff n (initial f g n) = coeff n X)
    (hF : Major f koebe) (hG : Major g positiveInverse) (h : Input (row f g)) (P : ℕ) :
    Controlled f g P :=
  controlled hF hG hg
    (first_of_rows (fun p _ _ => h.rows (by simp [row]) p) hfg hf)

theorem all_degrees (hf : constantCoeff f = 0) (hf1 : coeff 1 f = 1)
    (hg : constantCoeff g = 0) (hfg : ∀ n, coeff n (initial f g n) = coeff n X)
    (hF : Major f koebe) (hG : Major g positiveInverse) (h : Input (row f g))
    (q : Polynomial ℂ) (hq : q.natDegree ≤ P) (hn : P < n) :
    ‖coeff n (q.eval₂ C f)‖ ≤
      ∑ k ∈ Icc 1 P, weight n P k * ‖coeff k (q.eval₂ C f)‖ := by
  rw [poly_eq hq]
  exact composition hf hf1 (all_columns hf hg hfg hF hG h P) _ hn

end
end Grinshpan
