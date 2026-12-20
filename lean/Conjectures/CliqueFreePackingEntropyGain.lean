import Conjectures.CliqueFreePackingWalkPowers

/-!
# Relative entropy controls the distance between two rows

The difference between the tangent at a positive reference
value and the entropy of x dominates (√x - √a)². A quadratic
inequality then compares two values at the same reference.
We also handle a zero reference on the common zero set.
-/

namespace CliqueFreePacking.Drift
open Finset Real Sampling
open scoped Classical
noncomputable section

namespace Dual

def gap (q a x : ℝ) := x*log (q/a) + a - x - x*log (q/x)

theorem gap_lower {q x a : ℝ} (hq : 0 < q) (hx : 0 ≤ x) (ha : 0 ≤ a)
    (zero : a = 0 → x = 0) : (√x-√a)^2 ≤ gap q a x := by
  rcases hx.eq_or_lt with e|p
  · simp [gap,← e,sq_sqrt ha]
  have pos := ha.lt_of_ne (fun h => p.ne' (zero h.symm))
  have xp := sqrt_pos.mpr p
  have ap := sqrt_pos.mpr pos
  have le := log_le_sub_one_of_pos (div_pos ap xp)
  rw [log_div ap.ne' xp.ne',log_sqrt ha,log_sqrt hx] at le
  have e : x*(√a/√x) = √x*√a := by
    conv_lhs => lhs; rw [← sq_sqrt hx]
    field_simp
  have h := mul_le_mul_of_nonneg_left le hx
  rw [mul_sub x _ 1,e] at h
  rw [gap,log_div hq.ne' pos.ne',log_div hq.ne' p.ne']
  linarith only [h,sq_sqrt hx,sq_sqrt ha]

theorem gap_distance {q x y a l : ℝ} (hq : 0 < q) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : 0 ≤ a) (zero : a = 0 → x = 0 ∧ y = 0) (hl : 0 ≤ l) :
    √l * |x-y| ≤ l*(gap q a x + gap q a y) + (x+y) := by
  have gx := gap_lower hq hx ha fun e => (zero e).1
  have gy := gap_lower hq hy ha fun e => (zero e).2
  have h : (√x-√y)^2 ≤ 2*(gap q a x + gap q a y) := by
    linarith only [gx,gy,sq_nonneg (√x+√y-2*√a)]
  have eq : |x-y| = |√x-√y| * (√x+√y) := by
    rw [← abs_of_nonneg (add_nonneg (sqrt_nonneg x) (sqrt_nonneg y)),← abs_mul,
      mul_comm (√x-√y),← sq_sub_sq,sq_sqrt hx,sq_sqrt hy]
  have a' := sq_nonneg (√l*|√x-√y|-(√x+√y))
  rw [sub_sq,mul_pow,sq_sqrt hl,sq_abs] at a'
  rw [eq]
  linarith only [a',mul_le_mul_of_nonneg_left h hl,sq_nonneg (√x-√y),sq_sqrt hx,sq_sqrt hy]

variable {V : Type} [Fintype V] {q : V → ℝ} {l : ℝ} {P K : V → V → V → ℝ}

def deficit (q a p : V → ℝ) := ∑ k, gap (q k) (a k) (p k)

theorem deficit_bounds (hq : ∀ v, 0 < q v) (rows : Stochastic K) (hl : 0 ≤ l)
    {a : V → ℝ} {i j z : V} (ha : ∀ k, 0 ≤ a k)
    (zero : ∀ k, a k = 0 → K i j k = 0 ∧ K i z k = 0) :
    0 ≤ deficit q a (K i j) + deficit q a (K i z) ∧
      √l * Coupling.distance (K i) j z ≤
        l*(deficit q a (K i j) + deficit q a (K i z)) + 2 := by
  constructor
  · refine add_nonneg (sum_nonneg fun k _ => ?_) (sum_nonneg fun k _ => ?_)
    · exact (sq_nonneg _).trans (gap_lower (hq k) (rows.nonneg _ _ _) (ha k) (fun e => (zero k e).1))
    exact (sq_nonneg _).trans (gap_lower (hq k) (rows.nonneg _ _ _) (ha k) (fun e => (zero k e).2))
  have h := sum_le_sum (s:=univ) fun k _ =>
    gap_distance (hq k) (rows.nonneg i j k) (rows.nonneg i z k) (ha k) (zero k) hl
  rw [← mul_sum,sum_add_distrib,← mul_sum,sum_add_distrib,sum_add_distrib,rows.unit,rows.unit,
    one_add_one_eq_two] at h
  exact h

theorem deficit_mean (rows : Stochastic P) (K : V → V → V → ℝ) (q : V → ℝ) (i j : V) :
    (∑ z, P i j z*deficit q (chain P K i j) (K i z)) =
      rowEntropy q (chain P K i j) - ∑ z, P i j z*rowEntropy q (K i z) := by
  simp only [deficit,rowEntropy,mul_sum]
  rw [sum_comm,sum_comm (f:=fun z k => P i j z * (K i z k * log (q k / K i z k))),
    ← sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  let a := chain P K i j k
  have eq (z : V) :
      P i j z*gap (q k) a (K i z k) =
        P i j z*K i z k*log (q k/a) + P i j z*a - P i j z*K i z k -
          P i j z*(K i z k*log (q k/K i z k)) := by
    unfold gap
    ring
  change (∑ z, P i j z * gap (q k) a (K i z k)) = _
  simp only [eq,sum_sub_distrib,sum_add_distrib,← sum_mul,rows.unit,one_mul]
  unfold a chain
  ring

theorem hold_expect (P : V → V → V → ℝ) (i j : V) (b : V → ℝ) :
    ∑ z, hold P i j z*b z = (b j + ∑ z, P i j z*b z)/2 := by
  simp only [hold,div_mul_eq_mul_div,add_mul,ite_mul,one_mul,zero_mul,← sum_div,
    sum_add_distrib,sum_ite_eq,mem_univ,ite_true]

theorem chain_zero (rows : Stochastic P) (other : Stochastic K) {i j k z : V}
    (h : 0 < P i j z) (zero : chain (hold P) K i j k = 0) :
    K i j k = 0 ∧ K i z k = 0 := by
  rw [hold_left] at zero
  have eq := (div_eq_zero_iff.mp zero).resolve_right (by norm_num)
  have nn := (rows.chain other).nonneg i j k
  have hi := other.nonneg i j k
  have le : P i j z*K i z k ≤ chain P K i j k :=
    single_le_sum (fun u _ => mul_nonneg (rows.nonneg i j u) (other.nonneg i u k)) (mem_univ z)
  refine ⟨by linarith,le_antisymm ?_ (other.nonneg i z k)⟩
  apply le_of_mul_le_mul_left _ h
  rw [mul_zero]
  linarith

end Dual

end
end CliqueFreePacking.Drift
