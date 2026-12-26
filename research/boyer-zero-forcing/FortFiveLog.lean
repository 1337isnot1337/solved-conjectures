import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A binomial comparison for the five-neighbour alteration

The path fraction is bounded above by pairing opposite factors.
The resulting log gain pays for the loss from the random larger set.
-/

namespace Boyer

open Finset

/-- Reverse-pair the factors. The inequality follows from
`4xy ≤ (x+y)² ≤ c(x+y) ≤ c²`. -/
private theorem pair_bound {x y c z : ℕ} (hs : x + y ≤ c) :
    (c + 2*z) * x * ((c + 2*z) * y) ≤ c * (x+z) * (c * (y+z)) := by
  have h₁ : 4*x*y ≤ c*(x+y) := by
    linarith only [two_mul_le_add_sq x y, Nat.mul_le_mul_right (x+y) hs]
  have h₂ : 4*x*y ≤ c*c := h₁.trans (Nat.mul_le_mul_left c hs)
  linarith only [Nat.mul_le_mul_left (c*z) h₁, Nat.mul_le_mul_left (z*z) h₂]

private theorem paired_path {n k : ℕ} (hk : 0 < k) (hn : 2*k < n) :
    (n-k).choose k * (2*n-k+1)^k ≤ n.choose k * (2*n-3*k+1)^k := by
  have pair (i : ℕ) (hi : i ∈ range k) :
      (2*n-k+1) * (n-k-i) * ((2*n-k+1) * (n-k-(k-1-i))) ≤
        (2*n-3*k+1) * (n-i) * ((2*n-3*k+1) * (n-(k-1-i))) := by
    have hi' := mem_range.mp hi
    have h := pair_bound (x := n-k-i) (y := n-k-(k-1-i))
      (c := 2*n-3*k+1) (z := k) (by omega)
    rw [show 2*n-3*k+1+2*k = 2*n-k+1 by omega] at h
    exact h.trans (Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_le_mul_left _ (by omega)))
  have paired (m c : ℕ) :
      (∏ i ∈ range k, c * (m - i) * (c * (m - (k - 1 - i)))) =
        (m.descFactorial k * c ^ k) ^ 2 := by
    rw [prod_mul_distrib, prod_range_reflect (fun i => c * (m - i)),
      prod_mul_distrib, prod_const, card_range, Nat.descFactorial_eq_prod_range, sq]
    ac_rfl
  apply Nat.le_of_mul_le_mul_left _ k.factorial_pos
  rw [← mul_assoc, ← mul_assoc k.factorial, ← Nat.descFactorial_eq_factorial_mul_choose,
    ← Nat.descFactorial_eq_factorial_mul_choose]
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  rw [← paired, ← paired]
  exact prod_le_prod pair

/-- Two adjacent terms of the expansion of (7 + 2)^l save the rounding cost. -/
private theorem sample_choose {l k : ℕ} (hk : 7 ≤ k) (hkl : k ≤ l) (hl : 7*l ≤ 9*k) :
    5 * l.choose k ≤ 3 * 2^k := by
  let t := fun i => 7^i * 2^(l-i) * l.choose i
  have hw : 5 * t k ≤ 3 * 9^l := by
    have h₁ : t (k-1) + t k ≤ 9^l := by
      rw [show (9 : ℕ) = 7+2 by rfl, add_pow]
      simp only [Nat.cast_id]
      have hsub : ({k-1,k} : Finset ℕ) ⊆ range (l+1) := by
        intro i hi
        simp only [mem_insert, mem_singleton] at hi
        exact mem_range.mpr (by omega)
      have h := sum_le_sum_of_subset_of_nonneg (f := t) hsub (fun _ _ _ => Nat.zero_le _)
      rwa [sum_pair (by omega : k-1 ≠ k)] at h
    have h₂ : t (k-1) * (7*(l-k+1)) = t k * (2*k) := by
      have hb := Nat.choose_succ_right_eq l (k-1)
      rw [show l - (k-1) = l-k+1 by omega, Nat.sub_add_cancel (by omega : 1 ≤ k)] at hb
      have hu : 7^k = 7^(k-1) * (7:ℕ) := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]
      dsimp [t]
      rw [hu, show l - (k-1) = l-k+1 by omega, pow_succ (2:ℕ)]
      linarith only [congrArg (fun x : ℕ => 7^(k-1)*7*2^(l-k)*2*x) hb]
    have h₃ := Nat.mul_le_mul_left (t (k-1)) (show 7*(l-k+1) ≤ 3*k by omega)
    have h₄ : t k * 2 ≤ t (k-1) * 3 := by
      apply Nat.le_of_mul_le_mul_right (c := k) _ (by omega)
      rw [mul_assoc (t k) 2 k, mul_assoc (t (k-1)) 3 k]
      exact h₂.symm.le.trans h₃
    omega
  have hj : 9^l ≤ 7^k * 2^l := by
    apply (Nat.pow_le_pow_iff_left (by decide : 7 ≠ 0)).mp
    rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, Nat.mul_comm l 7]
    have heq : 9^(9*k) ≤ 7^(k*7) * 2^(9*k) := by
      rw [Nat.mul_comm k 7, pow_mul, pow_mul, pow_mul, ← mul_pow]
      exact Nat.pow_le_pow_left (by decide) k
    have h₁ := Nat.mul_le_mul_right (2^(7*l)) heq
    have h₂ : 9^(7*l) * 2^(9*k) ≤ 9^(9*k) * 2^(7*l) := by
      have he := Nat.pow_le_pow_left (by decide : 2 ≤ 9) (9*k-7*l)
      have h := Nat.mul_le_mul_left (9^(7*l) * 2^(7*l)) he
      rw [show 9*k = 7*l + (9*k-7*l) by omega, pow_add, pow_add]
      convert h using 1 <;> ring
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (by decide : 0<2) (n := 9*k))
    refine h₂.trans (h₁.trans ?_)
    exact le_of_eq (by ring)
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 7^k * 2^(l-k))
  calc
    _ = 5 * t k := by unfold t; ring
    _ ≤ 3 * 9^l := hw
    _ ≤ 3 * (7^k * 2^l) := Nat.mul_le_mul_left _ hj
    _ = _ := by
      rw [show 2^l = 2^(l-k) * (2:ℕ)^k from by rw [← pow_add, Nat.sub_add_cancel hkl]]
      ring

/-- The chord of log on [1,2] controls the cubic alteration cost. -/
private theorem log_chord {n k : ℝ} (hk : 0 < k) (hp : 5*k ≤ 2*n) :
    (5*k/(2*n))^3 * (k-1/2) * Real.log 2 ≤ k * Real.log ((2*n-k+1)/(2*n-3*k+1)) := by
  have hn : 0 < n := by linarith
  let y := 5*k/(2*n)
  have hy : 0 ≤ y := by unfold y; positivity
  have hy' : y ≤ 1 := (div_le_one (by positivity)).mpr hp
  have hc : 2*n-3*k ≥ 2*k := by linarith
  have hd : 0 < 2*n-3*k := by linarith
  let u := 2*k/(2*n-3*k+1)
  have hu : 0 ≤ u := div_nonneg (by positivity) (by linarith)
  have hu' : u ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have h := strictConcaveOn_log_Ioi.concaveOn.2
    (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num)
    (show (2 : ℝ) ∈ Set.Ioi 0 by norm_num)
    (sub_nonneg.mpr hu') hu (sub_add_cancel _ _)
  simp only [smul_eq_mul, Real.log_one, mul_zero, zero_add, mul_one] at h
  have he : 1-u + u*2 = (2*n-k+1)/(2*n-3*k+1) := by
    have hf : 2*n-3*k+1 ≠ 0 := by linarith
    rw [show 1-u+u*2 = 1+u by ring, eq_div_iff hf, add_mul, one_mul]
    unfold u
    rw [div_mul_cancel₀ _ hf]
    ring
  rw [he] at h
  have hy3 : y^3 * (2*n-3*k) ≤ 2*k := by
    have hpos := mul_nonneg (mul_nonneg hy (sub_nonneg.mpr hy'))
      (show 0 ≤ 2 + 2*y - 3*y^2 by nlinarith [mul_nonneg hy (sub_nonneg.mpr hy')])
    have heq : 2*n*y = 5*k := by unfold y; field_simp
    linarith only [congrArg (fun x : ℝ => y^3*x) heq, heq, mul_nonneg hn.le hpos]
  have hu₁ : y^3 * (k-1/2) ≤ k * u := by
    unfold u
    rw [← mul_div_assoc, le_div_iff₀ (by linarith)]
    have haux := mul_nonneg (pow_nonneg hy 3) (show 0 ≤ 2*n-3*k-2*k+1 by linarith)
    linarith only [haux, mul_le_mul_of_nonneg_left hy3 hk.le]
  exact (mul_le_mul_of_nonneg_right hu₁ (Real.log_nonneg (by norm_num))).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h hk.le)

/-- The comparison needed after interpolation of the sample counts. -/
theorem five_log {n k l : ℕ} (hk : 7 ≤ k) (hp : 5*k ≤ 2*n)
    (hkl : k ≤ l) (hl : 7*l ≤ 9*k) :
    (5*(k:ℝ)/(2*n))^3 * Real.log (l.choose k : ℝ) ≤
      Real.log (n.choose k : ℝ) - Real.log ((n-k).choose k : ℝ) := by
  have hn : 2*k < n := by omega
  have hpk : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hpr : 5*(k:ℝ) ≤ 2*n := by exact_mod_cast hp
  have hx : (0:ℝ) < 2*n-k+1 := by linarith
  have hy : (0:ℝ) < 2*n-3*k+1 := by linarith
  have ha : (0:ℝ) < ((n-k).choose k : ℝ) :=
    by exact_mod_cast Nat.choose_pos (show k ≤ n-k by omega)
  have hb : (0:ℝ) < (n.choose k : ℝ) :=
    by exact_mod_cast Nat.choose_pos (show k ≤ n by omega)
  have hpair : ((n-k).choose k : ℝ) * (2*n-k+1)^k ≤
      (n.choose k : ℝ) * (2*n-3*k+1)^k := by
    have hh := paired_path (by omega : 0 < k) hn
    have hh' := (Nat.cast_le (α := ℝ)).mpr hh
    push_cast [Nat.cast_sub (show k ≤ 2*n by omega),
      Nat.cast_sub (show 3*k ≤ 2*n by omega)] at hh'
    exact hh'
  have hlog := Real.log_le_log (by positivity) hpair
  rw [Real.log_mul ha.ne' (by positivity), Real.log_mul hb.ne' (by positivity),
    Real.log_pow, Real.log_pow] at hlog
  have hs : Real.log (l.choose k : ℝ) ≤ ((k:ℝ)-1/2)*Real.log 2 := by
    have hpos : 0 < (l.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hkl
    have hm : 5 * (l.choose k : ℝ) ≤ 3 * 2^k := by exact_mod_cast sample_choose hk hkl hl
    have hbnd : 2 * (l.choose k : ℝ)^2 ≤ ((2:ℝ)^k)^2 := by
      nlinarith only [pow_le_pow_left₀ (by positivity) hm 2, sq_nonneg (l.choose k : ℝ)]
    have h₁ := Real.log_le_log (by positivity) hbnd
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow] at h₁
    push_cast at h₁
    linarith
  have hch := log_chord hpk hpr
  rw [Real.log_div hx.ne' hy.ne'] at hch
  refine (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (5*(k:ℝ)/(2*n))^3)).trans ?_
  linarith only [hlog, hch]

end Boyer
