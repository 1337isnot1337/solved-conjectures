import Conjectures.CageOddMatrix

/-! Parseval for the boundary roots, followed by a least-distance estimate. -/

namespace MooreGap.Cage.Odd
open Finset Roots
noncomputable section

variable {s : ℕ} {b : ℝ} {a : Fin s → ℝ}

theorem interpolate (hs : 0 < s) (inj : Function.Injective a)
    (ha : ∀ i, F b s (a i) = 0) (x : ℝ) (j : Fin s) :
    ∑ i, K s (a i) x * (p j.val (a i) * mass s (a i)) = p j.val x := by
  have row (h : Fin s) :
      ∑ i, p h.val (a i) * p h.val x * (p j.val (a i) * mass s (a i)) =
      p h.val x * (if j = h then (1:ℝ) else 0) := by
    rw [← coordinates hs inj ha j h,mul_sum]
    exact sum_congr rfl fun i _ => by ring
  simp only [K,sum_mul]
  rw [sum_comm]
  simp [row]

theorem parseval (hs : 0 < s) (inj : Function.Injective a)
    (ha : ∀ i, F b s (a i) = 0) (x : ℝ) :
    ∑ i, K s (a i) x ^ 2 * mass s (a i) = K s x x := by
  have expand (i : Fin s) (c : ℝ) : c * K s (a i) x * mass s (a i) =
      ∑ j : Fin s, c * (p j.val (a i) * mass s (a i)) * p j.val x := by
    rw [K,mul_sum,sum_mul]
    exact sum_congr rfl fun j _ => by ring
  simp only [sq,expand]
  rw [sum_comm]
  simp only [← sum_mul,interpolate hs inj ha]
  rfl

theorem near (hs : 0 < s) (inj : Function.Injective a)
    (ha : ∀ i, F b s (a i) = 0) (x : ℝ) :
    ∃ i, |x - a i| ≤ |F b s x| := by
  obtain ⟨j,_,min⟩ := exists_min_image univ (fun i => |x-a i|) ⟨⟨0,hs⟩,mem_univ _⟩
  refine ⟨j,?_⟩
  have h : |x-a j|^2 ≤ |F b s x|^2 := calc
    _ ≤ |x-a j|^2 * K s x x := le_mul_of_one_le_right (sq_nonneg _) (K_diag hs x)
    _ = ∑ i, |x-a j|^2 * (K s (a i) x^2 * mass s (a i)) := by
      rw [← parseval hs inj ha,mul_sum]
    _ ≤ ∑ i, |F b s x|^2 * (p (s-1) (a i)^2 * mass s (a i)) := by
      refine sum_le_sum fun i _ => ?_
      have e := pow_le_pow_left₀ (abs_nonneg _) (min i (mem_univ _)) 2
      refine (mul_le_mul_of_nonneg_right e
        (mul_nonneg (sq_nonneg _) (mass_pos hs (a i)).le)).trans_eq ?_
      rw [sq_abs,sq_abs,← mul_assoc,← mul_pow,cross hs (ha i),mul_pow]
      ring
    _ = _ := by rw [← mul_sum,last_norm hs inj ha,mul_one]
  rw [sq_abs,sq_abs] at h
  exact sq_le_sq.mp h

end
end MooreGap.Cage.Odd
