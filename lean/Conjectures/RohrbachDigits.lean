import Conjectures.RohrbachCore

namespace Rohrbach.Witness
open Finset
noncomputable section


variable {n s i j B : ℕ} {x : ℕ → ℕ}

theorem rem_sum_le (n M : ℕ) (x : ℕ → ℕ) :
    (∑ i ∈ range n, x i) % M ≤ ∑ i ∈ range n, x i % M := by
  rw [sum_nat_mod]
  exact Nat.mod_le _ _

theorem digit_term (hB : 0 < B) (a b i j s : ℕ) :
    B * ((a*B^i*(b*B^j)) % B^(s+1)) ≤
      (a*b + B*(if i+j=s then a*b else 0))*B^s := by
  rw [mul_mul_mul_comm a _ b,← pow_add]
  rcases lt_trichotomy (i+j) s with h|h|h
  · rw [ite_eq_right h.ne,mul_zero,add_zero]
    apply (Nat.mul_le_mul_left B (Nat.mod_le _ _)).trans
    rw [mul_left_comm,← pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hB h)
  · rw [ite_eq_left h,h,add_mul]
    apply (Nat.mul_le_mul_left B (Nat.mod_le _ _)).trans
    rw [← mul_assoc]
    exact Nat.le_add_left _ _
  · rw [Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right
      (pow_dvd_pow B (show s+1 ≤ i+j from h)) _),mul_zero]
    exact Nat.zero_le _

theorem diag (hs : s < n) (x : ℕ → ℕ) :
    (∑ i ∈ range n, ∑ j ∈ range n, if i+j=s then x i*x j else 0) =
      ∑ i ∈ range (s+1), x i*x (s-i) := by
  rw [← sum_subset (range_mono (show s+1 ≤ n from hs)) (by
    intro i _ hi
    rw [mem_range] at hi
    exact sum_eq_zero (fun j _ => ite_eq_right (by omega)))]
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  rw [sum_eq_single_of_mem (s-i) (mem_range.mpr (by omega))
    (fun j _ hj => ite_eq_right (by omega)),ite_eq_left (by omega)]

/-- A digit of the square of the packed weights gives a lower bound
for a convolution coefficient. The entire mass squared is too small
to generate a carry from all lower columns together. -/
theorem digit_lower (hs : s < n) (hm : (∑ i ∈ range n, x i)^2 < B) :
    ((∑ i ∈ range n, x i * B^i)^2 % B^(s+1)) / B^s ≤
      ∑ i ∈ range (s+1), x i*x (s-i) := by
  have hb : 0 < B := lt_of_le_of_lt (Nat.zero_le _) hm
  let p i := x i * B^i
  let d := ((∑ i ∈ range n, p i)^2 % B^(s+1)) / B^s
  have h : B*d*B^s ≤
      ((∑ i ∈ range n, x i)^2 + B*(∑ i ∈ range (s+1), x i*x (s-i))) * B^s := by
    rw [mul_assoc]
    apply (Nat.mul_le_mul_left B (Nat.div_mul_le_self _ (B^s))).trans
    rw [sq,sum_mul]
    apply (Nat.mul_le_mul_left B (rem_sum_le n _ _)).trans
    conv_rhs => rw [← diag hs x,sq,sum_mul,mul_sum,← sum_add_distrib,sum_mul]
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    rw [mul_sum]
    apply (Nat.mul_le_mul_left B (rem_sum_le n _ _)).trans
    conv_rhs => rw [mul_sum,mul_sum,← sum_add_distrib,sum_mul]
    rw [mul_sum]
    exact sum_le_sum fun j _ => digit_term hb _ _ _ _ _
  have hl := Nat.le_of_mul_le_mul_right h (pow_pos hb _)
  change d ≤ _
  by_contra! hbad
  have hu := Nat.mul_le_mul_left B hbad
  rw [Nat.mul_succ] at hu
  omega

end
end Rohrbach.Witness
