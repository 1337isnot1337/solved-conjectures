import Conjectures.Erdos176Schedule

/-!
# Counting words incident to a fixed tuple

Keeping the two look-ahead levels costs only a constant factor because
the squares of the dimensions grow geometrically.
-/
namespace E176.Level
open Finset Real
noncomputable section

variable {M J : ℕ}

lemma size_bound (hM : 16 ≤ M) (hJ : M ≤ J) (i l : ℕ) (hl : l < i+3) :
    Grid.size (b M (J+l)) (b M (J+i)) ≤ 2^(20*(J+i)) := by
  have h₁ := length_high (show M ≤ J+l by omega)
  have h₂ := length_high (show M ≤ J+i by omega)
  have h₃ : 1 ≤ 2^(4*(J+i)) := one_le_pow₀ (by decide)
  calc
    _ ≤ 2^(4*(J+l)) * (4*(2*2^(4*(J+i)))) :=
      Nat.mul_le_mul h₁ (Nat.mul_le_mul_left 4 (by omega))
    _ = 2^(4*(J+l) + (3+4*(J+i))) := by rw [pow_add,pow_add _ 3]; ring
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

lemma sum_dim (J n : ℕ) : ∑ l ∈ range n, dim (J+l)^2 ≤ 256*4^(J+n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, square, ← add_assoc,pow_succ]
    omega

lemma total (hM : 16 ≤ M) (hJ : M ≤ J) (i : ℕ) :
    (family hM hJ).complexity i ≤ 2^(500000000*((J+i)*4^(J+i))) := by
  let j := J+i
  let t := 20*j
  change (∏ l ∈ range (i+3), Grid.size (b M (J+l)) (b M j) ^ (1452*dim (J+l)^2)) ≤ _
  have h := sum_dim J (i+3)
  rw [← add_assoc,pow_add _ (J+i)] at h
  have h' : ∑ l ∈ range (i+3), dim (J+l)^2 ≤ 16384*4^j := by unfold j; omega
  calc
    _ ≤ ∏ l ∈ range (i+3), (2^t)^(1452*dim (J+l)^2) := by
      apply prod_le_prod
      exact fun l hl => Nat.pow_le_pow_left (size_bound hM hJ i l (mem_range.mp hl)) _
    _ = 2^(t*(1452*(∑ l ∈ range (i+3),dim (J+l)^2))) := by
      rw [prod_pow_eq_pow_sum,← mul_sum,← pow_mul]
    _ ≤ _ := by
      apply Nat.pow_le_pow_right (by decide)
      refine (Nat.mul_le_mul_left t (Nat.mul_le_mul_left 1452 h')).trans ?_
      unfold t j
      nlinarith [show 0 ≤ (J+i)*4^(J+i) by positivity]

lemma numeric (hM : 16 ≤ M) (hJ : M ≤ J) {η : ℝ} (hη : 500000000 ≤ η^2/16 * M)
    (i : ℕ) :
    (J:ℝ)+i ≤ η^2/16 * (family hM hJ).B i ∧
    ((family hM hJ).complexity i:ℝ) ≤ exp (η^2/16 * (family hM hJ).B i) := by
  let n := (J+i) * 4^(J+i)
  have h : 500000000 * (n:ℝ) ≤ η^2/16 * (family hM hJ).B i := by
    have e : (family hM hJ).B i = M*n := Nat.mul_assoc _ _ _
    rw [e,Nat.cast_mul M n,← mul_assoc (η^2/16)]
    exact mul_le_mul_of_nonneg_right hη (by positivity)
  have h₁ : J+i ≤ n := Nat.le_mul_of_pos_right _ (by positivity)
  constructor
  · exact (show (J:ℝ)+i ≤ n by exact_mod_cast h₁).trans
      ((le_mul_of_one_le_left (Nat.cast_nonneg n) (by norm_num : (1:ℝ) ≤ 500000000)).trans h)
  calc
    _ ≤ (2:ℝ)^(500000000*n) := by exact_mod_cast total hM hJ i
    _ ≤ exp 1 ^ (500000000*n) := pow_le_pow_left₀ (by norm_num)
      (by linarith [add_one_le_exp 1]) _
    _ ≤ _ := by rw [← exp_nat_mul,mul_one]; exact exp_le_exp.mpr (by push_cast; exact h)

end
end E176.Level
