import Conjectures.FuTangHanZengGamma.Cone
import Conjectures.FuTangHanZengGamma.Ballot

/-!
# Products of ballot numbers lie in the Newton cone

For integers `r, a, M` the weight `u ↦ bal r (a+M-u) · bal r (a+u)` (`u = 0, …, M`) is the
distribution of the orientations of the `M` mixed central letters in a group. We show that it
lies in `Cone M 0` (`Cone.ballotWeight`), which is the analytic heart of the γ-positivity.

The proof uses the closed form of the ballot numbers, which writes the weight as
`((2r)!)² · (4u(M-u) + κ) · φ_b(u) · φ_c(u)` with `φ_b(u) = 1/((b-u)! (b+u-M)!)`, and the exact
expansion (`phi_expansion`, a Vandermonde convolution)

`1/((b-u)! (b+u-d)!) = ∑ⱼ u^{(j)} (d-u)^{(j)} / (j! b! (b+j-d)!)`.
-/

namespace FtzGamma

open Finset Nat

/-- `φ_b(u) = 1/((b-u)! (b+u-d)!)`, and `0` outside its support. -/
noncomputable def phi (d b u : ℕ) : ℚ :=
  if u ≤ b ∧ d ≤ b + u then (((b - u)! : ℚ) * ((b + u - d)! : ℚ))⁻¹ else 0

/-- The (nonnegative) Newton coefficients of `φ_b`. -/
noncomputable def phiCoeff (d b j : ℕ) : ℚ :=
  if d ≤ b + j then ((j ! : ℚ) * (b ! : ℚ) * ((b + j - d)! : ℚ))⁻¹ else 0

lemma phiCoeff_nonneg (d b j : ℕ) : 0 ≤ phiCoeff d b j := by
  unfold phiCoeff; split_ifs <;> positivity

/-- One term of the expansion of `φ_b(u)`, for `u ≤ b`. -/
lemma phiCoeff_mul_newton {d b u j : ℕ} (hu : u ≤ d) (hub : u ≤ b) :
    phiCoeff d b j * newton d j u
      = if j ≤ d - u then
          (u.choose j : ℚ) * ((b - u).choose (d - u - j) : ℚ) * ((d - u)! : ℚ)
            / (((b - u)! : ℚ) * (b ! : ℚ))
        else 0 := by
  rw [newton_natCast hu]
  set e := d - u with he
  set β := b - u with hβ
  split_ifs with hje
  · unfold phiCoeff
    split_ifs with hdb
    · have hc := Nat.choose_mul_factorial_mul_factorial (show e - j ≤ β by omega)
      have hd := Nat.factorial_mul_descFactorial hje
      have hU := Nat.descFactorial_eq_factorial_mul_choose u j
      rw [show b + j - d = β - (e - j) by omega, ← hc, ← hd, hU]
      have : ((β.choose (e - j)) : ℚ) ≠ 0 := by
        exact_mod_cast (Nat.choose_pos (show e - j ≤ β by omega)).ne'
      push_cast
      field_simp
    · rw [Nat.choose_eq_zero_of_lt (show β < e - j by omega)]; simp
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (show e < j by omega)]; simp

/-- The exact Newton expansion of `φ_b`. -/
lemma phi_expansion {d b u : ℕ} (hu : u ≤ d) :
    ∑ j ∈ range (d + 1), phiCoeff d b j * newton d j u = phi d b u := by
  rcases Nat.lt_or_ge b u with hbu | hub
  · rw [phi, ite_eq_right (by omega)]
    refine sum_eq_zero fun j _ => ?_
    unfold phiCoeff
    split_ifs with h
    · rw [newton_natCast hu, Nat.descFactorial_eq_zero_iff_lt.mpr
        (show d - u < j by omega)]; simp
    · simp
  · simp_rw [phiCoeff_mul_newton hu hub]
    rw [← sum_subset (range_subset_range.mpr (show d - u + 1 ≤ d + 1 by omega))
      (fun j _ hj => by rw [ite_eq_right (by simpa using hj)])]
    rw [sum_congr rfl (fun j hj => ite_eq_left (by simpa [Nat.lt_succ_iff] using hj)), ← sum_div,
      ← sum_mul]
    have hV : ∑ j ∈ range (d - u + 1), (u.choose j : ℚ) * ((b - u).choose (d - u - j) : ℚ)
        = (b.choose (d - u) : ℚ) := by
      rw [show b = u + (b - u) by omega, Nat.add_choose_eq,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      push_cast
      rw [show u + (b - u) - u = b - u by omega]
    rw [hV, phi]
    split_ifs with h
    · have hc := Nat.choose_mul_factorial_mul_factorial (show d - u ≤ b by omega)
      rw [← hc, show b - (d - u) = b + u - d by omega]
      push_cast
      have : ((b.choose (d - u)) : ℚ) ≠ 0 := by
        exact_mod_cast (Nat.choose_pos (show d - u ≤ b by omega)).ne'
      field_simp
    · rw [Nat.choose_eq_zero_of_lt (show b < d - u by omega)]; simp

lemma Cone.phi (d b : ℕ) : Cone d 0 (phi d b) :=
  (Cone.sum (range (d + 1)) (fun j => phiCoeff d b j • newton d j)
      (fun j _ => Cone.smul _ (phiCoeff_nonneg d b j) (Cone.newton' j (Nat.zero_le _)))).congr
    (fun u hu => by
      rw [Finset.sum_apply]; simp only [Pi.smul_apply, smul_eq_mul]; exact phi_expansion hu)

/-- The orientation weight of a group: `bal r (a+M-u) · bal r (a+u)`. -/
def ballotWeight (r a M u : ℕ) : ℚ := (bal r (a + M - u) : ℚ) * (bal r (a + u) : ℚ)

lemma ballotWeight_symm {r a M u : ℕ} (hu : u ≤ M) :
    ballotWeight r a M (M - u) = ballotWeight r a M u := by
  unfold ballotWeight; rw [show a + M - (M - u) = a + u by omega,
    show a + (M - u) = a + M - u by omega, mul_comm]

/-- The orientation weight of a group lies in the Newton cone. -/
theorem Cone.ballotWeight (r a M : ℕ) : Cone M 0 (ballotWeight r a M) := by
  by_cases har : r < a
  · exact Cone.zero.congr fun u _ => by
      simp [FtzGamma.ballotWeight, bal_eq_zero (show r < a + u by omega)]
  rw [not_lt] at har
  set b := r - a
  set c := r + a + M + 1
  set κ : ℚ := (2 * a + 1) * (2 * a + 2 * M + 1)
  have hcone : Cone M 0 (fun u => (4 * ((2 * r)! : ℚ) ^ 2) •
      ((xq M u + κ / 4) * (FtzGamma.phi M b u * FtzGamma.phi M c u))) :=
    Cone.smul _ (by positivity) (Cone.mul_xq_add _ (by positivity)
      (Cone.mul (Cone.phi M b) (Cone.phi M c)))
  refine hcone.congr fun u hu => ?_
  simp only [smul_eq_mul, FtzGamma.ballotWeight, FtzGamma.phi]
  rw [ite_eq_left (show u ≤ c ∧ M ≤ c + u by omega)]
  by_cases hs : u ≤ b ∧ M ≤ b + u
  · rw [ite_eq_left hs, bal_eq_balQ (show a + M - u ≤ r by omega), bal_eq_balQ (show a + u ≤ r by omega),
      balQ_eq (x := b + u - M) (y := c - u) (z := 2 * r) (by omega) (by omega) rfl,
      balQ_eq (x := b - u) (y := c + u - M) (z := 2 * r) (by omega) (by omega) rfl]
    simp only [xq, κ]
    rw [Nat.cast_sub (show u ≤ a + M by omega)]
    push_cast
    field_simp
    ring
  · rw [ite_eq_right hs]
    rcases not_and_or.mp hs with h | h
    · rw [bal_eq_zero (show r < a + u by omega)]; simp
    · rw [bal_eq_zero (show r < a + M - u by omega)]; simp

end FtzGamma
