import Conjectures.EightCycleQuadTape
import Conjectures.PCFProbUnion

namespace EightCycle.Quad
open Finset PCF
open scoped Classical
noncomputable section

theorem union_le {Ω ι : Type} [Fintype Ω] {U : Finset ι} {m : ℕ}
    (hu : U.card ≤ m) {q : ℝ} (hq : 0 ≤ q) {E : ι → Ω → Prop}
    (h : ∀ i ∈ U, prob (E i) ≤ q) :
    prob (fun w => ∃ i ∈ U, E i w) ≤ (m:ℝ)*q := by
  refine (prob_exists U E).trans ((sum_le_sum h).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hu) hq

theorem patterns {A : Type} [Fintype A] {s k n : ℕ}
    (hs : s ≤ k) (hn : Fintype.card A ≤ n) (hp : 1 ≤ n) :
    (powersetCard s (univ : Finset A)).card ≤ n^k := by
  rw [card_powersetCard,card_univ]
  exact (Nat.choose_le_pow _ _).trans
    ((Nat.pow_le_pow_left hn _).trans (Nat.pow_le_pow_right hp hs))

theorem scale_cost {a b : ℕ} (h : a+4 ≤ b) :
    (2:ℝ)^a * (1/2:ℝ)^b ≤ 1/16 := by
  rw [div_pow,one_pow,← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by norm_num),
    one_mul,show (16:ℝ) = 2^4 by norm_num,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) h

theorem grid_cost (k : ℕ) (hk : 4 ≤ k) :
    (↑((2^(k/8))^k : ℕ):ℝ) * ((↑((2^(k/8))^k : ℕ):ℝ) * (1/2:ℝ)^(k^2)) ≤ 1/16 := by
  simp only [Nat.cast_pow,Nat.cast_ofNat,← pow_mul,← mul_assoc,← pow_add]
  apply scale_cost
  nlinarith [Nat.div_mul_le_self k 8]

theorem rows_cost (h k : ℕ) (hk : 4 ≤ k) :
    (↑(2^(k/8):ℕ):ℝ) * ((↑(2^(k/8):ℕ):ℝ) * ((↑(2^k:ℕ):ℝ) *
      ((↑((2^(k/8))^k:ℕ):ℝ) * ((↑(2^h:ℕ):ℝ) * (1/2:ℝ)^(4*h+4*k^2))))) ≤ 1/16 := by
  simp only [Nat.cast_pow,Nat.cast_ofNat,← pow_mul,← mul_assoc,← pow_add]
  apply scale_cost
  nlinarith [Nat.div_mul_le_self k 8]

end
end EightCycle.Quad
