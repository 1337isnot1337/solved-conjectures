import Conjectures.OddEquationSteps
import Conjectures.OddEquationError

namespace OddEquation
open Finset
noncomputable section

theorem count_nonneg {I : Type} [Fintype I] [DecidableEq I] {n : ℕ} (a : I → ℤ)
    {f : Fin n → ℝ} (h : ∀ j, 0 ≤ f j) : 0 ≤ count a f := by
  apply sum_nonneg
  intro x _
  split
  · exact prod_nonneg fun _ _ => h _
  · exact le_rfl

theorem count_smul (e : Law) {n : ℕ} (f : Fin n → ℝ) (t : ℝ) :
    count e.a (fun j => t*f j) = t^(e.d+1) * count e.a f := by
  unfold count
  rw [mul_sum]
  exact sum_congr rfl fun x _ => by rw [mul_ite,prod_mul_distrib,prod_const,card_univ,e.size,mul_zero]

def Steps.plus (H : Steps) (t : ℝ) (n : ℕ) (j : Fin n) := 1 + t*H.sample n j

theorem Steps.plus_nonneg (H : Steps) {t : ℝ} (ht : |t| ≤ 1) (n : ℕ) (j : Fin n) :
    0 ≤ H.plus t n j := by
  have hh : |t*H.sample n j| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht).trans (H.abs_sample _)
  unfold Steps.plus
  linarith [(abs_le.mp hh).1]

namespace Law

variable (e : Law)

def sizeCount (n : ℕ) := count e.a (fun _ : Fin n => 1)
def density (n : ℕ) := e.sizeCount n / (n:ℝ)^e.d
def freq {n : ℕ} (f : Fin n → ℝ) := count e.a f / e.sizeCount n
def pair (H : Steps) (t : ℝ) (n : ℕ) :=
  count e.a (H.plus t n) / (n:ℝ)^e.d + count e.a (H.plus (-t) n) / (n:ℝ)^e.d

theorem pair_nonneg (H : Steps) {t : ℝ} (ht : |t| ≤ 1) (n : ℕ) :
    0 ≤ e.pair H t n := by
  have h := count_nonneg e.a (H.plus_nonneg ht n)
  have k := count_nonneg e.a (H.plus_nonneg (by rwa [abs_neg] : |-t| ≤ 1) n)
  unfold pair
  positivity

theorem freq_eq {n : ℕ} (hn : 1 ≤ n) (f : Fin n → ℝ) :
    e.freq f = count e.a f / (n:ℝ)^e.d / e.density n := by
  have hp : (0:ℝ) < n^e.d := pow_pos (Nat.cast_pos.mpr hn) _
  rw [density,div_div_div_cancel_right₀ hp.ne']
  rfl

end Law

end
end OddEquation
