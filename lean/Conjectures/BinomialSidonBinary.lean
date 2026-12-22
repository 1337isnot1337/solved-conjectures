import Conjectures.BinomialSidonBlocks
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FinCases

/-! Starting the induction without a logarithmic loss at arity two. -/

namespace BinomialSidon

variable {a p L : ℕ}

def binary (a p : ℕ) : Fin 2 → ℕ := next a p (fun _ : Fin 1 => 1)

theorem pair_eval (x : Fin 2 → ℕ) :
    form (binary a p) x = a * x 0 + p * x 1 := by
  rw [binary,form_next]
  simp [form]

private def evenDigits (x : Fin L → Fin p) := block (p^2) (fun i => (x i).val)

private theorem pair_unique (hp : 1 < p) (cop : p.Coprime a) (x y z w : Fin L → Fin p)
    (eq : a * evenDigits x + p * evenDigits y = a * evenDigits z + p * evenDigits w) :
    x = z ∧ y = w := by
  induction L with
  | zero => exact ⟨Subsingleton.elim _ _,Subsingleton.elim _ _⟩
  | succ L ih =>
    have pp : 0 < p := by omega
    have ex (x : Fin (L+1) → Fin p) :
        evenDigits x = (x 0).val + p^2 * evenDigits (fun i => x i.succ) := block_succ _
    have tail (x y : Fin (L+1) → Fin p) :
        a * evenDigits x + p * evenDigits y = a * (x 0).val +
          p * ((y 0).val + p * (a * evenDigits (fun i => x i.succ) +
            p * evenDigits (fun i => y i.succ))) := by
      rw [ex x,ex y]
      ring
    rw [tail,tail] at eq
    have units := congrArg (· % p) eq
    simp only [Nat.add_mul_mod_self_left] at units
    have hx : x 0 = z 0 := by
      have same := Nat.ModEq.cancel_left_of_coprime cop units
      exact Fin.ext (by simpa only [Nat.ModEq,Nat.mod_eq_of_lt (x 0).isLt,
        Nat.mod_eq_of_lt (z 0).isLt] using same)
    rw [hx] at eq
    have more := Nat.eq_of_mul_eq_mul_left pp (Nat.add_left_cancel eq)
    obtain ⟨hy,he⟩ := separate pp (y 0).isLt (w 0).isLt more
    obtain ⟨tx,ty⟩ := ih _ _ _ _ he
    exact ⟨funext fun i => Fin.cases hx (fun j => congrFun tx j) i,
      funext fun i => Fin.cases (Fin.ext hy) (fun j => congrFun ty j) i⟩

theorem binary_code {s : ℕ} (hp : 1 < p) (cop : p.Coprime a) (b : s ≤ p^L) :
    Code (binary a p) s ((p^2)^L) := by
  have bound (x : Fin L → Fin p) : evenDigits x < (p^2)^L := by
    apply block_lt
    intro i
    exact (x i).isLt.trans_le (by nlinarith)
  refine code_of_embedding (by simpa using b) bound ?_
  intro x y eq
  rw [pair_eval,pair_eval] at eq
  obtain ⟨h0,h1⟩ := pair_unique hp cop (x 0) (x 1) (y 0) (y 1) eq
  funext i
  fin_cases i
  · exact h0
  · exact h1

theorem rounding (hp : 1 < p) (n : ℕ) : p ^ Nat.clog p (2^n) ≤ 2^(p+n) := by
  have pp : p ≤ 2^p := (Nat.lt_two_pow_self).le
  rw [pow_add]
  cases hl : Nat.clog p (2^n) with
  | zero =>
    rw [pow_zero]
    exact Nat.succ_le_of_lt (by positivity)
  | succ l =>
    have low := (Nat.lt_clog_iff_pow_lt hp (y := l) (x := 2^n)).mp (by omega)
    rw [pow_succ']
    exact Nat.mul_le_mul pp low.le

def Efficient {h : ℕ} (c : Fin h → ℕ) :=
  ∃ K : ℕ, ∀ n : ℕ, 1 ≤ n →
    Code c (2^(n^(h-1))) (2^(h*n^(h-1) + K*n^(h-2)))

theorem binary_efficient (hp : 1 < p) (cop : p.Coprime a) : Efficient (binary a p) := by
  refine ⟨2*p,fun n _ => ?_⟩
  simp only [Nat.reduceSub,pow_one,pow_zero,mul_one]
  refine enlarge (binary_code hp cop (Nat.le_pow_clog hp (2^n))) ?_
  rw [← pow_mul,mul_comm 2 (Nat.clog p (2^n)),pow_mul]
  calc
    _ ≤ (2^(p+n))^2 := Nat.pow_le_pow_left (rounding hp n) 2
    _ = _ := by rw [← pow_mul]; congr 1; ring

end BinomialSidon
