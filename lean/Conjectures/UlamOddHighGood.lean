import Conjectures.UlamOddHighTrim

/-! After retaining any half of the source, one d-set has the required capped row weight. The row choices come from its link cover in the original system. -/

namespace Ulam.Odd.High
open Finset Filter
open scoped Classical
noncomputable section

open Ulam.Duo Real
variable {n m d r j k i h b : ℕ} {A B J : System (Fin n)}
  {S T I U : Finset (Fin n)} {x : Fin n} {t z C N : ℝ}

theorem good (a : Uniform (arity d) A) (mass : (n:ℝ)^d*t^(d+1) = A.card)
    (pt : 0 < t) (pn : 0 < n) (limit : 4*((rules (arity d):ℝ)+1) ≤ C)
    (miss : d ∉ sizes A (arity d) h) (sub : B ⊆ A) (many : A.card ≤ 2*B.card) :
    ∃ S : Finset (Fin n), S.card = d ∧ ∃ P : Finset (Fin n), P.card ≤ arity d*h ∧
      t^(d+1) ≤ C * weight (around B S) P d t := by
  have c1 : 1 ≤ C := by linarith [Nat.cast_nonneg (α:=ℝ) (rules (arity d))]
  have pc := zero_lt_one.trans_le c1
  by_contra! bad
  have u : Uniform (arity d) B := fun e he => a e (sub he)
  have ub : (B.card:ℝ) ≤ rules (arity d)*(n:ℝ)^d*(t/C)^(d+1) + (n:ℝ)^d*(t^(d+1)/C) := by
    apply trim u pt pc
    intro S len
    have lo : d < arity d := by unfold arity; omega
    obtain ⟨P,l,sep,get⟩ := missing (T:=S) (h:=h) a (len.trans_lt lo)
      (fun petals => miss (mem_sizes.mpr ⟨lo,S,len,petals⟩))
    refine ⟨P,sep,fun e he => get e (sub he),?_⟩
    rw [le_div_iff₀ pc,mul_comm]
    exact (bad S len P l).le
  have top : (B.card:ℝ)*C ≤ ((rules (arity d):ℝ)+1) * A.card := by
    have cmp : (t/C)^(d+1) ≤ t^(d+1)/C := by
      rw [div_pow]
      exact div_le_div_of_nonneg_left (by positivity) pc (le_self_pow₀ c1 (by omega))
    rw [← le_div_iff₀ pc]
    exact ub.trans ((add_le_add_left
      (mul_le_mul_of_nonneg_left cmp (by positivity : 0 ≤ (rules (arity d):ℝ)*(n:ℝ)^d)) _).trans_eq
      (by rw [← mass]; ring))
  have low : (A.card:ℝ) ≤ 2*B.card := by exact_mod_cast many
  have pos : (0:ℝ) < A.card := by rw [← mass]; positivity
  have bd := mul_le_mul_of_nonneg_left limit (Nat.cast_nonneg (α:=ℝ) B.card)
  linarith only [top,bd,mul_le_mul_of_nonneg_left low
    (show 0 ≤ (rules (arity d):ℝ)+1 by positivity),
    mul_pos (show 0 < (rules (arity d):ℝ)+1 by positivity) pos]

end
end Ulam.Odd.High
