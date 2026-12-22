import Conjectures.UlamOddAvailable

namespace Ulam.Odd
open Finset Function Real Filter
open scoped Classical
noncomputable section

variable {n m d r q h : ℕ} {V : Type} {H : Fin 2 → System V} {A B F : System V}

open Duo
variable [DecidableEq V] [Fintype V]

omit [Fintype V] in
theorem single (A : System V) (x : V) : codegree A {x} = degree A x := by
  simp [codegree,degree]

theorem degree_cost (a : Uniform (arity d) A) (b : Uniform (arity d) B)
    (no : ¬ Hit A B h) (zero : 0 ∉ sizes B (arity d) h) (x : V) :
    degree A x * B.card ≤ arity d * h^2 * (Fintype.card V)^(2*d) := by
  have l : (∅ : Finset V).card < arity d := by simp [arity]
  obtain ⟨C,len,_,get⟩ := missing (T := ∅) (h := h) b l (fun f =>
    zero (mem_sizes.mpr ⟨by simp [arity],∅,rfl,f⟩))
  have ch := charge B ∅ C get
  rw [← around_card,around_empty] at ch
  calc
    _ ≤ ∑ y ∈ C, degree A x * codegree B {y} := by
      rw [← mul_sum]
      exact Nat.mul_le_mul_left _ ch
    _ ≤ ∑ _ ∈ C, h * (Fintype.card V)^(2*d) := by
      apply sum_le_sum
      intro y _
      have e := product (T := {x}) (U := {y}) a b (by simp) no
      simpa [single,arity] using e
    _ ≤ _ := by
      rw [sum_const,smul_eq_mul]
      exact (Nat.mul_le_mul_right _ len).trans (by ring_nf; exact le_rfl)

theorem degree_bound {A B : System (Fin n)} {t : ℝ} (hn : 0 < n) (hm : 0 < m)
    (a : Uniform (arity d) A) (b : Uniform (arity d) B) (cnt : B.card = m)
    (e : t = scale d n m) (cap : (h:ℝ) ≤ 2*t*log n)
    (no : ¬ Hit A B h) (zero : 0 ∉ sizes B (arity d) h) (x : Fin n) :
    (degree A x:ℝ) * t^(2*d) ≤ 4*(arity d:ℝ)*m*(log n)^2 := by
  have u := degree_cost a b no zero x
  rw [Fintype.card_fin,cnt] at u
  have z : (degree A x:ℝ) * m ≤ arity d * (h:ℝ)^2 * (n:ℝ)^(2*d) := by exact_mod_cast u
  have p : (n:ℝ)^d * t^(d+1) = m := by rw [e,scale_pow hn]
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < m by positivity)
  calc
    _ = degree A x * (m:ℝ) * t^(2*d) := by ring
    _ ≤ (arity d:ℝ)*(2*t*log n)^2 * (n:ℝ)^(2*d) * t^(2*d) := by
      have pt : 0 < t := e.symm ▸ scale_pos hn hm d
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact z.trans (by gcongr)
    _ = _ := by
      rw [← p,pow_succ,mul_comm 2 d,pow_mul,pow_mul]
      ring

end
end Ulam.Odd
