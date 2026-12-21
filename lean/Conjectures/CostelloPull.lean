import Conjectures.CostelloEmbedding
import Conjectures.CostelloRounding

namespace Costello
open Finset
noncomputable section

open scoped Classical
variable {I : Type} [Fintype I] [DecidableEq I] {n m : ℕ} {a : I → ℤ}

def denom (a : I → ℤ) (n : ℕ) := (ringSize a n:ℝ)^(Fintype.card I-1)

omit [DecidableEq I] in
theorem denom_pos (a : I → ℤ) (n : ℕ) : 0 < denom a n :=
  pow_pos (Nat.cast_pos.mpr (NeZero.pos _)) _

theorem pull_sum (a : I → ℤ) {f : ZMod (ringSize a n) → ℝ}
    (hf : ∀ x, ¬ Inside (scale a) x → f x = 0) :
    (∑ x : I → ZMod (ringSize a n), if linear a x = 0 then ∏ i, f (x i) else 0) =
      OddEquation.count a (f ∘ enc a) := by
  symm
  have hi : Function.Injective (fun x : I → Fin n => enc a ∘ x) :=
    fun _ _ h => funext fun i => enc_inj a (congrFun h i)
  refine Fintype.sum_of_injective _ hi _ _ ?_ ?_
  · intro x hx
    have hh : ∃ i, ¬ Inside (scale a) (x i) := by
      by_contra! h
      choose j hj using fun i => enc_onto a (h i)
      exact hx ⟨j,funext hj⟩
    obtain ⟨i,hi'⟩ := hh
    split
    · exact prod_eq_zero (mem_univ i) (hf _ hi')
    · rfl
  · intro x
    simp only [enc_zero,Function.comp_apply]

theorem pull_mono (ha : Rich a) {f : ZMod (ringSize a n) → ℝ}
    (hf : ∀ x, ¬ Inside (scale a) x → f x = 0) :
    mono a f = OddEquation.count a (f ∘ enc a) / denom a n := by
  simp only [mono,form,pull_sum a hf,denom]
  have hh : Fintype.card I = Fintype.card I-1+1 := by have := ha.size;omega
  conv_lhs => rw [hh,pow_succ]
  have hp : (ringSize a n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  rw [mul_div_mul_right _ _ hp]

theorem pull_mask (ha : Rich a) (n : ℕ) :
    mono a (mask (q:=ringSize a n) (scale a)) = (total a n:ℝ) / denom a n := by
  rw [pull_mono (n:=n) (f:=mask (scale a)) ha (fun x hx => by simp [mask,hx])]
  congr 1
  simp only [OddEquation.count,Function.comp_apply,mask,inside_enc,ite_true,
    prod_const_one,← sum_filter,solutions,total,sum_const,nsmul_eq_mul,mul_one]

end
end Costello
