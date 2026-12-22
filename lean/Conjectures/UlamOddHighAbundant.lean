import Conjectures.UlamOddHighSetup

/-! A source with no size-zero sunflower is covered by a short vertex list. The vertex bound excludes that possibility and completes the classification. -/

namespace Ulam.Odd.High
open Finset Filter
open scoped Classical
noncomputable section

open Ulam.Duo Real
variable {n m d r j k i h b : ℕ} {A B J : System (Fin n)}
  {S T I U : Finset (Fin n)} {x : Fin n} {t z C N : ℝ}

open Align
variable (s : Level d n t)
include s

theorem Level.zero (a : Uniform (arity d) A) (pos : 0 < A.card)
    (low : h ≤ height n t)
    (cap : ∀ x, (degree A x:ℝ)*t^(2*d) ≤ 4*(arity d:ℝ)*A.card*(Real.log n)^2) :
    0 ∈ sizes A (arity d) h := by
  by_contra miss
  have ar : 0 < arity d := by unfold arity; omega
  obtain ⟨P,lim,_,get⟩ := missing (T:=∅) (h:=h) a (by simp [ar])
    (fun m => miss (mem_sizes.mpr ⟨ar,∅,rfl,m⟩))
  have u := charge A ∅ _ get
  rw [← around_card,around_empty] at u
  have c := (Nat.cast_le (α:=ℝ)).mpr u
  rw [Nat.cast_sum] at c
  have bound : (P.card:ℝ) ≤ arity d * (height n t:ℝ) := by
    exact_mod_cast lim.trans (Nat.mul_le_mul_left _ low)
  have ht := s.pt
  have bad : (A.card:ℝ)*t^(2*d) ≤ A.card*(4*(arity d:ℝ)^2*height n t*(Real.log n)^2) := calc
    _ ≤ (∑ x ∈ P, (codegree A (insert x ∅):ℝ))*t^(2*d) :=
      mul_le_mul_of_nonneg_right c (by positivity)
    _ ≤ ∑ _ ∈ P, 4*(arity d:ℝ)*A.card*(Real.log n)^2 := by
      rw [sum_mul]
      exact sum_le_sum (fun x _ => by rw [show insert x (∅ : Finset (Fin n)) = {x} from rfl,single]; exact cap x)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right bound (by positivity)).trans_eq (by ring)
  exact bad.not_gt (mul_lt_mul_of_pos_left s.light (by positivity))

theorem Level.shape (a : Uniform (arity d) A) (b : Uniform (arity d) B)
    (pos : 0 < A.card) (mass : (n:ℝ)^d*t^(d+1) = A.card)
    (no : ¬ Hit A B h) (ph : 0 < h) (low : h ≤ height n t)
    (cap : ∀ x, (degree A x:ℝ)*t^(2*d) ≤ 4*(arity d:ℝ)*A.card*(Real.log n)^2)
    (v : ∃ x, A.card*(Real.log n)^(d+2)/t < degree B x) :
    sizes A (arity d) h = range d ∧ ∀ i < d, i ∉ sizes B (arity d) h := by
  obtain ⟨x,big⟩ := v
  apply classify s.hd a b no ph ((Nat.mul_le_mul_left _ low).trans s.room)
    (s.zero a pos low cap) _ x
  · exact_mod_cast (s.expensive mass low).trans big
  exact lt_of_le_of_lt (by gcongr; omega) (s.full mass)

end
end Ulam.Odd.High
