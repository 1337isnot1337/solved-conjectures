import Conjectures.OddEquationAvoid
import Conjectures.OddEquationSaving

/-! The class of equations and a positive rational solution. -/
namespace OddEquation
open Finset
noncomputable section

structure Law where
  I : Type
  finite : Fintype I
  dec : DecidableEq I
  a : I → ℤ
  nz : ∀ i, a i ≠ 0
  pos : ∃ i, 0 < a i
  neg : ∃ i, a i < 0
  d : ℕ
  size : Fintype.card I = d+1
  even : Even d
  lower : 2 ≤ d

attribute [instance] Law.finite Law.dec

variable {I : Type}

def RationalVec (x : I → ℝ) := ∀ i, Q (x i)

theorem rational_blend {x y : I → ℝ} (hx : RationalVec x) (hy : RationalVec y)
    {t : ℝ} (ht : Q t) : RationalVec (blend x y t) :=
  fun i => (hx i).add (ht.mul ((hy i).sub (hx i)))

theorem form_blend [Fintype I] (a : I → ℤ) (x y : I → ℝ) (t : ℝ) :
    form a (blend x y t) = form a x + t*(form a y - form a x) := by
  unfold form
  rw [← sum_sub_distrib,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by rw [blend];ring

theorem rational_dir (x : ℝ) : Q (dir x) := Q.one.ite Q.one.neg

namespace Law
variable (e : Law)

theorem nonzero (i : e.I) : (e.a i:ℝ) ≠ 0 := by exact_mod_cast e.nz i

theorem card_pos : 0 < Fintype.card e.I := by rw [e.size];omega

theorem erase_card (m : e.I) : (univ.erase m).card = e.d := by
  rw [card_erase_of_mem (mem_univ m),card_univ,e.size];omega

theorem off_nonempty (m : e.I) : (univ.erase m).Nonempty :=
  Finset.card_pos.mp (by rw [e.erase_card];exact lt_of_lt_of_le (by decide) e.lower)

theorem pos_vector :
    ∃ x : e.I → ℝ, (RationalVec x ∧ form e.a x = 0) ∧ ∀ i, 0 < x i := by
  let S := ∑ i, |(e.a i:ℝ)|
  let T := ∑ i, (e.a i:ℝ)
  have hl : T < S := by
    obtain ⟨i,hi⟩ := e.neg
    have h : (e.a i:ℝ) < 0 := by exact_mod_cast hi
    exact sum_lt_sum (fun j _ => le_abs_self _) ⟨i,mem_univ _,h.trans_le (abs_nonneg _)⟩
  have hu : -T < S := by
    obtain ⟨i,hi⟩ := e.pos
    have h : 0 < (e.a i:ℝ) := by exact_mod_cast hi
    rw [show -T = ∑ j, -(e.a j:ℝ) from (sum_neg_distrib _).symm]
    exact sum_lt_sum (fun j _ => neg_le_abs _)
      ⟨i,mem_univ _,(neg_neg_of_pos h).trans_le (abs_nonneg _)⟩
  have hS : Q S := Q.sum fun i => (Q.int _).abs
  have hT : Q T := Q.sum fun i => Q.int _
  refine ⟨fun i => S-dir (e.a i)*T,⟨fun i =>
    hS.sub ((rational_dir _).mul hT),?_⟩,fun i => ?_⟩
  · have hh (i : e.I) :
        (e.a i:ℝ) * (S-dir (e.a i)*T) = (e.a i:ℝ)*S - |(e.a i:ℝ)| * T := by
      rw [mul_sub,← mul_assoc (e.a i:ℝ),mul_comm (e.a i:ℝ) (dir _),dir_apply]
    simp only [form,hh,sum_sub_distrib,← sum_mul]
    exact sub_eq_zero.mpr (mul_comm T S)
  · simp only [dir]; split <;> linarith

end Law
end
end OddEquation
