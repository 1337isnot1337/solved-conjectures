import Conjectures.OddEquationDistinct
import Mathlib.Algebra.BigOperators.Field

/-! A rational point in the relative interior of a top face of the slice. -/
namespace OddEquation.Law
open Finset
noncomputable section
variable (e : Law)

theorem solution :
    ∃ m : e.I, ∃ y : {i : e.I // i ≠ m} → ℝ,
      (∀ j, Q (y j)) ∧ (∀ j, 0 < y j ∧ y j < 1) ∧
      ∑ j, e.a j.val * y j = -(e.a m:ℝ) := by
  obtain ⟨x,⟨hx,hf⟩,hp,hd⟩ := e.distinct_vector
  obtain ⟨m,_,hm⟩ := exists_max_image univ x (univ_nonempty_iff.mpr
    (Fintype.card_pos_iff.mp e.card_pos))
  refine ⟨m,fun j => x j.val/x m,fun j => (hx _).div (hx _),fun j =>
    ⟨div_pos (hp _) (hp _),(div_lt_one (hp _)).mpr
      ((hm _ (mem_univ _)).lt_of_ne (fun he => j.property (hd he)))⟩,?_⟩
  have hs : ∑ j : {i : e.I // i ≠ m}, e.a j.val * x j.val = -(e.a m:ℝ) * x m := by
    unfold form at hf
    rw [← add_sum_erase _ _ (mem_univ m),
      sum_subtype (p:=fun i => i ≠ m) _ (fun i => by simp)] at hf
    linarith
  simp_rw [← mul_div_assoc]
  rw [← sum_div,hs,mul_div_cancel_right₀ _ (hp m).ne']

def pivot : e.I := e.solution.choose
abbrev Label := {i : e.I // i ≠ e.pivot}

theorem label_card : Fintype.card e.Label = e.d := by
  rw [Fintype.card_subtype]
  have h : (univ.filter (fun i => i ≠ e.pivot)) = univ.erase e.pivot := by ext; simp
  rw [h,e.erase_card]

instance labels : Nonempty e.Label := Fintype.card_pos_iff.mp
  (by rw [e.label_card];exact lt_of_lt_of_le (by decide) e.lower)

def first : e.Label := Classical.choice e.labels

def eps (j : e.Label) : ℝ := if j = e.first then -1 else 1

theorem eps_prod : ∏ j, e.eps j = -1 := by
  classical
  simp [eps]

def normal (j : e.Label) : ℝ := e.a j.val
theorem normal_ne (j : e.Label) : e.normal j ≠ 0 := e.nonzero _

def origin : e.Label → ℝ := e.solution.choose_spec.choose

theorem origin_Q (j : e.Label) : Q (e.origin j) := e.solution.choose_spec.choose_spec.1 _
theorem origin_in (j : e.Label) : 0 < e.origin j ∧ e.origin j < 1 :=
  e.solution.choose_spec.choose_spec.2.1 _
theorem origin_form : ∑ j, e.normal j * e.origin j = -(e.a e.pivot:ℝ) :=
  e.solution.choose_spec.choose_spec.2.2

end
end OddEquation.Law
