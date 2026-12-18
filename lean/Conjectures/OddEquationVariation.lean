import Conjectures.OddEquationGain

/-! Finite sums and products of varying weights change by at most a
constant times the size of a perturbation. -/
namespace OddEquation
open Finset
noncomputable section

def Variation (f : ℝ → ℝ) (a : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ t, 0 < t → t ≤ 1 → |f t-a| ≤ C*t

namespace Variation
variable {f g : ℝ → ℝ} {a b : ℝ}

theorem const (a : ℝ) : Variation (fun _ => a) a := ⟨0,le_rfl,by simp⟩

theorem id : Variation (fun t => t) 0 :=
  ⟨1,one_pos.le,fun t ht _ => by simp [abs_of_pos ht]⟩

theorem add (u : Variation f a) (v : Variation g b) :
    Variation (fun t => f t + g t) (a+b) := by
  obtain ⟨C,hC,h⟩ := u
  obtain ⟨D,hD,k⟩ := v
  refine ⟨C+D,by positivity,fun t ht ht' => ?_⟩
  rw [add_sub_add_comm,add_mul]
  exact (abs_add_le _ _).trans (add_le_add (h t ht ht') (k t ht ht'))

theorem mul (u : Variation f a) (v : Variation g b) :
    Variation (fun t => f t * g t) (a*b) := by
  obtain ⟨C,hC,h⟩ := u
  obtain ⟨D,hD,k⟩ := v
  refine ⟨(C+|a|) * D + C* |b|,by positivity,fun t ht ht' => ?_⟩
  have hb : |f t| ≤ C + |a| := by
    calc
      _ ≤ |f t-a| + |a| := by simpa using abs_sub_le (f t) a 0
      _ ≤ _ := by linarith [h t ht ht',mul_le_of_le_one_right hC ht']
  rw [show f t * g t - a*b = f t*(g t-b) + (f t-a)*b by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,add_mul,mul_assoc,mul_right_comm C]
  exact add_le_add (mul_le_mul hb (k t ht ht') (abs_nonneg _) (by positivity))
    (mul_le_mul_of_nonneg_right (h t ht ht') (abs_nonneg _))

theorem neg (h : Variation f a) : Variation (fun t => -f t) (-a) := by
  simpa using (const (-1)).mul h

theorem pos (h : Variation f a) (ha : 0 < a) : Near (fun t => 0 < f t) := by
  obtain ⟨C,_,h⟩ := h
  have h1 : Near (fun t => t ≤ 1 ∧ 0 < t) := ⟨1,one_pos,fun _ ht hu => ⟨hu.le,ht⟩⟩
  exact (h1.and (Near.pos ha (-C))).mono fun t ⟨⟨ht,hu⟩,hx⟩ => by
    linarith [neg_le_abs (f t-a),h t hu ht]

theorem sum {I : Type} {f : I → ℝ → ℝ} {a : I → ℝ}
    (s : Finset I) (h : ∀ i, Variation (f i) (a i)) :
    Variation (fun t => ∑ i ∈ s, f i t) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 0
  | @insert i s hi ih => simp only [sum_insert hi];exact (h i).add ih

theorem prod {I : Type} {f : I → ℝ → ℝ} {a : I → ℝ}
    (s : Finset I) (h : ∀ i, Variation (f i) (a i)) :
    Variation (fun t => ∏ i ∈ s, f i t) (∏ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 1
  | @insert i s hi ih => simp only [prod_insert hi];exact (h i).mul ih

end Variation
end
end OddEquation
