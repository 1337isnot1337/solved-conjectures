import Conjectures.CostelloMixture

namespace Costello
open Finset
noncomputable section

open scoped Classical
variable {I : Type} [Fintype I] [DecidableEq I] {n m : ℕ} {a : I → ℤ}

def red (χ : Fin n → Bool) (j : Fin n) : ℝ := if χ j then 1 else 0

theorem red_ok (χ : Fin n → Bool) : weights (red χ) :=
  fun j => by unfold red;split <;> simp

omit [Fintype I] [DecidableEq I] in
theorem plain_iff (χ : Fin n → Bool) (x : I → Fin n) :
    plain χ x ↔ (∀ i, χ (x i) = true) ∨ (∀ i, χ (x i) = false) := by
  constructor
  · intro h
    by_cases he : ∃ i, χ (x i) = true
    · obtain ⟨i,hi⟩ := he;exact Or.inl fun j => (h j i).trans hi
    · exact Or.inr fun i => Bool.eq_false_iff.mpr fun hi => he ⟨i,hi⟩
  · rintro (h|h) i j <;> rw [h,h]

omit [DecidableEq I] in
theorem red_eval (χ : Fin n → Bool) (x : I → Fin n) :
    singleColor (red χ) x = if ∀ i, χ (x i) = true then 1 else 0 := by
  split
  · rename_i h;exact prod_eq_one fun i _ => by simp [red,h]
  · rename_i h;push Not at h
    obtain ⟨i,hi⟩ := h
    exact prod_eq_zero (mem_univ i) (by simp [red,hi])

omit [DecidableEq I] in
theorem blue_eval (χ : Fin n → Bool) (x : I → Fin n) :
    singleColor (other (red χ)) x = if ∀ i, χ (x i) = false then 1 else 0 := by
  split
  · rename_i h;exact prod_eq_one fun i _ => by simp [other,red,h]
  · rename_i h;push Not at h
    obtain ⟨i,hi⟩ := h
    exact prod_eq_zero (mem_univ i) (by simp [other,red,hi])

omit [DecidableEq I] in
theorem both_eval [Nonempty I] (χ : Fin n → Bool) (x : I → Fin n) :
    bothAt (red χ) x = if plain χ x then 1 else 0 := by
  rw [bothAt,red_eval,blue_eval]
  simp only [plain_iff]
  obtain ⟨i⟩ := ‹Nonempty I›
  split_ifs <;> simp_all
  grind

theorem extend_binary {f : Fin n → ℝ} (hf : weights f) (a : I → ℤ) (s : Finset (Fin n)) :
    ∃ g, weights g ∧ (∀ i ∈ s, g i = 0 ∨ g i = 1) ∧
      injectiveCount a g ≤ injectiveCount a f := by
  induction s using Finset.induction_on with
  | empty => exact ⟨f,hf,by simp,le_rfl⟩
  | @insert i s hi ih =>
    obtain ⟨g,hg,hfix,hc⟩ := ih
    obtain ⟨u,hu,hb⟩ := round_choice a hg i
    refine ⟨Function.update g i u,fun j => ?_,fun j hj => ?_,hb.trans hc⟩
    · by_cases h : j = i
      · rw [h,Function.update_self];rcases hu with rfl|rfl <;> simp
      · rw [Function.update_of_ne h];exact hg _
    · rcases mem_insert.mp hj with rfl|hj
      · rwa [Function.update_self]
      · rw [Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ hj))]
        exact hfix _ hj

theorem exact_choice {f : Fin n → ℝ} (hf : weights f) (a : I → ℤ) :
    ∃ χ : Fin n → Bool, injectiveCount a (red χ) ≤ injectiveCount a f := by
  obtain ⟨g,_,h,hc⟩ := extend_binary hf a univ
  let χ := fun j => decide (g j = 1)
  have he : red χ = g := by
    funext j
    rcases h j (mem_univ _) with hh|hh <;> simp [red,χ,hh]
  exact ⟨χ,by rw [he];exact hc⟩

end
end Costello
