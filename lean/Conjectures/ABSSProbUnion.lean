import Conjectures.ABSSProbMean

namespace ABSS
open Finset Real
open scoped Classical
noncomputable section

variable {Ω : Type} [Fintype Ω] {p : Ω → ℝ}

theorem chance_nonneg (hp : ∀ i, 0 ≤ p i) (E : Ω → Prop) :
    0 ≤ chance p E := sum_nonneg fun i _ => hp i

theorem chance_le_one (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) (E : Ω → Prop) :
    chance p E ≤ 1 := by
  rw [chance_eq]
  refine (avg_mono hp (g:=fun _ => 1) ?_).trans_eq (avg_const hs 1)
  intro i
  split <;> simp

theorem chance_mono (hp : ∀ i, 0 ≤ p i) {E F : Ω → Prop} (sub : ∀ i, E i → F i) :
    chance p E ≤ chance p F := by
  rw [chance_eq,chance_eq]
  refine avg_mono hp fun i => ?_
  by_cases h : E i
  · simp [h,sub i h]
  simp only [h,ite_false]
  split <;> simp

theorem chance_not (hs : ∑ i, p i = 1) (E : Ω → Prop) :
    chance p (fun i => ¬ E i) = 1 - chance p E := by
  rw [chance_eq,chance_eq,← avg_const hs 1,← avg_sub]
  congr 1
  funext i
  by_cases h : E i <;> simp [h,avg_const hs]

theorem chance_or (hp : ∀ i, 0 ≤ p i) (E F : Ω → Prop) :
    chance p (fun i => E i ∨ F i) ≤ chance p E + chance p F := by
  rw [chance_eq,chance_eq,chance_eq,← avg_add]
  refine avg_mono hp fun i => ?_
  by_cases h : E i <;> by_cases k : F i <;> simp [h,k]

theorem chance_exists {I : Type} (hp : ∀ i, 0 ≤ p i) (T : Finset I) (E : I → Ω → Prop) :
    chance p (fun ω => ∃ i ∈ T, E i ω) ≤ ∑ i ∈ T, chance p (E i) := by
  simp only [chance_eq]
  rw [← avg_sum p T (fun i ω => if E i ω then 1 else 0)]
  refine avg_mono hp fun ω => ?_
  split
  · next h =>
      obtain ⟨i, hi, e⟩ := h
      have l := single_le_sum (f:=fun j => if E j ω then (1:ℝ) else 0)
        (fun j _ => by split <;> simp) hi
      simpa only [e,ite_true] using l
  · exact sum_nonneg fun _ _ => by split <;> simp

end
end ABSS
