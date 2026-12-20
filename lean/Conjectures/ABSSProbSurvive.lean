import Conjectures.ABSSProbUnion
import Conjectures.ABSSProbIndep

namespace ABSS
open Finset Real
open scoped Classical
noncomputable section

variable {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] {p : V → S → ℝ}
variable {I : Type} {T : Finset I} {c : I → ℝ} {kill : I → V → S → Prop}

theorem law_all (p : V → S → ℝ) (E : V → S → Prop) :
    chance (law p) (fun ω => ∀ z, E z (ω z)) = ∏ z, chance (p z) (E z) := by
  simp only [chance_eq]
  rw [← law_product p (fun z s => if E z s then 1 else 0)]
  congr 1
  funext ω
  by_cases h : ∀ z, E z (ω z)
  · simp [h]
  rw [ite_eq_right h]
  obtain ⟨z,hz⟩ := not_forall.mp h
  exact (prod_eq_zero (mem_univ z) (ite_eq_right hz)).symm

def survive (T : Finset I) (c : I → ℝ) (kill : I → V → S → Prop) (ω : V → S) : ℝ :=
  ∑ i ∈ T, if ∀ z, ¬kill i z (ω z) then c i else 0

theorem survive_mean (hs : ∀ z, ∑ s, p z s = 1) (T : Finset I) (c : I → ℝ)
    (kill : I → V → S → Prop) :
    avg (law p) (survive T c kill) = ∑ i ∈ T, c i * ∏ z, (1 - chance (p z) (kill i z)) := by
  unfold survive
  rw [avg_sum (law p) T (fun i ω => if ∀ z, ¬kill i z (ω z) then c i else 0)]
  refine sum_congr rfl fun i _ => ?_
  refine Eq.trans ?_ ((avg_indicator (law p) (fun ω => ∀ z, ¬kill i z (ω z)) (c i)).trans ?_)
  · congr 1
    funext ω
    by_cases e : ∀ z, ¬kill i z (ω z) <;> simp [e]
  rw [law_all p (fun z s => ¬kill i z s)]
  exact congrArg (c i * ·) (prod_congr rfl fun z _ => chance_not (hs z) _)

end
end ABSS
