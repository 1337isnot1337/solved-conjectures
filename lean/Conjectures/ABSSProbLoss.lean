import Conjectures.ABSSProbSurvive
import Conjectures.ABSSProbMarkov

namespace ABSS
open Finset Real
open scoped Classical
noncomputable section

variable {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] {p : V → S → ℝ}
variable {I : Type} {T : Finset I} {c : I → ℝ} {kill : I → V → S → Prop}

def damage (T : Finset I) (c : I → ℝ) (kill : I → V → S → Prop) (z : V) (s : S) : ℝ :=
  ∑ i ∈ T, if kill i z s then c i else 0

omit [DecidableEq V] in
theorem damage_total (p : V → S → ℝ) (T : Finset I) (c : I → ℝ) (kill : I → V → S → Prop) :
    ∑ z, avg (p z) (damage T c kill z) = ∑ i ∈ T, c i * ∑ z, chance (p z) (kill i z) := by
  unfold damage
  simp only [mul_sum]
  rw [sum_comm (s:=T)]
  refine sum_congr rfl fun z _ => ?_
  rw [avg_sum _ T (fun i s => if kill i z s then c i else 0)]
  exact sum_congr rfl fun i _ => avg_indicator _ _ _

omit [DecidableEq V] [Fintype S] in
theorem survive_envelope (hc : ∀ i ∈ T, 0 ≤ c i) (kill : I → V → S → Prop) :
    Envelope (damage T c kill) (survive T c kill) := by
  intro z x y same
  unfold damage survive
  rw [← sum_sub_distrib]
  refine sum_le_sum fun i hi => ?_
  have hx : 0 ≤ (if ∀ j, ¬kill i j (y j) then c i else 0) := by
    split
    · exact hc i hi
    · exact le_rfl
  by_cases hz : kill i z (y z)
  · rw [ite_eq_left hz]
    refine (sub_le_self _ hx).trans ?_
    split
    · exact le_rfl
    · exact hc i hi
  rw [ite_eq_right hz]
  by_cases h : ∀ j, ¬kill i j (x j)
  · have h' : ∀ j, ¬kill i j (y j) := by
      intro j
      by_cases e : j = z
      · rwa [e]
      rw [← same j e]
      exact h j
    simp [h,h']
  rw [ite_eq_right h]
  exact sub_nonpos.mpr hx

end
end ABSS
