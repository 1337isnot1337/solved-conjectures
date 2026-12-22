import Conjectures.ErdosFaudreeOrdmanThreshold
import Conjectures.ErdosFaudreeOrdmanFiveEnd

/-! The maximum of cp(G) / (n² cc(G)) tends to 1/56.
The strict inequality holds infinitely often at the limiting value. -/

namespace ErdosFaudreeOrdmanCliqueRatio
open Filter ErdosFaudreeOrdmanRectangle
noncomputable section

theorem objective_five : Objective 5 := by
  intro x hx Y h
  exact (Five.bound h hx.1 hx.2).trans (by norm_num)

theorem upper_five : FixedUpper 5 := of_objective (by decide) objective_five

theorem ratio_limit : Tendsto R atTop (nhds (1/56)) := only_five.mpr upper_five

theorem strict_threshold (c : ℝ) :
    {n : ℕ | ∃ H : SimpleGraph (Fin n), H.edgeSet.Nonempty ∧
      c * (n : ℝ)^2 < (cp H : ℝ) / cc H}.Infinite ↔ c ≤ 1/56 :=
  threshold_of_limit ratio_limit c

theorem clique_partition_ratio :
    Tendsto R atTop (nhds (1/56)) ∧
    (∀ t : ℕ, 1 ≤ t → 1/56 + 11/(392*(t:ℝ)) ≤ R (7*t)) ∧
    {n : ℕ | ∃ H : SimpleGraph (Fin n), H.edgeSet.Nonempty ∧
      (n:ℝ)^2/56 < (cp H : ℝ)/cc H}.Infinite :=
  ⟨ratio_limit,R_seven_mul_ge,strict_infinitely_many⟩

end
end ErdosFaudreeOrdmanCliqueRatio
