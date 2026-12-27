-- Prove2Me statement interface only. The proof is linked in https://github.com/1337isnot1337/solved-conjectures/blob/main/integrations/mission-proofs/SUPPORT.md#cyclic-generators.
-- https://prove2.me/theorems/36e87518-2dc1-5ba4-8713-f15e78983414?view=graph (Apache-2.0).
import Definitions.Def_Prove2MeFranklCyclicSpanFour

open Prove2MeFranklCyclicSpanFour

open scoped BigOperators

theorem Prove2MeFranklCyclicSpanFour.half_frequency_of_ten (F : Finset (Finset (Fin 10)))
    (hNonempty : ∃ B ∈ F, B.Nonempty) (hSpan : ∀ B ∈ F, SpanFour B) :
    ∃ x : Fin 10, (Generated F).card ≤ 2*frequency F x := by sorry
