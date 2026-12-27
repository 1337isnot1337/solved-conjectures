-- Prove2Me statement interface only. The proof is linked in https://github.com/1337isnot1337/solved-conjectures/blob/main/integrations/mission-proofs/SUPPORT.md#cyclic-generators.
-- https://prove2.me/theorems/c2cdd108-939a-5c19-b222-a1009c04acbc?view=graph (Apache-2.0).
import Definitions.Def_Prove2MeFranklCyclicSpanFour

open Prove2MeFranklCyclicSpanFour

open scoped BigOperators

theorem Prove2MeFranklCyclicSpanFour.half_frequency_of_le_ten (n : ℕ) (hn : n ≤ 10) (F : Finset (Finset (Fin n)))
    (hNonempty : ∃ B ∈ F, B.Nonempty) (hSpan : ∀ B ∈ F, SpanFour B) :
    ∃ x : Fin n, (Generated F).card ≤ 2*frequency F x := by sorry
