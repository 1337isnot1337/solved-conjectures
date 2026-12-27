-- Prove2Me statement interface only. The proof is linked in https://github.com/1337isnot1337/solved-conjectures/blob/main/integrations/mission-proofs/SUPPORT.md#cyclic-generators.
-- https://prove2.me/theorems/5a230a12-b96f-5cc2-9fe6-347cc5a6fadc?view=graph (Apache-2.0).
import Definitions.Def_Prove2MeFranklCyclicSpanFour

open Prove2MeFranklCyclicSpanFour

open scoped BigOperators

theorem Prove2MeFranklCyclicSpanFour.half_frequency_of_eleven_le (n : ℕ) (hn : 11 ≤ n) (F : Finset (Finset (Fin n)))
    (hNonempty : ∃ B ∈ F, B.Nonempty) (hSpan : ∀ B ∈ F, SpanFour B) :
    ∃ x : Fin n, (Generated F).card ≤ 2*frequency F x := by sorry
