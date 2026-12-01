import Definitions.Def_Prove2MeFranklCyclicSpanFour

open Prove2MeFranklCyclicSpanFour

open scoped BigOperators

theorem Prove2MeFranklCyclicSpanFour.half_frequency (n : ℕ) (F : Finset (Finset (Fin n)))
    (hNonempty : ∃ B ∈ F, B.Nonempty) (hSpan : ∀ B ∈ F, SpanFour B) :
    ∃ x : Fin n, (Generated F).card ≤ 2*frequency F x := by sorry
