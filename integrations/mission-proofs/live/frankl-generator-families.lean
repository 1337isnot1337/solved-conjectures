import Definitions.Def_Prove2MeFranklCyclicSpanFour
import Theorems.Thm_Prove2MeFranklCyclicSpanFour_half_frequency_of_eleven_le
import Theorems.Thm_Prove2MeFranklCyclicSpanFour_half_frequency_of_le_ten

open Prove2MeFranklCyclicSpanFour

open scoped BigOperators

theorem solution (n : ℕ) (F : Finset (Finset (Fin n)))
    (hNonempty : ∃ B ∈ F, B.Nonempty) (hSpan : ∀ B ∈ F, SpanFour B) :
    ∃ x : Fin n, (Generated F).card ≤ 2*frequency F x := by
  by_cases h : 11 ≤ n
  · exact Prove2MeFranklCyclicSpanFour.half_frequency_of_eleven_le n h F hNonempty hSpan
  · exact Prove2MeFranklCyclicSpanFour.half_frequency_of_le_ten n (by omega) F hNonempty hSpan
