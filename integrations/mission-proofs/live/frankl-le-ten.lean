import Definitions.Def_Prove2MeFranklCyclicSpanFour
import Theorems.Thm_Prove2MeFranklCyclicSpanFour_half_frequency_of_le_nine
import Theorems.Thm_Prove2MeFranklCyclicSpanFour_half_frequency_of_ten

open Prove2MeFranklCyclicSpanFour

open scoped BigOperators

theorem solution (n : ℕ) (hn : n ≤ 10) (F : Finset (Finset (Fin n)))
    (hNonempty : ∃ B ∈ F, B.Nonempty) (hSpan : ∀ B ∈ F, SpanFour B) :
    ∃ x : Fin n, (Generated F).card ≤ 2*frequency F x := by
  by_cases h : n ≤ 9
  · exact Prove2MeFranklCyclicSpanFour.half_frequency_of_le_nine n h F hNonempty hSpan
  · have h10 : n = 10 := by omega
    subst h10
    exact Prove2MeFranklCyclicSpanFour.half_frequency_of_ten F hNonempty hSpan
