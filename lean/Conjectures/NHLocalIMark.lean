import Conjectures.NHLocalIMarkPrefix
import Conjectures.NHLocalIMarkWindow00
import Conjectures.NHLocalIMarkWindow01
import Conjectures.NHLocalIMarkWindow02
import Conjectures.NHLocalIMarkWindow03
import Conjectures.NHLocalIMarkWindow04
import Conjectures.NHLocalIMarkWindow05
import Conjectures.NHLocalIMarkWindow06
import Conjectures.NHLocalIMarkWindow07
import Conjectures.NHLocalIMarkWindow08
import Conjectures.NHLocalIMarkWindow09
import Conjectures.NHLocalIMarkWindow10
import Conjectures.NHLocalIMarkWindow11
import Conjectures.NHLocalIMarkWindow12
import Conjectures.NHLocalIMarkWitness

/-!
# Sharp gap for Grundy value three in i-Mark: IMark

Contributed by NHLOCAL with OpenAI ChatGPT (GPT-6.2) in
https://github.com/1337isnot1337/solved-conjectures/issues/997.
Port of IMark.lean to Lean 4.35.
-/

namespace NHLocal

namespace IMark

/-- Exact uniform upper bound for the return of Grundy value three. -/
theorem upper_240 (n : Nat) : ∃ m : Nat, n < m ∧ m ≤ n+240 ∧ value m = 3 := by
  by_cases small : n < 3888
  · exact «prefix» n small
  let k := (n-3888)/1296
  have lower : 1296*k+3888 ≤ n := by dsimp [k]; omega
  have upper : n < 1296*k+5184 := by dsimp [k]; omega
  by_cases b0 : n < 1296*k+4044
  · exact window00 k n (by omega) b0
  by_cases b1 : n < 1296*k+4164
  · exact window01 k n (by omega) b1
  by_cases b2 : n < 1296*k+4344
  · exact window02 k n (by omega) b2
  by_cases b3 : n < 1296*k+4362
  · exact window03 k n (by omega) b3
  by_cases b4 : n < 1296*k+4506
  · exact window04 k n (by omega) b4
  by_cases b5 : n < 1296*k+4590
  · exact window05 k n (by omega) b5
  by_cases b6 : n < 1296*k+4620
  · exact window06 k n (by omega) b6
  by_cases b7 : n < 1296*k+4776
  · exact window07 k n (by omega) b7
  by_cases b8 : n < 1296*k+4884
  · exact window08 k n (by omega) b8
  by_cases b9 : n < 1296*k+4956
  · exact window09 k n (by omega) b9
  by_cases b10 : n < 1296*k+5010
  · exact window10 k n (by omega) b10
  by_cases b11 : n < 1296*k+5052
  · exact window11 k n (by omega) b11
  exact window12 k n (by omega) (by omega)

/-- For the natural interval (n,n+c], c=240 works and every smaller c fails. -/
theorem sharp_gap (c : Nat) :
    (∀ n : Nat, ∃ m : Nat, n < m ∧ m ≤ n+c ∧ value m=3) ↔ 240 ≤ c := by
  constructor
  · intro H
    obtain ⟨m,hm,hm',e⟩ := H 147707580
    have h := gap_240_witness
    by_cases hc : 240 ≤ c
    · exact hc
    · exact False.elim ((h.2.1 m (by omega) (by omega)) e)
  · intro hc n
    obtain ⟨m,hl,hu,e⟩ := upper_240 n
    exact ⟨m,hl,by omega,e⟩

end IMark

end NHLocal
