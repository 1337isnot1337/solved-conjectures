import WildFourthPair
import Mathlib.Tactic.FinCases

/-!
# Upper means for the two-team case

The two columns of bounds allow 5,631 or 6,431 usable markings.
The bound for a given home and diagonal covers all states of c,d.
-/

namespace WildExchange.Teams.Fourth

set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192

def count (big : Bool) : ℕ := if big then 6431 else 5631

def jobs : List ℕ :=
  [0,4,5,7,8,9,10,11,12,13,14,15,16,17,18,19,21,22,23,
    26,27,28,29,32,33,36,37,40,41,44,48]

def first (big : Bool) (j : ℕ) :=
  if big then [24360,52709,60097,60745,66040,48831][j]?.getD 0
  else [24564,54278,62390,64083,71118,52724][j]?.getD 0

def second (big : Bool) (j : ℕ) :=
  if big then [23570,47009,51506,61766,53938,30969][j]?.getD 0
  else [23661,50358,54449,63551,55285,31740][j]?.getD 0

def special (big : Bool) := if big then 24715 else 25604

def cap (big : Bool) (p : ℕ) :=
  if p = 27 then special big
  else if p / 24 = 1 then second big (p/4%6)
  else first big (p/4%6)

theorem single : ∀ p : Fin 49, p.val ∈ jobs → ∀ big : Bool,
    upper (fees p.val) (count big) ≤ cap big p.val := by
  intro p
  fin_cases p <;> as_aux_lemma => decide +kernel

end WildExchange.Teams.Fourth
