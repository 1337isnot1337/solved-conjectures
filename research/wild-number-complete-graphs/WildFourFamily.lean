import WildFourStars

/-!
# The six cases of the seven-set search

In O6 and O7 all seven vertices are ordinary. P appends an exceptional vertex
to an ordinary core. The S cases have a distinguished rainbow five-set
whose only productive extensions are exceptional. Two exceptions occur in
the S0 base and one in S6 and S7. Only S0 discards the remaining exception.
-/
namespace WildFour
inductive Family
  | O6 | O7 | P | S0 | S6 | S7
  deriving DecidableEq
namespace Family

def sat : Family → Bool
  | .S0 | .S6 | .S7 => true
  | _ => false

def n : Family → ℕ
  | .O7 | .S7 => 7
  | _ => 6

def forced : Family → Bool
  | .S0 => true
  | _ => false

def limit : Family → ℕ
  | .O6 | .O7 => 3
  | .S0 => 0
  | _ => 2

def target (f : Family) (i : Fin 3) : ℕ :=
  if f.n = 6 then
    if i = 0 then (if f = .P ∨ f = .S6 then 7 else 6) else 0
  else if f = .O7 then
    if i = 0 then 1 else if i = 1 then 3 else 7
  else
    if i = 0 then 2 else if i = 1 then 4 else 9

def flags : Family → ℕ
  | .O6 | .O7 => 0
  | .S0 => 2
  | _ => 1

theorem six_or_seven (f : Family) : f.n = 6 ∨ f.n = 7 := by
  cases f <;> decide

end Family
end WildFour
