import WildTeamsFees

/-!
# Exactly three components in a regular colour

Each component has three ordinary rows, one marker (a seed or
the root), and the same number of non-home points on either side
of the matching. The root gives the first component its name,
then come the components of the two seeds.
-/

namespace WildExchange.Teams.Third
open Nat

private def distribute (i j k : ℕ) := factorial (i+j+k) / (factorial i * factorial j * factorial k)

private def room (i : ℕ) := factorial (2*i+1) * factorial (4-i)^2

/-- The three numbers i,j,k count AAB in each component.
The bits u,v indicate the edges ce and df. -/
def groups (u v i j k : ℕ) :=
  distribute i j k * distribute (2-i) (2-j) (2-k) * 6 *
  distribute i j k * distribute (4-i) (3+u-j) (3+v-k) *
  room i * room j * room k

def triple (u v : ℕ) :=
  groups u v 1 1 1 +
  groups u v 0 1 2 + groups u v 0 2 1 +
  groups u v 1 0 2 + groups u v 1 2 0 +
  groups u v 2 0 1 + groups u v 2 1 0

def overcount (p : Pattern) :=
  if p.h.val ≠ 0 ∨ p.diff ≠ 0 then 0
  else 2 * triple (if p.m.val = 1 ∨ p.m.val = 5 then 1 else 0)
    (if p.m.val = 2 ∨ p.m.val = 5 then 1 else 0)

def exactCost (p : Pattern) := p.cost - overcount p

theorem triple_values :
    triple 0 0 = 11546620968960 ∧ triple 1 0 = 31693950812160 ∧
    triple 0 1 = 31693950812160 ∧ triple 1 1 = 95081852436480 := by decide +kernel

/- Remove the charge for the two extra counts, including a credit
of 844 on each same-seed edge. -/
set_option maxHeartbeats 5000000 in
theorem improved (p : Pattern) :
    unitCost * exactCost p + (483 + 844*p.same + 12132*p.roots + 4951*p.inner +
      4117*p.diff)*fillings ≤
      (23408 + 21252*p.same + 19976*p.both + 20810*p.mixed + 6100*p.rootCross +
        483*(p.roots+p.inner+p.diff))*fillings := by
  obtain ⟨h,m,ok⟩ := p
  revert ok
  revert h m
  decide +kernel

end WildExchange.Teams.Third
