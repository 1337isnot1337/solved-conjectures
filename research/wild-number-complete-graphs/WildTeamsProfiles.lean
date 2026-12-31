import WildTeamsCost

/-!
# Exact excess for two exceptional colours

In local names the home team is A, the other exceptional team B.
The marks of the first seed are a,c,e. The second marks b,d,f are
chosen in that order. Choices which leave the same types of partners
are counted with their exact multiplicities.
-/

namespace WildExchange.Teams
open Nat

def yes (p : Prop) [Decidable p] : ℕ := if p then 1 else 0

/-- r counts BB edges. The first cross marks c,e have partners in
teams t and u respectively, numbered from zero. -/
def possible (r t u : ℕ) : Prop :=
  yes (t = 1) ≤ r ∧ yes (u = 0) ≤ 2*r ∧ yes (t = 2)+yes (u = 1) ≤ 11-2*r

instance (r t u) : Decidable (possible r t u) := by unfold possible; infer_instance

structure Model where
  r : ℕ
  t : ℕ
  u : ℕ
  rev : Bool

structure Marking where
  b : ℕ
  d : ℕ
  f : ℕ

/-- Ordered tuple of unmarked edge counts. -/
structure Pairs where
  aa : ℕ
  bb : ℕ
  ac : ℕ
  bc : ℕ

def Model.first (m : Model) : Pairs :=
  ⟨5-m.r, m.r - yes (m.t = 1), 2*m.r - yes (m.u = 0),
    11 - 2*m.r - yes (m.t = 2) - yes (m.u = 1)⟩

/-- For b use the partner of e, an AA endpoint, or an AC endpoint.
For d use the partner of c, the partner of e, a BB endpoint, or a
BC endpoint. For f use the partner of c, of b, of d, an AC endpoint,
or a BC endpoint. The zero multiplicities discard impossible paths. -/
def Model.ways (m : Model) (p : Marking) : ℕ :=
  let q := m.first
  let b := if p.b = 0 then yes (m.u = 0) else if p.b = 1 then 2*q.aa else q.ac
  let d := if p.d = 0 then yes (m.t = 1) else if p.d = 1 then yes (m.u = 1)
           else if p.d = 2 then 2*q.bb else q.bc
  let f := if p.f = 0 then yes (m.t = 2) else if p.f = 1 then yes (p.b = 2)
           else if p.f = 2 then yes (p.d = 3) else if p.f = 3 then q.ac - yes (p.b = 2)
           else q.bc - yes (p.d = 3)
  b*d*f

def Model.remains (m : Model) (p : Marking) : Pairs :=
  let q := m.first
  ⟨q.aa - yes (p.b = 1),q.bb - yes (p.d = 2),
   q.ac - yes (p.b = 2) - yes (p.f = 3),q.bc - yes (p.d = 3) - yes (p.f = 4)⟩

def Marking.allowance (p : Marking) :=
  50000 + 21252*yes (p.f = 1 ∨ p.f = 2) - 4951*yes (p.d = 0) -
    4117*(yes (p.b = 0) + yes (p.d = 1) + yes (p.f = 0))

/-- Sum over the number j of chosen AC edges. -/
def Pairs.coeff (q : Pairs) (a b c : ℕ) : ℕ :=
  ((List.range (min (min q.ac a) c + 1)).map fun j =>
    let k := c-j
    if k ≤ b ∧ k ≤ q.bc ∧ (a-j)%2 = 0 ∧ (b-k)%2 = 0 then
      choose q.ac j * choose q.bc k * choose q.aa ((a-j)/2) * choose q.bb ((b-k)/2)
    else 0).sum
/-- u and v indicate the inclusion of the first and second seed.
The root is in the side exactly when the first seed is. Thus v
equals the parity of the number n of other rows and n ≤ 4. -/
def cuts (m : Model) (p : Marking) (i j k u : ℕ) : ℕ :=
  let n := i+j+k
  let v := n%2
  if n = 0 ∨ 5 < n+u+v ∨ ((p.b = 0 ∨ p.d ≤ 1 ∨ p.f = 0) ∧ u ≠ v) then 0 else
  let a := 2*i+k
  let b := if m.rev then 2*k+j else 2*j+i
  let c := if m.rev then 2*j+i else 2*k+j
  let da := u*yes (m.u = 0 ∧ p.b ≠ 0) + v*(yes (p.b = 1)+yes (p.f = 3))
  let db := u*(yes (m.t = 1 ∧ p.d ≠ 0)+yes (m.u = 1 ∧ p.d ≠ 1)) +
            v*(yes (p.d = 2)+yes (p.f = 4))
  let dc := u*yes (m.t = 2 ∧ p.f ≠ 0) +
            v*(yes (p.b = 2 ∧ p.f ≠ 1)+yes (p.d = 3 ∧ p.f ≠ 2))
  if a < da ∨ b < db ∨ c < dc then 0 else
    (m.remains p).coeff (a-da) (b-db) (c-dc) *
      choose 3 i * choose 3 j * choose 3 k * assign a * assign b * assign c

private def slots := List.range 4

def cost (m : Model) (p : Marking) : ℕ :=
  (slots.map fun i => (slots.map fun j => (slots.map fun k =>
    (switches.map fun u => cuts m p i j k u).sum).sum).sum).sum

def markings : List Marking :=
  (List.range 3).flatMap fun b => (List.range 4).flatMap fun d =>
    (List.range 5).map fun f => ⟨b,d,f⟩

def available (m : Model) := (markings.map (m.ways ·)).sum

def excess (m : Model) :=
  (markings.map fun p =>
    let z := m.ways p
    if z = 0 then 0 else z * (unitCost * cost m p - p.allowance * fillings)).sum

def Certificate (m : Model) : Prop :=
  possible m.r m.t m.u → available m = 1000 ∧ excess m ≤ 1000*9900*fillings

instance (m : Model) : Decidable (Certificate m) := by unfold Certificate; infer_instance
end WildExchange.Teams
