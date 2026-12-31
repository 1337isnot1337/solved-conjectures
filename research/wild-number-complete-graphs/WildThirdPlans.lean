import WildThirdData

/-!
# Joint use of the three costs

The three coordinates of a dimension code are its base-six digits,
in cyclic order starting from the home team. A plan specifies
a dimension and a marking for each of the three colours.
-/

namespace WildExchange.Teams.Third

abbrev Job := ℕ × ℕ
abbrev Plan := Job × Job × Job

def bill (p : Plan) : ℕ :=
  table p.1.1 p.1.2 + table p.2.1.1 p.2.1.2 + table p.2.2.1 p.2.2.2

def opposite (n : ℕ) := 36*(n/36) + 6*(n%6) + n/6%6
private def flip (t : ℕ) := (3-t)%3

def turn (a : ℕ) :=
  if a < 36 then
    (if a < 9 then 0 else 9 * (1 + flip (a/9-1))) +
      3 * flip (a%3) + flip (a/3%3)
  else if a = 37 then 38 else if a = 38 then 37 else 36

def mirror (j : Job) : Job := (opposite j.1,turn j.2)

def other (p : Plan) : Plan := (mirror p.1,mirror p.2.1,mirror p.2.2)

def best (p : Plan) := min (bill p) (bill (other p))

def prefer (p : Plan) := if bill p ≤ bill (other p) then p else other p

/-- a has partners h,3-h, and c has partners l,2-l, in order of
exceptional colours skipping its own. The third vertex has partners
p,q,3-p-q. Convert all three lists to coordinates local to the colour. -/
def common (x y z m : ℕ) : Plan :=
  let h := 1+m/12
  let l := 2*(m/6%2)
  let p := m/2%3
  let q := (p+1+m%2)%3
  ((x,3*l+p), (y,3*((q+2)%3)+(h-1)),
    (z,9+9*((4-(p+q))%3)+3*((4-h)%3)+(3-l)%3))

/-- Keep the colour order of each plan. The first colour here
has the singleton of the three fixed marks in its seed. -/
def splitPlan (x y z : ℕ) : Plan := ((x,36),(y,37),(z,38))

def splitTotal (x y z : ℕ) :=
  best (splitPlan x y z) + best (splitPlan y z x) + best (splitPlan z x y)

/-- The third diagonal is forced by the sums on the absolute teams.
The sentinel 216 is outside the range. -/
def last (x y : ℕ) :=
  let a := x%6 + y/6%6
  let b := x/36 + y%6
  let c := x/6%6 + y/36
  if 5 < a || 5 < b || 5 < c then 216 else 36*(5-a)+6*(5-b)+(5-c)

def coherent (x y : ℕ) : Bool :=
  feasible x && feasible y && last x y < 216 && feasible (last x y)

def fits (p : Plan) : Bool := decide (bill p ≤ 233482) || decide (bill (other p) ≤ 233482)

def check (x y : ℕ) : Bool :=
  if coherent x y then
    let z := last x y
    decide (splitTotal x y z ≤ 747906) &&
      (List.range 24).all fun m => fits (common x y z m)
  else true

end WildExchange.Teams.Third
