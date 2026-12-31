import WildFourthMarks
import WildThirdPlacement

/-!
# Two exceptional colours in each of two teams

A job 24*i + 4*j + t specifies the home i, number j of internal
edges on the other exceptional team, and the mates of c,d. For
t = 3 they are paired. Otherwise t counts mates in B, using
the symmetry between the two seeds.
-/

namespace WildExchange.Teams.Fourth

def shift : ℕ := 500000

def pairFee (l : List (ℕ × ℕ)) :=
  (l.map fun (i,j) => if j < 6 ∧ i/2 ≠ j/2 ∧ i%2 = j%2 then 20408 else 0).sum

def pairRefund (l : List (ℕ × ℕ)) :=
  (l.map fun (i,j) =>
    if j = 6 then if i/2 = 1 then 0 else 11650
    else if i/2 = j/2 then if i/2 = 1 then 0 else 4469
    else if i%2 = j%2 then 0 else 3634).sum

def pairScore (b : Board) :=
  fast (b.code false) + shift + pairRefund b.links - pairFee b.links

def pairStart (p : ℕ) :=
  let i := p / 24
  let j := p / 4 % 6
  let t := p % 4
  let start : Board :=
    {edges := dim i (5-j) (if i = 0 then j else 0) (if i = 1 then j else 0)}
  if i = 2 then ((start.mark 6 9).mark 2 7).mark 3 7
  else if i = 1 ∧ j ≠ 0 then (start.mark 2 6).mark 3 (9-t)
  else
    let q := start.mark 6 (7+i)
    if t = 3 then q.mark 2 3
    else (q.mark 2 (if t = 0 then 9 else 8)).mark 3 (if t = 2 then 8 else 9)

def paired (p : ℕ) : Placed :=
  ((pairStart p).place [0,1,4,5]).filter (fun a => a.2.clear)

abbrev Prices := List (ℕ × ℕ)

def fees (p : ℕ) : Prices := (paired p).map fun (n,b) => (n,pairScore b)

def excess (l : Prices) (g z : ℕ) := g*z + Third.over z l

def upper (l : Prices) (g : ℕ) :=
  (excess l g (Third.level g l) + (g-1))/g - shift

end WildExchange.Teams.Fourth
