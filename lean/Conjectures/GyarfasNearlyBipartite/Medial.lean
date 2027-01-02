import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.List.Range

/-!
# The medial matching of the cut disk

Definitions for the finite check in the disk calculation with split vertices. The eleven boundary
chambers are the ports `0, …, 10`, and the `22` ends of the other eleven strands are numbered so that
end `2 i` is just after port `i` and end `2 i - 1` just before it. A split at port `i` on the strand
with forward end `2 i + k - 1` is the site `(i, k)`, where `k` is `3`, `5`, `7` or `9`.

Retaining a list of sites replaces port `i` by consecutive copies. With `n` copies in all there are
`2 n` ends, where the copy number `c` has the ends `2 c` and `2 c + 1`.
-/

namespace GyarfasNearlyBipartite

/-- `force x f` is `f x`. The kernel evaluates arguments late, and this form makes it compute the
number `x` before it is used. -/
def force {α : Type} (x : ℕ) (f : ℕ → α) : α := Nat.rec (f 0) (fun n _ => f (n + 1)) x

theorem force_eq {α : Type} (x : ℕ) (f : ℕ → α) : force x f = f x := by cases x <;> rfl

/-- The number of sites with a property. -/
def tally (p : ℕ × ℕ → Bool) (l : List (ℕ × ℕ)) : ℕ :=
  List.rec 0 (fun s _ ih => bif p s then ih + 1 else ih) l

/-- The first copy of port `i`: the earlier ports have one copy each and one more for every site. -/
def firstCopy (cuts : List (ℕ × ℕ)) (i : ℕ) : ℕ := i + tally (fun s => Nat.blt s.1 i) cuts

/-- The copy of port `i` that comes just before the site `(i, k)`. Sites at one port are passed in
decreasing order of `k`. -/
def copyBefore (cuts : List (ℕ × ℕ)) (i k : ℕ) : ℕ :=
  firstCopy cuts i + tally (fun s => Nat.beq s.1 i && Nat.blt k s.2) cuts

/-- The new number of the strand end `e` of the unsplit disk. The end `2 i` is just after the last
copy of port `i`, and the end `2 i - 1` is just before the first copy of port `i`. -/
def strandEnd (cuts : List (ℕ × ℕ)) (e : ℕ) : ℕ :=
  bif Nat.beq (e % 2) 0 then 2 * firstCopy cuts (e / 2 + 1) - 1
  else 2 * firstCopy cuts ((e + 1) / 2 % 11)

/-- Insert a site into a list that is decreasing in the second entry. -/
def insertSite (s : ℕ × ℕ) (l : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  List.rec [s] (fun a l ih => bif Nat.blt a.2 s.2 then s :: a :: l else a :: ih) l

/-- The sites on the strand with forward end `f`, in decreasing order of the second entry. -/
def sitesAt (cuts : List (ℕ × ℕ)) (f : ℕ) : List (ℕ × ℕ) :=
  List.rec [] (fun s _ ih =>
    bif Nat.beq ((2 * s.1 + s.2 - 1) % 22) f then insertSite s ih else ih) cuts

/-- The pieces of a strand, from the end `start` through the listed sites to the end `stop`. At the
site `s` the incoming piece ends just after the copy `copyBefore cuts s.1 s.2` and the outgoing
piece starts just before the next copy. -/
def pieces (cuts l : List (ℕ × ℕ)) : ℕ → ℕ → List (ℕ × ℕ) :=
  List.rec (fun start stop => [(start, stop)]) (fun s _ ih start stop =>
    force (2 * copyBefore cuts s.1 s.2 + 1) fun c => (start, c) :: ih (c + 1) stop) l

/-- The pieces of the strand with ends `j` and `j + 11`, directed towards the forward end of its
sites. -/
def strandPieces (cuts : List (ℕ × ℕ)) (j : ℕ) : List (ℕ × ℕ) :=
  List.rec (pieces cuts (sitesAt cuts (j + 11)) (strandEnd cuts j) (strandEnd cuts (j + 11)))
    (fun s l _ => pieces cuts (s :: l) (strandEnd cuts (j + 11)) (strandEnd cuts j)) (sitesAt cuts j)

/-- The matching of the strand ends after cutting at the sites. -/
def medial (cuts : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  Nat.rec [] (fun j ih => strandPieces cuts j ++ ih) 11

/-- No strand has cuts with both of its ends as forward end. -/
def oneSided (cuts : List (ℕ × ℕ)) : Bool :=
  (List.range 11).all fun j => (sitesAt cuts j).isEmpty || (sitesAt cuts (j + 11)).isEmpty

/-- Do two pairs of ends alternate? -/
def alternates (a b : ℕ × ℕ) : Bool :=
  (Nat.blt (min a.1 a.2) b.1 && Nat.blt b.1 (max a.1 a.2)) !=
    (Nat.blt (min a.1 a.2) b.2 && Nat.blt b.2 (max a.1 a.2))

/-- The number of alternating pairs in a list. -/
def crossings : List (ℕ × ℕ) → ℕ
  | [] => 0
  | a :: l => (l.filter (alternates a)).length + crossings l

/-- The two necessary tests for a pair of sites: a common forward end on each strand, and all `55`
crossings of the eleven strands remain. -/
def pairOK (a b : ℕ × ℕ) : Bool :=
  oneSided [a, b] && Nat.beq (crossings (medial [a, b])) 55

/-- The possible sites. -/
def allSites : List (ℕ × ℕ) :=
  (List.range 11).flatMap fun i => [(i, 3), (i, 5), (i, 7), (i, 9)]

end GyarfasNearlyBipartite
