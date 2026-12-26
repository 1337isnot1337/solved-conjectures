import Std

/-!
# Exterior prices for a fixed pair of triples

In the nine exterior positions, each mask uses bits 0 through 8. The
templates are the eight rows O,I,C,D,J,G,F,H of profile.md. Only the
root partner, exterior matching edges and marked triples affect prices.
-/

namespace WildProfile

structure Kind where
  root : Nat
  edges : List Nat
  marks : List Nat

def kinds : List Kind := [
  ⟨1, [6], [7, 56, 448]⟩,
  ⟨1, [12, 48], [13, 49, 14, 50, 448]⟩,
  ⟨1, [12, 48], [13, 49]⟩,
  ⟨1, [24, 96, 384], [25, 97, 385, 7]⟩,
  ⟨1, [24, 96, 384], [25, 97, 385, 26, 98, 386, 28, 100, 388, 7]⟩,
  ⟨0, [24, 96], [7]⟩,
  ⟨0, [24, 96, 384], [7]⟩,
  ⟨0, [24, 96, 384], [25, 97, 385, 7]⟩]

structure Price where
  u : Nat
  v : Nat
  weight : List Nat
  fee : List Int
  allowance : List Nat

-- Each row gives (u, v, mark weights, edge prices, colour allowances).
def rules : List Price := [
  ⟨1, 0, [0, 1, 0, 0, 0, 0, 0, 0], [3, 0, 1, 0, 0], [1, 2, 1, 1, 3, 0, 0, 3]⟩,
  ⟨1, 0, [1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [2, 4, 2, 3, 7, 1, 1, 3]⟩,
  ⟨2, 0, [0, 1, 1, 0, 0, 0, 0, 0], [2, 0, 0, -1, 0], [2, 4, 2, 2, 7, 1, 1, 4]⟩,
  ⟨4, 0, [0, 0, 1, 1, 0, 0, 0, 0], [1, 0, 0, 0, 0], [2, 4, 2, 2, 6, 1, 1, 3]⟩,
  ⟨4, 0, [1, 0, 2, 2, 0, 0, 0, 0], [0, 0, 0, 0, 0], [5, 9, 4, 6, 16, 2, 2, 6]⟩,
  ⟨4, 0, [2, 1, 0, 0, 0, 0, 0, 0], [-2, 0, 0, 0, 0], [5, 8, 4, 4, 10, 2, 2, 4]⟩,
  ⟨1, 3, [1, 0, 2, 0, 2, 1, 0, 0], [0, 0, 0, 0, 0], [4, 8, 4, 5, 13, 2, 2, 5]⟩,
  ⟨4, 0, [3, 2, 0, 0, 0, 0, 0, 0], [-1, 0, -1, 0, 0], [9, 14, 10, 9, 16, 5, 3, 9]⟩,
  ⟨3, 0, [0, 1, 2, 2, 0, 0, 0, 0], [3, 0, 0, 0, 0], [3, 6, 3, 3, 11, 2, 2, 6]⟩,
  ⟨1, 3, [0, 2, 3, 3, 0, 0, 1, 0], [-1, 2, 0, 0, -1], [6, 11, 6, 6, 16, 3, 3, 8]⟩,
  ⟨3, 0, [3, 2, 1, 0, 0, 0, 0, 0], [-2, 0, 0, 0, 0], [8, 13, 6, 9, 22, 3, 3, 9]⟩,
  ⟨2, 0, [2, 1, 0, 0, 0, 0, 0, 0], [-2, 0, 0, 0, 0], [6, 9, 4, 6, 15, 2, 2, 6]⟩,
  ⟨1, 3, [1, 0, 2, 0, 2, 2, 0, 0], [2, 0, 0, 0, 0], [5, 9, 4, 6, 16, 2, 2, 8]⟩]

def pop : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, m => if m == 0 then 0 else 1 + pop n (m &&& (m - 1))

def sets (n : Nat) := (List.range 512).filter fun x => pop 9 x == n

def charge (r : Price) (u v t : Nat) : Nat :=
  let i := pop 3 (t &&& u)
  let j := pop 3 (t &&& v)
  r.weight[if r.v == 0 then i else 4 * i + j]?.getD 0

def localBound (r : Price) (k : Kind) (a u v : Nat) : Bool :=
  let ordinary := k.edges.foldl (· ^^^ ·) (511 ^^^ k.root)
  let count := fun (s : Nat) => k.edges.countP fun e => s &&& e == e
  let f := fun (i : Nat) => r.fee[i]?.getD 0
  let cost := f 0 * Int.ofNat (k.root &&& u) + f 1 * Int.ofNat (k.root &&& v) +
    f 2 * Int.ofNat (pop 4 (ordinary &&& u)) +
    f 3 * Int.ofNat (count u) + f 4 * Int.ofNat (count v)
  decide (((k.marks.map (charge r u v)).sum : Int) ≤ a + cost)

def check (r : Price) : Bool :=
  r.allowance.length == 8 && r.fee.length == 5 && r.weight.length == 8 &&
  ((sets r.u).all fun u => (sets r.v).all fun v => u &&& v != 0 ||
    (kinds.zip r.allowance).all fun (k, a) => localBound r k a u v)

set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

private theorem prices1 : (rules.take 6).all check = true := by decide +kernel
private theorem prices2 : ((rules.drop 6).take 3).all check = true := by decide +kernel
private theorem prices3 : ((rules.drop 9).take 3).all check = true := by decide +kernel
private theorem prices4 : (rules.drop 12).all check = true := by decide +kernel

private theorem split (xs : List Price) (i : Nat)
    (left : (xs.take i).all check = true) (right : (xs.drop i).all check = true) :
    xs.all check = true := by
  rw [← List.take_append_drop i xs, List.all_append, left, right]
  rfl

theorem prices : rules.all check = true := by
  apply split rules 6 prices1
  apply split _ 3 prices2
  rw [List.drop_drop]
  apply split _ 3 prices3
  rw [List.drop_drop]
  exact prices4

/-- In the exceptional family each of the two points of U is a centre
at most twice. Centres in L spend an added triple, those in U spend
two triples in the five-set, and the three O colours spend one each. -/
theorem centres (s p q : Nat) (all : s + p + q = 7) (special : s ≤ 4)
    (inside : 2*(p+q) + 3 ≤ 9) (more : q ≤ p) (capacity : 10 + 3*p ≤ 16) :
    s = 4 ∧ p = 2 ∧ q = 1 := by omega

/-- The three residual marks through the lighter twin are split between
C and the four F/G colours. Every F/G mark using it removes one possible
edge. If both C marks use it, C has it as centre and supplies no edge. -/
theorem twinEdges (c fg ce fge : Nat) (marks : c + fg = 3)
    (two : c ≤ 2) (matching : ce ≤ 1) (centre : c = 2 → ce = 0)
    (avoid : fge + fg ≤ 4) : ce + fge < 4 := by omega

end WildProfile
