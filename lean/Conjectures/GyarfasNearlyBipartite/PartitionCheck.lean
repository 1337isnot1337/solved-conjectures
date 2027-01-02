import Mathlib.Data.Nat.Bitwise

/-!
# Noncrossing partitions of ten points: the finite check

A noncrossing partition of the points `0, …, 9` on a circle is encoded by the first point in the
class of each point, as a number in base `16`. The check runs through all these partitions and finds
one class whose removal makes the graph joining opposite points bipartite.
-/

namespace GyarfasNearlyBipartite

/-- Two-colour the listed edges, where `a` and `b` are the sets already coloured. -/
def extendColoring (l : List (ℕ × ℕ)) : ℕ → ℕ → Bool :=
  List.rec (fun _ _ => true) (fun e _ ih a b => !(Nat.beq e.1 e.2) &&
    ((!b.testBit e.1 && !a.testBit e.2 && ih (a ||| 2 ^ e.1) (b ||| 2 ^ e.2)) ||
      (!a.testBit e.1 && !b.testBit e.2 && ih (a ||| 2 ^ e.2) (b ||| 2 ^ e.1)))) l

/-- The entry number `i` of a list of numbers below `16` written in base `16`. -/
def digit (L i : ℕ) : ℕ := (L >>> (4 * i)) % 16

/-- The edges joining opposite points whose ends avoid the class with first point `q`. -/
def edgesOff (L q : ℕ) (l : List ℕ) : List (ℕ × ℕ) :=
  List.rec [] (fun j _ ih => bif Nat.beq (digit L j) q || Nat.beq (digit L (j + 5)) q then ih
    else (digit L j, digit L (j + 5)) :: ih) l

/-- Does removing the class of `p` leave a bipartite graph? -/
def centralAt (L p : ℕ) : Bool :=
  extendColoring (edgesOff L (digit L p) [0, 1, 2, 3, 4]) 0 0

/-- Does removing the class of one of the first five points leave a bipartite graph? -/
def hasCentral (L : ℕ) : Bool :=
  centralAt L 0 || (centralAt L 1 || (centralAt L 2 || (centralAt L 3 || centralAt L 4)))

/-- No entry from position `r` on, among the next `m`, is less than `r`. -/
def tailOK (L r m : ℕ) : Bool :=
  Nat.rec true (fun m ih => Nat.ble r (digit L (r + m)) && ih) m

/-- Conjunction over the numbers below `n`. -/
def allBelow (f : ℕ → Bool) (n : ℕ) : Bool := Nat.rec true (fun m ih => f m && ih) n

/-- Extend a partition of the first `k` points by `n` more points in every noncrossing way and
apply `leaf` to the results. -/
def walk (leaf : ℕ → Bool) (n : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (fun _ L => leaf L) (fun _ ih k L => ih (k + 1) (L + k * 16 ^ k) &&
    allBelow (fun r => !(Nat.beq (digit L r) r && tailOK L r (k - r)) ||
      ih (k + 1) (L + r * 16 ^ k)) k) n

/-- The noncrossing partitions of the first four points. -/
def prefixes : List ℕ := [0, 12288, 512, 8704, 12800, 16, 12304, 272, 4368, 12560, 528, 4624, 8720, 12816]

theorem walk_prefixes : walk (fun L => prefixes.contains L) 4 0 0 = true := by decide +kernel

theorem central_0 : walk hasCentral 6 4 0 = true := by decide +kernel

theorem central_12288 : walk hasCentral 6 4 12288 = true := by decide +kernel

theorem central_512 : walk hasCentral 6 4 512 = true := by decide +kernel

theorem central_8704 : walk hasCentral 6 4 8704 = true := by decide +kernel

theorem central_12800 : walk hasCentral 6 4 12800 = true := by decide +kernel

theorem central_16 : walk hasCentral 6 4 16 = true := by decide +kernel

theorem central_12304 : walk hasCentral 6 4 12304 = true := by decide +kernel

end GyarfasNearlyBipartite
