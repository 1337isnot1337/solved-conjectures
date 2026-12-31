import WildThreeDefs
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Three teams of eleven with two special colours

Regular colours use Boruszewski's three-team patterns, with prices
adapted to the choice of two marked triples. The price also accounts
for repeated incidences of marked edges in one colour.

Here and in the exceptional calculation, total costs count pairs of
a filling and a closed side. The common denominator is (9!)³.
-/

namespace WildExchange.Teams
open Nat

def unitCost : ℕ := 1000000
def fillings : ℕ := (factorial 9)^3
def assign (s : ℕ) := factorial s * factorial (9-s)
def switches : List ℕ := [0,1]

/-- There are n ordinary rows of three types in counts i,j,k.
For equal counts across the non-home teams, i+j=2k. -/
theorem three_rows {i j k : ℕ} (lo : 1 ≤ i+j+k) (hi : i+j+k ≤ 5)
    (same : 2*j+i = 2*k+j) : k = 1 ∧ i ≤ 2 ∧ j = 2-i := by omega

/-- A home edge among ab, ax, bx, or none. In this order the
codes are 3, 1, 2, 0. The cross codes are respectively
none, ce, df, cf, de, ce+df, cf+de. -/
def good (h m : ℕ) : Bool :=
  !((h == 1 && (m == 1 || m == 5)) || (h == 2 && (m == 2 || m == 5)) ||
      (h == 3 && 5 ≤ m))

private def cross (m : ℕ) := if m = 0 then 0 else if 5 ≤ m then 2 else 1

private def counted (h m u v i : ℕ) :=
  let r := (1+u+v)%2
  let w := u+v
  let home := if h = 3 then u else if h = 0 then 0 else r
  let count := if m = 0 then 0 else if 5 ≤ m then w else if m = 2 then v else u
  let a := 2*i+1
  let b := 4-i
  let p := w+r-2*home
  let q := w-count
  if (h = 1 ∧ r ≠ u) ∨ (h = 2 ∧ r ≠ v) ∨ (h = 3 ∧ u ≠ v) ∨
      ((m = 3 ∨ m = 4 ∨ m = 6) ∧ u ≠ v) ∨ a < p ∨ b < q ∨ (a-p)%2 ≠ 0 then 0
  else choose 3 i * choose 3 (2-i) * 3 * choose (if h = 0 then 3 else 4) ((a-p)/2) *
    choose (7+cross m) (b-q) * assign a * assign b * assign b

def regular (h m : ℕ) :=
  (switches.map fun u => (switches.map fun v =>
    ([0,1,2].map fun i => counted h m u v i).sum).sum).sum
/-- Positive and negative parts of the edge prices, kept separate. -/
def plus (m : ℕ) :=
  if m = 1 ∨ m = 2 then 21252 else if m = 5 then 2*21252 else 0

def minus (h m : ℕ) :=
  (if h = 1 ∨ h = 2 then 12132 else if h = 3 then 4951 else 0) +
    (if m = 3 ∨ m = 4 then 4117 else if m = 6 then 2*4117 else 0)

def extra (h m : ℕ) :=
  (if h = 1 ∨ h = 2 then 6100*cross m else 0) +
  (if 5 ≤ m then 19976 else 0) +
  (if h = 3 ∧ (m = 3 ∨ m = 4) then 20810 else 0)

set_option maxHeartbeats 3000000 in
theorem regular_price : ∀ h : Fin 4, ∀ m : Fin 7, good h.val m.val = true →
    unitCost * regular h.val m.val + minus h.val m.val * fillings ≤
      (23408 + plus m.val + extra h.val m.val) * fillings := by
  decide +kernel

theorem regular_numbers :
    31*23408 + 6*21252 = 765077 + 6*4117 + 4*12132 + 3*4951 ∧
    100*(3*(2*19976+2*20810)+4*3*6100) = 31791600 := by decide
end WildExchange.Teams
