-- Original 448-row witness certificate from solved-conjectures #1267.
-- https://github.com/1337isnot1337/solved-conjectures/blob/2a072e9972af8fd609e0eba57bddfec4482f4bd5/research/erdos-1095-uniform-lcm/CompactCertificateData.lean
-- Lean 4.35 package port.

import Conjectures.Erdos1095WitnessData
import Conjectures.Erdos1095IntervalDigits
import Init.Data.Nat.Sqrt.Basic
import Lean.Elab.Term

set_option autoImplicit false

namespace ErdosSelfridgeInterval.Compact

structure WitnessRow where
  lower : Nat
  upper : Nat
  witness : Nat
  deriving Lean.ToExpr

structure Batch where
  factorHints : List Nat
  rows : List WitnessRow
  deriving Lean.ToExpr

def computeLCM (k : Nat) : Nat := (List.range' 1 k).foldl Nat.lcm 1

private def factorHint (p : Nat) : Nat :=
  ((List.range' 2 (p.sqrt - 1)).find? fun d => p % d == 0).getD 0

private def reconstruct (a b s h t : Nat) : Option WitnessRow := do
  guard (s ≤ b ∧ 2 ≤ h ∧ h ≤ b + 1 ∧ 1 ≤ t)
  let primes := (List.range' 2 (b - 1)).filter fun p => factorHint p == 0
  let numerator := t * computeLCM b * (primes.filter (· ≤ s)).prod
  let divisor := (primes.filter (h ≤ ·)).prod
  guard (numerator % divisor = 0)
  return ⟨a, b, numerator / divisor - 1⟩

open Lean Elab Term in
/-- Read a certificate slice and expand its witness formulas. The generated hints carry no proof. -/
elab "readCompactCertificate " "from " first:num " take " count:num : term => do
  let lines := ErdosSelfridgeInterval.witnessText.trimAscii.toString.splitOn "\n"
  let batch := (lines.drop (first.getNat - 1)).take count.getNat
  if first.getNat = 0 || batch.length != count.getNat then
    throwErrorAt first "certificate slice falls outside the supplied data"
  let rows ← batch.mapM fun line => do
    let kind :: fields := line.splitOn " "
      | throwErrorAt first "missing certificate row: {line}"
    let some values := fields.mapM String.toNat?
      | throwErrorAt first "invalid numeric field in certificate row: {line}"
    match kind, values with
    | "N", [a, b, n] => pure (⟨a, b, n⟩ : WitnessRow)
    | "B", [a, b, s, h, t] =>
        let some row := reconstruct a b s h t
          | throwErrorAt first "could not reconstruct the witness: {line}"
        pure row
    | _, _ => throwErrorAt first "invalid certificate row: {line}"
  let upper := rows.foldl (fun acc row => max acc row.upper) 1
  return toExpr ({factorHints := (List.range' 2 (upper - 1)).map factorHint, rows} : Batch)

def checkDigits (p : Nat) : Nat → Nat → Nat → Nat → Bool
  | 0, _, b, _ => b == 0
  | fuel + 1, a, b, n =>
      b == 0 || (decide (intervalResidueUpper p a b ≤ n % p) &&
        checkDigits p fuel (a / p) (b / p) (n / p))

def isProperFactor (p d : Nat) : Bool :=
  decide (1 < d ∧ d < p ∧ p % d = 0)

def checkBase (row : WitnessRow) (p : Nat) : Bool :=
  let fuel := row.upper.log2 + 1
  checkDigits p fuel (max row.lower p) row.upper (row.witness % p ^ fuel)

def checkBases (row : WitnessRow) : Nat → List Nat → Bool
  | p, [] => decide (row.upper < p)
  | p, d :: ds =>
      decide (row.upper < p) ||
        ((isProperFactor p d || checkBase row p) && checkBases row (p + 1) ds)

def checkRow (hints : List Nat) (row : WitnessRow) : Bool :=
  decide (row.upper + 1 < row.witness ∧ row.witness < computeLCM row.lower) &&
    checkBases row 2 hints

def checkRows (hints : List Nat) (stop : Nat) : Nat → List WitnessRow → Bool
  | start, [] => start == stop
  | start, row :: rest =>
      decide (row.lower = start ∧ start ≤ row.upper ∧ row.upper < stop) &&
        checkRow hints row && checkRows hints stop (row.upper + 1) rest

/-- Check consecutive coverage on the half-open interval and verify every witness. -/
def checkBatch (start stop : Nat) (data : Batch) : Bool :=
  checkRows data.factorHints stop start data.rows

end ErdosSelfridgeInterval.Compact
