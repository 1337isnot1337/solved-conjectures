import Std.Sat.CNF.Dimacs
import Std.Tactic.BVDecide.LRAT

open Std.Sat Std.Tactic.BVDecide

/-- Accept the canonical DIMACS format by checking a byte-for-byte round trip. -/
private def readFormula (data : ByteArray) : Except String (CNF Nat) := do
  let mut formula : CNF Nat := .empty
  let mut clause : CNF.Clause Nat := .empty
  let mut header := true
  let mut number := 0
  let mut positive := true
  for b in data do
    if header then
      if b == 10 then header := false
    else if 48 <= b && b <= 57 then
      number := number * 10 + (b.toNat - 48)
    else if b == 45 then
      positive := false
    else if b == 32 then
      if number == 0 then throw "expected a literal"
      clause := clause.add (number - 1) positive
      number := 0
      positive := true
    else if b == 10 then
      formula := formula.add clause
      clause := .empty
    else
      throw "unexpected DIMACS byte"
  unless formula.dimacs.toUTF8 == data do throw "DIMACS round-trip mismatch"
  return formula

def main (args : List String) : IO Unit := do
  let [input, proofFile] := args | throw <| IO.userError "usage: SevenLRAT file.cnf file.lrat"
  let formula ← IO.ofExcept <| readFormula (← IO.FS.readBinFile input)
  let cert ← LRAT.loadLRATProof proofFile
  unless LRAT.check cert formula do throw <| IO.userError "LRAT certificate rejected"
  IO.println s!"LRAT accepted for {formula.clauses.size} clauses and {cert.size} actions"
