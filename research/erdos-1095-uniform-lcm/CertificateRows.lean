import IntervalWitnesses
import Lean.Elab.Term

set_option autoImplicit false

namespace ErdosSelfridgeInterval

private def checkDigits (p : Nat) : Nat → Nat → Nat → Nat → Bool
  | 0, _, b, _ => b == 0
  | fuel + 1, a, b, n =>
      b == 0 || (decide (intervalResidueUpper p a b ≤ n % p) &&
        checkDigits p fuel (a / p) (b / p) (n / p))

private theorem checkDigits_sound {p fuel a b n : Nat} (hab : a ≤ b)
    (hcheck : checkDigits p fuel a b n = true) (j : Nat) :
    intervalResidueUpper p (a / p ^ j) (b / p ^ j) ≤ (n / p ^ j) % p := by
  induction fuel generalizing a b n j with
  | zero =>
    have hb : b = 0 := by simpa [checkDigits] using hcheck
    have ha : a = 0 := by omega
    simp [ha, hb, intervalResidueUpper]
  | succ fuel ih =>
    by_cases hb : b = 0
    · have ha : a = 0 := by omega
      simp [ha, hb, intervalResidueUpper]
    simp [checkDigits, hb, Bool.and_eq_true] at hcheck
    cases j with
    | zero => simpa using hcheck.1
    | succ j =>
      simpa [Nat.div_div_eq_div_mul, pow_succ'] using
        ih (Nat.div_le_div_right hab) hcheck.2 j

private def primesThrough (b : Nat) : List Nat :=
  (List.range (b + 1)).filter fun p => decide p.Prime

private theorem mem_primesThrough {p b : Nat} (hp : p.Prime) (hb : p ≤ b) :
    p ∈ primesThrough b := by
  simp [primesThrough, hp, hb]

private inductive WitnessCode where
  | literal (n : Nat)
  | sieve (s h t : Nat)

private structure Row where
  lower : Nat
  upper : Nat
  code : WitnessCode

private def decodeRow : List Nat → Option Row
  | [0, a, b, n] => some ⟨a, b, .literal n⟩
  | [1, a, b, s, h, t] => some ⟨a, b, .sieve s h t⟩
  | _ => none

open Lean Elab Term in
/-- Read the source file during elaboration and insert the rows as natural number literals. -/
local elab "readWitnessRows " file:str " from " first:num " take " count:num : term => do
  let sourceFile : System.FilePath := ⟨← getFileName⟩
  let some directory := sourceFile.parent
    | throwErrorAt file "cannot locate the certificate directory"
  let entries := (← IO.FS.readFile (directory / file.getString)).trimAscii.toString.splitOn "\n"
  let batch := (entries.drop (first.getNat - 1)).take count.getNat
  if first.getNat = 0 || batch.length != count.getNat then
    throwErrorAt file "certificate slice falls outside the source file"
  let rows ← batch.mapM fun line => do
    let (tag, expected, fields) ← match line.splitOn " " with
      | "N" :: fields => pure (0, 3, fields)
      | "B" :: fields => pure (1, 5, fields)
      | _ => throwErrorAt file "invalid certificate row: {line}"
    let some values := fields.mapM String.toNat?
      | throwErrorAt file "invalid numeric field in certificate row: {line}"
    if values.length != expected then
      throwErrorAt file "wrong number of fields in certificate row: {line}"
    return tag :: values
  return toExpr rows

private def computeLCM (k : Nat) : Nat := (List.range' 1 k).foldl Nat.lcm 1

private theorem foldl_lcm_dvd_iff (values : List Nat) (initial m : Nat) :
    values.foldl Nat.lcm initial ∣ m ↔ initial ∣ m ∧ ∀ x ∈ values, x ∣ m := by
  induction values generalizing initial with
  | nil => simp
  | cons n values ih =>
    simp only [List.foldl_cons, ih, Nat.lcm_dvd_iff, List.forall_mem_cons, and_assoc]

private theorem computeLCM_eq (k : Nat) : computeLCM k = witnessLCM k := by
  have spec (m : Nat) : computeLCM k ∣ m ↔ witnessLCM k ∣ m := by
    rw [computeLCM, foldl_lcm_dvd_iff, witnessLCM, Finset.lcm_dvd_iff]
    simp only [one_dvd, true_and, id_eq]
    have mem (x : Nat) : x ∈ List.range' 1 k ↔ x ∈ Finset.Icc 1 k := by
      rw [List.mem_range', Finset.mem_Icc]
      constructor
      · rintro ⟨i, hi, rfl⟩
        simp only [one_mul]
        omega
      · rintro ⟨h₁, h₂⟩
        refine ⟨x - 1, by omega, ?_⟩
        simp only [one_mul]
        omega
    simp only [mem]
  exact Nat.dvd_antisymm ((spec _).2 (dvd_refl _)) ((spec _).1 (dvd_refl _))

private def Row.witness (row : Row) (primes : List Nat) : Option Nat :=
  match row.code with
  | .literal n => some n
  | .sieve s h t => do
      guard (s ≤ row.upper ∧ 2 ≤ h ∧ h ≤ row.upper + 1 ∧ 1 ≤ t)
      let numerator := t * computeLCM row.upper * (primes.filter (· ≤ s)).prod
      let divisor := (primes.filter (h ≤ ·)).prod
      guard (numerator % divisor = 0)
      return numerator / divisor - 1

private def Row.checkWitness (row : Row) (primes : List Nat) (n : Nat) : Bool :=
  decide (row.upper + 1 < n ∧ n < computeLCM row.lower) &&
    primes.all (fun p => checkDigits p (row.upper.log2 + 1) (max row.lower p) row.upper n)

private theorem Row.checkWitness_sound {row : Row} {k n : Nat}
    (hlo : row.lower ≤ k) (hhi : k ≤ row.upper)
    (h : row.checkWitness (primesThrough row.upper) n = true) :
    IsWitness k n := by
  simp only [Row.checkWitness, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  apply isWitness_of_intervalDigits hlo hhi h.1.1 (by simpa only [computeLCM_eq] using h.1.2)
  intro p hp hpb j
  exact checkDigits_sound (max_le (hlo.trans hhi) hpb) (h.2 p (mem_primesThrough hp hpb)) j

private def checkRows (stop : Nat) : Nat → List Row → Bool
  | start, [] => start == stop
  | start, row :: rest =>
      decide (row.lower = start ∧ start ≤ row.upper ∧ row.upper < stop) &&
        (let primes := primesThrough row.upper
         match row.witness primes with
         | none => false
         | some n => row.checkWitness primes n) &&
        checkRows stop (row.upper + 1) rest

private theorem checkRows_sound {stop start k : Nat} {rows : List Row}
    (h : checkRows stop start rows = true) (hstart : start ≤ k) (hstop : k < stop) :
    ∃ n, IsWitness k n := by
  induction rows generalizing start with
  | nil =>
    have heq : start = stop := by simpa [checkRows] using h
    omega
  | cons row rest ih =>
    simp only [checkRows, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases hk : k ≤ row.upper
    · have hlo : row.lower ≤ k := h.1.1.1.trans_le hstart
      cases hw : row.witness (primesThrough row.upper) with
      | none => simp [hw] at h
      | some n =>
        exact ⟨n, Row.checkWitness_sound hlo hk (by simpa [hw] using h.1.2)⟩
    · exact ih h.2 (by omega)

private def checkBatch (start stop : Nat) (entries : List (List Nat)) : Bool :=
  (entries.mapM decodeRow).any (checkRows stop start)

private theorem checkBatch_sound {start stop k : Nat} {entries : List (List Nat)}
    (h : checkBatch start stop entries = true) (hlo : start ≤ k) (hhi : k < stop) :
    ∃ n, IsWitness k n := by
  unfold checkBatch at h
  cases hparse : entries.mapM decodeRow with
  | none => simp [hparse] at h
  | some rows =>
    exact checkRows_sound (by simpa [hparse] using h) hlo hhi

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem rows1To7_check :
    checkBatch 7 14 (readWitnessRows "cert.txt" from 1 take 7) = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem rows8To14_check :
    checkBatch 14 23 (readWitnessRows "cert.txt" from 8 take 7) = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem rows15To18_check :
    checkBatch 23 36 (readWitnessRows "cert.txt" from 15 take 4) = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem rows19To22_check :
    checkBatch 36 52 (readWitnessRows "cert.txt" from 19 take 4) = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem rows23To26_check :
    checkBatch 52 72 (readWitnessRows "cert.txt" from 23 take 4) = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem rows27To30_check :
    checkBatch 72 97 (readWitnessRows "cert.txt" from 27 take 4) = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem rows31To34_check :
    checkBatch 97 126 (readWitnessRows "cert.txt" from 31 take 4) = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem rows35To37_check :
    checkBatch 126 151 (readWitnessRows "cert.txt" from 35 take 3) = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem rows38To40_check :
    checkBatch 151 179 (readWitnessRows "cert.txt" from 38 take 3) = true := by
  decide +kernel

/-- Every index from 7 to 178 has a source witness from a checked row of `cert.txt`. -/
theorem witness_from_7_through_178 {k : Nat} (hlo : 7 ≤ k) (hhi : k ≤ 178) :
    ∃ n, IsWitness k n := by
  by_cases h₁ : k < 14
  · exact checkBatch_sound rows1To7_check hlo h₁
  by_cases h₂ : k < 23
  · exact checkBatch_sound rows8To14_check (by omega) h₂
  by_cases h₃ : k < 36
  · exact checkBatch_sound rows15To18_check (by omega) h₃
  by_cases h₄ : k < 52
  · exact checkBatch_sound rows19To22_check (by omega) h₄
  by_cases h₅ : k < 72
  · exact checkBatch_sound rows23To26_check (by omega) h₅
  by_cases h₆ : k < 97
  · exact checkBatch_sound rows27To30_check (by omega) h₆
  by_cases h₇ : k < 126
  · exact checkBatch_sound rows31To34_check (by omega) h₇
  by_cases h₈ : k < 151
  · exact checkBatch_sound rows35To37_check (by omega) h₈
  exact checkBatch_sound rows38To40_check (by omega) (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem rows41To44_check :
    checkBatch 179 221 (readWitnessRows "cert.txt" from 41 take 4) = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem rows45To48_check :
    checkBatch 221 269 (readWitnessRows "cert.txt" from 45 take 4) = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem rows49To52_check :
    checkBatch 269 323 (readWitnessRows "cert.txt" from 49 take 4) = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem rows53To56_check :
    checkBatch 323 384 (readWitnessRows "cert.txt" from 53 take 4) = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem rows57To60_check :
    checkBatch 384 452 (readWitnessRows "cert.txt" from 57 take 4) = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem rows61To64_check :
    checkBatch 452 528 (readWitnessRows "cert.txt" from 61 take 4) = true := by
  decide +kernel

/-- Every index from 7 to 527 has a source witness from a checked row of `cert.txt`. -/
theorem witness_from_7_through_527 {k : Nat} (hlo : 7 ≤ k) (hhi : k ≤ 527) :
    ∃ n, IsWitness k n := by
  by_cases h₀ : k < 179
  · exact witness_from_7_through_178 hlo (by omega)
  by_cases h₁ : k < 221
  · exact checkBatch_sound rows41To44_check (by omega) h₁
  by_cases h₂ : k < 269
  · exact checkBatch_sound rows45To48_check (by omega) h₂
  by_cases h₃ : k < 323
  · exact checkBatch_sound rows49To52_check (by omega) h₃
  by_cases h₄ : k < 384
  · exact checkBatch_sound rows53To56_check (by omega) h₄
  by_cases h₅ : k < 452
  · exact checkBatch_sound rows57To60_check (by omega) h₅
  exact checkBatch_sound rows61To64_check (by omega) (by omega)

/-- The first 14 rows cover all indices from 7 to 22. -/
theorem witness_from_7_through_22 {k : Nat} (hlo : 7 ≤ k) (hhi : k ≤ 22) :
    ∃ n, IsWitness k n :=
  witness_from_7_through_178 hlo (by omega)

end ErdosSelfridgeInterval
