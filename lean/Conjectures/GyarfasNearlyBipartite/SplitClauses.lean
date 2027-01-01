import Conjectures.GyarfasNearlyBipartite.SplitPairs
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Push

/-!
# The constraints on a split configuration

A configuration consists of the retained sites on one pseudoline and the bits at the eleven ports.
This file states the constraints of the disk calculation and puts them in the form evaluated by the
search.
-/

namespace GyarfasNearlyBipartite

/-- The attachment bit at gate `h` of port `i`: starting from the bit `c i` at gate `10`, it changes
at each retained site `(i, k)` with `k` greater than `h`. The site `(i, 2 t + 3)` is retained when
`cut i t` is true. -/
def gateBit (cut : ℕ → ℕ → Bool) (c : ℕ → Bool) (i h : ℕ) : Bool :=
  c i ^^ (Nat.blt h 3 && cut i 0) ^^ (Nat.blt h 5 && cut i 1) ^^ (Nat.blt h 7 && cut i 2) ^^
    (Nat.blt h 9 && cut i 3)

/-- The branch ports, gates and bits of the six tests at specified gates. -/
def gateTests : List (List (ℕ × ℕ × Bool)) :=
  [[(1, 5, false), (3, 2, true), (7, 7, false), (8, 5, true)],
   [(0, 4, false), (3, 5, true), (5, 9, false), (8, 2, true)],
   [(2, 5, false), (4, 7, false), (6, 3, false), (9, 5, false)],
   [(0, 9, false), (2, 5, false), (4, 7, true), (5, 2, false)],
   [(0, 4, false), (3, 5, true), (5, 3, false), (8, 2, true)],
   [(3, 8, false), (4, 6, false), (7, 6, false), (9, 2, false)]]

/-- Port `p` after the rotation by `r`, or after the reflection followed by this rotation. -/
def movedPort (d : Bool) (r p : ℕ) : ℕ := if d then (r + 11 - p) % 11 else (r + p) % 11

/-- Reflection exchanges gate `h` with gate `11 - h`. -/
def movedGate (d : Bool) (h : ℕ) : ℕ := if d then 11 - h else h

/-- The necessary conditions of the disk calculation, normalized so that there is a split at the
site `(0, 3)` or `(0, 5)` and the bit at gate `10` of port `0` is zero. -/
structure SplitConfiguration (cut : ℕ → ℕ → Bool) (c : ℕ → Bool) : Prop where
  pair : ∀ i < 11, ∀ t < 4, ∀ i' < 11, ∀ t' < 4, (i, t) ≠ (i', t') →
    cut i t = true → cut i' t' = true → pairOK (i, 2 * t + 3) (i', 2 * t' + 3) = true
  partner : ∀ i < 11, ∀ t < 4, cut i t = true →
    gateBit cut c ((i + 55 - 5 * (2 * t + 3)) % 11) 10 =
      gateBit cut c (((i + 55 - 5 * (2 * t + 3)) % 11 + 5) % 11) 1
  test : ∀ T ∈ gateTests, ∀ (d : Bool), ∀ r < 11, ∀ s : Bool,
    ¬∀ e ∈ T, gateBit cut c (movedPort d r e.1) (movedGate d e.2.1) = (e.2.2 ^^ s)
  site : cut 0 0 = true ∨ cut 0 1 = true
  bit : c 0 = false

/-! ### Encoding by numbers below `32` -/

/-- The bit at gate `10` and the four sites of a port. -/
def portCode (cut : ℕ → ℕ → Bool) (c : ℕ → Bool) (i : ℕ) : ℕ :=
  (c i).toNat + 2 * (cut i 0).toNat + 4 * (cut i 1).toNat + 8 * (cut i 2).toNat +
    16 * (cut i 3).toNat

/-- The bit at gate `h` in terms of the code. -/
def codeBit (v h : ℕ) : Bool :=
  v.testBit 0 ^^ (Nat.blt h 3 && v.testBit 1) ^^ (Nat.blt h 5 && v.testBit 2) ^^
    (Nat.blt h 7 && v.testBit 3) ^^ (Nat.blt h 9 && v.testBit 4)

theorem code_bits : ∀ a b0 b1 b2 b3 : Bool,
    let v := a.toNat + 2 * b0.toNat + 4 * b1.toNat + 8 * b2.toNat + 16 * b3.toNat
    v < 32 ∧ v.testBit 0 = a ∧ v.testBit 1 = b0 ∧ v.testBit 2 = b1 ∧ v.testBit 3 = b2 ∧
      v.testBit 4 = b3 := by decide

theorem portCode_lt (cut c i) : portCode cut c i < 32 := (code_bits _ _ _ _ _).1

theorem portCode_zero (cut c i) : (portCode cut c i).testBit 0 = c i := (code_bits _ _ _ _ _).2.1

theorem portCode_succ (cut c i) (t : ℕ) (ht : t < 4) :
    (portCode cut c i).testBit (t + 1) = cut i t := by
  obtain ⟨-, -, h0, h1, h2, h3⟩ := code_bits (c i) (cut i 0) (cut i 1) (cut i 2) (cut i 3)
  interval_cases t <;> assumption

theorem codeBit_portCode (cut c i h) : codeBit (portCode cut c i) h = gateBit cut c i h := by
  rw [codeBit, gateBit, portCode_zero, portCode_succ cut c i 0 (by omega),
    portCode_succ cut c i 1 (by omega), portCode_succ cut c i 2 (by omega),
    portCode_succ cut c i 3 (by omega)]

/-- The numbers below `n` with a property, as the bits of a number. -/
def maskOf (P : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n + 1 => maskOf P n ||| bif P n then 2 ^ n else 0

theorem testBit_maskOf (P : ℕ → Bool) : ∀ n v, (maskOf P n).testBit v = (decide (v < n) && P v) := by
  intro n
  induction n with
  | zero => intro v; simp [maskOf]
  | succ n ih =>
    intro v
    rw [maskOf, Nat.testBit_or, ih]
    by_cases hv : v = n
    · subst hv
      cases P v <;> simp
    · have h1 : (bif P n then 2 ^ n else 0).testBit v = false := by
        cases P n <;> simp [Ne.symm hv]
      have h2 : decide (v < n + 1) = decide (v < n) := by
        rw [decide_eq_decide]; omega
      rw [h1, h2, Bool.or_false]

/-- A conjunction of conditions on the codes of some ports, given by pairs of a port and the set of
codes that satisfy the condition. -/
abbrev Clause : Type := List (ℕ × ℕ)

/-- The constraint as a clause: the listed conditions never hold together. -/
def clauseOf : SplitTag → Clause
  | .norm => [(0, maskOf (fun v => v.testBit 0 || !(v.testBit 1 || v.testBit 2)) 32)]
  | .conflict j t i => [(j, maskOf (fun v => v.testBit (t + 1)) 32),
      (i, maskOf (fun v => [0, 1, 2, 3].any fun u => v.testBit (u + 1) &&
        !pairTable.testBit (44 * (4 * j + t) + (4 * i + u))) 32)]
  | .partner i t s => [(i, maskOf (fun v => v.testBit (t + 1)) 32),
      ((i + 55 - 5 * (2 * t + 3)) % 11, maskOf (fun v => codeBit v 10 == s) 32),
      (((i + 55 - 5 * (2 * t + 3)) % 11 + 5) % 11, maskOf (fun v => codeBit v 1 != s) 32)]
  | .test q d r s => (gateTests.getD q []).map fun e =>
      (movedPort d r e.1, maskOf (fun v => codeBit v (movedGate d e.2.1) == (e.2.2 ^^ s)) 32)

/-- The indices of a constraint are in range. -/
def tagOK : SplitTag → Bool
  | .norm => true
  | .conflict j t i => Nat.blt j 11 && Nat.blt t 4 && Nat.blt i 11 && !(Nat.beq i j)
  | .partner i t _ => Nat.blt i 11 && Nat.blt t 4
  | .test q _ r _ => Nat.blt q 6 && Nat.blt r 11

/-- Every constraint holds: its conditions are not all satisfied. -/
theorem clause_holds {cut : ℕ → ℕ → Bool} {c : ℕ → Bool} (h : SplitConfiguration cut c)
    (T : SplitTag) (hT : tagOK T = true) :
    ∃ e ∈ clauseOf T, e.2.testBit (portCode cut c e.1) = false := by
  by_contra hcon
  push Not at hcon
  simp only [ne_eq, Bool.not_eq_false] at hcon
  have key : ∀ i P, (i, maskOf P 32) ∈ clauseOf T → P (portCode cut c i) = true := by
    intro i P hi
    have := hcon _ hi
    rw [testBit_maskOf, Bool.and_eq_true] at this
    exact this.2
  cases T with
  | norm =>
    have h1 := key 0 _ (List.mem_singleton.2 rfl)
    rw [portCode_zero, portCode_succ cut c 0 0 (by omega), portCode_succ cut c 0 1 (by omega),
      h.bit] at h1
    rcases h.site with h2 | h2 <;> rw [h2] at h1 <;> simp at h1
  | conflict j t i =>
    simp only [tagOK, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true', ← Bool.not_eq_true,
      Nat.beq_eq] at hT
    obtain ⟨⟨⟨hj, ht⟩, hi⟩, hij⟩ := hT
    have h1 := key j _ (List.mem_cons_self ..)
    have h2 := key i _ (List.mem_cons_of_mem _ (List.mem_singleton.2 rfl))
    rw [portCode_succ cut c j t ht] at h1
    rw [List.any_eq_true] at h2
    obtain ⟨u, hu, h2⟩ := h2
    have hu : u < 4 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu; omega
    rw [Bool.and_eq_true, portCode_succ cut c i u hu, Bool.not_eq_true'] at h2
    have hne : (j, t) ≠ (i, u) := fun e => hij (Prod.ext_iff.1 e).1.symm
    rw [pairTable_sound j hj t ht i hi u hu (h.pair j hj t ht i hi u hu hne h1 h2.1) hne] at h2
    exact absurd h2.2 (by simp)
  | partner i t s =>
    simp only [tagOK, Bool.and_eq_true, Nat.blt_eq] at hT
    have h1 := key _ _ (List.mem_cons_self ..)
    have h2 := key _ _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have h3 := key _ _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton.2 rfl)))
    rw [portCode_succ cut c i t hT.2] at h1
    rw [codeBit_portCode, beq_iff_eq] at h2
    rw [codeBit_portCode, bne_iff_ne] at h3
    exact h3 ((h.partner i hT.1 t hT.2 h1).symm.trans h2)
  | test q d r s =>
    simp only [tagOK, Bool.and_eq_true, Nat.blt_eq] at hT
    have hq : gateTests.getD q [] ∈ gateTests := by
      have := hT.1
      interval_cases q <;> simp [gateTests]
    refine h.test _ hq d r hT.2 s fun e he => ?_
    have h1 := key (movedPort d r e.1)
      (fun v => codeBit v (movedGate d e.2.1) == (e.2.2 ^^ s)) (List.mem_map.2 ⟨e, he, rfl⟩)
    rwa [codeBit_portCode, beq_iff_eq] at h1

/-! ### The form used in the search -/

/-- The position of a port in the search order `0, 1, 2, 8, 7, 5, 10, 4, 6, 9, 3`. -/
def position (i : ℕ) : ℕ := [0, 1, 2, 10, 7, 5, 8, 4, 3, 9, 6].getD i 0

/-- The port at a position of the search order. -/
def portAt (n : ℕ) : ℕ := [0, 1, 2, 8, 7, 5, 10, 4, 6, 9, 3].getD n 0

/-- The conditions before the last position, as the set of the codes violating one of them. Codes
at position `p` use the bits from `32 p` on. -/
def earlierPart (n : ℕ) (C : Clause) : ℕ :=
  C.foldr (fun e X => (bif Nat.beq (position e.1) n then 0
    else (2 ^ 32 - 1 ^^^ e.2) <<< (32 * position e.1)) ||| X) 0

/-- The condition at the last position. -/
def lastPart (n : ℕ) (C : Clause) : ℕ :=
  C.foldr (fun e X => bif Nat.beq (position e.1) n then e.2 else X) 0

/-- Ports are in range and exactly the last position is not exceeded. -/
def clauseOK (n : ℕ) (C : Clause) : Bool :=
  C.all (fun e => Nat.blt e.1 11 && Nat.ble (position e.1) n) &&
    (C.filter fun e => Nat.beq (position e.1) n).length == 1

theorem tags_ok : ((List.range 11).all fun n => (splitTags.getD n []).all fun T =>
    tagOK T && clauseOK n (clauseOf T)) = true := by decide +kernel

theorem levels_eq : ∀ n < 11, splitLevels.getD n [] = (splitTags.getD n []).map fun T =>
    (earlierPart n (clauseOf T), lastPart n (clauseOf T)) := by decide +kernel

end GyarfasNearlyBipartite
