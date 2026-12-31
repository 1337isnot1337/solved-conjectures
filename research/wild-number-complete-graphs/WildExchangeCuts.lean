import WildTwoExchanges
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Powerset

/-!
# Checking the cuts of an eleven-triple layout

The bits of a 4096-bit natural number run over all subsets of the eleven
blocks and the root. For each port we mark the cuts its matching edge
leaves, in the direction from that port to its mate.
-/

set_option exponentiation.threshold 4096

namespace WildExchange
open Finset WildFour

private def index : Option Block → Fin 12
  | none => 11
  | some i => i.castSucc

private def side (j : Fin 4096) :=
  univ.filter fun b : Option Block => j.val.testBit (index b).val

private theorem side_bij : Function.Bijective side := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_, by simp [Block, Fintype.card_finset]⟩
  intro j k e
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 12
  · have onto : ∀ a : Fin 12, ∃ b, index b = a := by decide +kernel
    obtain ⟨b, hb⟩ := onto ⟨i, hi⟩
    have h : b ∈ side j ↔ b ∈ side k := by rw [e]
    apply Bool.eq_iff_iff.mpr
    simpa only [side, mem_filter, mem_univ, true_and, hb] using h
  · have bound : 4096 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide : 0 < 2) (show 12 ≤ i by omega)
    rw [Nat.testBit_lt_two_pow (j.isLt.trans_le bound), Nat.testBit_lt_two_pow (k.isLt.trans_le bound)]

private theorem empty_side : side 0 = ∅ := by
  ext b
  simp [side]

private theorem all_side : side 4095 = univ := by
  have h : ∀ b : Option Block, (4095 : ℕ).testBit (index b).val = true := by decide +kernel
  ext b
  simp [side, h]

private def full : ℕ := 2^4096 - 1

/-- Alternating runs of zeroes and ones of length 2^i. -/
private def digit (i : Fin 12) : ℕ :=
  let run := 2 ^ (2 ^ i.val)
  full / (run + 1) * run

private theorem full_bit (n : ℕ) : full.testBit n = decide (n < 4096) :=
  Nat.testBit_two_pow_sub_one 4096 n

private theorem digit_test (i : Fin 12) (j : Fin 4096) :
    (digit i).testBit j.val = j.val.testBit i.val := by
  -- Shifting the complemented column by one run gives the column back.
  have flip : ∀ k : Fin 12, digit k = (full ^^^ digit k) <<< (2 ^ k.val) := by
    decide +kernel
  suffices ∀ n < 4096, (digit i).testBit n = n.testBit i.val from this _ j.isLt
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    rw [flip i, Nat.testBit_shiftLeft]
    by_cases ge : n ≥ 2 ^ i.val
    · have lt : n - 2 ^ i.val < n := Nat.sub_lt
        (lt_of_lt_of_le (Nat.two_pow_pos _) ge) (Nat.two_pow_pos _)
      rw [decide_eq_true ge, Bool.true_and, Nat.testBit_xor, full_bit,
        decide_eq_true (lt_trans lt hn), Bool.true_xor, ih _ lt (lt_trans lt hn)]
      exact (Nat.testBit_two_pow_add_eq (n - 2 ^ i.val) i.val).symm.trans
        (by rw [Nat.add_sub_of_le ge])
    · rw [decide_eq_false ge, Bool.false_and, Nat.testBit_lt_two_pow (lt_of_not_ge ge)]

private def ports : List (Option Port) := none ::
  (List.finRange 11).flatMap fun b => (List.finRange 3).map fun i => some (b, i)

private theorem all_ports (p : Option Port) : p ∈ ports := by
  cases p with
  | none => exact List.mem_cons_self
  | some p => exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr
      ⟨p.1, List.mem_finRange _, List.mem_map.mpr ⟨p.2, List.mem_finRange _, rfl⟩⟩)

variable {V C : Type*} (F : Factorization V C) (L : Layout V) (c : C)

private def mark (ps : List (Option Port)) : ℕ :=
  ps.foldr (fun p acc =>
    let q := L.symm (F.mate c (L p))
    (digit (index (p.map Prod.fst)) &&& (full ^^^ digit (index (q.map Prod.fst)))) ||| acc)
    (1 ||| 2^4095)

private theorem mark_spec (j : Fin 4096) (ps : List (Option Port)) :
    (mark F L c ps).testBit j.val = false ↔
    j ≠ 0 ∧ j ≠ 4095 ∧ ∀ p ∈ ps, p.map Prod.fst ∈ side j →
        (L.symm (F.mate c (L p))).map Prod.fst ∈ side j := by
  induction ps with
  | nil =>
    change ((1 ||| 2^4095 : ℕ).testBit j.val = false) ↔ _
    rw [Nat.testBit_or, Bool.or_eq_false_iff, Nat.testBit_two_pow,
      ← Bool.not_eq_true, Nat.testBit_one_eq_true_iff_self_eq_zero]
    rw [decide_eq_false_iff_not, show 4095 = j.val ↔ j.val = 4095 from eq_comm]
    simp only [Ne, Fin.ext_iff, List.not_mem_nil, false_implies, implies_true, and_true]
    rfl
  | cons p ps ih =>
    change ((digit (index (p.map Prod.fst)) &&& (full ^^^ digit (index
      ((L.symm (F.mate c (L p))).map Prod.fst)))) ||| mark F L c ps).testBit j.val = false ↔ _
    rw [Nat.testBit_or, Bool.or_eq_false_iff, ih]
    have hf : full.testBit j.val = true := by rw [full_bit, decide_eq_true j.isLt]
    simp only [Nat.testBit_and, Nat.testBit_xor, hf, digit_test,
      side, mem_filter, mem_univ, true_and, List.forall_mem_cons]
    simp only [Bool.and_eq_false_imp, Bool.true_bne, Bool.not_eq_false']
    tauto

/-- A set bit witnesses an outgoing edge or one of the two trivial cuts. -/
def failedTest : Bool := (mark F L c ports &&& full) != full

theorem failedTest_iff : failedTest F L c = true ↔ Fails F L c := by
  simp only [failedTest, bne_iff_ne]
  constructor
  · intro h
    have miss : ∃ j : Fin 4096, (mark F L c ports).testBit j.val = false := by
      by_contra! hn
      apply h
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_and]
      by_cases hi : i < 4096
      · rw [show (mark F L c ports).testBit i = true from Bool.eq_true_of_not_eq_false (hn ⟨i, hi⟩), Bool.true_and]
      · rw [full_bit, decide_eq_false hi, Bool.and_false]
    obtain ⟨j, hj⟩ := miss
    obtain ⟨ne, nu, closed⟩ := (mark_spec F L c j ports).mp hj
    exact ⟨side j, nonempty_iff_ne_empty.mpr (by rw [← empty_side]; exact side_bij.1.ne ne),
      by rw [← all_side]; exact side_bij.1.ne nu, fun p => closed p (all_ports p)⟩
  · rintro ⟨U, ne, nu, closed⟩ eq
    obtain ⟨j, rfl⟩ := side_bij.2 U
    have h := (mark_spec F L c j ports).mpr
      ⟨fun e => ne.ne_empty (by rw [e, empty_side]), fun e => nu (by rw [e, all_side]),
        fun p _ => closed p⟩
    have bit := congrArg (fun w : ℕ => w.testBit j.val) eq
    simp only [Nat.testBit_and, h, full_bit, decide_eq_true j.isLt, Bool.false_and] at bit
    contradiction

end WildExchange
