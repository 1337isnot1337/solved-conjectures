import HookAudit
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! Arithmetic model of the limb loops in hook_audit.cpp.
The pairs are the two inputs, least significant words first.
The final carry or borrow can be dropped modulo the full word size. -/

namespace HookAudit

def base : ℤ := 2^64

def signed (sub : Bool) (x : ℤ) : ℤ := if sub then -x else x

def word (sub : Bool) (x y c : ℤ) : ℤ × ℤ :=
  let w := (x + signed sub (y+c)) % (2^128)
  (w % base, w / (if sub then 2^127 else base))

theorem word_correct (sub : Bool) {x y c : ℤ} (hx : 0 ≤ x ∧ x < base)
    (hy : 0 ≤ y ∧ y < base) (hc : 0 ≤ c ∧ c ≤ 1) :
    let r := word sub x y c
    (0 ≤ r.1 ∧ r.1 < base) ∧ (0 ≤ r.2 ∧ r.2 ≤ 1) ∧
      r.1 + base * signed sub r.2 = x + signed sub (y+c) := by
  cases sub <;> norm_num [word, signed, base] at * <;> omega

def pack (f : ℤ × ℤ → ℤ) : List (ℤ × ℤ) → ℤ
  | [] => 0
  | p :: ps => f p + base * pack f ps

def words (sub : Bool) : List (ℤ × ℤ) → ℤ → ℤ × ℤ
  | [], c => (0, c)
  | (x,y) :: ps, c =>
    let w := word sub x y c
    let r := words sub ps w.2
    (w.1 + base * r.1, r.2)

def legal (ps : List (ℤ × ℤ)) : Prop :=
  ∀ p ∈ ps, (0 ≤ p.1 ∧ p.1 < base) ∧ (0 ≤ p.2 ∧ p.2 < base)

theorem words_correct (sub : Bool) (ps : List (ℤ × ℤ)) (h : legal ps)
    {c : ℤ} (hc : 0 ≤ c ∧ c ≤ 1) :
    let r := words sub ps c
    r.1 + base ^ ps.length * signed sub r.2 =
      pack Prod.fst ps + signed sub (pack Prod.snd ps + c) := by
  induction ps generalizing c with
  | nil => simp [pack, words]
  | cons p ps ih =>
    obtain ⟨x, y⟩ := p
    obtain ⟨hx, hy⟩ := h (x,y) List.mem_cons_self
    obtain ⟨_, carry, eq⟩ := word_correct sub hx hy hc
    have tail := ih (fun q hq => h q (List.mem_cons_of_mem _ hq)) carry
    dsimp only [words, pack, List.length_cons]
    rw [pow_succ]
    cases sub <;> simp only [signed, Bool.false_eq_true, ite_true, ite_false] at eq tail ⊢ <;>
      linear_combination eq + base * tail

theorem words_mod (sub : Bool) (ps : List (ℤ × ℤ)) (h : legal ps) :
    (words sub ps 0).1 ≡ pack Prod.fst ps + signed sub (pack Prod.snd ps)
      [ZMOD base ^ ps.length] := by
  have eq := words_correct sub ps h (c := 0) (by decide)
  simp only [add_zero] at eq
  rw [← eq]
  exact (Int.modEq_iff_dvd.mpr ⟨signed sub (words sub ps 0).2, by ring⟩)

theorem widths : base^4 = 2*(2:ℤ)^255 ∧ base^6 = 2*(2:ℤ)^383 := by
  decide +kernel

end HookAudit
