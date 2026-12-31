import WildSectorShape

/-!
# Exhausting normalized rows

Build one permutation r with prescribed r(0) and r(1).
The three sets in a prefix mark the values already used by
r, by r minus the identity, and by r minus a reference row.
With reference zero the last condition just repeats the first.
Only leaves read the supplied hints. The proof gives coverage
even if an untrusted source supplies all the hints.
-/

namespace WildExchange.Sectors.Rows
open Cyclic

abbrev Row := Block → Block

structure Legal (b r : Row) : Prop where
  zero : r 0 = 0
  one : Function.Injective r
  two : Function.Injective (fun i => r i - i)
  three : Function.Injective (fun i => r i - b i)

def empty : Row := fun _ => 0

structure Pre where
  used : ℕ
  first : ℕ
  second : ℕ
  out : Row

def start : Pre := ⟨0,0,0,empty⟩

private def shift (n : ℕ) (u : Block) :=
  (n <<< u.val) ||| (n >>> (11-u.val))

private theorem shift_bit (n : ℕ) (u k : Block) (bound : n < 2048) :
    (shift n u).testBit k.val = n.testBit (k-u).val := by
  rw [shift,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_shiftRight]
  have diff : ∀ x y : Block, (x-y).val =
      if x.val ≥ y.val then x.val-y.val else 11-y.val+x.val := by decide +kernel
  rw [diff]
  by_cases h : k.val ≥ u.val
  · have z : 2048 ≤ 2^(11-u.val+k.val) :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (show 11 ≤ _ by omega)
    rw [ite_eq_left h,decide_eq_true h,Bool.true_and,Nat.testBit_lt_two_pow (bound.trans_le z),Bool.or_false]
  rw [ite_eq_right h,decide_eq_false h,Bool.false_and,Bool.false_or]

def forbidden (b : Row) (p : Pre) (i : Block) :=
  p.used ||| shift p.first i ||| shift p.second (b i)

private def mark (n : ℕ) (x : Block) := n ||| (1 <<< x.val)

private theorem mark_bit (n : ℕ) (x y : Block) :
    (mark n x).testBit y.val = true ↔ n.testBit y.val = true ∨ x = y := by
  rw [mark,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,
    decide_eq_true_eq,Fin.ext_iff]

private theorem bounded (n : ℕ) (x : Block) (h : n < 2048) : mark n x < 2048 := by
  change n ||| (1 <<< x.val) < 2^11
  apply Nat.or_lt_two_pow
  · exact h
  rw [Nat.shiftLeft_eq,Nat.one_mul]
  exact Nat.pow_lt_pow_right (by decide) x.isLt

def put (b : Row) (p : Pre) (i y : Block) : Pre :=
  ⟨mark p.used y,mark p.first (y-i),mark p.second (y-b i),
    fun j => if j = i then y else p.out j⟩

private structure Ready (b r : Row) (p : Pre) (l : List Block) : Prop where
  a : p.first < 2048
  d : p.second < 2048
  written : ∀ i ∉ l, p.out i = r i
  free : ∀ i ∈ l, p.used.testBit (r i).val = false ∧
    p.first.testBit (r i-i).val = false ∧ p.second.testBit (r i-b i).val = false

private theorem clear {b r : Row} {p : Pre} {i : Block} {l : List Block}
    (h : Ready b r p (i::l)) : (forbidden b p i).testBit (r i).val = false := by
  obtain ⟨a,c,d⟩ := h.free i List.mem_cons_self
  rw [forbidden,Nat.testBit_or,Nat.testBit_or,shift_bit _ _ _ h.a,shift_bit _ _ _ h.d,
    a,c,d]
  rfl

private theorem advance {b r : Row} {p : Pre} {i : Block} {l : List Block}
    (ok : Legal b r) (nd : (i::l).Nodup)
    (h : Ready b r p (i::l)) : Ready b r (put b p i (r i)) l := by
  refine ⟨bounded _ _ h.a,bounded _ _ h.d,?_,?_⟩
  · intro j hj
    by_cases e : j = i
    · simp [put,e]
    exact (ite_eq_right e).trans (h.written j (by simp [e,hj]))
  intro j hj
  have ne : i ≠ j := fun e => (List.nodup_cons.mp nd).1 (e.symm ▸ hj)
  obtain ⟨a,c,d⟩ := h.free j (List.mem_cons_of_mem i hj)
  simp only [put,← Bool.not_eq_true,mark_bit,a,c,d,Bool.false_eq_true,false_or]
  exact ⟨ok.one.ne ne,ok.two.ne ne,ok.three.ne ne⟩

private def sweep (f : Block → ℕ → ℕ) : List Block → ℕ → ℕ
  | [], z => z
  | i::is, z =>
    let t := f i z
    if t = 0 then 0 else
      -- Force a numeral between siblings even when there are no accepted leaves.
      sweep f is (t ||| 0)

private theorem swept (f : Block → ℕ → ℕ) (l : List Block) (z : ℕ)
    (ok : sweep f l z ≠ 0) (i : Block) (hi : i ∈ l) : ∃ t, f i t ≠ 0 := by
  induction l generalizing z with
  | nil => simp at hi
  | cons k l ih =>
    rw [sweep] at ok
    by_cases n : f k z = 0
    · simp [n] at ok
    rw [ite_eq_right n] at ok
    rcases List.mem_cons.mp hi with rfl|g
    · exact ⟨z,n⟩
    exact ih _ ok g

abbrev Finish := Row → ℕ → Bool

def visit (b : Row) (bits : ℕ) (accept : Finish) : List Block → Pre → ℕ → ℕ
  | [], p, z => if accept p.out (z % 2^bits) then z >>> bits else 0
  | i::is, p, z =>
    let m := forbidden b p i
    sweep (fun y u => if m.testBit y.val then u else
      visit b bits accept is (put b p i y) u) (List.finRange 11) z

private theorem complete {b r : Row} (ok : Legal b r) (bits : ℕ) (a : Finish)
    (l : List Block) (nd : l.Nodup) (p : Pre) (h : Ready b r p l)
    (z : ℕ) (s : visit b bits a l p z ≠ 0) : ∃ k, a r k = true := by
  induction l generalizing p z with
  | nil =>
    have e : p.out = r := funext fun j => h.written j (by simp)
    rw [visit,e] at s
    split at s
    · exact ⟨_,‹_›⟩
    contradiction
  | cons i l ih =>
    rw [visit] at s
    obtain ⟨t,u⟩ := swept _ _ _ s (r i) (List.mem_finRange _)
    rw [clear h] at u
    exact ih (List.nodup_cons.mp nd).2 _ (advance ok nd h) t u

private def rest : List Block := [2,3,4,5,6,7,8,9,10]

def run (b : Row) (bits : ℕ) (a : Finish) (k : Block) (z : ℕ) :=
  let p := put b start 0 0
  if (forbidden b p 1).testBit k.val then 1
  else visit b bits a rest (put b p 1 k) z

theorem sound {b r : Row} (ok : Legal b r) (bits : ℕ) (a : Finish) (z : Block → ℕ)
    (s : ∀ k, run b bits a k (z k) ≠ 0) : ∃ k, a r k = true := by
  have nd : (0::1::rest).Nodup := by decide
  have ready : Ready b r start (0::1::rest) := by
    refine ⟨by decide,by decide,?_,?_⟩
    · intro i hi
      have all : ∀ j : Block, j ∈ 0::1::rest := by decide
      exact (hi (all i)).elim
    intros
    simp [start]
  have e := advance ok nd ready
  rw [ok.zero] at e
  have z1 := s (r 1)
  simp only [run,clear e,Bool.false_eq_true,ite_false] at z1
  have n := (List.nodup_cons.mp nd).2
  exact complete ok bits a rest (List.nodup_cons.mp n).2 _ (advance ok n e) _ z1

end WildExchange.Sectors.Rows
