import Conjectures.ErdosFaudreeOrdmanStarLinear
import Conjectures.ErdosFaudreeOrdmanStarOrbit
import Mathlib.Data.Nat.Pairing

/-! The row variables for one pair of masks. Slot 0 is the full mask,
slots 1 through q are the leaves, and the last two slots encode the
chosen pair. Full or singleton masks reuse their star slots. -/

namespace ErdosFaudreeOrdmanRectangle.Star
open Finset Lift
noncomputable section

structure Box where
  q : ℕ
  floor : ℕ
  num : ℕ
  den : ℕ
  lo : ℕ
  hi : ℕ
  p : ℕ
  r : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  limited : Bool

structure Inputs (B : Box) (Y : Mask B.q → Mask B.q → ℝ) : Prop where
  arm : ∀ i : Fin B.q, (B.floor:ℝ) ≤ 1000 * clipped Y univ {i}
  low : (B.lo:ℝ) ≤ -1000 * clipped Y univ univ
  high : -1000 * clipped Y univ univ ≤ B.hi
  lower : (B.p:ℝ) ≤ 1000*(∑ i : Fin B.q, clipped Y univ {i})
  upper : 1000*(∑ i : Fin B.q, clipped Y univ {i}) ≤ B.r
  limit : B.limited = true → 2*(∑ i : Fin B.q, clipped Y univ {i}) + 3*clipped Y univ univ ≤ 9/2

structure Pattern where
  a : ℕ
  b : ℕ
  d : ℕ

def slot (q : ℕ) (t : Pattern) (i : ℕ) : Mask q :=
  if i = 0 then univ else if i ≤ q then univ.filter (fun j => j.val+1 = i)
  else if i = q+1 then left q t.a else right q t.a t.b t.d

def first (q : ℕ) (t : Pattern) := if t.a = q then 0 else if t.a = 1 then 1 else q+1
def last (q : ℕ) (t : Pattern) := if t.b = q then 0 else q+2

variable {q : ℕ} {Y : Mask q → Mask q → ℝ} {B : Box}

def mask (t : Pattern) (e : Fin q ≃ Fin q) (i : ℕ) :=
  (slot q t i).map e.toEmbedding

theorem slot_zero (t : Pattern) (e : Fin q ≃ Fin q) : mask t e 0 = univ := by
  simp [mask,slot]

theorem slot_leaf (t : Pattern) (e : Fin q ≃ Fin q) (i : Fin q) :
    mask t e (i.val+1) = {e i} := by
  have id : (univ.filter fun j : Fin q => j.val+1 = i.val+1) = {i} := by
    ext
    simp [Fin.ext_iff]
  simp only [mask,slot,Nat.succ_ne_zero,ite_false,show i.val+1 ≤ q from i.isLt,ite_true,id]
  simp

theorem slot_first (q : ℕ) (t : Pattern) :
    slot q t (first q t) = left q t.a := by
  by_cases ha : t.a = q
  · ext i
    simp [first,ha,slot,left]
  by_cases ho : t.a = 1
  · by_cases he : q = 0
    · subst q; ext i; exact Fin.elim0 i
    ext i
    rw [first,ite_eq_right ha,ite_eq_left ho,slot,ite_eq_right (by decide),ite_eq_left (by omega)]
    simp [left,ho]
  simp [first,ha,ho,slot]

theorem slot_last (q : ℕ) (t : Pattern) (he : t.b = q → t.d = t.a) :
    slot q t (last q t) = right q t.a t.b t.d := by
  by_cases hb : t.b = q
  · ext i
    simp [last,hb,slot,right,he hb]
    omega
  simp [last,hb,slot]

def values (Y : Mask q → Mask q → ℝ) (t : Pattern) (e : Fin q ≃ Fin q) (w : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => w
  | n+2 => clipped Y (mask t e (Nat.unpair n).1) (mask t e (Nat.unpair n).2)

def edge (i j : ℕ) := var (Nat.pair (min i j) (max i j)+2)

variable {t : Pattern} {e : Fin q ≃ Fin q} {w : ℝ}

theorem eval_edge (h : Dual (masks q) Y) (i j : ℕ) :
    Eval (values Y t e w) (edge i j) (clipped Y (mask t e i) (mask t e j)) := by
  have eq := Eval.var (values Y t e w) (Nat.pair (min i j) (max i j)+2)
  simp only [values,Nat.unpair_pair] at eq
  rcases le_total i j with hi|hi
  · simpa only [edge,min_eq_left hi,max_eq_right hi] using eq
  rw [h.clipped_sym]
  simpa only [edge,min_eq_right hi,max_eq_left hi] using eq

def tally (f : ℕ → Form) : ℕ → Form
  | 0 => const 0
  | n+1 => add (tally f n) (f n)

theorem eval_tally {x : ℕ → ℝ} (hx : x 0 = 1) (n : ℕ) (f : ℕ → Form) (u : ℕ → ℝ)
    (hf : ∀ i, Eval x (f i) (u i)) :
    Eval x (tally f n) (∑ i : Fin n, u i.val) := by
  induction n with
  | zero => simpa [tally] using Eval.const hx 0
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    exact ih.add (hf n)

def arms (q i : ℕ) := tally (fun j => edge i (j+1)) q

theorem eval_arms (h : Dual (masks q) Y) (i : ℕ) :
    Eval (values Y t e w) (arms q i) (∑ j : Fin q, clipped Y (mask t e i) {j}) := by
  have eq : (∑ j : Fin q, clipped Y (mask t e i) {j}) =
      ∑ j : Fin q, clipped Y (mask t e i) (mask t e (j.val+1)) := by
    simp only [slot_leaf]
    exact (Equiv.sum_comp e (fun j => clipped Y (mask t e i) {j})).symm
  rw [eq]
  exact eval_tally rfl q _ (fun j => clipped Y (mask t e i) (mask t e (j+1)))
    (fun j => eval_edge h i (j+1))

def row (B : Box) (i : ℕ) := add (mul B.a (edge i 0)) (mul B.b (arms B.q i))

def response (B : Box) (Y : Mask B.q → Mask B.q → ℝ) (i : Mask B.q) :=
  (B.a:ℝ)*clipped Y i univ + (B.b:ℝ)*(∑ j : Fin B.q, clipped Y i {j})

theorem eval_row {Y : Mask B.q → Mask B.q → ℝ} {e : Fin B.q ≃ Fin B.q}
    (h : Dual (masks B.q) Y) (i : ℕ) :
    Eval (values Y t e w) (row B i) (response B Y (mask t e i)) := by
  have ec := eval_edge (t:=t) (e:=e) (w:=w) h i 0
  rw [slot_zero] at ec
  exact (ec.mul B.a).add ((eval_arms h i).mul B.b)

end
end ErdosFaudreeOrdmanRectangle.Star
