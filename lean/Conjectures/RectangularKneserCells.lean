import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
A block version of the rectangular Kneser counterexample of #1419.
One column pair x consists of the actual columns 2x+1 and 2x+2.
At scale r, empty 32 disjoint rectangles along an antidiagonal and
fill their translates one block to the right. The paired cells admit
an injection into any anchored test rectangle up to a boundary loss.
-/

namespace RectangularKneser
open Finset
noncomputable section

abbrev Point := ℕ × ℕ

def sums (A B : Set Point) : Set Point := {p | ∃ a ∈ A, ∃ b ∈ B, a + b = p}

def scale : ℕ → ℕ
  | 0 => 1
  | n+1 => 1024 * (n+1) * scale n

theorem scale_pos (n : ℕ) : 0 < scale n := by
  induction n with
  | zero => exact Nat.one_pos
  | succ n ih => rw [scale]; positivity

theorem growth (n : ℕ) : 1024 * scale n ≤ scale (n+1) := by
  rw [scale]
  exact Nat.mul_le_mul_right _ (by omega)

theorem increasing : StrictMono scale := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  have := growth n
  have := scale_pos n
  omega

theorem separated {n m : ℕ} (h : n < m) : 1024 * scale n ≤ scale m :=
  (growth n).trans (increasing.monotone h)

theorem large (n : ℕ) : n < scale n := by
  induction n with
  | zero => exact Nat.one_pos
  | succ n ih => have := growth n; omega

def Cell (n i x y : ℕ) : Prop :=
  i < 32 ∧
  256 * scale n + 8 * (i * scale n) ≤ x ∧ x < 264 * scale n + 8 * (i * scale n) ∧
  1008 * scale n ≤ y + 16 * (i * scale n) ∧ y + 16 * (i * scale n) < 1024 * scale n

def Vacant (x y : ℕ) : Prop := ∃ n i, Cell n i x y

def A : Set Point := {p | ∃ x y, p.2 = y+1 ∧
    ((p.1 = 2*x+2 ∧ ¬ Vacant x y) ∨
     (p.1 = 2*x+1 ∧ ∃ n i z, Cell n i z y ∧ x = z + 8 * scale n))}

theorem coordinate_pos {p : Point} (h : p ∈ A) : 0 < p.1 ∧ 0 < p.2 := by
  obtain ⟨x,y,h,h'⟩ := h
  rcases h' with ⟨h',_⟩ | ⟨h',_⟩ <;> omega

theorem bounds {n i x y : ℕ} (h : Cell n i x y) :
    256 * scale n ≤ x ∧ x < 512 * scale n ∧
    512 * scale n ≤ y ∧ y < 1024 * scale n := by
  unfold Cell at h
  have hm := Nat.mul_le_mul_right (scale n) (show i ≤ 31 by omega)
  omega

theorem same_scale {n m x : ℕ}
    (h : 256 * scale n ≤ x) (h' : x ≤ 520 * scale n)
    (k : 256 * scale m ≤ x) (k' : x ≤ 520 * scale m) : n = m := by
  rcases lt_trichotomy n m with e|e|e
  · have := separated e
    have := scale_pos n
    omega
  · exact e
  · have := separated e
    have := scale_pos m
    omega

theorem block_mono {i j r : ℕ} (h : i < j) : i*r+r ≤ j*r := by
  simpa [Nat.succ_mul] using Nat.mul_le_mul_right r h

theorem same_column {n i j x y z : ℕ} (h : Cell n i x y) (k : Cell n j x z) : i = j := by
  unfold Cell at h k
  rcases lt_trichotomy i j with e|e|e
  · have := block_mono (r := scale n) e
    omega
  · exact e
  · have := block_mono (r := scale n) e
    omega

open Classical in
def step (x : ℕ) : ℕ :=
  if h : ∃ n, 256 * scale n ≤ x ∧ x < 512 * scale n then 8 * scale h.choose else 0

theorem cell_step {n i x y : ℕ} (h : Cell n i x y) : step x = 8 * scale n := by
  have b := bounds h
  have e : ∃ m, 256 * scale m ≤ x ∧ x < 512 * scale m := ⟨n,b.1,b.2.1⟩
  unfold step
  rw [dite_eq_left e, same_scale e.choose_spec.1 (by have := e.choose_spec.2; omega) b.1 (by omega)]

open Classical in
def send (p : Point) : Point :=
  if Vacant p.1 p.2 then (2*(p.1+step p.1)+1,p.2+1) else (2*p.1+2,p.2+1)

theorem send_mem (p : Point) : send p ∈ A := by
  unfold send
  split
  next h =>
    obtain ⟨n,i,h⟩ := h
    exact ⟨_,_,rfl,Or.inr ⟨rfl,n,i,_,h,by rw [cell_step h]⟩⟩
  next h => exact ⟨_,_,rfl,Or.inl ⟨rfl,h⟩⟩

theorem send_inj : Function.Injective send := by
  intro p q he
  unfold send at he
  split at he
  next h =>
    obtain ⟨n,i,h⟩ := h
    split at he
    next k =>
      obtain ⟨m,j,k⟩ := k
      rw [cell_step h,cell_step k,Prod.mk.injEq] at he
      have := bounds h
      have := bounds k
      have e : n = m := same_scale (x := p.1 + 8 * scale n)
        (by omega) (by omega) (by omega) (by omega)
      subst m
      exact Prod.ext (by omega) (by omega)
    next => rw [Prod.mk.injEq] at he; omega
  next =>
    split at he <;> rw [Prod.mk.injEq] at he
    · omega
    · exact Prod.ext (by omega) (by omega)

end
end RectangularKneser
