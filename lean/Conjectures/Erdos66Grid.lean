module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/Grid.lean
-- Import paths adapted for the shared package.

public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.AtTopBot.Tendsto
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-! A reverse-order implementation of the grid. At each stage a single
block is free. The lower a groups have not yet been visited. A group has
length h and consists of s short digits of length l, with s = 1 or 2.
The 2r upper groups are already restricted. The top starts at m. -/

@[expose] public section
open Filter
namespace Erdos66

structure Grid where
  l : ℕ
  s : ℕ
  a : ℕ
  r : ℕ

namespace Grid
variable (g : Grid)

def h := g.s * g.l
def d := g.a + 1 + g.r
def m := (g.a + 1 + 2*g.r) * g.h
def low := g.a * g.h
def high := g.low + g.h
def width := g.a * g.s + 1 + 2*g.r

structure Valid (g : Grid) : Prop where
  split : g.s = 1 ∨ g.s = 2
  big : 8 ≤ g.d
  delayed : g.d ≤ g.l

def seed (B : ℕ → ℕ) : Grid := ⟨max 8 (B 8), 1, 7, 0⟩

def advance (B : ℕ → ℕ) (g : Grid) : Grid :=
  if 0 < g.a then {g with a := g.a - 1, r := g.r + 1}
  else if 2*g.d ≤ g.h ∧ B (2*g.d) ≤ g.h then ⟨g.h,1,2*g.d-1,0⟩
  else ⟨g.h,2,g.d-1,0⟩

def schedule (B : ℕ → ℕ) : ℕ → Grid
  | 0 => seed B
  | j+1 => advance B (schedule B j)

theorem d_pos : 0 < g.d := by unfold d; omega

theorem m_decomp : g.m = g.low + g.h + 2*g.r*g.h := by unfold m low; ring

theorem high_le : g.high ≤ g.m := by rw [m_decomp, high]; omega

theorem m_lo : g.d * g.h ≤ g.m :=
  Nat.mul_le_mul_right _ (show g.d ≤ g.a+1+2*g.r by unfold d; omega)

theorem m_hi : g.m + g.h ≤ 2*g.d*g.h := by
  rw [m, ← Nat.succ_mul]
  apply Nat.mul_le_mul_right
  unfold d
  omega

variable {g} (B : ℕ → ℕ)

namespace Valid
variable (v : g.Valid)
include v

theorem l_pos : 0 < g.l := (by decide : 0 < 8).trans_le (v.big.trans v.delayed)

theorem l_le : g.l ≤ g.h := Nat.le_mul_of_pos_left _ (by have := v.split; omega)

theorem h_pos : 0 < g.h := v.l_pos.trans_le v.l_le

theorem h_le : g.h ≤ 2*g.l := Nat.mul_le_mul_right _ (by have := v.split; omega)

theorem d_le : g.d ≤ g.h := v.delayed.trans v.l_le

theorem width_le : g.width ≤ 2*g.d := by
  unfold width d
  rcases v.split with h | h <;> rw [h] <;> omega

theorem m_square : g.m ≤ 2*g.h^2 := by
  refine (Nat.le_add_right _ _).trans (g.m_hi.trans ?_)
  rw [pow_two, ← mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ v.d_le)

theorem next : (advance B g).Valid := by
  have hb := v.big
  have hd := v.delayed
  have hh := v.d_le
  unfold advance
  split_ifs with ha h
  · exact ⟨v.split, by dsimp [d]; unfold d at hb; omega, by dsimp [d]; unfold d at hd; omega⟩
  · exact ⟨Or.inl rfl,by simp only [d] at *; omega,by simp only [d] at *; omega⟩
  · exact ⟨Or.inr rfl,by simp only [d] at *; omega,by simp only [d] at *; omega⟩

theorem next_delay (h0 : B g.d ≤ g.l) : B (advance B g).d ≤ (advance B g).l := by
  have hb := g.d_pos
  unfold advance
  split_ifs with ha h
  · dsimp only [d]
    rw [show g.a - 1 + 1 + (g.r + 1) = g.d by unfold d; omega]
    exact h0
  · change B (2*g.d-1+1+0) ≤ g.h
    rw [show 2*g.d-1+1+0 = 2*g.d by omega]
    exact h.2
  · change B (g.d-1+1+0) ≤ g.h
    rw [show g.d-1+1+0 = g.d by omega]
    exact h0.trans v.l_le

omit v

theorem next_m : (advance B g).m = g.m + g.h := by
  have hd := g.d_pos
  unfold advance
  split_ifs with ha h
  · change (g.a-1+1+2*(g.r+1))*g.h = _
    rw [show g.a-1+1+2*(g.r+1) = (g.a+1+2*g.r)+1 by omega, Nat.succ_mul]
    rfl
  · change (2*g.d-1+1+2*0)*(1*g.h) = _
    rw [show 2*g.d-1+1+2*0 = (g.a+1+2*g.r)+1 by unfold d; omega,
      one_mul, Nat.succ_mul]
    rfl
  · change (g.d-1+1+2*0)*(2*g.h) = _
    rw [← mul_assoc, show (g.d-1+1+2*0)*2 = (g.a+1+2*g.r)+1 by unfold d; omega, Nat.succ_mul]
    rfl

theorem next_d : g.d ≤ (advance B g).d ∧ (advance B g).d ≤ 2*g.d := by
  unfold advance
  split_ifs <;> dsimp [d] <;> omega

theorem next_h : g.h ≤ (advance B g).h ∧ (advance B g).h ≤ 2*g.h := by
  unfold advance
  split_ifs <;> dsimp [h] <;> omega

end Valid

theorem valid_delay (j : ℕ) :
    (schedule B j).Valid ∧ B (schedule B j).d ≤ (schedule B j).l := by
  induction j with
  | zero =>
    exact ⟨⟨Or.inl rfl,le_rfl,le_max_left _ _⟩, le_max_right _ _⟩
  | succ j ih =>
    rw [schedule]
    exact ⟨ih.1.next B, ih.1.next_delay B ih.2⟩

theorem valid (j : ℕ) : (schedule B j).Valid := (valid_delay B j).1

theorem step (j : ℕ) :
    (schedule B (j+1)).m = (schedule B j).m + (schedule B j).h :=
  Valid.next_m B

theorem strict_m : StrictMono (fun j ↦ (schedule B j).m) :=
  strictMono_nat_of_lt_succ fun j ↦ by
    rw [step]
    exact Nat.lt_add_of_pos_right (valid B j).h_pos

theorem mono_h : Monotone (fun j ↦ (schedule B j).h) :=
  monotone_nat_of_le_succ fun j ↦ (Valid.next_h (g := schedule B j) B).1

theorem mono_d : Monotone (fun j ↦ (schedule B j).d) :=
  monotone_nat_of_le_succ fun j ↦ (Valid.next_d (g := schedule B j) B).1

end Grid
end Erdos66
