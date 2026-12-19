import Conjectures.CoverProductSpecial
import Mathlib.Data.Finset.Lattice.Fold

namespace CoverProduct
open Finset
noncomputable section

variable {α : Type*} [DecidableEq α]
  {V U W A B C D F G H I J K L P R S T X Y Z e f g : Finset α}
  {E M N : Finset (Finset α)} {x y z a b c : α}
  {r n k q d h i j l m t s : ℕ}

/-- Eligible transversal numbers, including both endpoints. -/
def keys (n r : ℕ) := (range (n+1)).filter fun k => 1 ≤ k ∧ k+r ≤ n+1

theorem key_iff (hr : 3 ≤ r) : k ∈ keys n r ↔ 1 ≤ k ∧ k+r ≤ n+1 := by
  simp only [keys,mem_filter,mem_range]
  omega

/-- b(k) in the product formula. This is a list of simultaneous
parameter pairs, not a claim of optimality separately for each k. -/
def allowance (n r k : ℕ) : ℕ :=
  if k+r = n+1 then n ⌈/⌉ r
  else if k+r = n ∧ Special n k (k ⌈/⌉ r) ((k-1)%r) r then k ⌈/⌉ r + 2
  else k ⌈/⌉ r + (n+1-(k+r))

def maximum (n r : ℕ) := (keys n r).sup fun k => k * allowance n r k

def Retained (n r k : ℕ) : Prop :=
  k ∈ keys n r ∧ k * allowance n r k = maximum n r

theorem le_maximum (hk : k ∈ keys n r) : k * allowance n r k ≤ maximum n r :=
  Finset.le_sup (f:=fun i => i * allowance n r i) hk

theorem exists_retained (hr : 3 ≤ r) (hv : r ≤ n) : ∃ k, Retained n r k := by
  have he : (keys n r).Nonempty := ⟨1,(key_iff hr).mpr (by omega)⟩
  obtain ⟨k,hk,heq⟩ := exists_mem_eq_sup _ he (fun i => i * allowance n r i)
  exact ⟨k,hk,heq.symm⟩

theorem ordinary_le (hn : k+r ≤ n) :
    k ⌈/⌉ r + (n+1-(k+r)) ≤ allowance n r k := by
  rw [allowance,ite_eq_right (show ¬ k+r=n+1 by omega)]
  split
  · rename_i h
    have := h.1
    omega
  exact le_rfl

theorem split_key (hr : 3 ≤ r) (hp : 1 ≤ k) :
    1 ≤ k ⌈/⌉ r ∧ (k-1)%r < r ∧ k+r = k ⌈/⌉ r * r + (k-1)%r+1 := by
  have hs := Nat.mod_lt (k-1) (by omega : 0 < r)
  have hd := Nat.div_add_mod (k-1) r
  rw [Nat.mul_comm] at hd
  have hk : k+r = ((k-1)/r+1)*r+(k-1)%r+1 := by rw [Nat.succ_mul];omega
  rw [quotient hk hs]
  exact ⟨Nat.succ_pos _,hs,hk⟩

end
end CoverProduct
