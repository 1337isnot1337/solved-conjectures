module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/DigitsTile.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66DigitsRecords
public import Mathlib.Logic.Equiv.Fin.Basic

/-! One labelled support at a prescribed radix. The labels of a joined
tile are packed in the same low-to-high order as its digits. -/

@[expose] public section
open Finset
noncomputable section

namespace Erdos66.Digit

structure Tile (q : ℕ) where
  pos : 0 < q
  D : Finset ℕ
  lt : ∀ x ∈ D, x < q
  τ : ℕ → Fin q

namespace Tile
variable {q r : ℕ}

def free (q : ℕ) (hq : 0 < q) : Tile q where
  pos := hq
  D := range q
  lt _ h := mem_range.mp h
  τ x := ⟨x % q, Nat.mod_lt x hq⟩

def table (A B : Tile q) : Labeled (Fin q) (Fin q) where
  q := q
  pos := A.pos
  left := A.D
  right := B.D
  left_lt := A.lt
  right_lt := B.lt
  l := A.τ
  r := B.τ

def pair (q r : ℕ) : Fin q × Fin r ≃ Fin (q*r) :=
  (Equiv.prodComm (Fin q) (Fin r)).trans
    (finProdFinEquiv.trans (finCongr (Nat.mul_comm r q)))

theorem pair_val (u : Fin q) (v : Fin r) :
    (pair q r (u,v)).val = u.val + q*v.val := rfl

def join (A : Tile q) (B : Tile r) : Tile (q*r) where
  pos := Nat.mul_pos A.pos B.pos
  D := packSet q A.D B.D
  lt _ h := lt_packSet A.lt B.lt h
  τ x := pair q r (A.τ (x%q), B.τ (x/q))

@[simp] theorem mem_free (hq : 0 < q) {x : ℕ} : x ∈ (free q hq).D ↔ x < q := mem_range

theorem free_val (hq : 0 < q) (x : ℕ) : ((free q hq).τ x).val = x%q := rfl

theorem free_val_of_lt (hq : 0 < q) {x : ℕ} (hx : x < q) :
    ((free q hq).τ x).val = x := Nat.mod_eq_of_lt hx

theorem free_inj (hq : 0 < q) : Set.InjOn (free q hq).τ (free q hq).D := by
  intro x hx y hy h
  have hv := congrArg Fin.val h
  rwa [free_val_of_lt hq ((mem_free hq).mp hx), free_val_of_lt hq ((mem_free hq).mp hy)] at hv

@[simp] theorem mem_join (A : Tile q) (B : Tile r) {x : ℕ} :
    x ∈ (A.join B).D ↔ x%q ∈ A.D ∧ x/q ∈ B.D := mem_packSet A.lt

theorem mem_join_pack (A : Tile q) (B : Tile r) {x : ℕ} (hx : x < q) (y : ℕ) :
    x+q*y ∈ (A.join B).D ↔ x ∈ A.D ∧ y ∈ B.D := by
  rw [mem_join, pack_mod hx, pack_div hx]

theorem join_card (A : Tile q) (B : Tile r) : #(A.join B).D = #A.D * #B.D := card_packSet A.lt

theorem join_val (A : Tile q) (B : Tile r) (x : ℕ) :
    ((A.join B).τ x).val = (A.τ (x%q)).val + q*(B.τ (x/q)).val := rfl

theorem join_val_pack (A : Tile q) (B : Tile r) {x : ℕ} (hx : x < q) (y : ℕ) :
    ((A.join B).τ (x+q*y)).val = (A.τ x).val + q*(B.τ y).val := by
  rw [join_val, pack_mod hx, pack_div hx]

theorem join_eq (A : Tile q) (B : Tile r) (x y : ℕ) :
    (A.join B).τ x = (A.join B).τ y ↔
      A.τ (x%q) = A.τ (y%q) ∧ B.τ (x/q) = B.τ (y/q) := by
  rw [join, (pair q r).injective.eq_iff, Prod.mk.injEq]

end Tile
end Erdos66.Digit
