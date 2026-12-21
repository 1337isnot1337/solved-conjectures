module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/DigitsLabels.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66DigitsInner
public import Conjectures.Erdos66DigitsWordInput

/-! The label alphabet can be compressed to Fin Q by choosing a
representative of every realized label. Equality on the digit range
preserves all recorded data exactly. -/

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Erdos66.Digit
open Plane Remote

def representative {α : Type*} {Q : ℕ} (hq : 0 < Q) (f : ℕ → α) (a : α) : Fin Q :=
  if h : ∃ x < Q, f x = a then ⟨h.choose,h.choose_spec.1⟩ else ⟨0,hq⟩

theorem representative_spec {α : Type*} {Q : ℕ} (hq : 0 < Q) (f : ℕ → α)
    {x : ℕ} (hx : x < Q) : f (representative hq f (f x)).val = f x := by
  have h : ∃ y < Q, f y = f x := ⟨x,hx,rfl⟩
  rw [representative,dite_eq_left h]
  exact h.choose_spec.2

namespace Encoding

abbrev Aux (m : Fin 16 → ℕ) (f K H : ℕ) :=
  Fin (I m) × (Fin 33 → Fin f) × Fin K × Bool × Fin H

variable {m : Fin 16 → ℕ} {p : ℕ} [Fact p.Prime] {E : Encoding m p}
    {Q K H : ℕ}

structure Labeling (E : Encoding m p) (Q K H : ℕ) where
  qpos : 0 < Q
  kpos : 0 < K
  cover : Q ≤ K * E.q
  g : ℕ → Fin H

def letters (E : Encoding m p) (x : ℕ) := wordCode E.A E.shifts (E.read (x%E.q))

namespace Labeling
variable (Z : E.Labeling Q K H)

def aux (x : ℕ) : Aux m E.f K H :=
  (idxCode m (E.idx x), E.coins (x%E.q), ⟨x/E.q % K,Nat.mod_lt _ Z.kpos⟩,
    decide (2*x < Q),Z.g x)

def key (x : ℕ) := (Z.aux x, E.letters x)

def encode (a : Aux m E.f K H) (u : Fin 16 → ℕ) : Fin Q :=
  representative Z.qpos Z.key (a,u)

def tile : Tile Q where
  pos := Z.qpos
  D := E.D Q
  lt _ hx := (E.mem_D.mp hx).1
  τ x := representative Z.qpos Z.key (Z.key (x%Q))

theorem tile_D : Z.tile.D = E.D Q := rfl

theorem periodic : Z.tile.Periodic := by
  intro x
  simp [tile]

theorem encode_eq {x : ℕ} (hx : x < Q) :
    Z.encode (Z.aux x) (E.letters x) = Z.tile.τ x := by
  simp only [tile, Nat.mod_eq_of_lt hx]
  rfl

theorem key_eq {x y : ℕ} (hx : x < Q) (hy : y < Q) (he : Z.tile.τ x = Z.tile.τ y) :
    Z.key x = Z.key y := by
  rw [← Z.encode_eq hx, ← Z.encode_eq hy] at he
  have H : representative Z.qpos Z.key (Z.key x) = representative Z.qpos Z.key (Z.key y) := he
  exact (representative_spec Z.qpos Z.key hx).symm.trans
    ((congrArg (fun i : Fin Q ↦ Z.key i.val) H).trans (representative_spec Z.qpos Z.key hy))

theorem aux_eq {x y : ℕ} (hx : x < Q) (hy : y < Q) (he : Z.tile.τ x = Z.tile.τ y) :
    Z.aux x = Z.aux y := by
  have h := Z.key_eq hx hy he
  unfold key at h
  exact (Prod.mk.inj h).1

theorem letters_eq {x y : ℕ} (hx : x < Q) (hy : y < Q) (he : Z.tile.τ x = Z.tile.τ y) :
    E.letters x = E.letters y := by
  have h := Z.key_eq hx hy he
  unfold key at h
  exact (Prod.mk.inj h).2

theorem coins_eq {x y : ℕ} (hx : x < Q) (hy : y < Q) (he : Z.tile.τ x = Z.tile.τ y) :
    E.coins (x%E.q) = E.coins (y%E.q) :=
  congrArg (fun a : Aux m E.f K H ↦ a.2.1) (Z.aux_eq hx hy he)

theorem hash_eq {x y : ℕ} (hx : x < Q) (hy : y < Q) (he : Z.tile.τ x = Z.tile.τ y) :
    Z.g x = Z.g y := congrArg (fun a : Aux m E.f K H ↦ a.2.2.2.2) (Z.aux_eq hx hy he)

theorem half_eq {x y : ℕ} (hx : x < Q) (hy : y < Q) (he : Z.tile.τ x = Z.tile.τ y) :
    2*x < Q ↔ 2*y < Q := by
  have H : decide (2*x<Q) = decide (2*y<Q) :=
    congrArg (fun a : Aux m E.f K H ↦ a.2.2.2.1) (Z.aux_eq hx hy he)
  simpa using H

include Z in
theorem copy_lt {x : ℕ} (hx : x < Q) : x/E.q < K :=
  (Nat.div_lt_iff_lt_mul E.q_pos).mpr (hx.trans_le Z.cover)

theorem copy_eq {x y : ℕ} (hx : x < Q) (hy : y < Q) (he : Z.tile.τ x = Z.tile.τ y) :
    x/E.q = y/E.q := by
  have H : x/E.q % K = y/E.q % K :=
    congrArg (fun a : Aux m E.f K H ↦ a.2.2.1.val) (Z.aux_eq hx hy he)
  rwa [Nat.mod_eq_of_lt (Z.copy_lt hx), Nat.mod_eq_of_lt (Z.copy_lt hy)] at H

theorem recover {x y : ℕ} (hx : x < Q) (hy : y < Q) (he : Z.tile.τ x = Z.tile.τ y)
    (hr : E.read (x%E.q) = E.read (y%E.q)) : x = y := by
  apply Raw.eq_of_mod_div _ (Z.copy_eq hx hy he)
  apply E.read_injective _ hr (Z.coins_eq hx hy he)
  rw [Nat.div_eq_of_lt (Nat.mod_lt x E.q_pos), Nat.div_eq_of_lt (Nat.mod_lt y E.q_pos)]

theorem deterministic : (Z.tile.table Z.tile).Deterministic := by
  apply Labeled.deterministic_of_halves
  · exact fun _ hx _ hy ↦ Z.half_eq (Z.tile.lt _ hx) (Z.tile.lt _ hy)
  · exact fun _ hx _ hy ↦ Z.half_eq (Z.tile.lt _ hx) (Z.tile.lt _ hy)

end Labeling
end Encoding
end Erdos66.Digit
