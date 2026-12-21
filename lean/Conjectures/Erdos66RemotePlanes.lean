module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/RemotePlanes.lean
-- Import paths adapted for the shared package.

public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Data.Finset.Union

/-! The common plane and prefix conventions of §§3 and 4.2. -/

@[expose] public section

open Finset
open scoped Classical

noncomputable section

namespace Erdos66.Remote

abbrev Planes (F : Type*) := Fin 16 → F × F

abbrev Shifts (F : Type*) := Fin 16 → Planes F → F × F

variable {F : Type*}

def Prefix (l : ℕ) (x y : Planes F) : Prop :=
  ∀ i : Fin 16, i.val < l → x i = y i

def PrefixShift (f : Shifts F) : Prop :=
  ∀ (i : Fin 16) (x y : Planes F), Prefix i.val x y → f i x = f i y

variable [Field F]

def planarWord (E : (i : Fin 16) → ℕ → Finset (F × F)) (f : Shifts F)
    (U : Planes F ≃ₗ[F] Planes F) (idx : Fin 16 → ℕ) (x : Planes F) : Prop :=
  ∀ i, U x i - f i (U x) ∈ E i (idx i)

def accepts (D : Fin 16 → Finset (F × F)) (f : Shifts F) (x : Planes F) : Prop :=
  ∀ i, x i - f i x ∈ D i

theorem planarWord_accepts {E : (i : Fin 16) → ℕ → Finset (F × F)} {f : Shifts F}
    {U : Planes F ≃ₗ[F] Planes F} {idx m : Fin 16 → ℕ} {x : Planes F}
    (hm : ∀ i, idx i < m i) (hw : planarWord E f U idx x) :
    accepts (fun i ↦ (range (m i)).biUnion (E i)) f (U x) :=
  fun i ↦ mem_biUnion.mpr ⟨idx i, mem_range.mpr (hm i), hw i⟩

end Erdos66.Remote
