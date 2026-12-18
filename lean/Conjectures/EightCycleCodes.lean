import Conjectures.EightCycleDigits
import Mathlib.Algebra.Field.ZMod

namespace EightCycle.Copies
open Finset
noncomputable section

open scoped Classical
open Function
variable {u p b n k l : ℕ} {I J F : Type*}


def encode (p : ℕ) (X : J → Vector k u) : Board J (Digits k) (ZMod p) :=
  fun a => (code (X a.1) a.2 : ℕ)

theorem encode_inj (J : Type*) (k : ℕ) (hu : 0 < u) (hp : u ≤ p) :
    Injective (encode (J:=J) (k:=k) (u:=u) p) := by
  intro X Y he
  ext j i
  rw [← reassemble hu (X j i).isLt,← reassemble hu (Y j i).isLt]
  refine sum_congr rfl fun a _ => congrArg (u^a.val * ·) ?_
  have hd : ((code (X j) (.inl (i,a)) : ℕ) : ZMod p) = (code (Y j) (.inl (i,a)) : ℕ) :=
    congrFun he (j,.inl (i,a))
  have h := congrArg ZMod.val hd
  rw [ZMod.val_natCast_of_lt ((code_lt hu _ _).trans_le hp),
    ZMod.val_natCast_of_lt ((code_lt hu _ _).trans_le hp)] at h
  exact h

def weight (z : Vector k u) : Option (Fin k) → ℕ
  | none => 1
  | some i => (z i).val

def probe (p : ℕ) (X : J → Vector k u) : Board (Option (Fin k)) J (ZMod p) :=
  fun a => (weight (X a.2) a.1 : ℕ)

theorem probe_ne_zero [Nonempty J] [Fact p.Prime] (X : J → Vector k u) :
    probe p X ≠ 0 := by
  intro h
  obtain ⟨j⟩ := (inferInstance : Nonempty J)
  have e := congrFun h (none,j)
  simp [probe,weight] at e

variable [Fintype J]

def slopes (J : Type*) [Fintype J] (k u p : ℕ) :=
  (univ : Finset (J → Vector k u)).image (encode p)

theorem slopes_size (J : Type*) [Fintype J] (k : ℕ) (hu : 0 < u) (hp : u ≤ p) :
    (slopes J k u p).card = ((u^k)^k)^Fintype.card J := by
  unfold slopes Vector
  rw [card_image_of_injective _ (encode_inj J k hu hp),card_univ,
    Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]

end
end EightCycle.Copies
