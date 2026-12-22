import Conjectures.CompoundTraceSpectrum
import Conjectures.CompoundTracePermanent

namespace CompoundTrace
open Finset
noncomputable section

open scoped Classical

variable {I J K : Type} [DecidableEq I] [DecidableEq J] [DecidableEq K]
  {R C S T : Finset I} {M N : Finset (I × I)} {i j k l : I}
  {E F : I → I → ℝ} {r c u v : I → ℝ}

variable [Fintype I] [Fintype J] [Fintype K]
  {a b : J ↪ I}

variable {A B : Matrix I I ℝ} {z : ℂ} {d : I → ℝ} {t : ℕ} {L : ℝ}


abbrev Degree (I : Type) [Fintype I] := Fin (Fintype.card I+1)
def kept (X : Finset I) := univ \ X
def degree (X : Finset I) : Degree I := ⟨(kept X).card,Nat.lt_succ_of_le (card_le_univ _)⟩
abbrev Face (I : Type) [Fintype I] [DecidableEq I] (k : Degree I) := Slice (@degree I _ _) k

def active {k : Degree I} (X : Face I k) := kept X.val

theorem active_card {k : Degree I} (X : Face I k) : (active X).card = k.val :=
  congrArg Fin.val X.property

theorem involutive (X : Finset I) : kept (kept X) = X := by
  ext i
  simp [kept]

def index (k : Degree I) : Face I k ≃ {S : Finset I // S.card = k.val} where
  toFun X := ⟨active X,active_card X⟩
  invFun Y := ⟨kept Y.val,Fin.ext (show (kept (kept Y.val)).card = _ by rw [involutive,Y.property])⟩
  left_inv X := Subtype.ext (involutive X.val)
  right_inv Y := Subtype.ext (involutive Y.val)

theorem all_entry (E : I → I → ℝ) (X Y : Finset I) :
    allDegrees E X Y = perfect E (kept X) (kept Y) := by
  simp [allDegrees,transfer,map_refl,perfect,kept]

theorem separated (E : I → I → ℝ) : Split degree (allDegrees E) := by
  intro X Y h
  rw [all_entry]
  exact unbalanced _ (fun he => h (Fin.ext he))

/-- The permanental compound. Rows and columns are indexed by the
complements of the omitted sets. -/
def compound (E : I → I → ℝ) (k : Degree I) := cut degree k (allDegrees E)

theorem entry (E : I → I → ℝ) {k : Degree I} (X Y : Face I k)
    (x : Fin k.val ≃ ↥(active X)) (y : Fin k.val ≃ ↥(active Y)) :
    compound E k X Y = (Matrix.of (fun i j => E (x i).val (y j).val)).permanent := by
  exact (all_entry E X.val Y.val).trans (subpermanent E x y)

end
end CompoundTrace
