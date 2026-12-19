import Conjectures.PostageBoard
import Conjectures.PostageGeneric
import Conjectures.PostageWindow

namespace Postage.Lift
open Finset
noncomputable section

variable {h p q s k D H : ℕ} {V E : Type} [Fintype E] [DecidableEq E]
  {G : Board h V E} {a : E} {e : Fin h → V} {o : Fin h}

abbrev Port (h : ℕ) (E : Type) := E × Fin h
abbrev Input (h : ℕ) (E : Type) := Option (Port h E)
abbrev Col (h : ℕ) (E : Type) := Option (Fin h × Input h E)

def pads (h : ℕ) (E : Type) [Fintype E] := h + (h-1)*Fintype.card (Port h E)
abbrev Extra (h : ℕ) (E : Type) [Fintype E] := Fin (pads h E)
abbrev Local (h : ℕ) (E : Type) [Fintype E] := Port h E ⊕ Extra h E
abbrev Row (h : ℕ) (E : Type) [Fintype E] := Option (Local h E)
abbrev Cell (h : ℕ) (E : Type) [Fintype E] := Row h E → Input h E → ℤ
abbrev Data (h : ℕ) (V E : Type) [Fintype E] := (V × Local h E × Input h E) → ℤ

abbrev port (a : E) (i : Fin h) : Row h E := some (.inl (a,i))
abbrev first (E : Type) (i : Fin h) : Col h E := some (i,none)

omit [DecidableEq E] in
theorem sizes (hh : 0 < h) : Fintype.card (Col h E) = Fintype.card (Row h E) := by
  have hc : h-1+1=h := by omega
  have hp := congrArg (· * Fintype.card (Port h E)) hc
  rw [add_mul,one_mul] at hp
  simp only [Col,Row,Local,Input,Extra,pads,Fintype.card_option,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_sum,mul_add,mul_one]
  simp only [Port,Fintype.card_prod,Fintype.card_fin] at hp
  omega

def vec (x : Col h E → ℝ) (i : Fin h) (t : Input h E) := x (some (i,t))
def block (x : Col h E → ℤ) (i : Fin h) (t : Input h E) := x (some (i,t))

/-- The constraints needed by the lifting argument. -/
structure Layout (G : Board h V E) (o : Fin h) (L : V → Cell h E) : Prop where
  total : ∀ v x, ∑ j, ran (L v) x j = x none
  select : ∀ a v i, G.row a v = some i → ∀ x j,
    ran (L v) x (port a j) = if j ≠ o ∧ i = j then x none else 0

def stack (L : V → Cell h E) (o : Fin h) (a : E) (e : Fin h → V) :
    Row h E → Col h E → ℤ
  | r, none => if r = port a o then 1 else 0
  | r, some (i,t) => L (e i) r t

theorem stacked (L : V → Cell h E) (o : Fin h) (a : E) (e : Fin h → V)
    (x : Col h E → ℝ) (r : Row h E) :
    ran (stack L o a e) x r =
      (if r = port a o then x none else 0) + ∑ i, ran (L (e i)) (vec x i) r := by
  simp only [ran,Fintype.sum_option,Fintype.sum_prod_type,stack,vec]
  split <;> simp

end
end Postage.Lift
