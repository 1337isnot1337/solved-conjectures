import Conjectures.CompoundTraceNumerical
import Conjectures.CompoundTraceAssignment

namespace CompoundTrace
open Finset
noncomputable section

open scoped Classical

variable {I J K : Type} [DecidableEq I] [DecidableEq J] [DecidableEq K]
  {R C S T : Finset I} {M N : Finset (I × I)} {i j k l : I}
  {E F : I → I → ℝ} {r c u v : I → ℝ}

variable [Fintype I] [Fintype J] [Fintype K]
  {a b : J ↪ I}

variable {k m : Degree I} {b : ℕ}

variable {t : ℕ}

variable {Q : I → I → ℚ}
open Function.Embedding

def lift (Q : I → I → ℚ) := fun i j => (Q i j : ℝ)

/-- An open chain of layers. The embeddings select its two boundaries. -/
structure Network (I : Type) where
  V : Type
  size : Fintype V
  eq : DecidableEq V
  entry : V → V → ℚ
  first : I ↪ V
  last : I ↪ V

attribute [instance] Network.size Network.eq

def single (Q : I → I → ℚ) : Network I where
  V := I
  size := inferInstance
  eq := inferInstance
  entry := Q
  first := Function.Embedding.refl I
  last := Function.Embedding.refl I

def append (D : Network I) (Q : I → I → ℚ) : Network I where
  V := D.V ⊕ I
  size := inferInstance
  eq := inferInstance
  entry
    | .inl i, .inl j => D.entry i j
    | .inl _, .inr _ => 0
    | .inr i, .inl j => if j = D.last i then 1 else 0
    | .inr i, .inr j => Q i j
  first := D.first.trans inl
  last := (Function.Embedding.refl I).trans inr

def chain (Q : I → I → ℚ) : ℕ → Network I
  | 0 => single Q
  | p+1 => append (chain Q p) Q

def closed (D : Network I) (i j : D.V) : ℚ :=
  D.entry i j + ∑ k : I, if (i,j) = (D.first k,D.last k) then 1 else 0

theorem append_lift (D : Network I) (Q : I → I → ℚ) :
    lift (append D Q).entry =
      connect D.last (Function.Embedding.refl I) (lift D.entry) (lift Q) := by
  funext i j
  change D.V ⊕ I at i j
  rcases i with i|i <;> rcases j with j|j
  · simp [lift,append,connect,wires,block]
  · simp [lift,append,connect,wires,block]
  · by_cases h : j = D.last i
    · simp [lift,append,connect,wires,block,h]
    have hh (x : I) : ¬(i = x ∧ j = D.last x) := by rintro ⟨rfl,h'⟩; exact h h'
    simp [lift,append,connect,wires,block,h,hh]
  simp [lift,append,connect,wires,block]

omit [DecidableEq I] in
theorem closed_lift (D : Network I) :
    lift (closed D) = wires (lift D.entry) D.first D.last univ := by
  funext i j
  simp [closed,lift,wires]

end
end CompoundTrace
