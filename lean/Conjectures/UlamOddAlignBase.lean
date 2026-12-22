import Conjectures.UlamOddAlignDefs
import Conjectures.UlamEmbedCut

namespace Ulam.Odd.Align
open Finset Function Real Filter PCF
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V]

abbrev Batch (V : Type) := Finset (Finset V × Finset V)

def input (p : Finset V × Finset V) := p.1 ∪ p.2

def output (g f : V → V) (p : Finset V × Finset V) := p.1.image g ∪ p.2.image f

structure Placement (Q R : System V) (l : Finset V → Finset V) (P : Batch V)
    (g f : V → V) : Prop where
  src : ∀ p ∈ P, input p ∈ Q
  left : ∀ p ∈ P, Disjoint p.1 p.2
  hit : ∀ p ∈ P, output g f p ∈ R
  right : ∀ p ∈ P, Disjoint (p.1.image g) (p.2.image f)
  centers : ∀ p ∈ P, ∀ x ∈ p.1, ∀ q ∈ P, ∀ y ∈ q.1, g x = g y → x = y
  cols : ∀ p ∈ P, ∀ x ∈ p.2, ∀ q ∈ P, ∀ y ∈ q.2, f x = f y → x = y
  sep : (↑P : Set _).PairwiseDisjoint (fun p => l (output g f p))

def colors (w : V → Bool) (A B : Finset V) :=
  (∀ x ∈ A, w x = true) ∧ ∀ y ∈ B, w y = false

def keep (P : Batch V) (w : V → Bool) := P.filter (fun p => colors w p.1 p.2)

def check (P : Batch V) (g f : V → V) (w : V → Bool) :=
  P.filter (fun p => colors w (p.1.image g) (p.2.image f))

variable {Q R : System V} {l : Finset V → Finset V} {g f : V → V} {P T : Batch V}

theorem Placement.sub (a : Placement Q R l P g f) (s : T ⊆ P) : Placement Q R l T g f :=
  ⟨fun p h => a.src p (s h),fun p h => a.left p (s h),fun p h => a.hit p (s h),
    fun p h => a.right p (s h),fun p h x hx q k => a.centers p (s h) x hx q (s k),
    fun p h x hx q k => a.cols p (s h) x hx q (s k),fun _ h _ k => a.sep (s h) (s k)⟩

theorem colors.unique {w : V → Bool} {p q : Finset V × Finset V}
    (a : colors w p.1 p.2) (b : colors w q.1 q.2) (e : input p = input q) : p = q := by
  have aux {p q : Finset V × Finset V} (a : colors w p.1 p.2)
      (b : colors w q.1 q.2) (e : input p = input q) :
      p.1 ⊆ q.1 ∧ p.2 ⊆ q.2 := by
    constructor
    · intro x m
      have t : x ∈ input p := mem_union_left _ m
      exact (mem_union.mp (e ▸ t : x ∈ input q)).resolve_right fun r =>
        Bool.noConfusion ((a.1 x m).symm.trans (b.2 x r))
    intro x m
    have t : x ∈ input p := mem_union_right _ m
    exact (mem_union.mp (e ▸ t : x ∈ input q)).resolve_left fun r =>
      Bool.noConfusion ((b.1 x r).symm.trans (a.2 x m))
  exact Prod.ext (Subset.antisymm (aux a b e).1 (aux b a e.symm).1)
    (Subset.antisymm (aux a b e).2 (aux b a e.symm).2)

end
end Ulam.Odd.Align
