import Conjectures.UlamOddAlignOutput
import Conjectures.UlamOddAlignInject
import Conjectures.UlamOddAlignScale
import Conjectures.UlamOddCount

namespace Ulam.Odd.Align.Heavy
open Finset Function Real PCF
open scoped Classical
noncomputable section

variable {d K n j : ℕ} {C t z N : ℝ}

variable {V Ω : Type} [DecidableEq V] {R Q F : System V}
    {P : Batch V} {l : Finset V → Finset V} {b : Ω → Finset V}
    {p : Finset V × Finset V} {L : ℝ}

def cores (P : Batch V) := P.image Prod.fst

def support (P : Batch V) := P.biUnion Prod.snd

structure Prepared (Q : System V) (P : Batch V) (d j : ℕ) : Prop where
  src : ∀ p ∈ P, input p ∈ Q
  dis : ∀ p ∈ P, Disjoint p.1 p.2
  cover : (↑(cores P) : Set (Finset V)).PairwiseDisjoint id
  sizes : ∀ p ∈ P, p.1.card = j ∧ p.2.card = d+1-j

theorem core_mem (h : p ∈ P) : p.1 ∈ cores P := mem_image_of_mem _ h

theorem support_size (a : Prepared Q P d j) :
    (support P).card ≤ P.card*(d+1-j) := by
  refine card_biUnion_le.trans ?_
  rw [← smul_eq_mul,← sum_const]
  exact sum_le_sum fun p h => (a.sizes p h).2.le

def Bad (R : System V) (l : Finset V → Finset V) (S e T : Finset V) :=
  ¬ Disjoint S T ∨ (T ∪ e ∈ R ∧ ¬ Disjoint (l (S ∪ e)) (l (T ∪ e)))

def GoodDraw (R : System V) (l : Finset V → Finset V) (P : Batch V)
    (b : Ω → Finset V) (p : Finset V × Finset V) (g : Finset V → Ω) (f : V → V) :=
  ∀ c ∈ cores P, c ≠ p.1 → ¬ Bad R l (b (g p.1)) (p.2.image f) (b (g c))

def GoodMap (R : System V) (l : Finset V → Finset V) (P : Batch V)
    (b : Ω → Finset V) (p : Finset V × Finset V) (g : Finset V → Ω) (f : V → V) :=
  CleanAt (support P) p.2 f ∧ ∀ q ∈ P, q.2 ≠ p.2 →
    ¬ conflict R l (b (g p.1)) p.2 (b (g q.1)) q.2 f

def success (R : System V) (l : Finset V → Finset V) (P : Batch V)
    (b : Ω → Finset V) (w : (Finset V → Ω) × (V → V)) (p : Finset V × Finset V) :=
  hit R (b (w.1 p.1)) p.2 w.2 ∧ GoodDraw R l P b p w.1 w.2 ∧ GoodMap R l P b p w.1 w.2

end
end Ulam.Odd.Align.Heavy
