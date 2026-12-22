import Conjectures.UlamEmbedDefs
import Conjectures.PCFFirstLaw
import Conjectures.PCFProbTail
import Conjectures.PCFPickCard
import Conjectures.PCFProbLocal

namespace Ulam.Embed
open Finset Function Real Filter
open scoped Classical
noncomputable section

variable {V : Type}

def Pairs (Q : System V) : Prop := ∀ e ∈ Q, e.card = 2

structure Labels (R : System V) (labels : Finset V → Finset V) (N : ℝ) : Prop where
  size : ∀ e ∈ R, ((labels e).card:ℝ) ≤ N
  bound : ∀ x l, ((R.filter fun e => x ∈ e ∧ l ∈ labels e).card:ℝ) ≤ N

def Found (Q R : System V) (labels : Finset V → Finset V) (u : ℝ) : Prop :=
  ∃ F ⊆ Q, ∃ p : Equiv.Perm V, (∀ e ∈ F, e.map p.toEmbedding ∈ R) ∧
    (↑F : Set (Finset V)).PairwiseDisjoint (fun e => labels (e.map p.toEmbedding)) ∧ u ≤ F.card

variable {Q Q' R R' : System V} {labels : Finset V → Finset V} {N u v : ℝ}

theorem Pairs.mono (h : Pairs Q) (sub : Q' ⊆ Q) : Pairs Q' := fun e he => h e (sub he)

theorem Labels.mono (h : Labels R labels N) (sub : R' ⊆ R) : Labels R' labels N := by
  refine ⟨fun e he => h.size e (sub he),fun x l => ?_⟩
  exact le_trans (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ sub))) (h.bound x l)

theorem Found.mono (h : Found Q R labels u) (q : Q ⊆ Q') (r : R ⊆ R') (le : v ≤ u) :
    Found Q' R' labels v := by
  obtain ⟨F,s,p,hp,d,b⟩ := h
  exact ⟨F,s.trans q,p,fun e he => r (hp e he),d,le.trans b⟩

variable [DecidableEq V]

/-- A placement uses two maps. A cut will select just one role per vertex. -/
structure Placement (Q R : System V) (labels : Finset V → Finset V)
    (P : Finset (V × V)) (g f : V → V) : Prop where
  src : ∀ p ∈ P, ({p.1,p.2} : Finset V) ∈ Q
  hit : ∀ p ∈ P, ({g p.1,f p.2} : Finset V) ∈ R
  rows : ∀ p ∈ P, ∀ q ∈ P, g p.1 = g q.1 → p.1 = q.1
  cols : ∀ p ∈ P, ∀ q ∈ P, f p.2 = f q.2 → p.2 = q.2
  cross : ∀ p ∈ P, ∀ q ∈ P, g p.1 ≠ f q.2
  dis : (↑P : Set (V × V)).PairwiseDisjoint (fun p => labels {g p.1,f p.2})

end
end Ulam.Embed
