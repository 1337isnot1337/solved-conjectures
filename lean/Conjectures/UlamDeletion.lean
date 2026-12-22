import Conjectures.UlamCover
import Conjectures.UlamCodegree

namespace Ulam
open Finset Function
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] {A : System V} {p q : Finset V} {s : ℕ}

def away (A : System V) (p : Finset V) := A.filter fun e => Disjoint p e

theorem away_sub (A : System V) (p : Finset V) : away A p ⊆ A := filter_subset _ _

theorem codegree_witness (h : 0 < codegree A p) : ∃ e ∈ A, p ⊆ e := by
  obtain ⟨e,he⟩ := card_pos.mp h
  exact ⟨e,mem_filter.mp he⟩

theorem away_disjoint (h : 0 < codegree (away A p) q) : Disjoint p q := by
  obtain ⟨e,he,sub⟩ := codegree_witness h
  exact Disjoint.mono_right sub (mem_filter.mp he).2

theorem away_strict (pos : 0 < codegree A p) (hp : p.card = 2) :
    away A p ⊂ A := by
  obtain ⟨e,he,sub⟩ := codegree_witness pos
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < p.card by rw [hp]; decide)
  exact ⟨away_sub _ _,fun h => disjoint_left.mp (mem_filter.mp (h he)).2 hx (sub hx)⟩

theorem away_loss {d : ℕ} (bound : ∀ x, degree A x ≤ d) (p : Finset V) :
    A.card ≤ (away A p).card + p.card*d := by
  let L (x : V) := A.filter fun e => x ∈ e
  have sub : A ⊆ away A p ∪ p.biUnion L := by
    intro e he
    by_cases d : Disjoint p e
    · exact mem_union_left _ (mem_filter.mpr ⟨he,d⟩)
    obtain ⟨x,hx,hxe⟩ := not_disjoint_iff.mp d
    exact mem_union_right _ (mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨he,hxe⟩⟩)
  refine (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add le_rfl ?_))
  refine card_biUnion_le.trans ((sum_le_sum fun x _ => bound x).trans ?_)
  rw [sum_const,smul_eq_mul]

theorem StarBound.away_loss (h : StarBound A s) (t : Triple A)
    (hp : p.card = 2) (top : ∀ q : Finset V, q.card = 2 → codegree A q ≤ codegree A p) :
    A.card ≤ (away A p).card + 4*s*codegree A p := by
  refine (Ulam.away_loss (h.degree_le t top) p).trans_eq ?_
  rw [hp]
  ring

end
end Ulam
