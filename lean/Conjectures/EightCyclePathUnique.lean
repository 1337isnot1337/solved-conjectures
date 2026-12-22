import Conjectures.EightCyclePathBranch

/-! No random coloring is needed. The first intermediate neighbor
cannot touch the other endpoint, since otherwise there would be two
two-edge paths from this middle vertex to that endpoint. -/

namespace EightCycle
open Finset
open scoped Classical
noncomputable section

variable {X : Type} {G H : SimpleGraph X} {A B S T : Finset X}
  {u v w x y z a b c d e : X} {n m k : ℕ} {δ : ℝ}

namespace Path

theorem unique_paths [Fintype X] (sep : Disjoint A B) (p : X × X) :
    Prize G (((through G A B p).card:ℝ)/4) := by
  let S := through G A B p
  by_cases h : S.Nonempty
  swap
  · change Prize G ((S.card:ℝ)/4)
    rw [not_nonempty_iff_eq_empty.mp h]
    simpa using prize_zero G
  have pick (x : X) : ∃ q : X × X, x ∈ S → q ∈ (nbr G B x).offDiag ∧
      p.1 ∈ singles G A B x q.1 ∧ p.2 ∈ singles G A B x q.2 := by
    by_cases hx : x ∈ S
    · obtain ⟨q,hq,hp⟩ := mem_biUnion.mp (mem_filter.mp hx).2
      exact ⟨q,fun _ => ⟨hq,mem_product.mp hp⟩⟩
    exact ⟨p,fun hz => (hx hz).elim⟩
  choose pair ok using pick
  let L (x : X) := (pair x).1
  let R (x : X) := (pair x).2
  have neighbors (x) (hx : x ∈ S) :
      L x ∈ nbr G B x ∧ R x ∈ nbr G B x ∧ L x ≠ R x :=
    mem_offDiag.mp (ok x hx).1
  have left (x) (hx : x ∈ S) : p.1 ∈ singles G A B x (L x) := (ok x hx).2.1
  have right (x) (hx : x ∈ S) : p.2 ∈ singles G A B x (R x) := (ok x hx).2.2
  obtain ⟨i,hi⟩ := h
  have ne : p.1 ≠ p.2 := by
    intro e
    exact (neighbors i hi).2.2
      (unique_middle (neighbors i hi).1 (e ▸ left i hi) (right i hi))
  have apart (x) (hx : x ∈ S) (y) (hy : y ∈ S) : L x ≠ R y := by
    intro eq
    have edge : G.Adj (L x) p.2 := eq.symm ▸ (single (right y hy)).2.2.1
    exact (neighbors x hx).2.2 ((single (right x hx)).2.2.2 _ (neighbors x hx).1 edge)
  have layer : Layer G A B S L R :=
    ⟨sep,filter_subset _ _,fun x hx => (mem_nbr.mp (neighbors x hx).1).1,
      fun x hx => (mem_nbr.mp (neighbors x hx).2.1).1,apart,fun x hx =>
      ⟨(mem_nbr.mp (neighbors x hx).1).2,(mem_nbr.mp (neighbors x hx).2.1).2⟩⟩
  have a : Tip G A S L p.1 :=
    ⟨(single (left i hi)).1,fun h => (single (left _ h)).2.1 rfl,
      fun x hx => (single (left x hx)).2.2.1.symm⟩
  have b : Tip G A S R p.2 :=
    ⟨(single (right i hi)).1,fun h => (single (right _ h)).2.1 rfl,
      fun x hx => (single (right x hx)).2.2.1.symm⟩
  exact layer.bound a b ne

end Path
end
end EightCycle
