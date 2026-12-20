import Conjectures.UlamOddHeavyDefs

namespace Ulam.Odd.Align.Heavy
open Finset Function Real PCF
open scoped Classical
noncomputable section

variable {d K n j : ℕ} {C t z N : ℝ}

variable {V Ω : Type} [DecidableEq V] {R Q F : System V}
    {P : Batch V} {l : Finset V → Finset V} {b : Ω → Finset V}
    {p : Finset V × Finset V} {L : ℝ}

theorem count_union {ι : Type} (A : Finset ι) (f : ι → Finset V)
    (lim : ∀ i ∈ A, ((f i).card:ℝ) ≤ L) :
    ((A.biUnion f).card:ℝ) ≤ A.card*L := by
  refine (Nat.cast_le.mpr card_biUnion_le).trans ?_
  rw [Nat.cast_sum,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum lim

theorem pick_core (A : System V) (S : Finset V) {B : ℝ}
    (h : 0 ≤ L) (degree : ∀ x ∈ S, (codegree Q {x}:ℝ) ≤ B)
    (threshold : (S.card:ℝ)*B + A.card*L <
      ((Q.filter fun e => ∃ a ∈ A, a ⊆ e).card:ℝ)) :
    ∃ a ∈ A, Disjoint a S ∧ L ≤ (codegree Q a:ℝ) := by
  by_contra! bad
  let D (x : V) := Q.filter fun e => {x} ⊆ e
  let E (a : Finset V) := if Disjoint a S then Q.filter (a ⊆ ·) else ∅
  have sub : (Q.filter fun e => ∃ a ∈ A, a ⊆ e) ⊆ S.biUnion D ∪ A.biUnion E := by
    intro e he
    obtain ⟨he,a,ha,k⟩ := mem_filter.mp he
    by_cases f : Disjoint a S
    · exact mem_union_right _ (mem_biUnion.mpr ⟨a,ha,by
        simp only [E,ite_eq_left f]
        exact mem_filter.mpr ⟨he,k⟩⟩)
    obtain ⟨x,hx,h'⟩ := not_disjoint_iff.mp f
    exact mem_union_left _ (mem_biUnion.mpr ⟨x,h',mem_filter.mpr
      ⟨he,singleton_subset_iff.mpr (k hx)⟩⟩)
  apply threshold.not_ge
  refine (Nat.cast_le.mpr ((card_le_card sub).trans (card_union_le _ _))).trans ?_
  rw [Nat.cast_add]
  refine add_le_add (count_union S D degree) (count_union A E ?_)
  intro a ha
  by_cases f : Disjoint a S
  · simpa only [E,ite_eq_left f] using (show ((Q.filter (a ⊆ ·)).card:ℝ) ≤ L from (bad a ha f).le)
  simpa only [E,ite_eq_right f,card_empty,Nat.cast_zero] using h

end
end Ulam.Odd.Align.Heavy
