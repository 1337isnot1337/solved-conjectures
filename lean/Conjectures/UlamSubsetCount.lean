import Conjectures.UlamDefs
import Mathlib.Data.Fintype.BigOperators

namespace Ulam
open Finset Function Filter
open scoped Classical
noncomputable section

variable {V X Y I : Type} {a n k m : ℕ}

namespace Examples
open Real
variable {M u S L : ℕ}

variable [DecidableEq X]

/-- Count sets of exact size m containing one prescribed pattern per coordinate. -/
def extend (T : Finset X) (m : ℕ) (p : Fin k → Finset X) :=
  Fintype.piFinset fun i => (T.powersetCard m).filter (p i ⊆ ·)

theorem extend_card {T : Finset X} {p : Fin k → Finset X}
    (hp : ∀ i, p i ⊆ T ∧ (p i).card = u) (hu : u ≤ m) :
    (extend T m p).card = ((T.card-u).choose (m-u))^k := by
  rw [extend,Fintype.card_piFinset]
  have c (i) : ((T.powersetCard m).filter (p i ⊆ ·)).card =
      (T.card-u).choose (m-u) := by
    obtain ⟨r,s⟩ := hp i
    rw [card_filter_powersetCard_subset _ _ _ r (s.trans_le hu),s]
  simp only [c,prod_const,card_univ,Fintype.card_fin]

theorem avoid {T : Finset X} {B : Finset (Fin k → Finset X)}
    (hp : ∀ p ∈ B, ∀ i, p i ⊆ T ∧ (p i).card = u) (hu : u ≤ m)
    (size : B.card * ((T.card-u).choose (m-u))^k < (T.card.choose m)^k) :
    ∃ A : Fin k → Finset X, (∀ i, A i ⊆ T ∧ (A i).card = m) ∧
      ∀ p ∈ B, ¬∀ i, p i ⊆ A i := by
  let D := B.biUnion (extend T m)
  let E := Fintype.piFinset fun _ : Fin k => T.powersetCard m
  have e : E.card = (T.card.choose m)^k := by
    rw [Fintype.card_piFinset_const,card_powersetCard]
  have d : D.card < E.card := by
    rw [e]
    refine lt_of_le_of_lt (card_biUnion_le.trans ?_) size
    rw [sum_congr rfl (fun p h => extend_card (hp p h) hu),sum_const,smul_eq_mul]
  obtain ⟨A,he,hd⟩ := exists_mem_notMem_of_card_lt_card d
  have a := Fintype.mem_piFinset.mp he
  exact ⟨A,fun i => mem_powersetCard.mp (a i),fun p h h' =>
    hd (mem_biUnion.mpr ⟨p,h,Fintype.mem_piFinset.mpr fun i =>
      mem_filter.mpr ⟨a i,h' i⟩⟩)⟩

end Examples
end
end Ulam
