import Conjectures.UlamOddSets

namespace Ulam.Odd
open Finset Function Real Filter
open scoped Classical
noncomputable section

variable {n m d r q h : ℕ} {V : Type} {H : Fin 2 → System V} {A B F : System V}

namespace Incidence
variable {X Y : Type}

theorem frankl_katona {I : Finset X} {S : Finset Y} (R : X → Y → Prop) (more : S.card < I.card) :
    ∃ J ⊆ I, (common S R J).card + 1 = J.card := by
  by_contra no
  apply more.not_ge
  apply weigh (R := R)
  · intro i hi
    by_contra h
    have e : row S R i = ∅ := not_nonempty_iff_eq_empty.mp h
    have eq : common S R {i} = row S R i := by ext; simp [common,row]
    exact no ⟨{i},singleton_subset_iff.mpr hi,by rw [eq,e]; simp⟩
  intro i hi y hy rel
  by_contra! big
  have yrow : y ∈ row S R i := mem_filter.mpr ⟨hy,rel⟩
  have icol : i ∈ col I R y := mem_filter.mpr ⟨hi,rel⟩
  have l : ((row S R i).erase y).card < ((col I R y).erase i).card := by
    have pos := card_pos.mpr ⟨y,yrow⟩
    rw [card_erase_of_mem yrow,card_erase_of_mem icol]
    omega
  obtain ⟨J,j,eq⟩ := frankl_katona R l
  have inn (z) (hz : z ∈ J) : z ≠ i ∧ z ∈ I ∧ R z y :=
    ⟨(mem_erase.mp (j hz)).1,mem_filter.mp (mem_erase.mp (j hz)).2⟩
  have ij : i ∉ J := fun h => (inn _ h).1 rfl
  have lead : y ∈ common S R (insert i J) := by
    refine mem_filter.mpr ⟨hy,?_⟩
    intro z hz
    rcases mem_insert.mp hz with rfl|h
    · exact rel
    exact (inn _ h).2.2
  have id : (common S R (insert i J)).erase y = common ((row S R i).erase y) R J := by
    ext
    simp [common,row,and_assoc]
  refine no ⟨insert i J,insert_subset hi (fun z h => (inn z h).2.1),?_⟩
  rw [← id,card_erase_of_mem lead] at eq
  rw [card_insert_of_notMem ij]
  have p := card_pos.mpr ⟨y,lead⟩
  omega
termination_by S.card
decreasing_by
  rw [card_erase_of_mem yrow]
  have pos := card_pos.mpr ⟨y,yrow⟩
  have size : (row S R i).card ≤ S.card := card_filter_le _ _
  omega

end Incidence

end
end Ulam.Odd
