import Conjectures.UlamOddHeavyChoose

namespace Ulam.Odd.Align.Heavy
open Finset Function Real PCF
open scoped Classical
noncomputable section

variable {d K n j : ℕ} {C t z N : ℝ}

variable {V Ω : Type} [DecidableEq V] {R Q F : System V}
    {P : Batch V} {l : Finset V → Finset V} {b : Ω → Finset V}
    {p : Finset V × Finset V} {L : ℝ}

theorem prepare {A : System V} (q : Uniform (d+1) Q) (a : Uniform j A)
    (dis : (↑A : Set (Finset V)).PairwiseDisjoint id) {D : ℝ}
    (lower : ∀ e ∈ A, L ≤ (codegree Q e:ℝ)) (upper : ∀ e ∈ A, (codegree Q e:ℝ) ≤ D) :
    ∃ P : Batch V, Prepared Q P d j ∧ (cores P).card ≤ A.card ∧
      A.card*L ≤ (P.card:ℝ) ∧ (P.card:ℝ) ≤ A.card*D := by
  let J (e) := (around Q e).image (Prod.mk e)
  let P := A.biUnion J
  have mem {p} (h : p ∈ P) : p.1 ∈ A ∧ p.2 ∈ around Q p.1 := by
    obtain ⟨e,he,v⟩ := mem_biUnion.mp h
    obtain ⟨u,hu,rfl⟩ := mem_image.mp v
    exact ⟨he,hu⟩
  have sub : cores P ⊆ A := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    exact (mem hp).1
  have c (e) : (J e).card = codegree Q e := by
    refine (card_image_of_injective _ ?_).trans (around_card Q e)
    exact fun _ _ eq => (Prod.mk.inj eq).2
  have b : (↑A : Set (Finset V)).PairwiseDisjoint J := by
    intro e _ f _ ne
    apply disjoint_left.mpr
    intro p he hf
    obtain ⟨x,_,rfl⟩ := mem_image.mp he
    obtain ⟨y,_,eq⟩ := mem_image.mp hf
    exact ne (Prod.mk.inj eq).1.symm
  have eq : (P.card:ℝ) = ∑ e ∈ A, (codegree Q e:ℝ) := by
    simp only [P,card_biUnion b,c,Nat.cast_sum]
  refine ⟨P,⟨?_,?_,?_,?_⟩,card_le_card sub,?_,?_⟩
  · intro p hp
    rw [input,union_comm]
    exact (mem_around.mp (mem hp).2).2
  · exact fun p hp => (mem_around.mp (mem hp).2).1.symm
  · exact fun _ h _ k ne => dis (sub h) (sub k) ne
  · intro p hp
    have u := a _ (mem hp).1
    exact ⟨u,(q.around _ _ (mem hp).2).trans (by rw [u])⟩
  · rw [eq,← nsmul_eq_mul,← sum_const]
    exact sum_le_sum lower
  rw [eq,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum upper

end
end Ulam.Odd.Align.Heavy
