import Conjectures.UlamSubsetCount
import Conjectures.UlamHyperTail

namespace Ulam
open Finset Function Filter
open scoped Classical
noncomputable section

variable {V X Y I : Type} {a n k m : ℕ}

namespace Examples
open Real
variable {M u S L : ℕ}

variable [DecidableEq X]

theorem sparse_sample (T : Finset X) (J : Finset Y) (E : Y → Finset X)
    (f : Y → Fin k → X → X)
    (hk : 0 < k) (hu : 0 < u) (hm : 2*m ≤ T.card) (ht : 0 < T.card)
    (small : ∀ j ∈ J, (E j).card ≤ S)
    (maps : ∀ j ∈ J, ∀ i, Set.MapsTo (f j i) ↑(E j) ↑T ∧ Set.InjOn (f j i) ↑(E j))
    (space : (J.card:ℝ) < exp u) (mean : 9*(S:ℝ)*(2*(m:ℝ)/T.card)^k ≤ u) :
    ∃ A : Fin k → Finset X, (∀ i, A i ⊆ T ∧ (A i).card = m) ∧
      ∀ j ∈ J, ∀ B ⊆ E j, (∀ i, B.image (f j i) ⊆ A i) → B.card ≤ u := by
  by_cases th : u ≤ m
  · let pat (j : Y) (R : Finset X) (i : Fin k) := R.image (f j i)
    let B := J.biUnion fun j => ((E j).powersetCard u).image (pat j)
    have size : B.card ≤ J.card * S.choose u := by
      refine card_biUnion_le.trans ?_
      rw [← smul_eq_mul,← sum_const]
      refine sum_le_sum fun j hj => card_image_le.trans ?_
      rw [card_powersetCard]
      exact Nat.choose_le_choose _ (small j hj)
    have each (p) (hp : p ∈ B) (i) : p i ⊆ T ∧ (p i).card = u := by
      obtain ⟨j,hj,a⟩ := mem_biUnion.mp hp
      obtain ⟨R,hR,rfl⟩ := mem_image.mp a
      obtain ⟨r,c⟩ := mem_powersetCard.mp hR
      obtain ⟨m,h⟩ := maps j hj i
      unfold pat
      exact ⟨image_subset_iff.mpr fun _ he => m (r he),
        (card_image_of_injOn (h.mono r)).trans c⟩
    have num := hit_count hu th ht hm space mean
    rw [← Nat.mul_assoc] at num
    obtain ⟨A,hA,g⟩ := avoid each th (lt_of_le_of_lt (Nat.mul_le_mul_right _ size) num)
    refine ⟨A,hA,?_⟩
    intro j hj R hr a
    by_contra! large
    obtain ⟨L,hl,hc⟩ := exists_subset_card_eq large.le
    exact g (pat j L) (mem_biUnion.mpr ⟨j,hj,mem_image_of_mem _
      (mem_powersetCard.mpr ⟨hl.trans hr,hc⟩)⟩) (fun i => (image_subset_image hl).trans (a i))
  · obtain ⟨A,hA,e⟩ := exists_subset_card_eq (show m ≤ T.card by omega)
    refine ⟨fun _ => A,fun _ => ⟨hA,e⟩,?_⟩
    intro j hj B hb a
    have s := card_le_card (a ⟨0,by omega⟩)
    rw [card_image_of_injOn ((maps _ hj _).2.mono hb),e] at s
    omega

end Examples
end
end Ulam
