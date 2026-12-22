import Conjectures.PathPairPortHall

namespace PathPair
open Finset Function SimpleGraph
open scoped Classical
noncomputable section

variable {I V W : Type} {G H : SimpleGraph V} {x y a c : I → V}

namespace Reserve
open Filter Real PCF
variable {n M k r h a J : ℕ} {X : Type}

open Price
variable [Fintype V] (L : V → Fin r → Fin M)
  (f : Fin M ⊕ ↥(excluded L J) ↪ X)

theorem from_clean (p : Fin M) (v : V) (hu : f (.inl p) ∈ repair L J f v) :
    v ∉ excluded L J ∧ ∃ i, L v i = p := by
  by_cases h : v ∈ excluded L J
  · simp [repair,h] at hu
  exact ⟨h,by simpa [repair,h] using hu⟩

theorem from_heavy (u : ↥(excluded L J)) (v : V) (hu : f (.inr u) ∈ repair L J f v) :
    v = u.val := by
  by_cases h : v ∈ excluded L J
  · have : u = ⟨v,h⟩ := by simpa [repair,h] using hu
    rw [this]
  simp [repair,h] at hu

theorem incoming (hj : 1 ≤ J) (x : X) :
    (univ.filter fun v => x ∈ repair L J f v).card ≤ J := by
  by_cases live : ∃ v, x ∈ repair L J f v
  · obtain ⟨v,hv⟩ := live
    have witness : ∃ p, f p = x := by
      unfold repair at hv
      split at hv
      · exact ⟨_,(mem_singleton.mp hv).symm⟩
      obtain ⟨i,_,hi⟩ := mem_image.mp hv
      exact ⟨_,hi⟩
    obtain ⟨p,rfl⟩ := witness
    cases p with
    | inr u =>
      refine le_trans (card_le_card (t:={u.val}) ?_) ((card_singleton _).le.trans hj)
      exact fun v h => mem_singleton.mpr (from_heavy L f u v (mem_filter.mp h).2)
    | inl p =>
      obtain ⟨clean,i,rfl⟩ := from_clean L f p v hv
      have bound : visits L (L v i) ≤ J :=
        le_of_not_gt (fun bad => clean (mem_excluded.mpr ⟨i,bad⟩))
      let B := univ.filter fun t : V × Fin r => L t.1 t.2 = L v i
      refine le_trans (card_le_card (t:=B.image Prod.fst) ?_) (card_image_le.trans bound)
      intro w hw
      obtain ⟨j,e⟩ := (from_clean L f _ w (mem_filter.mp hw).2).2
      exact mem_image.mpr ⟨(w,j),mem_filter.mpr ⟨mem_univ _,e⟩,rfl⟩
  push Not at live
  simp [live]

end Reserve

end
end PathPair
