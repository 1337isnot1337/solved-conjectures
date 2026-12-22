import Conjectures.UlamLowDefs
import Conjectures.UlamMomentFresh
import Conjectures.UlamMomentWeights

namespace Ulam.Low
open Finset Function PCF Moment
open scoped Classical
noncomputable section

variable {n k : ℕ} {S : Fin k → Side n}

theorem cover_card (I : Finset (Tuple S)) (B : Fin k → Finset (Fin n))
    (cover : ∀ x ∈ I, ∃ i, (x i).val 1 ∈ B i) :
    (I.card:ℝ) ≤ ∑ i, ∑ a ∈ B i, degree I i a := by
  let D (i : Fin k) (a : Fin n) := I.filter fun x => (x i).val 1 = a
  have sub : I ⊆ univ.biUnion (fun i => (B i).biUnion (D i)) := by
    intro x hx
    obtain ⟨i,m⟩ := cover x hx
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_biUnion.mpr
      ⟨_,m,mem_filter.mpr ⟨hx,rfl⟩⟩⟩
  have c : I.card ≤ ∑ i, ∑ a ∈ B i, (D i a).card :=
    (card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum fun i _ => card_biUnion_le))
  change (I.card:ℝ) ≤ ∑ i, ∑ a ∈ B i, ((D i a).card:ℝ)
  exact_mod_cast c

theorem select (hk : 0 < k) (hn : 0 < n) (I : Finset (Tuple S)) :
    ∃ J ⊆ I, (∀ i, Set.InjOn (fun x : Tuple S => (x i).val 1) ↑J) ∧
      (I.card:ℝ)^2 ≤ (k:ℝ)*J.card * ∑ i, collisions I i := by
  have _ : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let g (x : Tuple S) (i : Fin k) := (x i).val 1
  obtain ⟨J,sub,f,h,m⟩ := maximal I (fun x t => t = g x)
  let B (i : Fin k) := J.image (fun x => f x i)
  have cover (x) (hx : x ∈ I) : ∃ i, g x i ∈ B i := by
    by_cases a : x ∈ J
    · let i : Fin k := ⟨0,hk⟩
      exact ⟨i,mem_image.mpr ⟨x,a,congrFun (h.legal _ a) i⟩⟩
    by_contra! e
    exact m _ hx a ⟨g x,rfl,e⟩
  refine ⟨J,sub,?_,?_⟩
  · intro i x hx y hy e
    apply h.injective i hx hy
    change f x i = f y i
    rw [h.legal _ hx,h.legal _ hy]
    exact e
  have sq := Moment.selected_sq B (degree I) (d:=J.card) (fun _ => card_image_le)
  rw [Fintype.card_fin] at sq
  exact (pow_le_pow_left₀ (Nat.cast_nonneg _) (cover_card I B cover) 2).trans sq

end
end Ulam.Low
