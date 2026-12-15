import Conjectures.JointWordPlace

/-! Every positive ranked entry receives exactly one original slot.
Consequently sorting preserves all sums with zero contribution at
zero, including mass and every positive integral power sum. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open Circuits
open scoped Classical
noncomputable section

attribute [local instance] Circuits.compactRanks_space arrayBorel unitSecond
variable {J K : Type} [Fintype J] [Fintype K] {m : ℕ} [NeZero m]
variable {x y : RankSpace}

theorem place_hits (hx : Summable x) (hn : ∀ i, 0 ≤ x i) {k : ℕ}
    (hk : 0 < rankAt x k) : ∃ i, 0 < x i ∧ place x i = k := by
  obtain ⟨s,hs⟩ := finite_level hx hk
  have hp (j) (hj : j ∈ s) := hk.trans_le ((hs j).mp hj)
  have hr := rankAt_level hx hn hk hs
  have ha : s.image (place x) ⊆ range s.card := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    rw [mem_range,← hr,place_has_value hx hn (hp _ hj)]
    exact (hs j).mp hj
  have he : s.image (place x) = range s.card := by
    apply eq_of_subset_of_card_le ha
    rw [card_range,card_image_iff.mpr ((place_injective hx).mono (fun i hi => hp i hi))]
  have hm : k ∈ s.image (place x) := he.symm ▸ (mem_range.mpr ((hr k).mp le_rfl))
  obtain ⟨i,hi,h⟩ := mem_image.mp hm
  exact ⟨i,hp i hi,h⟩

theorem rank_sum (hx : Summable x) (hn : ∀ i, 0 ≤ x i)
    {f : ℝ → ℝ} (hf : f 0 = 0) {a : ℝ} (hs : HasSum (fun i => f (x i)) a) :
    HasSum (fun i => f (rankAt x i)) a := by
  let S := {i | 0 < x i}
  let p := fun i : S => place x i.val
  have hi : Function.Injective p := fun i j h =>
    Subtype.ext (place_injective hx i.property j.property h)
  have hz (k) (hk : k ∉ Set.range p) : f (rankAt x k) = 0 := by
    rcases (rankAt_nonneg hx hn k).eq_or_lt with he | he
    · rw [← he,hf]
    obtain ⟨i,hi,hp⟩ := place_hits hx hn he
    exact (hk ⟨⟨i,hi⟩,hp⟩).elim
  have hu : Function.support (fun i => f (x i)) ⊆ S := by
    intro i h
    rcases (hn i).eq_or_lt with he | he
    · exact (h ((congrArg f he.symm).trans hf)).elim
    exact he
  apply (hi.hasSum_iff hz).mp
  refine (hasSum_subtype_iff_of_support_subset hu).mpr hs |>.congr_fun ?_
  intro i
  exact congrArg f (place_has_value hx hn i.property)

end
end FerayNonpower.Joint
