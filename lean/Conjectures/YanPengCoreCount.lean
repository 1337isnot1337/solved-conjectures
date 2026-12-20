import Conjectures.YanPengCorePair

namespace YanPengSparsePerfection.Turan
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] {r t n q : ℕ} {G H : Graph V} {U e : Finset V}
  {x y z : V} {F : Graph (Fin t)} {φ : Fin t → V}

theorem supersets_card (u : IsUniform r G) (onU : On G U) (s : Finset V) :
    (G.filter (s ⊆ ·)).card ≤ U.card^(r-s.card) := by
  let D := G.filter (s ⊆ ·)
  have le : D.card ≤ (powersetCard (r-s.card) U).card := by
    refine card_le_card_of_injOn (fun e => e \ s) ?_ ?_
    · intro e he
      obtain ⟨h,m⟩ := mem_filter.mp he
      exact mem_powersetCard.mpr ⟨sdiff_subset.trans (onU e h),
        by rw [card_sdiff_of_subset m,u e h]⟩
    intro e he f hf h
    change e \ s = f \ s at h
    rw [← sdiff_union_of_subset (mem_filter.mp he).2,h,
      sdiff_union_of_subset (mem_filter.mp hf).2]
  rw [card_powersetCard] at le
  exact le.trans (Nat.choose_le_pow _ _)

theorem pair_bound (u : IsUniform r G) (onU : On G U) (h : x ≠ y) :
    (pairStar G x y).card ≤ U.card^(r-2) := by
  have e : pairStar G x y = G.filter ({x,y} ⊆ ·) := by
    ext a
    simp [subset_iff,and_assoc]
  rw [e]
  simpa only [card_pair h] using supersets_card u onU {x,y}

theorem meet_bound (u : IsUniform r G) (onU : On G U) {p Z : Finset V} (size : p.card = 2) :
    ((G.filter (p ⊆ ·)).filter fun e => ((e \ p) ∩ Z).Nonempty).card ≤
      Z.card * U.card^(r-3) := by
  let D (z : V) := G.filter (insert z p ⊆ ·)
  have sub : ((G.filter (p ⊆ ·)).filter fun e => ((e \ p) ∩ Z).Nonempty) ⊆
      (Z \ p).biUnion D := by
    intro e he
    obtain ⟨a,z,hz⟩ := mem_filter.mp he
    obtain ⟨b,c⟩ := mem_filter.mp a
    obtain ⟨d,g⟩ := mem_inter.mp hz
    obtain ⟨l,m⟩ := mem_sdiff.mp d
    exact mem_biUnion.mpr ⟨z,mem_sdiff.mpr ⟨g,m⟩,mem_filter.mpr ⟨b,insert_subset l c⟩⟩
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  refine (sum_le_sum (g:=fun _ => U.card^(r-3)) ?_).trans ?_
  · intro z hz
    have h := supersets_card u onU (insert z p)
    rw [card_insert_of_notMem (mem_sdiff.mp hz).2,size] at h
    exact h
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (card_le_card sdiff_subset)

end
end YanPengSparsePerfection.Turan
