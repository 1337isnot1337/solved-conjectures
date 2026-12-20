import Conjectures.ABSSPartAvoid

namespace ABSS.Part
open Finset Function Equiv
open scoped Classical
noncomputable section

variable {Ω ι : Type} [Fintype Ω] [DecidableEq Ω] [DecidableEq ι]
    {A : Finset ι} {B : ι → Finset Ω} {N : ι → Finset ι}

variable [Nonempty Ω]

theorem Rare.half (h : Rare A B N) {S : Finset ι} (s : S ⊆ A) {i : ι} (hi : i ∈ A)
    (ih : ∀ U ⊂ S, ∀ j ∈ A, j ∉ U →
      vol (B j ∩ avoid B U) * Fintype.card Ω ≤ 2 * vol (B j) * vol (avoid B U)) :
    vol (avoid B (S \ N i)) ≤ 2 * vol (avoid B S) := by
  let U := S \ N i
  let D := S ∩ N i
  let F := fun j => B j ∩ avoid B U
  have sub : avoid B U ⊆ avoid B S ∪ D.biUnion F := by
    intro x m
    by_cases o : x ∈ avoid B S
    · exact mem_union_left _ o
    rw [mem_avoid] at o
    push Not at o
    obtain ⟨j,l,b⟩ := o
    have ne : j ∈ N i := by
      by_contra a
      exact mem_avoid.mp m _ (mem_sdiff.mpr ⟨l,a⟩) b
    exact mem_union_right _ (mem_biUnion.mpr ⟨j,mem_inter.mpr ⟨l,ne⟩,mem_inter.mpr ⟨b,m⟩⟩)
  have loss := (vol_mono sub).trans (vol_union.trans (add_le_add le_rfl
    (vol_cover (show D.biUnion F ⊆ D.biUnion F from Subset.refl _))))
  have each (j) (m : j ∈ D) : vol (F j) * Fintype.card Ω ≤
      2 * vol (B j) * vol (avoid B U) := by
    obtain ⟨l,r⟩ := mem_inter.mp m
    have out : j ∉ U := fun a => (mem_sdiff.mp a).2 r
    exact ih U ⟨sdiff_subset,fun z => out (z l)⟩ j (s l) out
  have cost := sum_le_sum each
  rw [← sum_mul,← sum_mul,← mul_sum] at cost
  have price : 4 * (∑ j ∈ D, vol (B j)) ≤ Fintype.card Ω :=
    (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
      (show D ⊆ N i from inter_subset_right) (fun _ _ _ => vol_nonneg _))
      (by norm_num : (0:ℝ) ≤ 4)).trans (h.small _ hi)
  have pos : (0:ℝ) < Fintype.card Ω := Nat.cast_pos.mpr Fintype.card_pos
  have bound := mul_le_mul_of_nonneg_right price (vol_nonneg (avoid B U))
  have la := mul_le_mul_of_nonneg_right loss pos.le
  apply le_of_mul_le_mul_right _ pos
  change vol (avoid B U) * _ ≤ _
  linarith only [cost,bound,la]

theorem Rare.conditional (h : Rare A B N) {S : Finset ι} (s : S ⊆ A)
    (i) (hi : i ∈ A) (_out : i ∉ S) :
    vol (B i ∩ avoid B S) * Fintype.card Ω ≤ 2 * vol (B i) * vol (avoid B S) := by
  induction S using Finset.strongInductionOn generalizing i with
  | _ S ih =>
  have den := h.half s hi (fun U u j a b => ih U u (u.1.trans s) j a b)
  have sub : B i ∩ avoid B S ⊆ B i ∩ avoid B (S \ N i) := by
    intro x m
    obtain ⟨b,l⟩ := mem_inter.mp m
    exact mem_inter.mpr ⟨b,mem_avoid.mpr fun j a => mem_avoid.mp l _ (mem_sdiff.mp a).1⟩
  refine (mul_le_mul_of_nonneg_right (vol_mono sub) (Nat.cast_nonneg _)).trans ?_
  refine (h.remote i hi _ (sdiff_subset.trans s) sdiff_disjoint).trans ?_
  linarith only [mul_le_mul_of_nonneg_left den (vol_nonneg (B i))]

theorem Rare.exists_good (h : Rare A B N) : ∃ x, ∀ i ∈ A, x ∉ B i := by
  suffices many : ∀ S ⊆ A, (avoid B S).Nonempty by
    obtain ⟨x,m⟩ := many A (Subset.refl _)
    exact ⟨x,mem_avoid.mp m⟩
  intro S
  induction S using Finset.induction_on with
  | empty => exact fun _ => ⟨Classical.arbitrary Ω,mem_avoid.mpr (by simp)⟩
  | @insert i S out ih =>
    intro sub
    obtain ⟨hi,s⟩ := insert_subset_iff.mp sub
    have pos := vol_pos.mpr (ih s)
    have cond := h.conditional s i hi out
    have fee : 4 * vol (B i) ≤ Fintype.card Ω :=
      (mul_le_mul_of_nonneg_left (single_le_sum (fun j _ => vol_nonneg (B j)) (h.self _ hi))
        (by norm_num : (0:ℝ) ≤ 4)).trans (h.small i hi)
    by_contra z
    have cover : avoid B S ⊆ B i ∩ avoid B S := by
      intro x m
      refine mem_inter.mpr ⟨?_,m⟩
      by_contra bad
      exact z ⟨x,mem_avoid.mpr (by rw [forall_mem_insert]; exact ⟨bad,mem_avoid.mp m⟩)⟩
    have p : (0:ℝ) < Fintype.card Ω := Nat.cast_pos.mpr Fintype.card_pos
    linarith only [mul_pos pos p,mul_le_mul_of_nonneg_right fee pos.le,cond,
      mul_le_mul_of_nonneg_right (vol_mono cover) p.le]
end
end ABSS.Part
