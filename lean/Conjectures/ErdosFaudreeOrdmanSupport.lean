import Conjectures.ErdosFaudreeOrdmanLabels

/-! Obtain a finite plan on the positive support, then restore the
original types. No profile uses a type of mass zero. -/

namespace ErdosFaudreeOrdmanRectangle.Profiles
open Finset
open scoped Classical
noncomputable section

variable {I C : Type} {S : C → Finset I} {s : Finset I}

private def restrictTypes (S : C → Finset I) (s : Finset I) (c : C) : Finset (↥s) :=
  univ.filter fun i => i.val ∈ S c

private theorem restrict_meet (i j : ↥s) :
    meet (restrictTypes S s) i j ↔ meet S i.val j.val := by
  simp [meet,restrictTypes]

private def restore (q : Profile (restrictTypes S s)) : Profile S where
  V := q.V
  labels t := (q.labels t).val
  ok a b h := (restrict_meet _ _).mp (q.ok a b h)

private theorem restored_pairs (q : Profile (restrictTypes S s)) (i j : ↥s) :
    (restore q).pairs i.val j.val = q.pairs i j := by
  change (univ.filter (fun t : q.V × q.V =>
    t.1 ≠ t.2 ∧ (q.labels t.1).val = i.val ∧ (q.labels t.2).val = j.val)) = q.pairs i j
  ext t
  simp only [Profile.pairs,mem_filter,Subtype.val_inj]

private theorem absent (q : Profile (restrictTypes S s)) {i j : I} (h : ¬(i ∈ s ∧ j ∈ s)) :
    (restore q).pairs i j = ∅ := by
  apply eq_empty_of_forall_notMem
  intro t ht
  obtain ⟨_,hi,hj⟩ := (mem_filter.mp ht).2
  apply h
  constructor
  · rw [← hi]
    exact (q.labels t.1).property
  rw [← hj]
  exact (q.labels t.2).property

variable [Fintype I] [Fintype C] {x : I → ℝ}

theorem nonnegative_nine (S : C → Finset I) (hq : 9 ≤ Fintype.card C)
    (hx : ∀ i, 0 ≤ x i) (sx : ∑ i, x i = 1) :
    ∃ (A : Type) (_ : Fintype A) (p : A → Profile S) (b : A → ℝ),
      (∀ a, 0 < b a ∧ 2 ≤ Fintype.card (p a).V) ∧
      (∑ a, b a) < (Fintype.card C:ℝ)/56 ∧
      ∀ i j, (∑ a, b a * ((p a).pairs i j).card) = if meet S i j then x i*x j else 0 := by
  let L := univ.filter fun i => 0 < x i
  have hz (i : I) (h : i ∉ L) : x i = 0 :=
    le_antisymm (le_of_not_gt fun hp => h (mem_filter.mpr ⟨mem_univ _,hp⟩)) (hx i)
  have pos (i : ↥L) : 0 < x i.val := (mem_filter.mp i.property).2
  have total : ∑ i : ↥L, x i.val = 1 := by
    refine (sum_attach L x).trans ?_
    exact (sum_subset (subset_univ L) fun i _ hi => hz i hi).trans sx
  obtain ⟨A,fa,p,b,hb,hs,he⟩ := finite_nine (restrictTypes S L) hq pos total
  refine ⟨A,fa,fun a => restore (p a),b,hb,hs,?_⟩
  intro i j
  by_cases h : i ∈ L ∧ j ∈ L
  · have eq := he ⟨i,h.1⟩ ⟨j,h.2⟩
    simp only [← restored_pairs,restrict_meet] at eq
    exact eq
  have hzero : x i*x j = 0 := by
    by_cases hi : i ∈ L
    · rw [hz j (fun hj => h ⟨hi,hj⟩),mul_zero]
    rw [hz i hi,zero_mul]
  simp [absent _ h,hzero]

end
end ErdosFaudreeOrdmanRectangle.Profiles
