import Conjectures.ABSSPartGroup

namespace ABSS.Part
open Finset Function Equiv
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]
    {G : Board V} {B d q : ℝ}

theorem trial_load (size : ∀ A, vol (G.group A) ≤ 2*B) (hb : 0 ≤ B)
    (lim : ∀ A, vol (adjacent G A) ≤ 2*B*d) (x : V) :
    vol ((trials G).filter fun p => x ∈ insert p.1 (G.group p.2)) ≤
      (2*B+1)*(2*B*d) := by
  let A := adjacent G (G.g x)
  let send := A.image (Prod.mk x)
  let recv (C) := (G.group C).image fun i => (i,G.g x)
  have sub : ((trials G).filter fun p => x ∈ insert p.1 (G.group p.2)) ⊆
      send ∪ A.biUnion recv := by
    rintro ⟨i,C⟩ m
    obtain ⟨a,b⟩ := mem_filter.mp m
    have e : G.linked (G.g i) C := (mem_filter.mp a).2
    change x ∈ insert i (G.group C) at b
    rcases mem_insert.mp b with rfl|r
    · exact mem_union_left _ (mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_univ _,e⟩,rfl⟩)
    have h := G.mem_group.mp r
    subst C
    obtain ⟨u,l,v,w,p⟩ := e
    have sym : G.linked (G.g x) (G.g i) := ⟨v,w,u,l,G.rs p⟩
    exact mem_union_right _ (mem_biUnion.mpr ⟨_,mem_filter.mpr ⟨mem_univ _,sym⟩,
      mem_image.mpr ⟨i,G.mem_group.mpr rfl,rfl⟩⟩)
  have first : vol send ≤ 2*B*d := (Nat.cast_le.mpr card_image_le).trans (lim _)
  have second (C) (_ : C ∈ A) : vol (recv C) ≤ 2*B :=
    (Nat.cast_le.mpr card_image_le).trans (size _)
  refine (vol_mono sub).trans (vol_union.trans ?_)
  have b := (vol_cover (show A.biUnion recv ⊆ A.biUnion recv from Subset.refl _)).trans
    (sum_le_sum second)
  rw [sum_const,nsmul_eq_mul] at b
  have endB : vol (A.biUnion recv) ≤ 2*B*d*(2*B) :=
    b.trans (mul_le_mul_of_nonneg_right (lim _) (by positivity))
  linarith only [first,endB]

theorem trial_tests (size : ∀ A, vol (G.group A) ≤ 2*B)
    (large : ∀ x, B ≤ vol (G.group (G.g x))) (deg : ∀ x, vol (nbr G.R x) ≤ d)
    (hb : 0 ≤ B) (hd : 0 ≤ d) :
    Tests (trials G) Prod.fst (fun p => G.group p.2) B (2*B+1) (2*B*d) := by
  have lim := adj_limit size deg hd
  refine ⟨?_,trial_limit lim,trial_load size hb lim⟩
  intro p m
  obtain ⟨_,_,_,y,r,_⟩ := mem_filter.mp m
  refine ⟨?_,?_⟩
  · simpa only [G.mem_group.mp r] using large y
  have h : vol (insert p.1 (G.group p.2)) ≤ vol (G.group p.2) + 1 := by
    unfold vol
    exact_mod_cast card_insert_le _ _
  exact h.trans (add_le_add (size _) le_rfl)
end
end ABSS.Part
