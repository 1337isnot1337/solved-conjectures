import WildTightParity

/-! # The points outside the preserved squares -/

namespace WildFour.Factorization.Rooted.Design.Tight
open Finset

variable {V C : Type*} [DecidableEq V] [Fintype V] [Fintype C] [DecidableEq C]
  {F : Factorization V C} {a b c d : C} {x : V} {Q : Finset V}

def region (F : Factorization V C) (a b c : C) :=
  (univ : Finset V) \ (regular F a b c).biUnion id

theorem first_subset (F : Factorization V C) (a b c : C) :
    hole F a b ⊆ region F a b c := by
  intro x hx
  refine mem_sdiff.mpr ⟨mem_univ _,fun h => ?_⟩
  obtain ⟨Q,hq,m⟩ := mem_biUnion.mp h
  exact piece_out (mem_filter.mp hq).1 m hx

theorem second_subset (F : Factorization V C) (a b c : C) :
    hole F a c ⊆ region F a b c := by
  intro x hx
  refine mem_sdiff.mpr ⟨mem_univ _,fun h => ?_⟩
  obtain ⟨Q,hq,m⟩ := mem_biUnion.mp h
  exact ((mem_filter.mp hq).2 x m).1 hx

theorem third_subset (F : Factorization V C) (a b c : C) :
    hole F b c ⊆ region F a b c := by
  intro x hx
  refine mem_sdiff.mpr ⟨mem_univ _,fun h => ?_⟩
  obtain ⟨Q,hq,m⟩ := mem_biUnion.mp h
  exact ((mem_filter.mp hq).2 x m).2 hx

theorem region_stable (ac : Good F a c) (bc : Good F b c) :
    Stable F {a,b,c} (region F a b c) := by
  refine (show Stable F {a,b,c} univ from fun _ _ _ _ => mem_univ _).diff ?_
  intro i hi x hx
  have sub : regular F a b c ⊆ pieces F {a,b} := filter_subset ..
  by_cases h : i ∈ ({a,b} : Finset C)
  · exact pieces_stable sub _ h _ hx
  have e : i = c := by
    simp only [mem_insert,mem_singleton] at hi h
    grind
  subst i
  obtain ⟨Q,q,hq⟩ := mem_biUnion.mp hx
  exact mem_biUnion.mpr ⟨_,send_regular ac bc q,mem_image_of_mem _ hq⟩

theorem region_size (nv : Fintype.card V = 34) (ab : Good F a b) (ac : Good F a c)
    (bc : Good F b c) : (region F a b c).card = 6 + 4 * (pivot F a b c).card := by
  let A := regular F a b c
  have sub : A ⊆ pieces F {a,b} := filter_subset ..
  have dis : (A : Set (Finset V)).PairwiseDisjoint id := by
    intro Q hQ R hR ne
    exact disjoint_left.mpr fun x hx hy =>
      ne ((piece_corner ab (sub hQ) hx).trans (piece_corner ab (sub hR) hy).symm)
  have n : (A.biUnion id).card = A.card * 4 := by
    rw [card_biUnion dis]
    exact sum_const_nat fun Q hq => (piece_iff.mp (sub hq)).1
  unfold region
  rw [card_sdiff_of_subset (subset_univ _),card_univ,nv,n]
  have k : A.card + (pivot F a b c).card = 7 := regular_card nv ab ac bc
  omega

/-- A fourth pairwise tight colour leaves zero or one disrupted square. -/
theorem at_most_one (nv : Fintype.card V = 34)
    (ab : Good F a b) (ac : Good F a c) (bc : Good F b c)
    (ad : Good F a d) (bd : Good F b d) (cd : Good F c d) :
    (pivot F a b c).card ≤ 1 := by
  obtain ⟨le,_,_,_,t⟩ := intersections nv ab ac bc
  by_contra! large
  have no : (hole F a b ∩ hole F a c ∩ hole F b c).card = 0 := by omega
  have even := regular_even nv ab ac bc ad bd cd
    (fun _ _ _ _ h => by rw [card_eq_zero.mp no] at h; exact notMem_empty _ h)
  have := regular_card nv ab ac bc
  omega

theorem overlap (nv : Fintype.card V = 34)
    (ab : Good F a b) (ac : Good F a c) (bc : Good F b c)
    (ad : Good F a d) (bd : Good F b d) (cd : Good F c d) :
    4 ≤ (hole F a b ∩ hole F a c).card := by
  have h := (intersections nv ab ac bc).2.1
  have := at_most_one nv ab ac bc ad bd cd
  omega

theorem six_region (nv : Fintype.card V = 34) (ab : Good F a b)
    (ac : Good F a c) (bc : Good F b c) (zero : (pivot F a b c).card = 0) :
    hole F a b = region F a b c :=
  eq_of_subset_of_card_le (first_subset ..) (by rw [region_size nv ab ac bc,ab.six nv,zero])

/-- If the fourth colour fixes the first hexagon setwise, it cannot
be a six-point region for the other three. -/
theorem positive (nv : Fintype.card V = 34)
    (ab : Good F a b) (ac : Good F a c) (bc : Good F b c)
    (ad : Good F a d) (bd : Good F b d) (cd : Good F c d)
    (st : ∀ x ∈ hole F a b, F.mate d x ∈ hole F a b) :
    (pivot F a b c).card = 1 := by
  have no (Q) (q : Q ∈ regular F a b c) (x) (hx : x ∈ Q) :
      F.mate d x ∉ hole F a b ∩ hole F a c ∩ hole F b c := by
    intro h
    have k := st _ (mem_inter.mp (mem_inter.mp h).1).1
    rw [F.invol] at k
    exact piece_out (mem_filter.mp q).1 hx k
  have even := regular_even nv ab ac bc ad bd cd no
  have k := at_most_one nv ab ac bc ad bd cd
  have := regular_card nv ab ac bc
  omega

end WildFour.Factorization.Rooted.Design.Tight
