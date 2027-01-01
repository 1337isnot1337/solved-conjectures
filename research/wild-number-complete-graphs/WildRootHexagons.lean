import WildNearTriangle
import WildNearGraph
import WildRootBook

/-!
# At most 272 tight pairs whose hexagon meets a prescribed point

Use the three-hexagon intersection theorem and the guards from the earlier
tight-pair proof. For each edge, three possible mates inside the hexagon
and one forced colour outside bound the book size by four.
-/

namespace WildFour.Factorization.Rooted.Design.Tight.Near
open Finset
variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {F : Factorization V C} {a b c : C} {T : Finset V} {x : V}

omit [DecidableEq C] in
private theorem third_edge {y z : V} (three : T.card = 3) (g : guards F c T)
    (eq : T = {x,y,z}) (no : F.mate c x ∉ T) : F.mate c y = z := by
  obtain ⟨t,ht⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (internal three g))
  obtain ⟨p,q⟩ := mem_filter.mp ht
  have h := F.invol c t
  have k := F.ne c t
  simp only [eq,mem_insert,mem_singleton] at p q no
  grind

omit [DecidableEq C] in
private theorem determined_third (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (three : T.card = 3) (g : guards F a T) (h : guards F b T)
    (i : guards F c T) (hx : x ∈ T) (no : F.mate c x ∉ T) :
    c = F.colour (F.mate a x) (F.mate b x) := by
  have sz : (T.erase x).card = 2 := by rw [card_erase_of_mem hx,three]
  obtain ⟨y,z,_,yz⟩ := card_eq_two.mp sz
  have eq : T = {x,y,z} := by rw [← yz,insert_erase hx]
  have cc := third_edge three i eq no
  have stay {d : C} (j : guards F d T) (ne : d ≠ c) : F.mate d x ∈ T := by
    by_contra bad
    exact ne (F.colour_mate_inj y ((third_edge three j eq bad).trans cc.symm))
  have u := stay g ac
  have v := stay h bc
  have r : T = {x,F.mate a x,F.mate b x} := by
    symm
    refine eq_of_subset_of_card_le (by simp [insert_subset_iff,hx,u,v]) ?_
    rw [three,card_eq_three.mpr ⟨_,_,_,(F.ne a x).symm,(F.ne b x).symm,
      (F.colour_mate_inj x).ne ab,rfl⟩]
  have e := third_edge three i r no
  rw [← e,F.mate_colour]

variable [Fintype V] [Fintype C]

abbrev exceptional (F : Factorization V C) (x : V) (P : Finset C) :=
  tight F P ∧ P ∉ squares F x

/-- Exactly four choices of root per square of a pair. This is the
disjointness argument from WildTightSets, without assuming tightness. -/
theorem square_roots (F : Factorization V C) (P : Finset C)
    (hp : P ∈ (univ : Finset C).powersetCard 2) :
    (univ.filter fun z => P ∈ squares F z).card = (pieces F P).card * 4 := by
  have two := (mem_powersetCard.mp hp).2
  have dis : ((pieces F P) : Set (Finset V)).PairwiseDisjoint id := by
    intro S hS T hT st
    obtain ⟨s4,s⟩ := piece_iff.mp hS
    obtain ⟨t4,t⟩ := piece_iff.mp hT
    refine disjoint_left.mpr fun x hx ht => st (eq_of_subset_of_card_le ?_ (by omega))
    have a := (s.inter t).large (card_pos.mpr ⟨x,mem_inter.mpr ⟨hx,ht⟩⟩)
    intro y hy
    by_contra no
    have j := (s.diff t).large (card_pos.mpr ⟨y,mem_sdiff.mpr ⟨hy,no⟩⟩)
    have := card_sdiff_add_card_inter S T
    omega
  have eq : (univ.filter fun z => P ∈ squares F z) = (pieces F P).biUnion id := by
    obtain ⟨a,b,ne,rfl⟩ := card_eq_two.mp two
    ext z
    have sq : ({a,b} : Finset C) ∈ squares F z ↔
        F.mate a (F.mate b z) = F.mate b (F.mate a z) := by
      rw [squares,mem_filter,and_iff_right hp]
      simp [ne,ne.symm,eq_comm]
    have e := misses (F := F) (x := z) ne
    simp only [leftover,mem_sdiff,mem_univ,true_and] at e
    rw [mem_filter,and_iff_right (mem_univ _),sq]
    exact (not_iff_not.mp e).symm
  rw [eq,card_biUnion dis]
  exact sum_const_nat fun Q hq => (piece_iff.mp hq).1

theorem special_edge (F : Factorization V C) (x : V) {a b : C} (ne : a ≠ b) :
    exceptional F x {a,b} ↔
      (univ.filter fun z => F.mate a (F.mate b z) = F.mate b (F.mate a z)).card = 28 ∧
        F.mate a (F.mate b x) ≠ F.mate b (F.mate a x) := by
  have p : ({a,b} : Finset C) ∈ (univ : Finset C).powersetCard 2 :=
    mem_powersetCard.mpr ⟨subset_univ _,card_pair ne⟩
  have sq (z : V) : ({a,b} : Finset C) ∈ squares F z ↔
      F.mate a (F.mate b z) = F.mate b (F.mate a z) := by
    rw [squares,mem_filter,and_iff_right p]
    simp [ne,ne.symm,eq_comm]
  have e := square_roots F {a,b} p
  simp_rw [sq] at e
  rw [exceptional,sq,e]
  unfold tight
  exact and_congr (by omega) Iff.rfl

private theorem hit_of_edge (ne : a ≠ b) (h : exceptional F x {a,b}) :
    Good F a b ∧ x ∈ hole F a b := by
  have ab : Good F a b := ⟨ne,h.1⟩
  refine ⟨ab,ab.hit.mpr fun e => h.2 ?_⟩
  exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,card_pair ne⟩,
    a,by simp,b,by simp,ne,e⟩

private theorem force (nv : Fintype.card V = 34) (ab : Good F a b)
    (ac : Good F a c) (bc : Good F b c) (hit : x ∈ points F a b c)
    (no : F.mate c x ∉ hole F a b) : c = F.colour (F.mate a x) (F.mate b x) := by
  have p := card_pos.mpr ⟨x,hit⟩
  unfold points at p
  obtain ⟨_,_,_,_,t⟩ := intersections nv ab ac bc
  by_cases z : (pivot F a b c).card = 0
  · have st : ∀ y ∈ hole F a b, F.mate c y ∈ hole F a b := by
      rw [six_region nv ab ac bc z]
      exact region_stable ac bc c (by simp)
    exact (no (st x (mem_inter.mp (mem_inter.mp hit).1).1)).elim
  obtain ⟨sz,g,h,i⟩ := guarded nv ab ac bc (by omega)
  exact determined_third ab.ne ac.ne bc.ne sz g h i hit fun m =>
    no (mem_inter.mp (mem_inter.mp m).1).1

theorem exceptional_book (nv : Fintype.card V = 34) {D : Finset C}
    (ab : Good F a b) (hx : x ∈ hole F a b) (ac : Close F a D) (bc : Close F b D)
    (hit : ∀ c ∈ D, x ∈ points F a b c) : D.card ≤ 4 := by
  let d := F.colour (F.mate a x) (F.mate b x)
  let T : Finset V := {x,F.mate a x,F.mate b x}
  have t : T.card = 3 := card_eq_three.mpr
    ⟨_,_,_,(F.ne a x).symm,(F.ne b x).symm,(F.colour_mate_inj x).ne ab.ne,rfl⟩
  have sub : T ⊆ hole F a b := by
    simp [T,insert_subset_iff,hx,ab.step.mpr hx,ab.step'.mpr hx]
  have incl : (D.erase d).image (fun c => F.mate c x) ⊆ hole F a b \ T := by
    intro z hz
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hz
    obtain ⟨ne,m⟩ := mem_erase.mp hc
    refine mem_sdiff.mpr ⟨Classical.byContradiction fun h =>
      ne (force nv ab (ac c m) (bc c m) (hit c m) h),?_⟩
    simp [T,F.ne, (F.colour_mate_inj x).ne (ac c m).ne.symm,
      (F.colour_mate_inj x).ne (bc c m).ne.symm]
  have u := card_le_card incl
  rw [card_image_of_injective _ (F.colour_mate_inj x),card_sdiff_of_subset sub,ab.six nv,t] at u
  by_cases k : d ∈ D
  · rw [card_erase_of_mem k] at u
    omega
  rw [erase_eq_of_notMem k] at u
  omega

theorem common_bound (F : Factorization V C) (nv : Fintype.card V = 34) (x : V)
    (a b : C) (h : b ∈ nbr (exceptional F x) univ a) :
    (nbr (exceptional F x) univ a ∩ nbr (exceptional F x) univ b).card ≤ 4 := by
  let N := nbr (exceptional F x) univ
  have m (a b) (e : b ∈ N a) : Good F a b ∧ x ∈ hole F a b :=
    hit_of_edge (mem_filter.mp e).2.1 (mem_filter.mp e).2.2
  obtain ⟨ab,hx⟩ := m a b h
  apply exceptional_book nv ab hx (fun c hc => (m a c (mem_inter.mp hc).1).1)
    (fun c hc => (m b c (mem_inter.mp hc).2).1)
  intro c hc
  obtain ⟨p,q⟩ := mem_inter.mp hc
  exact mem_inter.mpr ⟨mem_inter.mpr ⟨hx,(m a c p).2⟩,(m b c q).2⟩

theorem exceptional_bound (F : Factorization V C) (nv : Fintype.card V = 34) (x : V) :
    (edges (exceptional F x) univ).card ≤ 272 := by
  let N := nbr (exceptional F x) univ
  have s (a b) : b ∈ N a ↔ a ∈ N b := by
    simp only [N,mem_nbr,mem_univ,true_and]
    rw [pair_comm a b,ne_comm]
  have e := WildFour.RootBook.bound N s (colour_count F x nv) (common_bound F nv x)
  unfold N at e
  rw [sum_degree] at e
  omega

/-- Trade tight pairs and total squares against the actual support at a root.
The double labels retain the full histogram correction. -/
theorem support_tradeoff (F : Factorization V C) (nv : Fintype.card V = 34) (x : V) :
    2 * (edges (tight F) univ).card + 3 * (blocks F x).card + hist F x 2 ≤ 2128 ∧
    2 * allSquares F + 3 * (blocks F x).card + hist F x 2 ≤ 8464 := by
  have cover : edges (tight F) univ ⊆ edges (exceptional F x) univ ∪ squares F x := by
    intro P hp
    by_cases h : P ∈ squares F x
    · exact mem_union_right _ h
    obtain ⟨p,t⟩ := mem_filter.mp hp
    exact mem_union_left _ (mem_filter.mpr ⟨p,t,h⟩)
  have count := (card_le_card cover).trans (card_union_le _ _)
  have cap := exceptional_bound F nv x
  have extra := squares_excess F nv
  have relation := (histogram F x nv).2.1
  have dist := distribution F x (show blocks F x ⊆ blocks F x from Subset.rfl)
  dsimp only at dist relation
  rw [labels F x nv] at dist
  omega

end WildFour.Factorization.Rooted.Design.Tight.Near
