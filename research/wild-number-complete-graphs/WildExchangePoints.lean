import WildExchangeScore

/-!
# Three repairs using six different points

Rows and columns index points on the two sides of a cut. A cell
touches the 32 cells in its row or column, including itself. For
two different cells the common part is one line or just two cells.
-/
namespace WildExchange
open Finset

variable {X : Finset Block} {r s t v : Move} {A B S : Finset Move}

private def touch (X : Finset Block) (t : Move) : Finset Move :=
  cross X |>.filter fun v => v.1 = t.1 ∨ v.2 = t.2

private theorem touches (ht : t ∈ cross X) : t ∈ touch X t :=
  mem_filter.mpr ⟨ht,Or.inl rfl⟩

private theorem count_touch (ht : t ∈ cross X) : (touch X t).card ≤ 32 := by
  obtain ⟨a,b⟩ := mem_product.mp ht
  have sub : touch X t ⊆
      {t.1} ×ˢ ((univ \ X) ×ˢ univ) ∪ ((X ×ˢ univ).erase t.1) ×ˢ {t.2} := by
    intro w hw
    obtain ⟨h,eq⟩ := mem_filter.mp hw
    obtain ⟨l,r⟩ := mem_product.mp h
    by_cases e : w.1 = t.1
    · exact mem_union_left _ (mem_product.mpr ⟨mem_singleton.mpr e,r⟩)
    · exact mem_union_right _ (mem_product.mpr
        ⟨mem_erase.mpr ⟨e,l⟩,mem_singleton.mpr (eq.resolve_left e)⟩)
  have hp := card_pos.mpr ⟨t.1,a⟩
  have hq := card_pos.mpr ⟨t.2,b⟩
  refine (card_le_card sub).trans ((card_union_le _ _).trans ?_)
  simp only [card_product,card_singleton,card_erase_of_mem a,
    card_sdiff_of_subset (subset_univ X),card_univ,Fintype.card_fin] at hp hq ⊢
  omega

private theorem two (l : r.1 ≠ s.1) (h : r.2 ≠ s.2) :
    (touch X r ∩ touch X s).card ≤ 2 := by
  have sub : touch X r ∩ touch X s ⊆ {(r.1,s.2),(s.1,r.2)} := by
    intro v hv
    obtain ⟨a,b⟩ := mem_inter.mp hv
    rcases (mem_filter.mp a).2 with e | e <;> rcases (mem_filter.mp b).2 with f | f
    · exact (l (e.symm.trans f)).elim
    · exact mem_insert.mpr (Or.inl (Prod.ext e f))
    · exact mem_insert.mpr (Or.inr (mem_singleton.mpr (Prod.ext f e)))
    · exact (h (e.symm.trans f)).elim
  exact (card_le_card sub).trans (card_le_two)

private theorem common (lo : 2 ≤ X.card) (hi : X.card ≤ 9) (ne : r ≠ s) :
    (touch X r ∩ touch X s).card ≤ 27 := by
  by_cases a : r.1 = s.1
  · have diff : r.2 ≠ s.2 := fun e => ne (Prod.ext a e)
    have sub : touch X r ∩ touch X s ⊆ {r.1} ×ˢ ((univ \ X) ×ˢ univ) := by
      intro v hv
      obtain ⟨p,q⟩ := mem_inter.mp hv
      refine mem_product.mpr ⟨mem_singleton.mpr ?_,(mem_product.mp (mem_filter.mp p).1).2⟩
      rcases (mem_filter.mp p).2 with e | e
      · exact e
      rcases (mem_filter.mp q).2 with f | f
      · exact f.trans a.symm
      · exact (diff (e.symm.trans f)).elim
    refine (card_le_card sub).trans ?_
    simp only [card_product,card_singleton,card_sdiff_of_subset (subset_univ X),
      card_univ,Fintype.card_fin]
    omega
  by_cases b : r.2 = s.2
  · have sub : touch X r ∩ touch X s ⊆ (X ×ˢ univ) ×ˢ {r.2} := by
      intro v hv
      obtain ⟨p,q⟩ := mem_inter.mp hv
      refine mem_product.mpr ⟨(mem_product.mp (mem_filter.mp p).1).1,mem_singleton.mpr ?_⟩
      rcases (mem_filter.mp p).2 with e | e
      · rcases (mem_filter.mp q).2 with f | f
        · exact (a (e.symm.trans f)).elim
        · exact f.trans b.symm
      · exact e
    refine (card_le_card sub).trans ?_
    simp only [card_product,card_singleton,card_univ,Fintype.card_fin]
    omega
  exact (two a b).trans (by decide)

private theorem join_bound (lo : 2 ≤ X.card) (hi : X.card ≤ 9) (ne : r ≠ s)
    (hr : r ∈ cross X) (ht : t ∈ cross X) :
    (touch X t ∪ (touch X r ∩ touch X s)).card ≤ 58 := by
  have bound := count_touch ht
  have cap := common lo hi ne
  have i := card_union_add_card_inter (touch X t) (touch X r ∩ touch X s)
  by_cases small : (touch X r ∩ touch X s).card ≤ 2
  · omega
  have pos : (touch X t ∩ (touch X r ∩ touch X s)).Nonempty := by
    obtain ⟨a,b⟩ := mem_product.mp hr
    obtain ⟨p,q⟩ := mem_product.mp ht
    by_cases l : r.1 = s.1
    · have z : (r.1,t.2) ∈ cross X := mem_product.mpr ⟨a,q⟩
      exact ⟨_,mem_inter.mpr ⟨mem_filter.mpr ⟨z,Or.inr rfl⟩,
        mem_inter.mpr ⟨mem_filter.mpr ⟨z,Or.inl rfl⟩,mem_filter.mpr ⟨z,Or.inl l⟩⟩⟩⟩
    have e : r.2 = s.2 := Classical.byContradiction fun h => small (two l h)
    have z : (t.1,r.2) ∈ cross X := mem_product.mpr ⟨p,b⟩
    exact ⟨_,mem_inter.mpr ⟨mem_filter.mpr ⟨z,Or.inl rfl⟩,
      mem_inter.mpr ⟨mem_filter.mpr ⟨z,Or.inr rfl⟩,mem_filter.mpr ⟨z,Or.inr e⟩⟩⟩⟩
  have := card_pos.mpr pos
  omega

private theorem choices (lo : 2 ≤ X.card) (hi : X.card ≤ 9)
    (large : 7 ≤ S.card) (size : 100 ≤ B.card) (sub : B ⊆ cross X)
    (dis : Disjoint S B) :
    ∃ T ⊆ B, 78 ≤ T.card ∧ ∀ t ∈ T, 2 ≤ (S \ touch X t).card := by
  let P := B.filter fun t => (S \ touch X t).card ≤ 1
  have subP : P ⊆ B := filter_subset _ _
  have few : P.card ≤ 22 := by
    by_cases twoP : 1 < P.card
    · have many {u w : Move} (hu : u ∈ P) (hw : w ∈ P) :
          5 ≤ (S ∩ (touch X u ∩ touch X w)).card := by
        have l := (mem_filter.mp hu).2
        have r := (mem_filter.mp hw).2
        have sub' : S \ (touch X u ∩ touch X w) ⊆ (S \ touch X u) ∪ (S \ touch X w) := by
          intro y hy
          obtain ⟨a,b⟩ := mem_sdiff.mp hy
          by_cases hit : y ∈ touch X u
          · exact mem_union_right _ (mem_sdiff.mpr ⟨a,fun h => b (mem_inter.mpr ⟨hit,h⟩)⟩)
          · exact mem_union_left _ (mem_sdiff.mpr ⟨a,hit⟩)
        have z := (card_le_card sub').trans (card_union_le _ _)
        rw [card_sdiff,inter_comm] at z
        omega
      have same {u w : Move} (hu : u ∈ P) (hw : w ∈ P) : u ∈ touch X w := by
        refine mem_filter.mpr ⟨sub (subP hu),?_⟩
        by_contra bad
        have small := (card_le_card (show S ∩ (touch X u ∩ touch X w) ⊆
          touch X u ∩ touch X w from inter_subset_right)).trans
            (two (r := u) (s := w) (fun e => bad (Or.inl e)) (fun e => bad (Or.inr e)))
        have := many hu hw
        omega
      obtain ⟨u,hu,w,hw,ne⟩ := one_lt_card.mp twoP
      let A := touch X u ∩ touch X w
      have pa : P ⊆ A := fun _ h => mem_inter.mpr ⟨same h hu,same h hw⟩
      have cut : Disjoint (S ∩ A) P := dis.mono inter_subset_left subP
      have bound := card_le_card (union_subset inter_subset_right pa : (S ∩ A) ∪ P ⊆ A)
      rw [card_union_of_disjoint cut] at bound
      have high : A.card ≤ 27 := common lo hi ne
      have low : 5 ≤ (S ∩ A).card := many hu hw
      omega
    omega
  refine ⟨B \ P,sdiff_subset,?_,?_⟩
  · rw [card_sdiff_of_subset subP]
    omega
  · intro t ht
    obtain ⟨hb,hp⟩ := mem_sdiff.mp ht
    exact Nat.lt_of_not_ge fun h => hp (mem_filter.mpr ⟨hb,h⟩)

private theorem keep_two (lo : 2 ≤ X.card) (hi : X.card ≤ 9) (hs : S ⊆ cross X)
    (large : 7 ≤ S.card) (ht : t ∈ cross X) (hts : t ∉ S)
    (left : 2 ≤ (S \ touch X t).card)
    {U : Finset Move}
    (dis : Disjoint S U) (out : t ∉ U) (size : 51 ≤ U.card) :
    ∃ s ∈ S, ∃ v ∈ U, s ∉ touch X t ∧ v ∉ touch X t ∧ v ∉ touch X s := by
  let A := S \ touch X t
  have subA : A ⊆ S := sdiff_subset
  by_contra absent
  have inc {r s : Move} (hr : r ∈ A) (hw : s ∈ A) :
      U ⊆ touch X t ∪ (touch X r ∩ touch X s) := by
    intro v hv
    by_cases h : v ∈ touch X t
    · exact mem_union_left _ h
    have forced {w : Move} (a : w ∈ A) : v ∈ touch X w :=
      Classical.byContradiction fun e => absent
        ⟨w,subA a,v,hv,(mem_sdiff.mp a).2,h,e⟩
    exact mem_union_right _ (mem_inter.mpr ⟨forced hr,forced hw⟩)
  have hit {r s : Move} (hr : r ∈ A) (hw : s ∈ A) : r ∈ touch X s := by
    refine mem_filter.mpr ⟨hs (subA hr),?_⟩
    by_contra bad
    have a := (card_le_card (inc hr hw)).trans (card_union_le _ _)
    have b := count_touch ht
    have c := two (X := X) (r := r) (s := s)
      (fun e => bad (Or.inl e)) (fun e => bad (Or.inr e))
    omega
  obtain ⟨r,hr,s,hw,ne⟩ := one_lt_card.mp left
  have all : insert t (S ∪ U) ⊆ touch X t ∪ (touch X r ∩ touch X s) := by
    apply insert_subset (mem_union_left _ (touches ht))
    refine union_subset ?_ (inc hr hw)
    intro w hg
    by_cases h : w ∈ touch X t
    · exact mem_union_left _ h
    have a : w ∈ A := mem_sdiff.mpr ⟨hg,h⟩
    exact mem_union_right _ (mem_inter.mpr ⟨hit a hr,hit a hw⟩)
  have cap := (card_le_card all).trans (join_bound lo hi ne (hs (subA hr)) ht)
  rw [card_insert_of_notMem (by simp [hts,out]),card_union_of_disjoint dis] at cap
  omega

def apart (s t : Move) : Prop :=
  s.1 ≠ t.1 ∧ s.2 ≠ t.2 ∧ s.1 ≠ t.2 ∧ s.2 ≠ t.1

private theorem of_untouched (hs : s ∈ cross X) (ht : t ∈ cross X)
    (h : s ∉ touch X t) : apart s t := by
  have sn := (mem_sdiff.mp (mem_product.mp (mem_product.mp hs).2).1).2
  have tn := (mem_sdiff.mp (mem_product.mp (mem_product.mp ht).2).1).2
  have sa := (mem_product.mp (mem_product.mp hs).1).1
  have ta := (mem_product.mp (mem_product.mp ht).1).1
  exact ⟨fun e => h (mem_filter.mpr ⟨hs,Or.inl e⟩),
    fun e => h (mem_filter.mpr ⟨hs,Or.inr e⟩),
    fun e => tn (e ▸ sa), fun e => sn (e.symm ▸ ta)⟩

open WildFour

variable {V C : Type*} [Fintype C] [DecidableEq C]
  {F : Factorization V C} {L : Layout V} {c d : C}

/-- The branch in which all cheap moves break the same colour. The
78 choices count middle moves t, with s and v chosen after t. -/
theorem six_points (start : bad F L = {c}) (lo : 2 ≤ X.card) (hi : X.card ≤ 9)
    (pos : ∀ u ∈ repairs F L c X, 0 < (after F L u).card)
    (budget : Budget (repairs F L c X) (after F L) 7 100)
    (pair : Paired (repairs F L c X) (after F L) 51)
    (fixed : ∀ s ∈ cheap (repairs F L c X) (after F L), after F L s = {d}) :
    ∃ T ⊆ repairs F L c X, 78 ≤ T.card ∧ ∀ t ∈ T,
      ∃ s ∈ cheap (repairs F L c X) (after F L), ∃ v ∈ repairs F L c X,
        apart s t ∧ apart v t ∧ apart v s ∧ Disjoint (after F L t) (after F L v) ∧
        Path F (change L s) s t d c 2 ∧ Path F (change L s) s v d c 2 := by
  let R := repairs F L c X
  let S := cheap R (after F L)
  let B := keep R (after F L) d 2
  have dis : Disjoint S B := by
    apply disjoint_left.mpr
    intro y hy hb
    exact (mem_filter.mp hb).2.1 ((fixed y hy).symm ▸ mem_singleton_self d)
  have large : 7 ≤ S.card := budget.many pos
  have sc : S ⊆ cross X := fun _ h => (repaired (mem_filter.mp h).1).1
  have bc : B ⊆ cross X := fun _ h => (repaired (mem_filter.mp h).1).1
  have cost {t : Move} (ht : t ∈ B) : (after F L t).card = 2 := by
    obtain ⟨hr,_,n⟩ := mem_filter.mp ht
    have := pos t hr
    have notOne : (after F L t).card ≠ 1 := fun e =>
      disjoint_left.mp dis (mem_filter.mpr ⟨hr,e⟩) ht
    omega
  have size : 100 ≤ B.card := by
    have empty : keep R (after F L) d 1 = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro v hv
      have := cost (keep_mono R _ d hv)
      have := (mem_filter.mp hv).2.2
      omega
    have h := budget.kept pos d
    rw [empty,card_empty,zero_add] at h
    exact h
  obtain ⟨T,sub,many,openings⟩ := choices lo hi large size bc dis
  refine ⟨T,sub.trans (filter_subset _ _),many,?_⟩
  intro t ht
  have h := sub ht
  obtain ⟨U,ub,_,num,avoid⟩ := further pair pos h
    (fun v hv => (cost h).trans_le (cost hv).symm.le)
  have out : t ∉ U := by
    intro e
    obtain ⟨y,hy⟩ := card_pos.mp (pos t (mem_filter.mp h).1)
    exact disjoint_left.mp (avoid t e) hy hy
  obtain ⟨s,hs,v,hv,st,vt,vs⟩ := keep_two lo hi sc large (bc h)
    (fun e => disjoint_left.mp dis e h) (openings t ht)
    (dis.mono_right ub) out (num (cost h))
  have sv := ub hv
  exact ⟨s,hs,v,(mem_filter.mp sv).1,of_untouched (sc hs) (bc h) st,
    of_untouched (bc sv) (bc h) vt,of_untouched (bc sv) (sc hs) vs,avoid v hv,
    path_of_keep start (mem_filter.mp hs).1 (fixed s hs) (mem_filter.mp h).1
      (mem_filter.mp h).2.1 (cost h),
    path_of_keep start (mem_filter.mp hs).1 (fixed s hs) (mem_filter.mp sv).1
      (mem_filter.mp sv).2.1 (cost sv)⟩


/-! ### Counting ordered pairs with different sole failures -/

instance (s t : Move) : Decidable (Separate s t) := by unfold Separate; infer_instance

private def corners (s : Move) :=
  (same s.1).erase s.1 ×ˢ (same s.2).erase s.2

private theorem corners_count (s : Move) : (corners s).card = 4 := by
  unfold corners
  rw [card_product,card_erase_of_mem ((mem_same _ _).mpr rfl),
    card_erase_of_mem ((mem_same _ _).mpr rfl),card_same,card_same]

private theorem not_separate (hs : s ∈ cross X) (ht : t ∈ cross X) (h : ¬Separate s t) :
    t ∈ touch X s ∨ t ∈ corners s := by
  by_cases h1 : t.1 = s.1
  · exact Or.inl (mem_filter.mpr ⟨ht,Or.inl h1⟩)
  by_cases h2 : t.2 = s.2
  · exact Or.inl (mem_filter.mpr ⟨ht,Or.inr h2⟩)
  have out : t ∉ touch X s :=
    fun p => (mem_filter.mp p).2.elim h1 h2
  have a := of_untouched ht hs out
  have z : t.1.1 = s.1.1 ∧ t.2.1 = s.2.1 := by
    by_contra b
    exact h ⟨h1,h2,a.2.2.1,a.2.2.2,by tauto⟩
  exact Or.inr (mem_product.mpr
    ⟨mem_erase.mpr ⟨h1,(mem_same _ _).mpr z.1⟩,
      mem_erase.mpr ⟨h2,(mem_same _ _).mpr z.2⟩⟩)

private theorem both (hr : r ∈ cross X) (hs : s ∈ cross X)
    (sub : B ⊆ cross X) (many : 27 ≤ B.card) (x : r.1 ≠ s.1) (y : r.2 ≠ s.2) :
    17 ≤ (B.filter (Separate r)).card + (B.filter (Separate s)).card := by
  let D := (touch X r ∩ touch X s) ∪ corners r ∪ corners s
  have cap : D.card ≤ 10 := by
    refine (card_union_le _ _).trans ((Nat.add_le_add_right (card_union_le _ _) _).trans ?_)
    rw [corners_count,corners_count]
    have := two (X := X) x y
    omega
  have subB : B ⊆ (B.filter (Separate r) ∪ B.filter (Separate s)) ∪ D := by
    intro t ht
    by_cases a : Separate r t
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨ht,a⟩))
    by_cases b : Separate s t
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨ht,b⟩))
    apply mem_union_right
    rcases not_separate hr (sub ht) a with u | u
    · rcases not_separate hs (sub ht) b with v | v
      · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨u,v⟩))
      exact mem_union_right _ v
    exact mem_union_left _ (mem_union_right _ u)
  have top := (card_le_card subB).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  omega

private theorem single_line (lo : 2 ≤ X.card) (hi : X.card ≤ 9)
    (sub : S ⊆ cross X) (many : 4 ≤ S.card) (subB : B ⊆ cross X)
    (line : ∀ r ∈ S, ∀ s ∈ S, r.1 = s.1 ∨ r.2 = s.2) :
    ∃ D : Finset Move, S ⊆ D ∧ D.card ≤ 27 ∧
      ∀ t ∈ B \ D, (S.filter fun s => ¬Separate s t).card ≤ 3 := by
  obtain ⟨r,hr⟩ := card_pos.mp (by omega : 0 < S.card)
  have shape : (∀ s ∈ S, s.1 = r.1) ∨ (∀ s ∈ S, s.2 = r.2) := by
    by_cases l : ∀ s ∈ S, s.1 = r.1
    · exact Or.inl l
    push Not at l
    obtain ⟨q,hq,b⟩ := l
    have eq := (line q hq r hr).resolve_left b
    right
    intro s hs
    rcases line s hs r hr with u|u
    · exact ((line s hs q hq).resolve_left (fun k => b (k.symm.trans u))).trans eq
    exact u
  rcases shape with rows|cols
  · refine ⟨{r.1} ×ˢ ((univ \ X) ×ˢ univ),fun s hs =>
      mem_product.mpr ⟨mem_singleton.mpr (rows s hs),(mem_product.mp (sub hs)).2⟩,?_,?_⟩
    · simp only [card_product,card_singleton,card_univ,card_sdiff_of_subset (subset_univ X),
        Fintype.card_fin]
      omega
    intro t ht
    obtain ⟨u,v⟩ := mem_sdiff.mp ht
    have a : t.1 ≠ r.1 := fun h =>
      v (mem_product.mpr ⟨mem_singleton.mpr h,(mem_product.mp (subB u)).2⟩)
    have l : (S.filter fun s => ¬Separate s t) ⊆ {r.1} ×ˢ same t.2 := by
      intro s hs
      obtain ⟨m,n⟩ := mem_filter.mp hs
      refine mem_product.mpr ⟨mem_singleton.mpr (rows s m),(mem_same _ _).mpr ?_⟩
      rcases not_separate (sub m) (subB u) n with h|h
      · exact congrArg Prod.fst ((mem_filter.mp h).2.resolve_left
          (fun z => a (z.trans (rows s m)))).symm
      exact ((mem_same _ _).mp (mem_erase.mp (mem_product.mp h).2).2).symm
    exact (card_le_card l).trans (by rw [card_product,card_singleton,card_same])
  refine ⟨(X ×ˢ univ) ×ˢ {r.2},fun s hs =>
    mem_product.mpr ⟨(mem_product.mp (sub hs)).1,mem_singleton.mpr (cols s hs)⟩,?_,?_⟩
  · simp only [card_product,card_singleton,card_univ,Fintype.card_fin]
    omega
  intro t ht
  obtain ⟨u,v⟩ := mem_sdiff.mp ht
  have a : t.2 ≠ r.2 := fun h =>
    v (mem_product.mpr ⟨(mem_product.mp (subB u)).1,mem_singleton.mpr h⟩)
  have l : (S.filter fun s => ¬Separate s t) ⊆ same t.1 ×ˢ {r.2} := by
    intro s hs
    obtain ⟨m,n⟩ := mem_filter.mp hs
    refine mem_product.mpr ⟨(mem_same _ _).mpr ?_,mem_singleton.mpr (cols s m)⟩
    rcases not_separate (sub m) (subB u) n with h|h
    · exact congrArg Prod.fst ((mem_filter.mp h).2.resolve_right
        (fun z => a (z.trans (cols s m)))).symm
    exact ((mem_same _ _).mp (mem_erase.mp (mem_product.mp h).1).2).symm
  exact (card_le_card l).trans (by rw [card_product,card_singleton,card_same])

private theorem point_score (lo : 2 ≤ X.card) (hi : X.card ≤ 9)
    (subB : B ⊆ cross X) (many : 27 ≤ B.card) (k : ℕ) (sub : S ⊆ cross X)
    (dis : Disjoint S B) (size : 2*k+2 ≤ S.card) (total : 36+2*k ≤ S.card+B.card) :
    17*k ≤ (∑ s ∈ S, (B.filter (Separate s)).card) + 6 := by
  classical
  induction k generalizing S with
  | zero => simp
  | succ k ih =>
    by_cases line : ∀ r ∈ S, ∀ s ∈ S, r.1 = s.1 ∨ r.2 = s.2
    · obtain ⟨D,sd,cap,avoid⟩ := single_line lo hi sub (by omega) subB line
      have diff : 11 ≤ (B \ D).card := by
        have t : S ∪ B ⊆ D ∪ (B \ D) := by
          intro x hx
          rcases mem_union.mp hx with h|h
          · exact mem_union_left _ (sd h)
          by_cases z : x ∈ D
          · exact mem_union_left _ z
          exact mem_union_right _ (mem_sdiff.mpr ⟨h,z⟩)
        have l := (card_le_card t).trans (card_union_le _ _)
        rw [card_union_of_disjoint dis] at l
        omega
      have score : (∑ _t ∈ B \ D, (2*k+1)) ≤ ∑ t ∈ B, (S.filter fun s => Separate s t).card := by
        refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset (show B \ D ⊆ B from sdiff_subset))
        intro t ht
        have a := avoid t ht
        have b := card_filter_add_card_filter_not (s := S) (fun s => Separate s t)
        omega
      have eq : (∑ t ∈ B, (S.filter fun s => Separate s t).card) =
          ∑ s ∈ S, (B.filter (Separate s)).card := by
        simp only [card_filter]
        rw [sum_comm]
      rw [eq,sum_const,Nat.nsmul_eq_mul] at score
      have := Nat.mul_le_mul_right (2*k+1) diff
      omega
    push Not at line
    obtain ⟨r,hr,s,hs,x,y⟩ := line
    have m := both (sub hr) (sub hs) subB many x y
    have ne : s ≠ r := fun h => x (congrArg Prod.fst h.symm)
    have hs' := mem_erase.mpr ⟨ne,hs⟩
    let A := (S.erase r).erase s
    have ca : A.card = S.card-2 := by
      unfold A
      rw [card_erase_of_mem hs',card_erase_of_mem hr]
      omega
    have subA : A ⊆ S := (erase_subset _ _).trans (erase_subset _ _)
    have a := ih (subA.trans sub) (dis.mono_left subA) (by omega) (by omega)
    rw [← sum_erase_add _ _ hr,← sum_erase_add _ _ hs']
    unfold A at a
    omega

/-- Take S to be the moves with a particular frequent sole failure
and B to be the other cost-one moves. Each counted pair has four
different points and uses different block pairs. -/
theorem point_pairs (lo : 2 ≤ X.card) (hi : X.card ≤ 9)
    (sub : S ⊆ cross X) (subB : B ⊆ cross X) (dis : Disjoint S B)
    (large : 8 ≤ S.card) (many : 27 ≤ B.card) (total : 42 ≤ S.card+B.card) :
    45 ≤ ∑ s ∈ S, (B.filter (Separate s)).card := by
  have := point_score lo hi subB many 3 sub dis large total
  omega

end WildExchange
