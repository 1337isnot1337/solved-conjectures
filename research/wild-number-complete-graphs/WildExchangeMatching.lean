import WildExchangeScore

/-!
# A matching bound for disjoint sets of failures

For moves with two failures, take a maximum matching. At a matched
edge, its endpoints have at most u incidences with unmatched vertices
in total. Otherwise two edges would replace one. This counts parallel
edges separately. The final bound also allows singleton failures.
-/

namespace WildExchange
open Finset

variable {M C : Type*} [DecidableEq C] {R A : Finset M} {f : M → Finset C} {u k : ℕ}

/-- The maximum number of moves with disjoint failures is at most k. -/
def limited (R : Finset M) (f : M → Finset C) (k : ℕ) :=
  ∀ T ⊆ R, (T : Set M).PairwiseDisjoint f → T.card ≤ k

private def tips (R : Finset M) (f : M → Finset C) (U : Finset C) (x : C) :=
  R.filter fun s => f s ∩ U = {x}

omit [DecidableEq C] in
private theorem insert_edge [DecidableEq M] {s : M} (pd : (A : Set M).PairwiseDisjoint f)
    (fresh : ∀ t ∈ A, Disjoint (f s) (f t)) (pos : (f s).Nonempty) :
    ∃ B : Finset M, B = insert s A ∧ (B : Set M).PairwiseDisjoint f ∧ B.card = A.card+1 := by
  classical
  have out : s ∉ A := by
    intro h
    obtain ⟨x,hx⟩ := pos
    exact disjoint_left.mp (fresh s h) hx hx
  refine ⟨_,rfl,?_,card_insert_of_notMem out⟩
  rw [coe_insert]
  exact pd.insert_of_notMem out fresh

private theorem no_pair [DecidableEq M] (sub : A ⊆ R)
    (pd : (A : Set M).PairwiseDisjoint f) (mx : limited R f A.card)
    {s t v : M} {x y : C} (hs : s ∈ A) (hx : x ∈ f s) (hy : y ∈ f s)
    (ht : t ∈ tips R f (A.biUnion f) x) (hv : v ∈ tips R f (A.biUnion f) y) :
    ¬Disjoint (f t) (f v) := by
  intro dis
  let U := A.biUnion f
  let B := A.erase s
  have away (w : M) (z : C) (hz : z ∈ f s) (hw : w ∈ tips R f U z) :
      (f w).Nonempty ∧ ∀ r ∈ B, Disjoint (f w) (f r) := by
    have e : f w ∩ U = {z} := (mem_filter.mp hw).2
    have a : z ∈ f w ∩ U := by simp only [e,mem_singleton]
    refine ⟨⟨z,(mem_inter.mp a).1⟩,?_⟩
    intro r hr
    obtain ⟨ne,b⟩ := mem_erase.mp hr
    refine disjoint_left.mpr ?_
    intro i iw ir
    have j : i ∈ f w ∩ U := mem_inter.mpr ⟨iw,mem_biUnion.mpr ⟨r,b,ir⟩⟩
    have eq : i = z := mem_singleton.mp (e ▸ j)
    exact disjoint_left.mp (pd b hs ne) ir (eq.symm ▸ hz)
  have bt := away t x hx ht
  have bv := away v y hy hv
  have bs : B ⊆ A := erase_subset _ _
  obtain ⟨B',rfl',p',c'⟩ := insert_edge
    (A := B) (f := f) (fun _ hr _ hq ne => pd (bs hr) (bs hq) ne) bt.2 bt.1
  subst B'
  have fresh : ∀ r ∈ insert t B, Disjoint (f v) (f r) := by
    intro r hr
    rcases mem_insert.mp hr with rfl|hh
    · exact dis.symm
    exact bv.2 _ hh
  obtain ⟨D,eq,dp,dc⟩ := insert_edge p' fresh bv.1
  have bound := mx D (by
    rw [eq]
    exact insert_subset (mem_filter.mp hv).1
      (insert_subset (mem_filter.mp ht).1 (bs.trans sub))) dp
  have bs' : B.card = A.card-1 := card_erase_of_mem hs
  omega

private theorem has (x : C) (U : Finset C) : tips R f U x ⊆ hit R f x := by
  intro t ht
  obtain ⟨a,b⟩ := mem_filter.mp ht
  exact mem_filter.mpr ⟨a,(mem_inter.mp (show x ∈ f t ∩ U by simp [b])).1⟩

private theorem two_tips {U : Finset C} {x y : C} (ne : x ≠ y)
    (pair : ∀ t ∈ R, (f t).card = 2) (cap : ∀ d, (hit R f d).card ≤ u)
    (meet : ∀ t ∈ tips R f U x, ∀ v ∈ tips R f U y, ¬Disjoint (f t) (f v)) :
    (tips R f U x).card + (tips R f U y).card ≤ u := by
  classical
  by_cases a : (tips R f U x).Nonempty
  case neg =>
    rw [not_nonempty_iff_eq_empty.mp a,card_empty,zero_add]
    exact (card_le_card (has y U)).trans (cap y)
  by_cases b : (tips R f U y).Nonempty
  case neg =>
    rw [not_nonempty_iff_eq_empty.mp b,card_empty,add_zero]
    exact (card_le_card (has x U)).trans (cap x)
  obtain ⟨p,hp⟩ := a
  obtain ⟨q,hq⟩ := b
  obtain ⟨z,pz,qz⟩ := not_disjoint_iff.mp (meet _ hp _ hq)
  have outside {t v : M} (ht : t ∈ tips R f U x) (hv : v ∈ tips R f U y)
      {w : C} (i : w ∈ f t) (j : w ∈ f v) : w ∉ U := by
    intro h
    have l : w ∈ f t ∩ U := mem_inter.mpr ⟨i,h⟩
    have r : w ∈ f v ∩ U := mem_inter.mpr ⟨j,h⟩
    rw [(mem_filter.mp ht).2] at l
    rw [(mem_filter.mp hv).2] at r
    exact ne ((mem_singleton.mp l).symm.trans (mem_singleton.mp r))
  have oz := outside hp hq pz qz
  have unique {d : C} {t : M} (ht : t ∈ tips R f U d) (tz : z ∈ f t)
      {w : C} (tw : w ∈ f t) (hw : w ∉ U) : w = z := by
    have eq : (f t \ U).card = 1 := by
      have add := card_sdiff_add_card_inter (f t) U
      rw [(mem_filter.mp ht).2,card_singleton,pair t (mem_filter.mp ht).1] at add
      omega
    obtain ⟨i,e⟩ := card_eq_one.mp eq
    have one (a : C) (ta : a ∈ f t) (out : a ∉ U) : a = i := by
      have m := mem_sdiff.mpr ⟨ta,out⟩
      rwa [e,mem_singleton] at m
    exact (one w tw hw).trans (one z tz oz).symm
  have sub : tips R f U x ∪ tips R f U y ⊆ hit R f z := by
    intro t ht
    rcases mem_union.mp ht with h|h
    · obtain ⟨w,tw,qw⟩ := not_disjoint_iff.mp (meet _ h _ hq)
      exact mem_filter.mpr ⟨(mem_filter.mp h).1,unique hq qz qw (outside h hq tw qw) ▸ tw⟩
    obtain ⟨w,pw,tw⟩ := not_disjoint_iff.mp (meet _ hp _ h)
    exact mem_filter.mpr ⟨(mem_filter.mp h).1,unique hp pz pw (outside hp h pw tw) ▸ tw⟩
  have disj : Disjoint (tips R f U x) (tips R f U y) := by
    refine disjoint_left.mpr fun t ht hv => ne ?_
    exact singleton_inj.mp ((mem_filter.mp ht).2.symm.trans (mem_filter.mp hv).2)
  rw [← card_union_of_disjoint disj]
  exact (card_le_card sub).trans (cap z)


private theorem count (U : Finset C) (h : ∀ s ∈ R, (f s ∩ U).Nonempty) :
    2*R.card ≤ ∑ d ∈ U, ((hit R f d).card + (tips R f U d).card) := by
  have lower (s : M) (hs : s ∈ R) :
      2 ≤ ∑ d ∈ U, ((if d ∈ f s then 1 else 0) +
        if f s ∩ U = {d} then 1 else 0) := by
    rw [sum_add_distrib, ← sum_filter, ← sum_filter,filter_mem_eq_inter, inter_comm]
    simp only [sum_const,Nat.nsmul_eq_mul,mul_one]
    have p := card_pos.mpr (h s hs)
    by_cases low : (f s ∩ U).card = 1
    · obtain ⟨d,hd⟩ := card_eq_one.mp low
      have dU : d ∈ U := (mem_inter.mp (show d ∈ f s ∩ U by simp [hd])).2
      have a := card_pos.mpr (show (U.filter fun i => f s ∩ U = {i}).Nonempty from
        ⟨d,mem_filter.mpr ⟨dU,hd⟩⟩)
      omega
    omega
  have z := sum_le_sum lower
  rw [sum_const,Nat.nsmul_eq_mul,Nat.mul_comm,sum_comm] at z
  simp only [sum_add_distrib, ← sum_filter,sum_const,Nat.nsmul_eq_mul,mul_one] at z
  rw [sum_add_distrib]
  exact z

/-- For a multigraph of maximum degree u and matching number at
most k the number of edges is at most 3uk/2. -/
theorem pair_bound (pair : ∀ t ∈ R, (f t).card = 2)
    (cap : ∀ d, (hit R f d).card ≤ u) (size : limited R f k) :
    2*R.card ≤ 3*u*k := by
  classical
  let P := R.powerset.filter fun T : Finset M => (T : Set M).PairwiseDisjoint f
  obtain ⟨A,hA,maximal⟩ := exists_max_image P card ⟨∅,by simp [P]⟩
  obtain ⟨raw,pd⟩ := mem_filter.mp hA
  have sub := mem_powerset.mp raw
  have mx : limited R f A.card :=
    fun _ h p => maximal _ (mem_filter.mpr ⟨mem_powerset.mpr h,p⟩)
  let U := A.biUnion f
  have meets (s : M) (hs : s ∈ R) : (f s ∩ U).Nonempty := by
    by_contra h
    have fresh : ∀ t ∈ A, Disjoint (f s) (f t) := by
      intro t ht
      exact disjoint_left.mpr fun d hd hd' =>
        h ⟨d,mem_inter.mpr ⟨hd,mem_biUnion.mpr ⟨t,ht,hd'⟩⟩⟩
    obtain ⟨B,rfl',p,b⟩ := insert_edge pd fresh (show (f s).Nonempty from
      card_pos.mp (by rw [pair s hs]; decide))
    have := mx B (by rw [rfl']; exact insert_subset hs sub) p
    omega
  let fee := fun d => (hit R f d).card + (tips R f U d).card
  have local_bound (s : M) (hs : s ∈ A) : ∑ d ∈ f s, fee d ≤ 3*u := by
    obtain ⟨x,y,ne,eq⟩ := card_eq_two.mp (pair s (sub hs))
    have bound : (tips R f U x).card + (tips R f U y).card ≤ u :=
      two_tips ne pair cap (fun _ ht _ hv => no_pair sub pd mx hs
        (by rw [eq]; exact mem_insert_self _ _) (by rw [eq]; simp) ht hv)
    rw [eq,sum_pair ne]
    unfold fee
    have := cap x
    have := cap y
    omega
  calc
    2*R.card ≤ ∑ d ∈ U, fee d := count U meets
    _ = ∑ s ∈ A, ∑ d ∈ f s, fee d := sum_biUnion pd
    _ ≤ ∑ _s ∈ A, 3*u := sum_le_sum local_bound
    _ ≤ 3*u*k := by
      rw [sum_const,Nat.nsmul_eq_mul,Nat.mul_comm]
      exact Nat.mul_le_mul_left _ (size A sub pd)


variable [Fintype C]

private def extra (A : Finset M) (f : M → Finset C) (u : ℕ) :=
  ∑ d, (2*(hit (cheap A f) f d).card - u)

private def loss (A : Finset M) (f : M → Finset C) (u : ℕ) :=
  ∑ d, ((hit A f d).card - u)

private theorem trim (R : Finset M) (f : M → Finset C) (u : ℕ)
    (pos : ∀ s ∈ R, 0 < (f s).card) :
    ∃ A ⊆ R, (∀ s ∈ A, (f s).card ≤ 2) ∧ (∀ d, (hit A f d).card ≤ u) ∧
      3*R.card ≤ total R f + 2 * loss R f u + A.card + (cheap A f).card := by
  classical
  induction R using Finset.strongInductionOn with
  | _ R ih =>
    by_cases cap : ∀ d, (hit R f d).card ≤ u
    · let B := R.filter fun s => (f s).card ≤ 2
      have sub : B ⊆ R := filter_subset _ _
      have h : ∑ _s ∈ R, 3 ≤
          ∑ s ∈ R, ((f s).card + (if (f s).card ≤ 2 then 1 else 0) +
            if (f s).card = 1 then 1 else 0) := by
        apply sum_le_sum
        intro s hs
        have := pos s hs
        split_ifs <;> omega
      simp only [sum_add_distrib,← sum_filter,sum_const,Nat.nsmul_eq_mul,mul_one] at h
      change R.card*3 ≤ total R f + B.card + (cheap R f).card at h
      have sub' : cheap R f ⊆ cheap B f := by
        intro t ht
        obtain ⟨a,b⟩ := mem_filter.mp ht
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨a,by omega⟩,b⟩
      refine ⟨B,sub,fun s hs => (mem_filter.mp hs).2,
        fun d => (card_le_card (filter_subset_filter _ sub)).trans (cap d),?_⟩
      have := card_le_card sub'
      omega
    obtain ⟨x,hx⟩ := not_forall.mp cap
    obtain ⟨s,hs⟩ := card_pos.mp (show 0 < (hit R f x).card by omega)
    have h := (mem_filter.mp hs).1
    let B := R.erase s
    have sub : B ⊆ R := erase_subset _ _
    obtain ⟨A,ha,p,q,est⟩ := ih B (erase_ssubset h) (fun t ht => pos t (sub ht))
    have drop : loss B f u < loss R f u := by
      refine sum_lt_sum (fun d _ => Nat.sub_le_sub_right
        (card_le_card (filter_subset_filter (fun t => d ∈ f t) sub)) u)
        ⟨x,mem_univ x,?_⟩
      have eq : hit B f x = (hit R f x).erase s := by
        unfold hit B
        rw [filter_erase]
      rw [eq,card_erase_of_mem hs]
      omega
    refine ⟨A,ha.trans sub,p,q,?_⟩
    have n : B.card = R.card - 1 := card_erase_of_mem h
    have m : total B f + (f s).card = total R f := sum_erase_add _ _ h
    have := pos s h
    omega

/-- Deleting all moves touching a singleton of colour d costs
at most u plus the number of singletons of colour d. -/
private theorem capped (pos : ∀ t ∈ R, 0 < (f t).card)
    (pair : ∀ t ∈ R, (f t).card ≤ 2) (cap : ∀ d, (hit R f d).card ≤ u)
    (size : limited R f k) :
    2*(R.card+(cheap R f).card) ≤ 3*u*k + extra R f u := by
  classical
  induction k generalizing R with
  | zero =>
    have e : R = ∅ := by
      refine eq_empty_of_forall_notMem fun t ht => ?_
      have b := size {t} (singleton_subset_iff.mpr ht) (by simp)
      simp at b
    simp [e,cheap]
  | succ k ih =>
    by_cases nc : cheap R f = ∅
    · have p : ∀ t ∈ R, (f t).card = 2 := by
        intro t ht
        have out : (f t).card ≠ 1 := by
          intro e
          have m : t ∈ cheap R f := mem_filter.mpr ⟨ht,e⟩
          simp [nc] at m
        have := pair t ht
        have := pos t ht
        omega
      rw [nc,card_empty,add_zero]
      exact (pair_bound p cap size).trans (Nat.le_add_right _ _)
    obtain ⟨s,hs⟩ := nonempty_iff_ne_empty.mpr nc
    obtain ⟨h,one⟩ := mem_filter.mp hs
    obtain ⟨d,eq⟩ := card_eq_one.mp one
    let B := R.filter fun t => d ∉ f t
    have sub : B ⊆ R := filter_subset _ _
    have lim : limited B f k := by
      intro T ht pd
      have fresh : ∀ t ∈ T, Disjoint (f s) (f t) := by
        intro t m
        rw [eq,disjoint_singleton_left]
        exact (mem_filter.mp (ht m)).2
      obtain ⟨S,a,b,c⟩ := insert_edge pd fresh (card_pos.mp (pos s h))
      have z := size S (by rw [a]; exact insert_subset h (ht.trans sub)) b
      omega
    have c := ih (R := B) (fun t ht => pos t (sub ht)) (fun t ht => pair t (sub ht))
      (fun i => (card_le_card (filter_subset_filter _ sub)).trans (cap i)) lim
    let m := (hit (cheap R f) f d).card
    have e : R.card = (hit R f d).card + B.card :=
      (card_filter_add_card_filter_not (s := R) (fun t => d ∈ f t)).symm
    have e' : (cheap R f).card = m + (cheap B f).card := by
      have g : cheap B f = (cheap R f).filter fun t => d ∉ f t := by
        ext t
        simp [cheap,B,and_comm,and_left_comm,and_assoc]
      rw [g]
      exact (card_filter_add_card_filter_not (s := cheap R f) (fun t => d ∈ f t)).symm
    have charge : extra B f u + (2*m - u) ≤ extra R f u := by
      have fees : ∑ i, ((2*(hit (cheap B f) f i).card-u) + if i = d then 2*m-u else 0)
          ≤ extra R f u := by
        apply sum_le_sum
        intro i _
        by_cases q : i = d
        · subst i
          have z : hit (cheap B f) f d = ∅ := by
            ext t
            simp [hit,cheap,B]; grind
          simp only [z,card_empty,ite_true,zero_add,mul_zero,Nat.zero_sub]
          exact le_rfl
        rw [ite_eq_right q,add_zero]
        exact Nat.sub_le_sub_right (Nat.mul_le_mul_left _ (card_le_card
          (filter_subset_filter _ (filter_subset_filter _ sub)))) _
      rwa [sum_add_distrib, sum_ite_eq',ite_eq_left (mem_univ d)] at fees
    rw [Nat.mul_succ]
    have := cap d
    omega


/-- The same charge as in the packing test, now with threshold 29u/4. -/
def matchingScore (R : Finset M) (D Q : C → ℕ) (σ u : ℕ) :=
  (σ + 522*u + (∑ d, Q d) - 216*R.card) +
    ∑ d, (72 * D d + 144 * (D d - u) - Q d)

/-- Either five moves have disjoint failures or at least three
different colours occur frequently as sole failures. Even after
one specified colour is excluded there are at least 27 choices. -/
theorem five_or_many (D Q : C → ℕ) (σ u : ℕ) (lo : 15 ≤ u)
    (caps : ∀ d, (hit R f d).card ≤ D d)
    (small : matchingScore R D Q σ u < σ)
    (pos : ∀ t ∈ R, 0 < (f t).card) :
    (∃ S ⊆ R, 5 ≤ S.card ∧ (∀ t ∈ S, (f t).card ≤ 2) ∧
      (S : Set M).PairwiseDisjoint f) ∨
    (42 ≤ (cheap R f).card ∧ (∀ d, 27 ≤ (keep R f d 1).card) ∧
      (∀ d e, 12 ≤ ((cheap R f).filter fun t => d ∉ f t ∧ e ∉ f t).card) ∧
      ∃ U : Finset C, 3 ≤ U.card ∧ ∀ d ∈ U, 8 ≤ (hit (cheap R f) f d).card) := by
  classical
  obtain ⟨A,sub,pair,cap,save⟩ := trim R f u pos
  have enough : 29*u < 4*(A.card + (cheap A f).card) := by
    have hh : ∑ d, (72 * (hit R f d).card + 144 * ((hit R f d).card - u)) ≤
        ∑ d, ((72 * D d + 144 * (D d - u) - Q d) + Q d) := by
      refine sum_le_sum fun d _ => ?_
      have := caps d
      omega
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← sum_hits, sum_add_distrib] at hh
    unfold matchingScore at small
    unfold loss at save
    omega
  by_cases few : limited A f 4
  case neg =>
    unfold limited at few
    push Not at few
    obtain ⟨S,h,p,k⟩ := few
    exact Or.inl ⟨S,h.trans sub,k,fun t ht => pair t (h ht),p⟩
  right
  have bound := capped (fun t ht => pos t (sub ht)) pair cap few
  let mult := fun d => (hit (cheap A f) f d).card
  have le (d) : mult d ≤ u :=
    (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans (cap d)
  let H := univ.filter fun d => u < 2 * mult d
  have big : 5*u < 2*∑ d ∈ H, (2*mult d - u) := by
    have eq : ∑ d ∈ H, (2*mult d-u) = extra A f u := by
      exact sum_subset (filter_subset _ _) (fun d hd out =>
        Nat.sub_eq_zero_of_le (not_lt.mp fun h => out (mem_filter.mpr ⟨hd,h⟩)))
    rw [eq]
    omega
  have many : 3 ≤ H.card := by
    have upper : ∑ d ∈ H, (2*mult d-u) ≤ ∑ _d ∈ H, u :=
      sum_le_sum fun d _ => by have := le d; omega
    rw [sum_const,Nat.nsmul_eq_mul] at upper
    by_contra h
    have := Nat.mul_le_mul_right u (show H.card ≤ 2 by omega)
    omega
  have total_le : 11*u < 4*(cheap A f).card := by
    have exact_sum : ∑ d, mult d = (cheap A f).card := by
      unfold mult
      rw [← sum_hits]
      exact (sum_congr rfl (g := fun _ => (1:ℕ)) (fun _ h =>
        (mem_filter.mp h).2)).trans (by simp only [sum_const,Nat.nsmul_eq_mul,mul_one,cheap])
    have add : (∑ d ∈ H, (2*mult d-u)) + (∑ _d ∈ H, u) = 2*∑ d ∈ H, mult d := by
      rw [← sum_add_distrib,mul_sum]
      exact sum_congr rfl fun _ h => Nat.sub_add_cancel (le_of_lt (mem_filter.mp h).2)
    rw [sum_const,Nat.nsmul_eq_mul] at add
    have bigger : ∑ d ∈ H, mult d ≤ ∑ d, mult d :=
      sum_le_sum_of_subset (subset_univ _)
    have := Nat.mul_le_mul_right u many
    omega
  have cq : cheap A f ⊆ cheap R f := filter_subset_filter _ sub
  refine ⟨le_trans (by omega) (card_le_card cq),?_,?_,H,many,?_⟩
  · intro d
    have part : cheap A f ⊆ hit (cheap A f) f d ∪ keep R f d 1 := by
      intro t ht
      by_cases h : d ∈ f t
      · exact mem_union_left _ (mem_filter.mpr ⟨ht,h⟩)
      obtain ⟨r,b⟩ := mem_filter.mp (cq ht)
      exact mem_union_right _ (mem_filter.mpr ⟨r,h,b.le⟩)
    have e := (card_le_card part).trans (card_union_le _ _)
    have g := le d
    unfold mult at g
    omega
  · intro d e
    have part : cheap A f ⊆ (hit (cheap A f) f d ∪ hit (cheap A f) f e) ∪
        ((cheap R f).filter fun t => d ∉ f t ∧ e ∉ f t) := by
      intro t ht
      by_cases h : d ∈ f t
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨ht,h⟩))
      by_cases i : e ∈ f t
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨ht,i⟩))
      exact mem_union_right _ (mem_filter.mpr ⟨cq ht,h,i⟩)
    have a := (card_le_card part).trans (card_union_le _ _)
    have b := (card_union_le (hit (cheap A f) f d) (hit (cheap A f) f e)).trans
      (Nat.add_le_add (le d) (le e))
    omega
  · intro d hd
    have h : u < 2*mult d := (mem_filter.mp hd).2
    have m : mult d ≤ (hit (cheap R f) f d).card :=
      card_le_card (filter_subset_filter _ cq)
    omega

end WildExchange
