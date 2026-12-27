import WildRootBasic
import WildRootCentres

/-!
# Two supported triples from groups with at least two centres

At an exterior pair, two distinct support points inside the group give
a four-set. We bound the choices with an additional supported triple and
show that every remaining four-set identifies its pair and its group.
-/

namespace WildFour.Factorization.Rooted
open Finset

variable {V C : Type*} [DecidableEq V]

private theorem pair_incidence (S : Finset V) (f : V → Finset V → ℕ) :
    (∑ P ∈ S.powersetCard 2, ∑ a ∈ P, f a P) =
      ∑ a ∈ S, ∑ b ∈ S.erase a, f a {a,b} := by
  calc
    _ = ∑ P ∈ S.powersetCard 2, ∑ a ∈ S, if a ∈ P then f a P else 0 := by
      refine sum_congr rfl fun P hp => ?_
      rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (mem_powersetCard.mp hp).1]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun a ha => ?_
      rw [← sum_filter]
      symm
      refine sum_bij (fun b _ => ({a,b} : Finset V)) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro b hb
        obtain ⟨ne, inS⟩ := mem_erase.mp hb
        exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset ha (singleton_subset_iff.mpr inS),
          card_eq_two.mpr ⟨a,b,ne.symm,rfl⟩⟩, mem_insert_self ..⟩
      · intro b hb c _ eq
        have m : b ∈ ({a,c} : Finset V) := eq ▸ (by simp : b ∈ ({a,b} : Finset V))
        exact mem_singleton.mp ((mem_insert.mp m).resolve_left (mem_erase.mp hb).1)
      · intro P hP
        obtain ⟨hp, ap⟩ := mem_filter.mp hP
        obtain ⟨sub, size⟩ := mem_powersetCard.mp hp
        obtain ⟨b, eb⟩ := card_eq_one.mp (show (P.erase a).card = 1 by
          rw [card_erase_of_mem ap, size])
        have hb := mem_erase.mp (show b ∈ P.erase a by simp [eb])
        exact ⟨b, mem_erase.mpr ⟨hb.1, sub hb.2⟩, by rw [← eb, insert_erase ap]⟩

private theorem ordered_mass (S : Finset V) (f : Finset V → ℕ) :
    (∑ a ∈ S, ∑ b ∈ S.erase a, f {a,b}) = 2 * ∑ P ∈ S.powersetCard 2, f P := by
  rw [← pair_incidence S (fun _ P => f P), mul_sum]
  refine sum_congr rfl fun P hp => ?_
  rw [sum_const, Nat.nsmul_eq_mul, (mem_powersetCard.mp hp).2]

private theorem add_one {T P : Finset V} (sub : P ⊆ T) (size : T.card = P.card + 1) :
    ∃ a ∈ T \ P, T = insert a P := by
  obtain ⟨a, ha⟩ := card_eq_one.mp (show (T \ P).card = 1 by
    rw [card_sdiff_of_subset sub, size]; omega)
  exact ⟨a, by simp [ha], by simpa [ha] using (sdiff_union_of_subset sub).symm⟩

private theorem pair_split {P Q T : Finset V} (hp : P.card = 2) (hq : Q.card = 2)
    (sep : Disjoint P Q) (ht : T ∈ (P ∪ Q).powersetCard 3) :
    (∃ x ∈ Q, T = insert x P) ∨ ∃ a ∈ P, T = insert a Q := by
  obtain ⟨sub, size⟩ := mem_powersetCard.mp ht
  obtain ⟨b, hb, eq⟩ := add_one sub (by rw [card_union_of_disjoint sep, hp, hq, size])
  have pick (m : P ⊆ T) : ∃ x ∈ Q, T = insert x P := by
    obtain ⟨x, hx, e⟩ := add_one m (by rw [size, hp])
    exact ⟨x, (mem_union.mp (sub (mem_sdiff.mp hx).1)).resolve_left (mem_sdiff.mp hx).2, e⟩
  by_cases bq : b ∈ Q
  · left
    apply pick
    intro a ha
    have m : a ∈ insert b T := eq ▸ mem_union_left Q ha
    exact (mem_insert.mp m).resolve_left (fun h => disjoint_left.mp sep ha (h.symm ▸ bq))
  right
  have m : Q ⊆ T := by
    intro a ha
    have m : a ∈ insert b T := eq ▸ mem_union_right P ha
    exact (mem_insert.mp m).resolve_left (fun h => bq (h ▸ ha))
  obtain ⟨x, hx, e⟩ := add_one m (by rw [size, hq])
  exact ⟨x, (mem_union.mp (sub (mem_sdiff.mp hx).1)).resolve_right (mem_sdiff.mp hx).2, e⟩

variable [Fintype V] [Fintype C]
    (F : Factorization V C) (z : V) {G P Q : Finset V}

private def bigGroups : Finset (Finset V) :=
  ((pool z).powersetCard 5).filter fun G => 2 ≤ (centres F z G).card

private def hits (G P : Finset V) : Finset V :=
  G.filter fun x => 0 < wt F z (insert x P)

private def witnesses (G P : Finset V) : Finset (Finset V) :=
  ((hits F z G P).powersetCard 2).filter fun Q => ∀ a ∈ P, wt F z (insert a Q) = 0

private theorem witness_faces (hp : P ∈ (pool z \ G).powersetCard 2)
    (hq : Q ∈ witnesses F z G P) :
    Disjoint P Q ∧ Q ⊆ G ∧ Q.card = 2 ∧
    faces F z (P ∪ Q) = Q.image fun x => insert x P := by
  obtain ⟨hp', cp⟩ := mem_powersetCard.mp hp
  obtain ⟨hh, clean⟩ := mem_filter.mp hq
  obtain ⟨hit, cq⟩ := mem_powersetCard.mp hh
  have sub : Q ⊆ G := hit.trans (filter_subset _ _)
  have sep : Disjoint P Q := disjoint_left.mpr fun _ h h' =>
    (mem_sdiff.mp (hp' h)).2 (sub h')
  refine ⟨sep, sub, cq, ?_⟩
  ext T
  constructor
  · intro h
    obtain ⟨ht, pos⟩ := mem_filter.mp h
    rcases pair_split cp cq sep ht with ⟨x,hx,rfl⟩ | ⟨a,ha,rfl⟩
    · exact mem_image.mpr ⟨x,hx,rfl⟩
    exact (pos.ne' (clean a ha)).elim
  · intro h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    have no : x ∉ P := fun xin => disjoint_left.mp sep xin hx
    exact mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨insert_subset (mem_union_right _ hx) subset_union_left,
       by rw [card_insert_of_notMem no, cp]⟩, (mem_filter.mp (hit hx)).2⟩

private theorem witness_card (hp : P ∈ (pool z \ G).powersetCard 2)
    (hq : Q ∈ witnesses F z G P) : (faces F z (P ∪ Q)).card = 2 := by
  obtain ⟨sep, _, cq, eq⟩ := witness_faces F z hp hq
  rw [eq, card_image_of_injOn, cq]
  intro x hx y _ same
  change insert x P = insert y P at same
  have m : x ∈ insert y P := same ▸ mem_insert_self x P
  exact (mem_insert.mp m).resolve_right (fun h => disjoint_left.mp sep h hx)

private theorem recover_pair (hp : P ∈ (pool z \ G).powersetCard 2)
    (hq : Q ∈ witnesses F z G P) {G' P' Q' : Finset V}
    (hp' : P' ∈ (pool z \ G').powersetCard 2)
    (hq' : Q' ∈ witnesses F z G' P') (same : P ∪ Q = P' ∪ Q') : P = P' := by
  obtain ⟨_, _, cq, eq⟩ := witness_faces F z hp hq
  obtain ⟨_, _, _, eq'⟩ := witness_faces F z hp' hq'
  symm
  refine eq_of_subset_of_card_le ?_ (by rw [(mem_powersetCard.mp hp).2, (mem_powersetCard.mp hp').2])
  intro x hx
  by_contra no
  have sub : Q ⊆ {x} := by
    intro y hy
    have h : insert y P ∈ faces F z (P ∪ Q) := eq.symm ▸ mem_image_of_mem _ hy
    rw [same, eq'] at h
    obtain ⟨u, _, hu⟩ := mem_image.mp h
    have m : x ∈ insert y P := hu ▸ mem_insert_of_mem hx
    exact mem_singleton.mpr ((mem_insert.mp m).resolve_right no).symm
  have := card_le_card sub
  rw [card_singleton] at this
  omega

private def gain (G : Finset V) : ℕ :=
  ∑ P ∈ (pool z \ G).powersetCard 2, (witnesses F z G P).card

private def loss (G : Finset V) : ℕ :=
  ∑ P ∈ (pool z \ G).powersetCard 2, ∑ x ∈ G, repeatAt F z (insert x P)

private def crossing (G : Finset V) : ℕ :=
  ∑ Q ∈ G.powersetCard 2, ∑ a ∈ pool z \ G, wt F z (insert a Q)

private def extra (G P Q : Finset V) (a : V) : ℕ :=
  if Q ⊆ hits F z G P ∧ 0 < wt F z (insert a Q) then 1 else 0

private theorem row_estimate (size : G.card = 5) (P : Finset V) :
    (∑ x ∈ G, wt F z (insert x P)) ≤
      1 + (witnesses F z G P).card + (∑ x ∈ G, repeatAt F z (insert x P)) +
        ∑ Q ∈ G.powersetCard 2, ∑ a ∈ P, extra F z G P Q a := by
  have hs : hits F z G P ⊆ G := filter_subset _ _
  have mass : (∑ x ∈ G, wt F z (insert x P)) =
      (hits F z G P).card + ∑ x ∈ G, repeatAt F z (insert x P) := by
    rw [hits, card_filter, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    unfold repeatAt
    split <;> omega
  have pairs : (hits F z G P).card ≤ 1 + ((hits F z G P).powersetCard 2).card := by
    rw [card_powersetCard]
    have small := (card_le_card hs).trans_eq size
    exact (show ∀ i : Fin 6, i.val ≤ 1 + i.val.choose 2 by decide) ⟨_, Nat.lt_succ_of_le small⟩
  have budget : ((hits F z G P).powersetCard 2).card ≤ (witnesses F z G P).card +
      ∑ Q ∈ G.powersetCard 2, ∑ a ∈ P, extra F z G P Q a := by
    have sub : (hits F z G P).powersetCard 2 ⊆ G.powersetCard 2 := powersetCard_mono hs
    have bound := sum_le_sum_of_subset sub (f := fun Q => ∑ a ∈ P, extra F z G P Q a)
    refine le_trans ?_ (Nat.add_le_add_left bound _)
    rw [witnesses, card_filter, ← sum_add_distrib]
    have ones : (∑ _Q ∈ (hits F z G P).powersetCard 2, 1) =
        ((hits F z G P).powersetCard 2).card := by simp
    rw [← ones]
    refine sum_le_sum fun Q hq => ?_
    split
    · omega
    next no =>
      push Not at no
      obtain ⟨a, ha, pos⟩ := no
      have e : extra F z G P Q a = 1 :=
        ite_eq_left ⟨(mem_powersetCard.mp hq).1, Nat.pos_of_ne_zero pos⟩
      rw [zero_add, ← e]
      exact single_le_sum (f := extra F z G P Q) (fun a _ => Nat.zero_le _) ha
  omega

/-- Each exterior occurrence at an internal pair is paid for by a
pair of vertices that are not centres. It costs at most one unit. -/
private theorem crossing_bound (hg : G ∈ (pool z).powersetCard 5)
    (lg : 2 ≤ (centres F z G).card)
    (mass : ∀ P ∈ (pool z).powersetCard 2, (∑ a ∈ pool z \ P, wt F z (insert a P)) = 3) :
    crossing F z G ≤ (5 - (centres F z G).card).choose 2 := by
  obtain ⟨sub, size⟩ := mem_powersetCard.mp hg
  have sc : centres F z G ⊆ G := filter_subset _ _
  have val : (5 - (centres F z G).card).choose 2 =
      ∑ Q ∈ G.powersetCard 2,
        if Q ∈ (G \ centres F z G).powersetCard 2 then 1 else 0 := by
    rw [← card_filter, filter_mem_eq_inter, inter_eq_right.mpr (powersetCard_mono sdiff_subset),
        card_powersetCard, card_sdiff_of_subset sc, size]
  rw [val]
  refine sum_le_sum fun Q hq => ?_
  obtain ⟨sq, cq⟩ := mem_powersetCard.mp hq
  have split : pool z \ Q = pool z \ G ∪ (G \ Q) := by
    ext a
    simp only [mem_sdiff, mem_union]
    exact ⟨fun h => (or_iff_not_imp_left.mpr fun no =>
      ⟨of_not_not (fun n => no ⟨h.1,n⟩), h.2⟩),
      fun h => h.elim (fun t => ⟨t.1, mt (@sq a) t.2⟩) (fun t => ⟨sub t.1,t.2⟩)⟩
  have sep : Disjoint (pool z \ G) (G \ Q) :=
    disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h).2 (mem_sdiff.mp h').1
  have three := mass Q (powersetCard_mono sub hq)
  rw [split, sum_union sep] at three
  have pos {a x : V} (ha : a ∈ G \ Q) (hx : x ∈ centres F z G) (h : x ∈ insert a Q) :
      0 < wt F z (insert a Q) := by
    exact ((mem_centre_iff F z hg).mp hx).2 _ (mem_powersetCard.mpr
      ⟨insert_subset (mem_sdiff.mp ha).1 sq, by rw [card_insert_of_notMem (mem_sdiff.mp ha).2, cq]⟩) h
  by_cases hit : ∃ x ∈ Q, x ∈ centres F z G
  · obtain ⟨x,xq,hx⟩ := hit
    have all : ∑ _a ∈ G \ Q, 1 ≤ ∑ a ∈ G \ Q, wt F z (insert a Q) := by
      exact sum_le_sum fun a ha => pos ha hx (mem_insert_of_mem xq)
    rw [sum_const, Nat.nsmul_eq_mul, card_sdiff_of_subset sq, size, cq] at all
    omega
  have inC : centres F z G ⊆ G \ Q :=
    fun x hx => mem_sdiff.mpr ⟨sc hx, fun m => hit ⟨x,m,hx⟩⟩
  have both : ∑ _a ∈ centres F z G, 1 ≤ ∑ a ∈ G \ Q, wt F z (insert a Q) := by
    refine le_trans ?_ (sum_le_sum_of_subset inC)
    exact sum_le_sum fun a ha => pos (inC ha) ha (mem_insert_self ..)
  rw [sum_const, Nat.nsmul_eq_mul] at both
  rw [ite_eq_left (mem_powersetCard.mpr
    ⟨fun x hx => mem_sdiff.mpr ⟨sq hx, fun h => hit ⟨x,hx,h⟩⟩,cq⟩)]
  omega

/-- The pair a,x already extends to y. At most two other vertices b
can make a,x,b a supported triple. -/
private theorem extra_row (sub : G ⊆ pool z) (hq : Q ∈ G.powersetCard 2)
    {a : V} (ha : a ∈ pool z \ G)
    (bound : ∀ x ∈ pool z, ∀ y ∈ (pool z).erase x, (nb F z x y).card ≤ 3) :
    (∑ b ∈ (pool z \ G).erase a, extra F z G {a,b} Q a) ≤ 2 * wt F z (insert a Q) := by
  by_cases pos : 0 < wt F z (insert a Q)
  swap
  · simp [extra, pos]
  obtain ⟨inc, size⟩ := mem_powersetCard.mp hq
  obtain ⟨x,y,ne,rfl⟩ := card_eq_two.mp size
  obtain ⟨hx, hy⟩ := insert_subset_iff.mp inc
  have ay := singleton_subset_iff.mp hy
  have xa : x ≠ a := fun h => (mem_sdiff.mp ha).2 (h ▸ hx)
  have ya : y ≠ a := fun h => (mem_sdiff.mp ha).2 (h ▸ ay)
  have yn : y ∈ nb F z a x :=
    mem_filter.mpr ⟨mem_erase.mpr ⟨ya,sub ay⟩,ne.symm,pos⟩
  have deg := bound a (mem_sdiff.mp ha).1 x (mem_erase.mpr ⟨xa, sub hx⟩)
  have room : ((nb F z a x).erase y).card ≤ 2 * wt F z (insert a {x,y}) := by
    rw [card_erase_of_mem yn]
    omega
  simp only [extra, pos, and_true]
  rw [← card_filter]
  refine le_trans (card_le_card ?_) room
  intro b hb
  obtain ⟨mem, in_hits⟩ := mem_filter.mp hb
  obtain ⟨ba, bn⟩ := mem_erase.mp mem
  obtain ⟨bp, bg⟩ := mem_sdiff.mp bn
  have w := (mem_filter.mp (in_hits (mem_insert_self ..))).2
  rw [insert_comm] at w
  exact mem_erase.mpr ⟨fun h => bg (h.symm ▸ ay), mem_filter.mpr
    ⟨mem_erase.mpr ⟨ba,bp⟩,fun h => bg (h.symm ▸ hx), w⟩⟩

private theorem extra_bound (sub : G ⊆ pool z)
    (bound : ∀ x ∈ pool z, ∀ y ∈ (pool z).erase x, (nb F z x y).card ≤ 3) :
    (∑ P ∈ (pool z \ G).powersetCard 2,
      ∑ Q ∈ G.powersetCard 2, ∑ a ∈ P, extra F z G P Q a) ≤ 2 * crossing F z G := by
  rw [sum_comm, crossing, mul_sum]
  refine sum_le_sum fun Q hq => ?_
  rw [pair_incidence _ (fun a P => extra F z G P Q a), mul_sum]
  exact sum_le_sum fun _ ha => extra_row F z sub hq ha bound

/-- Count the 50 pairs with one point on each side of the group.
Every triple meeting both sides appears exactly twice. -/
private theorem across_mass (hg : G ∈ (pool z).powersetCard 5)
    (ten : (pool z \ G).card = 10)
    (mass : ∀ P ∈ (pool z).powersetCard 2, (∑ a ∈ pool z \ P, wt F z (insert a P)) = 3) :
    crossing F z G +
      (∑ P ∈ (pool z \ G).powersetCard 2, ∑ x ∈ G, wt F z (insert x P)) = 75 := by
  let U := pool z \ G
  obtain ⟨sub, size⟩ := mem_powersetCard.mp hg
  have both (x) (hx : x ∈ G) (a) (ha : a ∈ U) :
      (∑ y ∈ G.erase x, wt F z (insert a {x,y})) +
      (∑ b ∈ U.erase a, wt F z (insert x {a,b})) = 3 := by
    obtain ⟨ap,ag⟩ := mem_sdiff.mp ha
    have ne : x ≠ a := fun e => ag (e ▸ hx)
    have eq : pool z \ {x,a} = G.erase x ∪ U.erase a := by
      ext y
      simp only [U, mem_union, mem_erase, mem_sdiff, mem_insert, mem_singleton]
      by_cases hy : y ∈ G
      · have ya : y ≠ a := fun e => ag (e ▸ hy)
        simp [hy, sub hy, ya]
      have yx : y ≠ x := fun e => hy (e.symm ▸ hx)
      simp [hy,yx,and_comm]
    have sep : Disjoint (G.erase x) (U.erase a) := disjoint_left.mpr fun _ m h =>
      (mem_sdiff.mp (mem_of_mem_erase h)).2 (mem_of_mem_erase m)
    have val := mass {x,a} (mem_powersetCard.mpr
      ⟨insert_subset (sub hx) (singleton_subset_iff.mpr ap),card_pair ne⟩)
    rw [eq, sum_union sep] at val
    refine Eq.trans (congrArg₂ Nat.add ?_ ?_) val
    · refine sum_congr rfl fun y _ => ?_
      rw [insert_comm y x, pair_comm y a, insert_comm x a]
    · refine sum_congr rfl fun b _ => ?_
      rw [insert_comm b x, pair_comm b a]
  have all := sum_congr (s₁ := G) rfl fun x hx =>
    sum_congr (s₁ := U) rfl fun a ha => both x hx a ha
  simp only [sum_add_distrib, sum_const, Nat.nsmul_eq_mul] at all
  have left :
      (∑ x ∈ G, ∑ a ∈ U, ∑ y ∈ G.erase x, wt F z (insert a {x,y})) = 2 * crossing F z G := by
    rw [sum_comm, crossing, sum_comm (s := G.powersetCard 2) (t := pool z \ G), mul_sum]
    exact sum_congr rfl fun a _ => ordered_mass G (fun Q => wt F z (insert a Q))
  have right :
      (∑ x ∈ G, ∑ a ∈ U, ∑ b ∈ U.erase a, wt F z (insert x {a,b})) =
         2 * ∑ P ∈ U.powersetCard 2, ∑ x ∈ G, wt F z (insert x P) := by
    rw [sum_comm (s := U.powersetCard 2) (t := G), mul_sum]
    exact sum_congr rfl fun x _ => ordered_mass U (fun P => wt F z (insert x P))
  rw [left, right, size, show U.card = 10 from ten] at all
  change crossing F z G + (∑ P ∈ U.powersetCard 2, ∑ x ∈ G, wt F z (insert x P)) = 75
  omega

/-- Each counted four-set determines the common pair of its two
supported faces, then the other pair and hence the group. -/
private theorem gain_total : (∑ G ∈ bigGroups F z, gain F z G) ≤ count F z 2 := by
  let D := (bigGroups F z).sigma fun G =>
    ((pool z \ G).powersetCard 2).sigma (witnesses F z G)
  have total : D.card = ∑ G ∈ bigGroups F z, gain F z G := by
    simp only [D, card_sigma, gain]
  rw [← total, count]
  refine card_le_card_of_injOn (fun t => t.2.1 ∪ t.2.2) ?_ ?_
  · rintro ⟨G, P, Q⟩ ht
    obtain ⟨hg,h⟩ := mem_sigma.mp ht
    obtain ⟨hp,hq⟩ := mem_sigma.mp h
    obtain ⟨sep,sub,cq,_⟩ := witness_faces F z hp hq
    obtain ⟨sp,cp⟩ := mem_powersetCard.mp hp
    have sg := (mem_powersetCard.mp (mem_filter.mp hg).1).1
    exact mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨union_subset (sp.trans sdiff_subset) (sub.trans sg),
        by dsimp only; rw [card_union_of_disjoint sep, cp, cq]⟩,
        witness_card F z hp hq⟩
  rintro ⟨G, P, Q⟩ ht ⟨G', P', Q'⟩ hu same
  obtain ⟨hg,h⟩ := mem_sigma.mp ht
  obtain ⟨hp,hq⟩ := mem_sigma.mp h
  obtain ⟨hg',h'⟩ := mem_sigma.mp hu
  obtain ⟨hp',hq'⟩ := mem_sigma.mp h'
  change P ∪ Q = P' ∪ Q' at same
  have eq : P = P' := recover_pair F z hp hq hp' hq' same
  subst P'
  obtain ⟨sep,sub,cq,_⟩ := witness_faces F z hp hq
  obtain ⟨sep',sub',_,_⟩ := witness_faces F z hp' hq'
  have qq : Q = Q' := by
    have e := congrArg (fun R => R \ P) same
    simpa only [Finset.union_sdiff_left, sdiff_eq_self_of_disjoint sep.symm,
      sdiff_eq_self_of_disjoint sep'.symm] using e
  subst Q'
  have two := card_le_card (show Q ⊆ G ∩ G' from subset_inter sub sub')
  rw [cq] at two
  have eq : G = G' := large_pair F z (mem_filter.mp hg).1 (mem_filter.mp hg).2
    (mem_filter.mp hg').1 (mem_filter.mp hg').2 two
  subst G'
  rfl

private theorem incidence (nv : Fintype.card V = 16) (x : V) :
    ((bigGroups F z).filter fun G => x ∈ G).card ≤ 3 := by
  let D := (bigGroups F z).filter fun G => x ∈ G
  have dis : (↑D : Set (Finset V)).PairwiseDisjoint (fun G => G.erase x) := by
    intro G hg H hh ne
    obtain ⟨g,xg⟩ := mem_filter.mp hg
    obtain ⟨h,xh⟩ := mem_filter.mp hh
    refine disjoint_left.mpr fun y gy hy => ne ?_
    have sub : ({x,y} : Finset V) ⊆ G ∩ H := insert_subset
      (mem_inter.mpr ⟨xg,xh⟩) (singleton_subset_iff.mpr
        (mem_inter.mpr ⟨mem_of_mem_erase gy,mem_of_mem_erase hy⟩))
    exact large_pair F z (mem_filter.mp g).1 (mem_filter.mp g).2
      (mem_filter.mp h).1 (mem_filter.mp h).2
      (by simpa only [card_pair (Ne.symm (mem_erase.mp gy).1)] using card_le_card sub)
  have cap : D.biUnion (fun G => G.erase x) ⊆ pool z := by
    refine biUnion_subset_iff_forall_subset.mpr fun G hg => ?_
    exact (erase_subset ..).trans (mem_powersetCard.mp (mem_filter.mp (mem_filter.mp hg).1).1).1
  have sizes : (∑ G ∈ D, (G.erase x).card) = ∑ _G ∈ D, 4 := by
    refine sum_congr rfl fun G hg => ?_
    obtain ⟨h,mem⟩ := mem_filter.mp hg
    rw [card_erase_of_mem mem, (mem_powersetCard.mp (mem_filter.mp h).1).2]
  have few := card_le_card cap
  rw [card_biUnion dis, sizes, sum_const, Nat.nsmul_eq_mul, pool_size z nv] at few
  change D.card ≤ 3
  omega

private def atPoint (x : V) : ℕ :=
  ∑ P ∈ (pool z).powersetCard 2, if x ∈ pool z \ P then repeatAt F z (insert x P) else 0

private theorem atPoint_total : (∑ x ∈ pool z, atPoint F z x) = 3 * reps F z := by
  unfold atPoint
  rw [sum_comm]
  calc
    _ = ∑ P ∈ (pool z).powersetCard 2, ∑ x ∈ pool z \ P, repeatAt F z (insert x P) := by
      refine sum_congr rfl fun P _ => ?_
      rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr sdiff_subset]
    _ = _ := by
      rw [← face_sum (S := pool z) 2 (fun T _ => repeatAt F z T), reps, mul_sum]
      refine sum_congr rfl fun T ht => ?_
      rw [sum_const, Nat.nsmul_eq_mul, card_powersetCard, (mem_powersetCard.mp ht).2]
      rfl

/-- Each repeated occurrence is charged at three points. At each
point it can contribute to the loss of at most three groups. -/
private theorem loss_total (nv : Fintype.card V = 16) :
    (∑ G ∈ bigGroups F z, loss F z G) ≤ 9 * reps F z := by
  calc
    _ ≤ ∑ G ∈ bigGroups F z, ∑ x ∈ pool z, if x ∈ G then atPoint F z x else 0 := by
      refine sum_le_sum fun G hg => ?_
      have sub := (mem_powersetCard.mp (mem_filter.mp hg).1).1
      rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr sub, loss, sum_comm]
      refine sum_le_sum fun x hx => ?_
      unfold atPoint
      refine le_trans ?_ (sum_le_sum_of_subset (powersetCard_mono
        (show pool z \ G ⊆ pool z from sdiff_subset)))
      refine sum_le_sum fun P hp => ?_
      have out : x ∉ P := fun h => (mem_sdiff.mp ((mem_powersetCard.mp hp).1 h)).2 hx
      rw [ite_eq_left (mem_sdiff.mpr ⟨sub hx, out⟩)]
    _ ≤ 3 * ∑ x ∈ pool z, atPoint F z x := by
      rw [sum_comm, mul_sum]
      refine sum_le_sum fun x _ => ?_
      rw [← sum_filter, sum_const, Nat.nsmul_eq_mul]
      exact Nat.mul_le_mul_right _ (incidence F z nv x)
    _ = _ := by rw [atPoint_total, ← mul_assoc, show 3 * 3 = 9 by decide]

variable [DecidableEq C]

private theorem group_estimate (nv : Fintype.card V = 16) (hG : G ∈ bigGroups F z) :
    6 * (centres F z G).card ≤ gain F z G + loss F z G := by
  obtain ⟨hg,lg⟩ := mem_filter.mp hG
  obtain ⟨sub,size⟩ := mem_powersetCard.mp hg
  have ten : (pool z \ G).card = 10 := by
    rw [card_sdiff_of_subset sub, pool_size z nv, size]
  have mass := across_mass F z hg ten (fun _ => pair_mass F z)
  have cr := crossing_bound F z hg lg (fun _ => pair_mass F z)
  have ext := extra_bound F z sub (fun _ hx _ hy => nb_le F z hx hy)
  have row := sum_le_sum (s := (pool z \ G).powersetCard 2) fun P _ =>
    row_estimate F z size P
  simp only [sum_add_distrib, sum_const, Nat.nsmul_eq_mul, mul_one, card_powersetCard, ten,
    show Nat.choose 10 2 = 45 by decide] at row
  have cap : (centres F z G).card ≤ 5 := (card_le_card (filter_subset _ G)).trans_eq size
  have price := (show ∀ i : Fin 6, 6 * i.val + 3 * (5 - i.val).choose 2 ≤ 30 by decide)
    ⟨_,Nat.lt_succ_of_le cap⟩
  dsimp only at price
  unfold gain loss
  omega

/-- Groups with at least two centres supply at least six four-sets
per centre with exactly two supported faces, up to a charge of nine
per excess triple occurrence. -/
theorem full_bound (nv : Fintype.card V = 16) :
    6 * heavy F z ≤ count F z 2 + 9 * reps F z := by
  refine le_trans ?_ (Nat.add_le_add (gain_total F z) (loss_total F z nv))
  rw [heavy, ← sum_filter, mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun _ hg => group_estimate F z nv hg

end WildFour.Factorization.Rooted
