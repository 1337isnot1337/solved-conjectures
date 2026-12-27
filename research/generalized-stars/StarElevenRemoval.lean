import StarElevenAvoid

/-!
# Removing six vertices of high internal density

A vertex of a six-set can use at most one external host triple in
addition to the number of missing internal triples through it.
With at most three holes, the cap-ten pair count then bounds the loss.
For four holes on a common pair, count separately the crossing cliques
that meet one of the four other vertices.
-/

namespace Stars.Eleven
open Finset
open Ten (crossing outside)

variable {A : Type*} [DecidableEq A] {E H : Finset (Finset A)} {V C P F : Finset A}
    {x : A}

private theorem external_degree (s : Setup E H V) (six : C.card = 6) (hx : x ∈ C) :
    (outside H C x).card ≤ ((missingInside H C 3).filter fun T => x ∈ T).card + 1 := by
  have dis : Disjoint (outside H C x) (through x C) :=
    disjoint_left.mpr fun T ho hi =>
      (mem_filter.mp ho).2.2 (mem_powersetCard.mp (mem_filter.mp hi).1).1
  have sub : outside H C x ∪ through x C ⊆
      H.filter ({x} ⊆ ·) ∪ (missingInside H C 3).filter (fun T => x ∈ T) := by
    intro T ht
    rcases mem_union.mp ht with ho | hi
    · obtain ⟨t, xt, _⟩ := mem_filter.mp ho
      exact mem_union_left _ (mem_filter.mpr ⟨t, singleton_subset_iff.mpr xt⟩)
    obtain ⟨tc, xt⟩ := mem_filter.mp hi
    by_cases h : T ∈ H
    · exact mem_union_left _ (mem_filter.mpr ⟨h, xt⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨tc, h⟩, singleton_subset_iff.mp xt⟩)
  have count := (card_le_card sub).trans (card_union_le _ _)
  rw [card_union_of_disjoint dis, through_count hx, six,
    show Nat.choose (6-1) 2 = 10 by decide] at count
  have cap := s.cap x
  unfold linkDegree at cap
  omega

private theorem missing_sum (H : Finset (Finset A)) (C : Finset A) :
    (∑ x ∈ C, ((missingInside H C 3).filter fun T => x ∈ T).card) =
      3 * (missingInside H C 3).card := by
  calc
    _ = ∑ T ∈ missingInside H C 3, (C.filter fun x => x ∈ T).card := by
      simp only [card_filter]
      exact sum_comm
    _ = ∑ _ ∈ missingInside H C 3, (3 : ℕ) := by
      refine sum_congr rfl fun T ht => ?_
      obtain ⟨tc, three⟩ := mem_powersetCard.mp (mem_sdiff.mp ht).1
      rwa [filter_mem_eq_of_subset tc]
    _ = _ := by simp [Nat.mul_comm]

private theorem loss_le (E : Finset (Finset A)) (C : Finset A) :
    (E.filter fun T => ¬ Disjoint T C).card ≤
      (E.filter fun T => T ⊆ C).card + (crossing E C).card := by
  refine (card_le_card ?_).trans (card_union_le _ _)
  intro T ht
  obtain ⟨t, meet⟩ := mem_filter.mp ht
  by_cases tc : T ⊆ C
  · exact mem_union_left _ (mem_filter.mpr ⟨t, tc⟩)
  exact mem_union_right _ (mem_filter.mpr ⟨t, meet, tc⟩)

private theorem choose_small {n : ℕ} (few : n ≤ 3) : n.choose 2 ≤ n := by
  rw [Nat.choose_two_right]
  have cases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases cases with rfl | rfl | rfl | rfl <;> omega

/-- One to three distinct holes leave some point in one or two holes.
For three holes, use a point distinguishing two of them. -/
private theorem partial_point (few : (missingInside H C 3).card ≤ 3)
    (hole : ¬ powersetCard 3 C ⊆ H) :
    ∃ x ∈ C, let n := ((missingInside H C 3).filter fun T => x ∈ T).card
             1 ≤ n ∧ n ≤ 2 := by
  let M := missingInside H C 3
  change M.card ≤ 3 at few
  have data (T) (ht : T ∈ M) : T ⊆ C ∧ T.card = 3 :=
    mem_powersetCard.mp (mem_sdiff.mp ht).1
  by_cases many : 1 < M.card
  · obtain ⟨T, ht, U, hu, ne⟩ := one_lt_card.mp many
    have diff : ¬ T ⊆ U := fun sub =>
      ne (eq_of_subset_of_card_le sub (by rw [(data U hu).2, (data T ht).2]))
    obtain ⟨x, xt, xu⟩ := not_subset.mp diff
    have lt : (M.filter fun T => x ∈ T).card < M.card :=
      card_lt_card ⟨filter_subset .., fun h => xu (mem_filter.mp (h hu)).2⟩
    exact ⟨x, (data T ht).1 xt, card_pos.mpr ⟨T, mem_filter.mpr ⟨ht, xt⟩⟩,
      Nat.le_of_lt_succ (lt.trans_le few)⟩
  obtain ⟨T, ht⟩ := (show M.Nonempty from sdiff_nonempty.mpr hole)
  obtain ⟨x, xt⟩ := card_pos.mp (show 0 < T.card by rw [(data T ht).2]; decide)
  exact ⟨x, (data T ht).1 xt, card_pos.mpr ⟨T, mem_filter.mpr ⟨ht, xt⟩⟩,
    (card_filter_le _ _).trans (by change M.card ≤ 2; omega)⟩

variable [Fintype A]

/-- With at most three holes the deletion cost is at most fifteen.
Equality requires every triple of the six-set. -/
theorem loss_few (s : Setup E H V) (six : C.card = 6)
    (few : (missingInside H C 3).card ≤ 3) :
    (E.filter fun T => ¬ Disjoint T C).card ≤ 15 ∧
    (15 ≤ (E.filter fun T => ¬ Disjoint T C).card → powersetCard 3 C ⊆ H) := by
  let n (x : A) := ((missingInside H C 3).filter fun T => x ∈ T).card
  have pay (x) (hx : x ∈ C) : (outside H C x).card.choose 2 ≤ 2 * n x := by
    refine (Nat.choose_le_choose 2 (external_degree s six hx)).trans ?_
    rw [Nat.choose_succ_succ, Nat.choose_one_right, two_mul]
    exact Nat.add_le_add le_rfl
      (choose_small ((card_filter_le _ (fun T : Finset A => x ∈ T)).trans few))
  have total : (∑ x ∈ C, 2 * n x) = 2 * (3 * (missingInside H C 3).card) := by
    rw [← mul_sum, ← missing_sum]
  have cross := Ten.crossing_bound s.sub C
  have paid := sum_le_sum pay
  have inside := Ten.inside_bound six s.sub
  have loss := loss_le E C
  have small := choose_small few
  refine ⟨by omega, fun high => ?_⟩
  by_contra fail
  obtain ⟨x, hx, lo, hi⟩ := partial_point few fail
  change 1 ≤ n x at lo
  change n x ≤ 2 at hi
  have lt : (outside H C x).card.choose 2 < 2 * n x := by
    apply lt_of_le_of_lt (Nat.choose_le_choose 2 (external_degree s six hx))
    change (n x + 1).choose 2 < 2 * n x
    rcases (show n x = 1 ∨ n x = 2 by omega) with h | h <;> rw [h] <;> decide
  have := sum_lt_sum pay ⟨x, hx, lt⟩
  omega

theorem remove_few (s : Setup E H V) (sub : C ⊆ V) (six : C.card = 6)
    (few : (missingInside H C 3).card ≤ 3) : Removable E V :=
  ⟨C, sub, six, (loss_few s six few).1⟩

/-- At a vertex with only two available external triples, any crossing
clique has three old vertices and uses both available triples. -/
private theorem exhausted (s : Setup E H V) (f : F ∈ crossing E C)
    (xf : x ∈ F) (xc : x ∈ C) (few : (outside H C x).card ≤ 2) :
    (F ∩ C).card = 3 ∧ 2 ≤ (outside H C x).card ∧ outside H C x ⊆ through x F := by
  obtain ⟨mem, _, out⟩ := mem_filter.mp f
  have four := s.uniform _ mem
  have lt : (F ∩ C).card < F.card :=
    card_lt_card ⟨inter_subset_left, fun h => out (h.trans inter_subset_right)⟩
  have inside : through x (F ∩ C) ⊆ through x F := by
    intro T ht
    obtain ⟨tf, xt⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨powersetCard_mono inter_subset_left tf, xt⟩
  have use : through x F \ through x (F ∩ C) ⊆ outside H C x := by
    intro T ht
    obtain ⟨a, b⟩ := mem_sdiff.mp ht
    obtain ⟨tf, xt⟩ := mem_filter.mp a
    refine mem_filter.mpr ⟨(mem_filter.mp (s.sub mem)).2 tf, singleton_subset_iff.mp xt, ?_⟩
    intro tc
    obtain ⟨sub, three⟩ := mem_powersetCard.mp tf
    exact b (mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_inter sub tc, three⟩, xt⟩)
  have count := card_sdiff_add_card_eq_card inside
  rw [through_count (mem_inter.mpr ⟨xf, xc⟩), through_count xf, four,
    show Nat.choose (4 - 1) 2 = 3 by decide] at count
  have le := (card_le_card use).trans few
  have n := Nat.choose_ne_zero_iff.mp (show ((F ∩ C).card - 1).choose 2 ≠ 0 by omega)
  have size : (F ∩ C).card = 3 := by omega
  rw [size, show Nat.choose (3 - 1) 2 = 1 by decide] at count
  have eq := eq_of_subset_of_card_le use (by omega)
  exact ⟨size, by rw [← eq]; omega, eq ▸ sdiff_subset⟩

omit [Fintype A] in
private theorem core_degree (s : Setup E H V) (six : C.card = 6)
    (two : P.card = 2) (holes : ∀ T ∈ missingInside H C 3, P ⊆ T)
    (hx : x ∈ C \ P) : (outside H C x).card ≤ 2 := by
  obtain ⟨xc, xp⟩ := mem_sdiff.mp hx
  refine (external_degree s six xc).trans (Nat.add_le_add_right ?_ 1)
  have unique (T) (ht : T ∈ (missingInside H C 3).filter fun T => x ∈ T) : insert x P = T := by
    obtain ⟨hole, xt⟩ := mem_filter.mp ht
    apply eq_of_subset_of_card_le (insert_subset xt (holes T hole))
    rw [(mem_powersetCard.mp (mem_sdiff.mp hole).1).2, card_insert_of_notMem xp, two]
  exact card_le_one.mpr fun F f G g => (unique F f).symm.trans (unique G g)

/-- Two distinct four-sets through x have at most one common triple. -/
private theorem core_unique (s : Setup E H V) (xc : x ∈ C)
    (few : (outside H C x).card ≤ 2) {D : Finset (Finset A)} (sub : D ⊆ crossing E C) :
    (D.filter fun F => x ∈ F).card ≤ 1 := by
  apply card_le_one.mpr
  intro F f G g
  obtain ⟨hf, xf⟩ := mem_filter.mp f
  obtain ⟨hg, xg⟩ := mem_filter.mp g
  obtain ⟨_, two, left⟩ := exhausted s (sub hf) xf xc few
  obtain ⟨_, _, right⟩ := exhausted s (sub hg) xg xc few
  by_contra ne
  have hit := meet_pair (s.uniform F (mem_filter.mp (sub hf)).1)
    (s.uniform G (mem_filter.mp (sub hg)).1) ne xf xg
  have := two.trans ((card_le_card (subset_inter left right)).trans hit.1)
  omega

/-- A crossing clique touching the core needs at least two core points,
since using both points of the exceptional pair would require a hole. -/
private theorem core_two (s : Setup E H V) (two : P.card = 2)
    (miss : ∀ T ∈ powersetCard 3 C, P ⊆ T → T ∉ H)
    (few : ∀ x ∈ C \ P, (outside H C x).card ≤ 2)
    (f : F ∈ crossing E C) (meet : ¬ Disjoint F (C \ P)) :
    2 ≤ ((C \ P).filter fun x => x ∈ F).card := by
  obtain ⟨x, xf, xc⟩ := not_disjoint_iff.mp meet
  have three := (exhausted s f xf (mem_sdiff.mp xc).1 (few x xc)).1
  have avoid : ¬ P ⊆ F ∩ C := by
    intro sub
    apply miss _ (mem_powersetCard.mpr ⟨inter_subset_right, three⟩) sub
    exact (mem_filter.mp (s.sub (mem_filter.mp f).1)).2
      (mem_powersetCard.mpr ⟨inter_subset_left, three⟩)
  have lt : ((F ∩ C) ∩ P).card < P.card :=
    card_lt_card ⟨inter_subset_right, fun h => avoid (h.trans inter_subset_left)⟩
  have count := card_sdiff_add_card_inter (F ∩ C) P
  rw [filter_mem_eq_inter, inter_comm, ← inter_sdiff_assoc]
  omega

/-- If all outside triples through the exceptional pair avoid the core,
a crossing that meets the core uses three of its points. -/
private theorem core_three (s : Setup E H V) (pc : P ⊆ C)
    (full : ∀ x ∈ P, ∀ T ∈ outside H C x, Disjoint T (C \ P))
    (few : ∀ x ∈ C \ P, (outside H C x).card ≤ 2)
    (f : F ∈ crossing E C) (meet : ¬ Disjoint F (C \ P)) :
    3 ≤ ((C \ P).filter fun x => x ∈ F).card := by
  obtain ⟨a, af, ac⟩ := not_disjoint_iff.mp meet
  have three := (exhausted s f af (mem_sdiff.mp ac).1 (few a ac)).1
  obtain ⟨mem, _, out⟩ := mem_filter.mp f
  obtain ⟨z, zf, zc⟩ := not_subset.mp out
  rw [← three]
  refine card_le_card fun x hx => ?_
  obtain ⟨xf, xc⟩ := mem_inter.mp hx
  refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨xc, ?_⟩, xf⟩
  intro xp
  have za : z ≠ a := fun h => zc (h ▸ (mem_sdiff.mp ac).1)
  have xz : x ≠ z := fun h => zc (h ▸ pc xp)
  have xa : x ≠ a := fun h => (mem_sdiff.mp ac).2 (h ▸ xp)
  have tri : ({x, z, a} : Finset A).card = 3 := by
    rw [card_insert_of_notMem (by simp [xz, xa]), card_pair za]
  have sub : ({x, z, a} : Finset A) ⊆ F :=
    insert_subset xf (insert_subset zf (singleton_subset_iff.mpr af))
  have ext : ({x, z, a} : Finset A) ∈ outside H C x := mem_filter.mpr
    ⟨(mem_filter.mp (s.sub mem)).2 (mem_powersetCard.mpr ⟨sub, tri⟩),
      mem_insert_self .., fun h => zc (h (by simp))⟩
  exact disjoint_left.mp (full x xp _ ext) (by simp) ac

/-- Two core crossings would force a crossing through one point
of the exceptional pair. This prevents simultaneous equality in the two crossing counts. -/
private theorem crossing_pair (s : Setup E H V) (six : C.card = 6) (pc : P ⊆ C)
    (two : P.card = 2) (holes : ∀ T ∈ missingInside H C 3, P ⊆ T)
    (miss : ∀ T ∈ powersetCard 3 C, P ⊆ T → T ∉ H)
    (deg : ∀ x ∈ P, (outside H C x).card ≤ 5) : (crossing E C).card ≤ 5 := by
  let D := (crossing E C).filter fun F => ¬ Disjoint F (C \ P)
  have few := fun x hx => core_degree (x := x) s six two holes hx
  have count (k : ℕ) (cost : ∀ F ∈ D, k ≤ ((C \ P).filter fun x => x ∈ F).card) :
      k * D.card ≤ 4 := by
    calc
      _ = ∑ _ ∈ D, k := by simp [Nat.mul_comm]
      _ ≤ ∑ F ∈ D, ((C \ P).filter fun x => x ∈ F).card := sum_le_sum cost
      _ = ∑ x ∈ C \ P, (D.filter fun F => x ∈ F).card := by
        simp only [card_filter]
        exact sum_comm
      _ ≤ ∑ _ ∈ C \ P, (1 : ℕ) := sum_le_sum fun x hx =>
        core_unique s (mem_sdiff.mp hx).1 (few x hx) (filter_subset ..)
      _ = _ := by simp [card_sdiff_of_subset pc, six, two]
  obtain ⟨avoid, full⟩ := avoid_saturation s pc two deg
  have split := card_filter_add_card_filter_not (s := crossing E C) (fun F => Disjoint F (C \ P))
  change ((crossing E C).filter fun F => Disjoint F (C \ P)).card + D.card = _ at split
  have hit := count 2 fun F hf =>
    core_two s two miss few (mem_filter.mp hf).1 (mem_filter.mp hf).2
  by_contra! large
  have sat := full (by omega)
  have := count 3 fun F hf =>
    core_three s pc sat few (mem_filter.mp hf).1 (mem_filter.mp hf).2
  omega

/-- If all holes share a pair, deleting the six-set costs at most fifteen.
In the four-hole case the cost is at most nine plus five. -/
theorem loss_pair (s : Setup E H V) (six : C.card = 6)
    {P : Finset A} (two : P.card = 2)
    (holes : ∀ T ∈ missingInside H C 3, P ⊆ T) :
    (E.filter fun T => ¬ Disjoint T C).card ≤ 15 ∧
    (15 ≤ (E.filter fun T => ¬ Disjoint T C).card → powersetCard 3 C ⊆ H) := by
  by_cases few : (missingInside H C 3).card ≤ 3
  · exact loss_few s six few
  obtain ⟨T, ht⟩ := card_pos.mp (show 0 < (missingInside H C 3).card by omega)
  have pc := (holes T ht).trans (mem_powersetCard.mp (mem_sdiff.mp ht).1).1
  have bound : ((powersetCard 3 C).filter (P ⊆ ·)).card = 4 := by
    rw [card_filter_powersetCard_subset _ _ _ pc (by omega), six, two]
    decide
  have all : missingInside H C 3 = (powersetCard 3 C).filter (P ⊆ ·) :=
    eq_of_subset_of_card_le
      (fun T ht => mem_filter.mpr ⟨(mem_sdiff.mp ht).1, holes T ht⟩) (by omega)
  have miss (T) (tc : T ∈ powersetCard 3 C) (tp : P ⊆ T) : T ∉ H :=
    (mem_sdiff.mp (show T ∈ missingInside H C 3 by rw [all]; exact mem_filter.mpr ⟨tc, tp⟩)).2
  have four : (missingInside H C 3).card = 4 := by rw [all, bound]
  have deg (x) (xp : x ∈ P) : (outside H C x).card ≤ 5 := by
    have := external_degree s six (pc xp)
    have := card_filter_le (missingInside H C 3) (fun T => x ∈ T)
    omega
  have hit := crossing_pair s six pc two holes miss deg
  have inner := Ten.inside_bound six s.sub
  rw [four, show Nat.choose 4 2 = 6 by decide] at inner
  have := loss_le E C
  exact ⟨by omega, by omega⟩

/-- A six-set whose holes all contain a prescribed pair is removable. -/
theorem remove_pair (s : Setup E H V) (sub : C ⊆ V) (six : C.card = 6)
    {P : Finset A} (two : P.card = 2)
    (holes : ∀ T ∈ missingInside H C 3, P ⊆ T) : Removable E V :=
  ⟨C, sub, six, (loss_pair s six two holes).1⟩

end Stars.Eleven
