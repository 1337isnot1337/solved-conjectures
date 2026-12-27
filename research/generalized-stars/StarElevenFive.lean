import StarTenDefs
import StarTenTriangles

/-!
# A point in five triangles

Assume that each vertex belongs to at most four triangles. If there is
no complete four-set, a degree count forces the triangle support to
have six points. Removing a point in at most one triangle then produces
a complete four-set. Any complete four-set leaves too few edges to
supply another three triangles.
-/

namespace Stars.Eleven
open Finset

variable {A : Type*} [DecidableEq A] [Fintype A] {G : Finset (Finset A)}
  {V C : Finset A}

private theorem local_link
    (none : ¬ ∃ C : Finset A, C.card = 4 ∧ powersetCard 2 C ⊆ G) (x : A) :
    linkDegree (cliques G 1 3) {x} ≤ (linkDegree G {x}).choose 2 ∧
    (linkDegree G {x} ≤ 3 → linkDegree (cliques G 1 3) {x} < 3) := by
  let F := cliques G 1 3
  let S := ((F.filter ({x} ⊆ ·)).biUnion id) \ {x}
  have bound : S.card ≤ linkDegree G {x} := clique_support G 3 (card_singleton x)
  have sub : linkFamily F {x} ⊆ powersetCard 2 S := by
    intro P hp
    refine mem_powersetCard.mpr ⟨?_, KK.link_uniform (cliques_uniform _ _ _) x P hp⟩
    obtain ⟨T, ht, rfl⟩ := mem_image.mp hp
    exact sdiff_subset_sdiff (subset_biUnion_of_mem id ht) Subset.rfl
  constructor
  · rw [← linkFamily_card]
    exact (card_le_card sub).trans (by rw [card_powersetCard]; exact Nat.choose_le_choose 2 bound)
  intro low
  by_contra! many
  apply none
  have size := bound.trans low
  have big : 3 ≤ (linkFamily F {x}).card := many.trans_eq (linkFamily_card F {x}).symm
  have three : S.card = 3 := by
    have le := big.trans (card_le_card sub)
    rw [card_powersetCard] at le
    by_contra! ne
    have : 3 ≤ 1 := le.trans (Nat.choose_le_choose 2 (show S.card ≤ 2 by omega))
    omega
  have eq := eq_of_subset_of_card_le sub (by rw [card_powersetCard, three]; exact big)
  have out : x ∉ S := fun h => (mem_sdiff.mp h).2 (mem_singleton_self _)
  refine ⟨insert x S, by rw [card_insert_of_notMem out, three], ?_⟩
  intro P hp
  obtain ⟨inc, two⟩ := mem_powersetCard.mp hp
  by_cases h : x ∈ P
  · obtain ⟨y, hy⟩ := card_eq_one.mp (show (P.erase x).card = 1 by
      rw [card_erase_of_mem h, two])
    have ys : y ∈ S := by
      have py : y ∈ P.erase x := hy.symm ▸ mem_singleton_self y
      obtain ⟨ne, mem⟩ := mem_erase.mp py
      exact (mem_insert.mp (inc mem)).resolve_left ne
    obtain ⟨T, ht, yt⟩ := mem_biUnion.mp (mem_sdiff.mp ys).1
    obtain ⟨mem, xt⟩ := mem_filter.mp ht
    apply (mem_filter.mp mem).2
    refine mem_powersetCard.mpr ⟨?_, two⟩
    rw [← insert_erase h, hy]
    exact insert_subset (singleton_subset_iff.mp xt) (singleton_subset_iff.mpr yt)
  have ps : P ⊆ S := fun y hy => (mem_insert.mp (inc hy)).resolve_left
    (fun e => h (e ▸ hy))
  have mem : P ∈ linkFamily F {x} := eq.symm ▸ mem_powersetCard.mpr ⟨ps, two⟩
  obtain ⟨T, ht, rfl⟩ := mem_image.mp mem
  exact (mem_filter.mp (mem_filter.mp ht).1).2 (mem_powersetCard.mpr ⟨sdiff_subset, two⟩)

omit [Fintype A] in
private theorem near_five (size : V.card = 5)
    (rich : 9 ≤ (powersetCard 2 V ∩ G).card) :
    ∃ C : Finset A, C.card = 4 ∧ powersetCard 2 C ⊆ G := by
  let M := powersetCard 2 V \ G
  have one : M.card ≤ 1 := by
    have count := card_sdiff_add_card_inter (powersetCard 2 V) G
    rw [card_powersetCard, size, show Nat.choose 5 2 = 10 by decide] at count
    unfold M
    omega
  obtain ⟨z, hz, all⟩ : ∃ z ∈ V, ∀ P ∈ M, z ∈ P := by
    by_cases h : M.Nonempty
    · obtain ⟨Q, hq⟩ := h
      obtain ⟨inc, two⟩ := mem_powersetCard.mp (mem_sdiff.mp hq).1
      obtain ⟨z, hz⟩ := card_pos.mp (show 0 < Q.card by omega)
      exact ⟨z, inc hz, fun P hp => (card_le_one.mp one _ hq _ hp) ▸ hz⟩
    obtain ⟨z, hz⟩ := card_pos.mp (show 0 < V.card by omega)
    exact ⟨z, hz, fun P hp => False.elim (h ⟨P, hp⟩)⟩
  refine ⟨V.erase z, by rw [card_erase_of_mem hz, size], ?_⟩
  intro P hp
  by_contra out
  have miss : P ∈ M := mem_sdiff.mpr ⟨powersetCard_mono (erase_subset ..) hp, out⟩
  exact notMem_erase z V ((mem_powersetCard.mp hp).1 (all _ miss))

private theorem degree_cost
    (none : ¬ ∃ C : Finset A, C.card = 4 ∧ powersetCard 2 C ⊆ G)
    (x : A) (pos : 1 ≤ linkDegree (cliques G 1 3) {x})
    (cap : linkDegree (cliques G 1 3) {x} ≤ 4) :
    4 + 2 * linkDegree (cliques G 1 3) {x} ≤ 3 * linkDegree G {x} ∧
    (2 ≤ linkDegree (cliques G 1 3) {x} →
      4 + linkDegree (cliques G 1 3) {x} ≤ 2 * linkDegree G {x}) := by
  obtain ⟨bound, third⟩ := local_link none x
  have first := Nat.choose_ne_zero_iff.mp (Nat.ne_of_gt (pos.trans bound))
  have second : linkDegree G {x} ≤ 2 → linkDegree (cliques G 1 3) {x} ≤ 1 :=
    fun low => bound.trans (Nat.choose_le_choose 2 low)
  omega

omit [Fintype A] in
private theorem degree_sum {F : Finset (Finset A)} {k : ℕ}
    (u : Uniform F k) (inside : ∀ T ∈ F, T ⊆ V) :
    ∑ x ∈ V, linkDegree F {x} = F.card * k := by
  have count := sum_linkDegree_on u 1 V inside
  rw [powersetCard_one, sum_map, Nat.choose_one_right] at count
  exact count

/-- Without a complete four-set the degree inequalities force a vertex
whose removal leaves six triangles on five points. -/
private theorem force_four (u : Uniform G 2) (small : G.card ≤ 11)
    (rich : 7 ≤ (cliques G 1 3).card) (cap : ∀ x, linkDegree (cliques G 1 3) {x} ≤ 4) :
    ∃ C : Finset A, C.card = 4 ∧ powersetCard 2 C ⊆ G := by
  by_contra none
  let F := cliques G 1 3
  let W := F.biUnion id
  change 7 ≤ F.card at rich
  have edges : (∑ x ∈ W, linkDegree G {x}) ≤ 22 := by
    apply le_trans (sum_le_sum_of_subset (subset_univ W))
    rw [degree_sum u (fun _ _ => subset_univ _)]
    omega
  have cover : ∀ T ∈ F, T ⊆ W := fun T ht => subset_biUnion_of_mem id ht
  have total := degree_sum (cliques_uniform G 1 3) cover
  change (∑ x ∈ W, linkDegree F {x}) = F.card * 3 at total
  have cost (x : A) (hx : x ∈ W) :
      4 + 2 * linkDegree F {x} ≤ 3 * linkDegree G {x} ∧
      (2 ≤ linkDegree F {x} → 4 + linkDegree F {x} ≤ 2 * linkDegree G {x}) := by
    obtain ⟨T, ht, xt⟩ := mem_biUnion.mp hx
    exact degree_cost none x (card_pos.mpr ⟨T, mem_filter.mpr
      ⟨ht, singleton_subset_iff.mpr xt⟩⟩) (cap x)
  have six : W.card = 6 := by
    have lo : (∑ x ∈ W, linkDegree F {x}) ≤ ∑ _x ∈ W, 4 :=
      sum_le_sum fun x _ => cap x
    have hi := sum_le_sum fun x hx => (cost x hx).1
    rw [sum_const, smul_eq_mul] at lo
    rw [sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum, ← mul_sum] at hi
    omega
  obtain ⟨x, hx, low⟩ : ∃ x ∈ W, linkDegree F {x} ≤ 1 := by
    by_contra! high
    have le := sum_le_sum fun x hx => (cost x hx).2 (high x hx)
    rw [sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum] at le
    omega
  apply none
  apply near_five (V := W.erase x) (by rw [card_erase_of_mem hx, six])
  have away : Uniform (F.filter (x ∉ ·)) 3 :=
    fun T h => cliques_uniform _ _ _ _ (mem_filter.mp h).1
  have split := KK.split_card F x
  rw [linkFamily_card] at split
  have left : 6 ≤ (F.filter (x ∉ ·)).card := by omega
  have need : 9 ≤ ((F.filter (x ∉ ·)).biUnion (powersetCard 2)).card :=
    Ten.two_more away (by decide : 3 ≤ 4) left
  refine need.trans (card_le_card ?_)
  intro P hp
  obtain ⟨T, ht, pt⟩ := mem_biUnion.mp hp
  obtain ⟨mem, out⟩ := mem_filter.mp ht
  exact mem_inter.mpr ⟨powersetCard_mono (subset_erase.mpr ⟨cover T mem, out⟩) pt,
    (mem_filter.mp mem).2 pt⟩

/-- Edges of T with exactly one endpoint in C. -/
private def boundary (C T : Finset A) : Finset (Finset A) :=
  (powersetCard 2 T).filter fun P => ¬ Disjoint P C ∧ ¬ P ⊆ C

omit [Fintype A] in
private theorem crossing_cost {T : Finset A} (three : T.card = 3)
    (hit : ¬ Disjoint T C) (out : ¬ T ⊆ C) : 2 ≤ (boundary C T).card := by
  have cover : powersetCard 2 T ⊆
      boundary C T ∪ powersetCard 2 (T ∩ C) ∪ powersetCard 2 (T \ C) := by
    intro P hp
    obtain ⟨sub, two⟩ := mem_powersetCard.mp hp
    by_cases dis : Disjoint P C
    · exact mem_union.mpr (.inr (mem_powersetCard.mpr
        ⟨fun y hy => mem_sdiff.mpr ⟨sub hy, disjoint_left.mp dis hy⟩, two⟩))
    by_cases pc : P ⊆ C
    · exact mem_union.mpr (.inl (mem_union.mpr (.inr
        (mem_powersetCard.mpr ⟨subset_inter sub pc, two⟩))))
    exact mem_union.mpr (.inl (mem_union.mpr (.inl (mem_filter.mpr ⟨hp, dis, pc⟩))))
  have le := (card_le_card cover).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_union_le _ _) le_rfl))
  rw [card_powersetCard, card_powersetCard, card_powersetCard, three] at le
  have pos : 0 < (T ∩ C).card :=
    card_pos.mpr (nonempty_iff_ne_empty.mpr (mt disjoint_iff_inter_eq_empty.mpr hit))
  have rest : 0 < (T \ C).card := card_pos.mpr (sdiff_nonempty.mpr out)
  have sum := card_inter_add_card_sdiff T C
  rcases (show (T ∩ C).card = 1 ∧ (T \ C).card = 2 ∨
      (T ∩ C).card = 2 ∧ (T \ C).card = 1 by omega) with h | h <;>
    rw [h.1, h.2] at le <;> norm_num [Nat.choose] at le <;> omega

private theorem internal_triangles (full : powersetCard 2 C ⊆ G) :
    powersetCard 3 C ⊆ cliques G 1 3 := by
  intro T ht
  obtain ⟨sub, three⟩ := mem_powersetCard.mp ht
  exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, three⟩,
    (powersetCard_mono sub).trans full⟩

/-- Each vertex of a complete four-set already lies in three internal
triangles. Two crossing triangles cannot share a boundary edge. -/
private theorem boundary_count (four : C.card = 4) (full : powersetCard 2 C ⊆ G)
    (cap : ∀ x, linkDegree (cliques G 1 3) {x} ≤ 4) :
    (Ten.crossing (cliques G 1 3) C).card * 2 ≤
      ((Ten.crossing (cliques G 1 3) C).biUnion (boundary C)).card := by
  let F := cliques G 1 3
  let B := Ten.crossing F C
  have few (x : A) (hx : x ∈ C) : (B.filter ({x} ⊆ ·)).card ≤ 1 := by
    let I := (powersetCard 3 C).filter ({x} ⊆ ·)
    have size : I.card = 3 := by
      unfold I
      rw [card_filter_powersetCard_subset _ _ _ (singleton_subset_iff.mpr hx) (by simp),
        card_singleton, four]
      decide
    have dis : Disjoint I (B.filter ({x} ⊆ ·)) := by
      refine disjoint_left.mpr ?_
      intro T ht h
      exact (mem_filter.mp (mem_filter.mp h).1).2.2
        (mem_powersetCard.mp (mem_filter.mp ht).1).1
    have sub : I ∪ B.filter ({x} ⊆ ·) ⊆ F.filter ({x} ⊆ ·) :=
      union_subset (filter_subset_filter _ (internal_triangles full))
        (filter_subset_filter _ (filter_subset ..))
    have le := (card_le_card sub).trans (cap x)
    rw [card_union_of_disjoint dis, size] at le
    omega
  have apart : (↑B : Set (Finset A)).PairwiseDisjoint (boundary C) := by
    intro T ht U hu ne
    refine disjoint_left.mpr ?_
    intro P pt pu
    obtain ⟨x, xp, xc⟩ := not_disjoint_iff.mp (mem_filter.mp pt).2.1
    exact ne (card_le_one.mp (few x xc)
      T (mem_filter.mpr ⟨ht, singleton_subset_iff.mpr
        ((mem_powersetCard.mp (mem_filter.mp pt).1).1 xp)⟩)
      U (mem_filter.mpr ⟨hu, singleton_subset_iff.mpr
        ((mem_powersetCard.mp (mem_filter.mp pu).1).1 xp)⟩))
  change B.card * 2 ≤ (B.biUnion (boundary C)).card
  rw [card_biUnion apart]
  have le : (∑ _T ∈ B, 2) ≤ ∑ T ∈ B, (boundary C T).card := by
    refine sum_le_sum fun T ht => ?_
    obtain ⟨mem, hit, out⟩ := mem_filter.mp ht
    exact crossing_cost (cliques_uniform G 1 3 T mem) hit out
  rwa [sum_const, smul_eq_mul] at le

omit [Fintype A] in
private theorem away_cost {D : Finset (Finset A)} (u : Uniform D 3) :
    min D.card 3 * 2 ≤ (D.biUnion (powersetCard 2)).card := by
  by_cases many : 3 ≤ D.card
  · rw [min_eq_right many]
    exact Ten.two_more u (le_refl 3) many
  by_cases two : 2 ≤ D.card
  · have le : 5 ≤ (D.biUnion (powersetCard 2)).card :=
      kk_next (u := 2) (t := 3) (by decide) (by decide) (by decide) u two
    omega
  by_cases pos : 0 < D.card
  · obtain ⟨T, ht⟩ := card_pos.mp pos
    have le := card_le_card (subset_biUnion_of_mem (powersetCard 2) ht)
    rw [card_powersetCard, u T ht, show Nat.choose 3 2 = 3 by decide] at le
    omega
  omega

/-- Seven triangles on at most eleven edges force a point in five of
the triangles. Edges outside all triangles are allowed. -/
theorem five_triangles (u : Uniform G 2) (small : G.card ≤ 11)
    (rich : 7 ≤ (cliques G 1 3).card) : ∃ y : A, 5 ≤ linkDegree (cliques G 1 3) {y} := by
  by_contra! light
  have cap : ∀ x, linkDegree (cliques G 1 3) {x} ≤ 4 := fun x => Nat.le_of_lt_succ (light x)
  obtain ⟨C, four, full⟩ := force_four u small rich cap
  let F := cliques G 1 3
  let B := Ten.crossing F C
  let D := F.filter (Disjoint · C)
  have extra : 3 ≤ B.card + D.card := by
    have sub : F ⊆ powersetCard 3 C ∪ B ∪ D := by
      intro T ht
      by_cases dis : Disjoint T C
      · exact mem_union.mpr (.inr (mem_filter.mpr ⟨ht, dis⟩))
      by_cases tc : T ⊆ C
      · exact mem_union.mpr (.inl (mem_union.mpr (.inl
          (mem_powersetCard.mpr ⟨tc, cliques_uniform _ _ _ T ht⟩))))
      exact mem_union.mpr (.inl (mem_union.mpr (.inr (mem_filter.mpr ⟨ht, dis, tc⟩))))
    have le := (rich.trans (card_le_card sub)).trans ((card_union_le _ _).trans
      (Nat.add_le_add (card_union_le _ _) le_rfl))
    rw [card_powersetCard, four, show Nat.choose 4 3 = 4 by decide] at le
    omega
  let Y := B.biUnion (boundary C)
  let Z := D.biUnion (powersetCard 2)
  have hy : ∀ P ∈ Y, P ∈ G ∧ ¬ Disjoint P C ∧ ¬ P ⊆ C := by
    intro P hp
    obtain ⟨T, ht, pt⟩ := mem_biUnion.mp hp
    exact ⟨(mem_filter.mp (mem_filter.mp ht).1).2 (mem_filter.mp pt).1,
      (mem_filter.mp pt).2⟩
  have hz : ∀ P ∈ Z, P ∈ G ∧ Disjoint P C ∧ P.card = 2 := by
    intro P hp
    obtain ⟨T, ht, pt⟩ := mem_biUnion.mp hp
    obtain ⟨mem, dis⟩ := mem_filter.mp ht
    obtain ⟨sub, two⟩ := mem_powersetCard.mp pt
    exact ⟨(mem_filter.mp mem).2 pt, dis.mono_left sub, two⟩
  have first : Disjoint (powersetCard 2 C) Y :=
    disjoint_left.mpr fun P hp h => (hy P h).2.2 (mem_powersetCard.mp hp).1
  have second : Disjoint (powersetCard 2 C ∪ Y) Z := by
    refine disjoint_left.mpr ?_
    intro P hp h
    obtain ⟨_, dis, two⟩ := hz P h
    obtain ⟨x, hx⟩ := card_pos.mp (show 0 < P.card by omega)
    rcases mem_union.mp hp with inside | cross
    · exact disjoint_left.mp dis hx ((mem_powersetCard.mp inside).1 hx)
    exact (hy P cross).2.1 dis
  have used : powersetCard 2 C ∪ Y ∪ Z ⊆ G :=
    union_subset (union_subset full (fun P h => (hy P h).1)) (fun P h => (hz P h).1)
  have budget := (card_le_card used).trans small
  rw [card_union_of_disjoint second, card_union_of_disjoint first, card_powersetCard,
    four, show Nat.choose 4 2 = 6 by decide] at budget
  have cross : B.card * 2 ≤ Y.card := boundary_count four full cap
  have away : min D.card 3 * 2 ≤ Z.card :=
    away_cost (D := D) fun T h => cliques_uniform _ _ _ T (mem_filter.mp h).1
  omega

end Stars.Eleven
