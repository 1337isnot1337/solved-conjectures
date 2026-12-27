import StarKKNext

/-!
# Seven triangles on at most ten edges

The colex comparison in `StarKKShadow` gives two small shadow bounds.
We apply them before and after deleting a vertex of degree three.
In the second step we keep all surviving edges, including those that
no longer lie in a triangle.
-/

namespace Stars.Ten
open Finset

variable {A : Type*} [DecidableEq A] {F E : Finset (Finset A)} {V : Finset A} {t : ℕ}

/-- Two triangles beyond a complete layer require three additional edges.
The cases t = 3 and t = 4 give the bounds on five and eight edges. -/
private theorem two_more (u : Uniform F 3) (fit : 3 ≤ t) (rich : t.choose 3 + 2 ≤ F.card) :
    t.choose 2 + 3 ≤ (F.biUnion (powersetCard 2)).card := by
  obtain ⟨n, _, C, hu, size, shadow, _⟩ := KK.relabel u 2
  have room : t < n := by
    by_contra! hn
    have sub : C ⊆ powersetCard 3 univ := fun Y hy =>
      mem_powersetCard.mpr ⟨subset_univ _, hu Y hy⟩
    have le := card_le_card sub
    rw [card_powersetCard, card_univ, Fintype.card_fin, size] at le
    have := le.trans (Nat.choose_le_choose 3 hn)
    omega
  obtain ⟨D, sub, count⟩ := exists_subset_card_eq (rich.trans_eq size.symm)
  let z : Fin n := ⟨t, room⟩
  have high : D.card ≤ (t+1).choose 3 := by
    have many : 3 ≤ t.choose 2 := Nat.choose_le_choose 2 fit
    rw [count, Nat.choose_succ_succ, Nat.add_comm (t.choose 2)]
    exact Nat.add_le_add le_rfl (le_trans (by decide : 2 ≤ 3) many)
  obtain ⟨W, subW, sizeW, cmp⟩ := KK.over_layer (E := D) (m := 2) (u := 1)
    (fun Y hy => hu Y (sub hy)) (by decide) z fit
    (by change t.choose 3 < D.card; omega) high
  change W.card + t.choose 3 = D.card at sizeW
  have lower : 3 ≤ (W.biUnion (powersetCard 1)).card :=
    kk_next (u := 1) (m := 2) (t := 2) (by decide) (by decide) (by decide)
      (fun Y hy => (mem_powersetCard.mp (subW hy)).2) (by change 1 < W.card; omega)
  rw [← shadow]
  refine (Nat.add_le_add le_rfl lower).trans (cmp.trans (card_le_card ?_))
  intro P hp
  obtain ⟨Y, hy, py⟩ := mem_biUnion.mp hp
  exact mem_biUnion.mpr ⟨Y, sub hy, py⟩

private theorem link_cover (cover : F.biUnion (powersetCard 2) ⊆ E) (x : A) :
    (linkFamily F {x}).biUnion (powersetCard 1) ⊆ linkFamily E {x} := by
  intro P hp
  obtain ⟨Y, hy, py⟩ := mem_biUnion.mp hp
  obtain ⟨T, ht, rfl⟩ := mem_image.mp hy
  obtain ⟨mem, xt⟩ := mem_filter.mp ht
  obtain ⟨pt, one⟩ := mem_powersetCard.mp py
  have out : x ∉ P := fun h => (mem_sdiff.mp (pt h)).2 (mem_singleton_self _)
  have edge : insert x P ∈ E := cover (mem_biUnion.mpr ⟨T, mem, mem_powersetCard.mpr
    ⟨insert_subset (singleton_subset_iff.mp xt) (pt.trans sdiff_subset),
      by rw [card_insert_of_notMem out, one]⟩⟩)
  exact mem_image.mpr ⟨insert x P, mem_filter.mpr
    ⟨edge, singleton_subset_iff.mpr (mem_insert_self ..)⟩,
    by rw [sdiff_singleton_eq_erase, erase_insert out]⟩

/-- A vertex of degree d lies in at most d choose 2 triangles. -/
private theorem through_bound (u : Uniform F 3) (cover : F.biUnion (powersetCard 2) ⊆ E)
    (x : A) (fit : 2 ≤ t) (cap : linkDegree E {x} ≤ t) :
    (linkFamily F {x}).card ≤ t.choose 2 := by
  apply kk_bound (u := 1) (by decide) (by decide) fit (KK.link_uniform u x)
  rw [Nat.choose_one_right]
  exact (card_le_card (link_cover cover x)).trans ((linkFamily_card E {x}).trans_le cap)

private theorem away_cover (cover : F.biUnion (powersetCard 2) ⊆ E) (x : A) :
    (F.filter (x ∉ ·)).biUnion (powersetCard 2) ⊆ E.filter (x ∉ ·) := by
  intro P hp
  obtain ⟨Y, hy, py⟩ := mem_biUnion.mp hp
  obtain ⟨mem, out⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨cover (mem_biUnion.mpr ⟨Y, mem, py⟩),
    fun h => out ((mem_powersetCard.mp py).1 h)⟩

/-- Deleting a degree-two vertex costs at most one triangle. -/
private theorem degree_three (u : Uniform F 3) (cover : F.biUnion (powersetCard 2) ⊆ E)
    (fit : 3 ≤ t) (rich : t.choose 3 + 3 ≤ F.card) (small : E.card ≤ t.choose 2 + 4)
    (x : A) (two : 2 ≤ linkDegree E {x}) : 3 ≤ linkDegree E {x} := by
  by_contra! low
  have through : (linkFamily F {x}).card ≤ 1 :=
    through_bound u cover x (le_refl 2) (by omega)
  have split := KK.split_card F x
  have edges := KK.split_card E x
  rw [linkFamily_card] at edges
  have away : Uniform (F.filter (x ∉ ·)) 3 := fun Y h => u Y (mem_filter.mp h).1
  have need := (two_more away fit (by omega)).trans (card_le_card (away_cover cover x))
  omega

private theorem low_degree (u : Uniform E 2) (sub : ∀ Y ∈ E, Y ⊆ V)
    (small : E.card * 2 < V.card * t) :
    ∃ x ∈ V, linkDegree E {x} < t := by
  have avg : (∑ P ∈ powersetCard 1 V, linkDegree E P) < ∑ _P ∈ powersetCard 1 V, t := by
    rw [sum_linkDegree_on u 1 V sub, sum_const, smul_eq_mul, card_powersetCard,
      Nat.choose_one_right, Nat.choose_one_right]
    exact small
  obtain ⟨P, hp, low⟩ := exists_lt_of_sum_lt avg
  obtain ⟨inside, one⟩ := mem_powersetCard.mp hp
  obtain ⟨x, rfl⟩ := card_eq_one.mp one
  exact ⟨x, singleton_subset_iff.mp inside, low⟩

/-- Deleting one vertex removes at most one edge at every remaining vertex. -/
private theorem degree_drop (u : Uniform E 2) {x y : A} (ne : y ≠ x) :
    linkDegree E {y} ≤ linkDegree (E.filter (x ∉ ·)) {y} + 1 := by
  apply le_trans _ (card_insert_le {x, y} _)
  apply card_le_card
  intro P hp
  obtain ⟨mem, sub⟩ := mem_filter.mp hp
  by_cases h : x ∈ P
  · exact mem_insert.mpr (.inl (eq_of_subset_of_card_le (insert_subset h sub)
      (by rw [u P mem, card_insert_of_notMem (by simp [Ne.symm ne]), card_singleton])).symm)
  exact mem_insert.mpr (.inr (mem_filter.mpr ⟨mem_filter.mpr ⟨mem, h⟩, sub⟩))

/-- Seven triangles supported on six or more vertices exceed the edge budget. -/
private theorem support_upper (u : Uniform F 3) (rich : 7 ≤ F.card)
    (small : (F.biUnion (powersetCard 2)).card ≤ 10) :
    (F.biUnion id).card ≤ 5 := by
  by_contra! many
  let V := F.biUnion id
  let E := F.biUnion (powersetCard 2)
  change 5 < V.card at many
  change E.card ≤ 10 at small
  have cover : F.biUnion (powersetCard 2) ⊆ E := Subset.rfl
  have edges : Uniform E 2 := by
    intro P hp
    obtain ⟨_, _, mem⟩ := mem_biUnion.mp hp
    exact (mem_powersetCard.mp mem).2
  have sub : ∀ P ∈ E, P ⊆ V := by
    intro P hp
    obtain ⟨T, ht, mem⟩ := mem_biUnion.mp hp
    exact (mem_powersetCard.mp mem).1.trans (subset_biUnion_of_mem id ht)
  have minimum (x : A) (hx : x ∈ V) : 3 ≤ linkDegree E {x} := by
    apply degree_three u cover (by decide : 3 ≤ 4) rich small
    obtain ⟨T, ht, xt⟩ := mem_biUnion.mp hx
    have mem : T \ {x} ∈ linkFamily F {x} :=
      mem_image.mpr ⟨T, mem_filter.mpr ⟨ht, singleton_subset_iff.mpr xt⟩, rfl⟩
    have le := card_le_card ((subset_biUnion_of_mem (powersetCard 1) mem).trans
      (link_cover cover x))
    rwa [card_powersetCard, Nat.choose_one_right, KK.link_uniform u x _ mem,
      linkFamily_card] at le
  obtain ⟨x, hx, low⟩ := low_degree (t := 4) edges sub (by omega)
  have three := minimum x hx
  have split := KK.split_card E x
  rw [linkFamily_card] at split
  have few : (E.filter (x ∉ ·)).card ≤ 7 := by omega
  have edge' : Uniform (E.filter (x ∉ ·)) 2 := fun P h => edges P (mem_filter.mp h).1
  have sub' : ∀ P ∈ E.filter (x ∉ ·), P ⊆ V.erase x := fun P h =>
    subset_erase.mpr ⟨sub P (mem_filter.mp h).1, (mem_filter.mp h).2⟩
  obtain ⟨y, hy, dy⟩ := low_degree (t := 3) edge' sub' (by rw [card_erase_of_mem hx]; omega)
  obtain ⟨ne, yv⟩ := mem_erase.mp hy
  have two : 2 ≤ linkDegree (E.filter (x ∉ ·)) {y} := by
    have := (minimum y yv).trans (degree_drop edges ne)
    omega
  have left : 4 ≤ (F.filter (x ∉ ·)).card := by
    have through : (linkFamily F {x}).card ≤ 3 :=
      through_bound u cover x (by decide : 2 ≤ 3) (by omega)
    have := KK.split_card F x
    omega
  have away : Uniform (F.filter (x ∉ ·)) 3 := fun T h => u T (mem_filter.mp h).1
  exact dy.not_ge (degree_three away (away_cover cover x) (le_refl 3) left few y two)

/-- Seven or more triangles using at most ten edges have exactly five
vertices and use at least nine edges. -/
theorem triangle_support (u : Uniform F 3) (rich : 7 ≤ F.card)
    (small : (F.biUnion (powersetCard 2)).card ≤ 10) :
    (F.biUnion id).card = 5 ∧ 9 ≤ (F.biUnion (powersetCard 2)).card := by
  refine ⟨le_antisymm (support_upper u rich small) ?_,
    two_more u (by decide : 3 ≤ 4) (le_trans (by decide) rich)⟩
  by_contra! low
  have sub : F ⊆ powersetCard 3 (F.biUnion id) := fun T ht =>
    mem_powersetCard.mpr ⟨subset_biUnion_of_mem id ht, u T ht⟩
  have le := card_le_card sub
  rw [card_powersetCard] at le
  have : F.card ≤ 4 := le.trans (Nat.choose_le_choose 3 (show (F.biUnion id).card ≤ 4 by omega))
  omega

end Stars.Ten
