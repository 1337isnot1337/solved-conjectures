import StarElevenFive
import StarElevenFan
import StarElevenNeighbors

/-!
# A universal point of the link graph

Seven triples on six points use eleven pairs. Five graph triangles
at one point either use all six points or force nine pairs on a
five-set. In the latter case an escaping triple supplies a universal
point. Any universal point lies in at least five of the seven triples.
-/

namespace Stars.Eleven.Light
open Finset

variable {A : Type*} [DecidableEq A] {F G : Finset (Finset A)} {W T : Finset A} {y : A}

/-- With at most one missing pair in W, at least one end of a
present pair in W avoids every missing pair. -/
private theorem clean_end (few : (powersetCard 2 W \ G).card ≤ 1)
    (two : (T ∩ W).card = 2) (hit : T ∩ W ∈ G) :
    ∃ a ∈ T ∩ W, ∀ P ∈ powersetCard 2 W \ G, a ∉ P := by
  by_cases h : (powersetCard 2 W \ G).Nonempty
  · obtain ⟨P, hp⟩ := h
    have size := (mem_powersetCard.mp (mem_sdiff.mp hp).1).2
    have out : ¬ T ∩ W ⊆ P := fun sub =>
      (mem_sdiff.mp hp).2 ((eq_of_subset_of_card_le sub (by omega)) ▸ hit)
    obtain ⟨a, ha, absent⟩ := not_subset.mp out
    exact ⟨a, ha, fun Q hq => (card_le_one.mp few P hp Q hq) ▸ absent⟩
  obtain ⟨a, ha⟩ := card_pos.mp (show 0 < (T ∩ W).card by omega)
  exact ⟨a, ha, fun P hp => (h ⟨P,hp⟩).elim⟩

/-- An exterior triple uses two points of W. At an end of the
shared edge avoiding the missing pair, all five pairs occur. -/
private theorem near_five (size : G.card = 11) (five : W.card = 5)
    (cost : (G \ powersetCard 2 W).card ≤ 2) (three : T.card = 3)
    (out : ¬ T ⊆ W) (cover : powersetCard 2 T ⊆ G) :
    ∃ a, 5 ≤ linkDegree G {a} := by
  have two : (T ∩ W).card = 2 := by
    have sub : powersetCard 2 T \ powersetCard 2 W ⊆ G \ powersetCard 2 W :=
      sdiff_subset_sdiff_left _ cover
    have le := (card_le_card sub).trans cost
    have sum := card_sdiff_add_card_inter (powersetCard 2 T) (powersetCard 2 W)
    rw [← powersetCard_inter, card_powersetCard, card_powersetCard, three,
      show Nat.choose 3 2 = 3 by decide] at sum
    have lt : (T ∩ W).card < T.card :=
      card_lt_card ⟨inter_subset_left, fun h => out (h.trans inter_subset_right)⟩
    have := Nat.choose_ne_zero_iff.mp (show (T ∩ W).card.choose 2 ≠ 0 by omega)
    omega
  have few : (powersetCard 2 W \ G).card ≤ 1 := by
    have a := card_sdiff_add_card_inter G (powersetCard 2 W)
    have b := card_sdiff_add_card_inter (powersetCard 2 W) G
    rw [inter_comm, card_powersetCard, five, show Nat.choose 5 2 = 10 by decide] at b
    omega
  obtain ⟨a, ha, clean⟩ := clean_end few two (cover (mem_powersetCard.mpr ⟨inter_subset_left,two⟩))
  obtain ⟨at', aw⟩ := mem_inter.mp ha
  have large : (T ∪ W).card = 6 := by have := card_union_add_card_inter T W; omega
  have sub : (powersetCard 2 (T ∪ W)).filter ({a} ⊆ ·) ⊆ G.filter ({a} ⊆ ·) := by
    intro P hp
    obtain ⟨mem, inc⟩ := mem_filter.mp hp
    obtain ⟨all, sz⟩ := mem_powersetCard.mp mem
    have ap := singleton_subset_iff.mp inc
    refine mem_filter.mpr ⟨?_, inc⟩
    by_cases pw : P ⊆ W
    · exact by_contra fun miss =>
        clean P (mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨pw,sz⟩, miss⟩) ap
    obtain ⟨b, bp, bw⟩ := not_subset.mp pw
    have bt := (mem_union.mp (all bp)).resolve_right bw
    have ne : a ≠ b := fun e => bw (e ▸ aw)
    have eq : ({a,b} : Finset A) = P := eq_of_subset_of_card_le
      (insert_subset ap (singleton_subset_iff.mpr bp)) (by rw [card_pair ne, sz])
    exact cover (mem_powersetCard.mpr ⟨eq ▸ insert_subset at' (singleton_subset_iff.mpr bt), sz⟩)
  have le := card_le_card sub
  rw [card_filter_powersetCard_subset _ _ _ (singleton_subset_iff.mpr (mem_union_left _ at'))
    (by simp), card_singleton, large] at le
  exact ⟨a, le⟩

variable [Fintype A]

private theorem five_pairs (u : Uniform F 3) (many : F.card = 7) (size : G.card = 11)
    (six : (F.biUnion id).card = 6) (graph : F.biUnion (powersetCard 2) = G) :
    ∃ a, 5 ≤ linkDegree G {a} := by
  have cover (T) (ht : T ∈ F) : powersetCard 2 T ⊆ G :=
    (subset_biUnion_of_mem _ ht).trans graph.subset
  have pairs : Uniform G 2 := by
    intro P hp
    obtain ⟨_, _, h⟩ := mem_biUnion.mp (graph.symm ▸ hp)
    exact (mem_powersetCard.mp h).2
  have rich : F ⊆ cliques G 1 3 := fun T ht =>
    mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, u T ht⟩, cover _ ht⟩
  obtain ⟨y, big⟩ := five_triangles pairs size.le (many.symm.trans_le (card_le_card rich))
  obtain ⟨W, five, cost, rest, _⟩ := fan_bound size.le big
  by_cases eq : W.card = 5
  · have out : ¬ F.biUnion id ⊆ W := fun h => by have := card_le_card h; omega
    rw [biUnion_subset_iff_forall_subset] at out
    push Not at out
    obtain ⟨T, ht, ext⟩ := out
    exact near_five size eq (by omega) (u T ht) ext (cover _ ht)
  refine ⟨y, ?_⟩
  have split := card_filter_add_card_filter_not (s := G) (y ∈ ·)
  simp only [linkDegree, singleton_subset_iff]
  omega

omit [Fintype A] in
/-- Each point other than y survives in the support of the edges
avoiding y. Indeed a triple containing that point still supplies such
an edge, even if the triple itself contains y. -/
private theorem support_away (u : Uniform F 3) (graph : F.biUnion (powersetCard 2) = G)
    (y : A) : (F.biUnion id).erase y ⊆ (G.filter (y ∉ ·)).biUnion id := by
  intro z hz
  obtain ⟨ne, mem⟩ := mem_erase.mp hz
  obtain ⟨T, ht, zt⟩ := mem_biUnion.mp mem
  have sub : ({z} : Finset A) ⊆ T.erase y := singleton_subset_iff.mpr (mem_erase.mpr ⟨ne, zt⟩)
  have fit : 2 ≤ (T.erase y).card := by rw [card_erase_eq_ite, u T ht]; split <;> decide
  obtain ⟨P, zp, pt, two⟩ := exists_subsuperset_card_eq sub (by simp) fit
  have edge : P ∈ G := by
    rw [← graph]
    exact mem_biUnion.mpr ⟨T, ht, mem_powersetCard.mpr ⟨pt.trans (erase_subset _ _), two⟩⟩
  exact mem_biUnion.mpr ⟨P, mem_filter.mpr ⟨edge, fun h => notMem_erase _ _ (pt h)⟩,
    singleton_subset_iff.mp zp⟩

/-- A point seeing all five others is on at least five of the
specified triples, since at most two triangles survive its deletion. -/
theorem twin_fan (u : Uniform F 3) (many : F.card = 7) (size : G.card = 11)
    (six : (F.biUnion id).card = 6) (graph : F.biUnion (powersetCard 2) = G) :
    ∃ y ∈ F.biUnion id, 5 ≤ linkDegree G {y} ∧ 5 ≤ linkDegree F {y} ∧
      ∀ z ∈ F.biUnion id, y ≠ z → ({y,z} : Finset A) ∈ G := by
  obtain ⟨y, high⟩ := five_pairs u many size six graph
  let S := F.biUnion id
  have sub : G ⊆ powersetCard 2 S := by
    rw [← graph]
    intro P hp
    obtain ⟨T, ht, pt⟩ := mem_biUnion.mp hp
    exact powersetCard_mono (subset_biUnion_of_mem id ht) pt
  have ys : y ∈ S := by
    obtain ⟨P, hp⟩ := card_pos.mp (show 0 < linkDegree G {y} by omega)
    obtain ⟨mem, hit⟩ := mem_filter.mp hp
    exact (mem_powersetCard.mp (sub mem)).1 (singleton_subset_iff.mp hit)
  refine ⟨y, ys, high, ?_, ?_⟩
  · let J := G.filter (y ∉ ·)
    have small : J.card ≤ 6 := by
      have split := card_filter_add_card_filter_not (s := G) (y ∈ ·)
      simp only [linkDegree, singleton_subset_iff] at high
      unfold J
      omega
    have edges : Uniform J 2 :=
      fun P hp => (mem_powersetCard.mp (sub (mem_filter.mp hp).1)).2
    have large : 5 ≤ (J.biUnion id).card := by
      have := card_le_card (support_away u graph y)
      rw [card_erase_of_mem ys, six] at this
      exact this
    have away : F.filter (y ∉ ·) ⊆ cliques J 1 3 := by
      intro T ht
      obtain ⟨mem, out⟩ := mem_filter.mp ht
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, u T mem⟩, ?_⟩
      intro P hp
      exact mem_filter.mpr ⟨graph ▸ mem_biUnion.mpr ⟨T, mem, hp⟩,
        fun h => out ((mem_powersetCard.mp hp).1 h)⟩
    have := (card_le_card away).trans (neighbors_bound edges large small).1
    have split := KK.split_card F y
    rw [linkFamily_card] at split
    omega
  intro z hz ne
  have all : G.filter ({y} ⊆ ·) = (powersetCard 2 S).filter ({y} ⊆ ·) := by
    apply eq_of_subset_of_card_le (filter_subset_filter _ sub)
    rw [card_filter_powersetCard_subset _ _ _ (singleton_subset_iff.mpr ys) (by simp),
      card_singleton, show S.card = 6 from six]
    exact high
  apply (show G.filter ({y} ⊆ ·) ⊆ G from filter_subset _ _)
  rw [all]
  exact mem_filter.mpr ⟨mem_powersetCard.mpr
    ⟨insert_subset ys (singleton_subset_iff.mpr hz), card_pair ne⟩,
    singleton_subset_iff.mpr (mem_insert_self ..)⟩

end Stars.Eleven.Light
