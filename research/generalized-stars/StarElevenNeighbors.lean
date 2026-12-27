import StarTenDefs
import StarTenTriangles

/-!
# The triangles on five or more neighbours

Two triangles use at least five edges. If they use exactly five,
their union has four vertices and the sixth edge must leave that union.
Consequently no third triangle fits in the graph.
-/
namespace Stars.Eleven
open Finset

variable {A : Type*} [DecidableEq A] {P Q : Finset A}

private theorem overlap (p : P.card = 3) (q : Q.card = 3) (ne : P ≠ Q) :
    (powersetCard 2 P ∩ powersetCard 2 Q).card ≤ 1 := by
  have low : (P ∩ Q).card ≤ 2 := by
    by_contra! large
    have left := eq_of_subset_of_card_le (inter_subset_left (s₁ := P) (s₂ := Q)) (by omega)
    have right := eq_of_subset_of_card_le (inter_subset_right (s₁ := P) (s₂ := Q)) (by omega)
    exact ne (left.symm.trans right)
  rw [← powersetCard_inter, card_powersetCard]
  exact Nat.choose_le_choose 2 low

/-- On five or more nonisolated vertices a graph with at most six edges
has at most two triangles, and two require all six edges. -/
theorem neighbors_bound [Fintype A] {J : Finset (Finset A)} (u : Uniform J 2)
    (low : 5 ≤ (J.biUnion id).card) (small : J.card ≤ 6) :
    (cliques J 1 3).card ≤ 2 ∧ (2 ≤ (cliques J 1 3).card → J.card = 6) := by
  by_cases many : 1 < (cliques J 1 3).card
  · obtain ⟨P, hp, Q, hq, ne⟩ := one_lt_card.mp many
    have p := cliques_uniform J 1 3 P hp
    have q := cliques_uniform J 1 3 Q hq
    let D := powersetCard 2 P ∪ powersetCard 2 Q
    let U := P ∪ Q
    let K := J.filter (· ⊆ U)
    have dk : D ⊆ K := by
      intro T ht
      rcases mem_union.mp ht with h | h
      · exact mem_filter.mpr ⟨(mem_filter.mp hp).2 h, (mem_powersetCard.mp h).1.trans subset_union_left⟩
      · exact mem_filter.mpr ⟨(mem_filter.mp hq).2 h, (mem_powersetCard.mp h).1.trans subset_union_right⟩
    have kj : K ⊆ J := filter_subset _ _
    have cost : D.card + (powersetCard 2 P ∩ powersetCard 2 Q).card = 6 := by
      unfold D
      rw [card_union_add_card_inter, card_powersetCard, card_powersetCard, p, q]
      decide
    have use : 5 ≤ D.card := by have := overlap p q ne; omega
    -- If all edges lie in U then the triangles have at most one common vertex.
    have exactSize : J.card = 6 ∧ K = D := by
      have le := card_le_card dk
      have up := card_le_card kj
      have either : K.card < J.card ∨ D.card = 6 := by
        by_cases lt : K.card < J.card
        · exact .inl lt
        right
        have all := eq_of_subset_of_card_le kj (by omega)
        have sub : J.biUnion id ⊆ U := by
          rw [← all, biUnion_subset_iff_forall_subset]
          exact fun _ h => (mem_filter.mp h).2
        have size := low.trans (card_le_card sub)
        have count : U.card + (P ∩ Q).card = 6 := by
          unfold U
          rw [card_union_add_card_inter, p, q]
        rw [← powersetCard_inter, card_powersetCard,
          Nat.choose_eq_zero_of_lt (show (P ∩ Q).card < 2 by omega)] at cost
        omega
      exact ⟨by omega, (eq_of_subset_of_card_le dk (by omega)).symm⟩
    refine ⟨?_, fun _ => exactSize.1⟩
    rw [← card_pair ne]
    apply card_le_card
    intro R hr
    have r := cliques_uniform J 1 3 R hr
    have three : (powersetCard 2 R).card = 3 := by rw [card_powersetCard, r]; decide
    have edges : powersetCard 2 R ⊆ J := (mem_filter.mp hr).2
    have common : 2 ≤ (powersetCard 2 R ∩ K).card := by
      have e := card_union_add_card_inter (powersetCard 2 R) K
      have := card_le_card (union_subset edges kj)
      have := card_le_card dk
      omega
    have inU : R ⊆ U := by
      have ku : K ⊆ powersetCard 2 U := fun T ht => mem_powersetCard.mpr
        ⟨(mem_filter.mp ht).2, u T (kj ht)⟩
      have bound := common.trans (card_le_card (inter_subset_inter_left ku))
      rw [← powersetCard_inter, card_powersetCard] at bound
      apply inter_eq_left.mp
      apply eq_of_subset_of_card_le inter_subset_left
      by_contra! lt
      have small' : (R ∩ U).card.choose 2 ≤ 1 :=
        Nat.choose_le_choose 2 (show (R ∩ U).card ≤ 2 by omega)
      omega
    have all : powersetCard 2 R ⊆ K := fun T ht =>
      mem_filter.mpr ⟨edges ht, (mem_powersetCard.mp ht).1.trans inU⟩
    rw [exactSize.2] at all
    by_contra out
    simp only [mem_insert, mem_singleton, not_or] at out
    have sum := card_union_le (powersetCard 2 R ∩ powersetCard 2 P)
      (powersetCard 2 R ∩ powersetCard 2 Q)
    rw [← inter_union_distrib_left, inter_eq_left.mpr all] at sum
    have := overlap r p out.1
    have := overlap r q out.2
    omega
  · omega

variable {F : Finset (Finset A)} {y : A}

/-- An away triple whose three pairs belong to the link at y
extends to a complete four-set with y. -/
private theorem complete_at (u : Uniform F 3)
    (full : (F.filter (y ∉ ·)).biUnion (powersetCard 2) ⊆ linkFamily F {y})
    (hp : P ∈ F.filter (y ∉ ·)) :
    (insert y P).card = 4 ∧ powersetCard 3 (insert y P) ⊆ F := by
  obtain ⟨p, out⟩ := mem_filter.mp hp
  have three := u P p
  refine ⟨by rw [card_insert_of_notMem out, three], ?_⟩
  intro T ht
  obtain ⟨sub, size⟩ := mem_powersetCard.mp ht
  by_cases hy : y ∈ T
  · have pair : T.erase y ∈ powersetCard 2 P := by
      refine mem_powersetCard.mpr ⟨?_, by rw [card_erase_of_mem hy, size]⟩
      intro z hz
      obtain ⟨ne, mem⟩ := mem_erase.mp hz
      exact (mem_insert.mp (sub mem)).resolve_left ne
    obtain ⟨S, hs, eq⟩ := mem_image.mp (full (mem_biUnion.mpr ⟨P, hp, pair⟩))
    obtain ⟨hS, atS⟩ := mem_filter.mp hs
    rw [sdiff_singleton_eq_erase] at eq
    have same : S = T := by
      rw [← insert_erase (singleton_subset_iff.mp atS), eq, insert_erase hy]
    exact same ▸ hS
  have inc : T ⊆ P := fun z hz =>
    (mem_insert.mp (sub hz)).resolve_left (fun eq => hy (eq ▸ hz))
  rwa [eq_of_subset_of_card_le inc (by omega)]

/-- The two away triples give two distinct complete four-sets. -/
theorem two_blocks (u : Uniform F 3) (two : (F.filter (y ∉ ·)).card = 2)
    (full : (F.filter (y ∉ ·)).biUnion (powersetCard 2) ⊆ linkFamily F {y}) :
    ∃ L R : Finset A, L.card = 4 ∧ R.card = 4 ∧ L ≠ R ∧
      powersetCard 3 L ⊆ F ∧ powersetCard 3 R ⊆ F := by
  obtain ⟨P, Q, ne, eq⟩ := card_eq_two.mp two
  have hp : P ∈ F.filter (y ∉ ·) := by simp [eq]
  have hq : Q ∈ F.filter (y ∉ ·) := by simp [eq]
  obtain ⟨p, lp⟩ := complete_at u full hp
  obtain ⟨q, lq⟩ := complete_at u full hq
  refine ⟨insert y P, insert y Q, p, q, ?_, lp, lq⟩
  intro same
  apply ne
  rw [← erase_insert (mem_filter.mp hp).2, same, erase_insert (mem_filter.mp hq).2]

end Stars.Eleven
