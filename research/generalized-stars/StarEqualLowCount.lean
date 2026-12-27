import StarEqualLight

/-!
# Counting triples from a point with only low neighbours

A point missed by the high points lies in at least as many cliques as
there are low points. This forces six low points and fifteen host triples
on them. The remaining triples must supply forty-four high incidences.
-/

namespace Stars.Eleven.Light.Low
open Finset

variable {A : Type*} [DecidableEq A] {E H : Finset (Finset A)}
    {V B : Finset A} {p : A}

/-- Count incidences after separating a single low point. -/
private theorem low_degrees (s : Setup E H V) (ten : V.card = 10) (count : E.card = 16)
    (sub : B ⊆ V) (high : ∀ x ∈ B, linkDegree E {x} = 7)
    (low : ∀ x ∈ V \ B, linkDegree E {x} ≤ 6) :
    ∀ p ∈ V \ B, (V \ B).card ≤ linkDegree E {p} := by
  intro p hp
  have total := degree_sum s.uniform s.inside
  rw [← sum_sdiff sub, sum_congr (s₁ := B) rfl high, sum_const, smul_eq_mul, count,
    ← sum_erase_add _ _ hp] at total
  have bound := sum_le_sum (s := (V \ B).erase p) (fun x hx => low x (mem_of_mem_erase hx))
  rw [sum_const, smul_eq_mul, card_erase_of_mem hp] at bound
  have size := card_sdiff_of_subset sub
  have pos := card_pos.mpr (show (V \ B).Nonempty from ⟨p, hp⟩)
  omega

/-- If the cliques at p use only low points, there must be six such
points, all of clique degree six. -/
theorem six_low (s : Setup E H V) (ten : V.card = 10) (count : E.card = 16)
    (sub : B ⊆ V) (high : ∀ x ∈ B, linkDegree E {x} = 7)
    (low : ∀ x ∈ V \ B, linkDegree E {x} ≤ 6)
    (hp : p ∈ V \ B) (miss : nbr E p ⊆ V \ B) :
    B.card = 4 ∧ ∀ x ∈ V \ B, linkDegree E {x} = 6 := by
  have lower := low_degrees s ten count sub high low
  have inc : linkFamily E {p} ⊆ powersetCard 3 ((V \ B).erase p) := by
    intro T ht
    have inside : T ⊆ nbr E p := subset_biUnion_of_mem id ht
    exact mem_powersetCard.mpr ⟨subset_erase.mpr ⟨inside.trans miss,
      fun h => (mem_nbr.mp (inside h)).1 rfl⟩, KK.link_uniform s.uniform p T ht⟩
  have fit := card_le_card inc
  rw [linkFamily_card, card_powersetCard, card_erase_of_mem hp] at fit
  have six : (V \ B).card = 6 := by
    have pos := card_pos.mpr (show (V \ B).Nonempty from ⟨p, hp⟩)
    have many := lower p hp
    have cap := low p hp
    by_contra bad
    have test : ∀ n : Fin 6, (n.val - 1).choose 3 < n.val ∨ n.val = 0 := by decide
    have h := test ⟨(V \ B).card, by omega⟩
    dsimp only at h
    omega
  have size := card_sdiff_of_subset sub
  exact ⟨by omega, fun x hx => le_antisymm (low x hx) (six ▸ lower x hx)⟩

/-- Nine triples through p and six distinct opposite triples avoid B. -/
theorem fifteen_low (s : Setup E H V) (hp : p ∈ V \ B)
    (miss : nbr E p ⊆ V \ B) (degree : linkDegree E {p} = 6) :
    15 ≤ (H.filter fun T => Disjoint T B).card := by
  obtain ⟨u, graph⟩ := setup_graph s p
  have rich : 6 ≤ (linkFamily E {p}).card := by rw [linkFamily_card, degree]
  have need : 9 ≤ (linkFamily H {p}).card := by
    rw [← graph]
    exact Ten.two_more (t := 4) u (by decide) rich
  rw [linkFamily_card] at need
  let F := H.filter ({p} ⊆ ·)
  have opp (T) (ht : T ∈ linkFamily E {p}) : T ⊆ nbr E p ∧ T ∈ H := by
    refine ⟨subset_biUnion_of_mem id ht, ?_⟩
    have three := u T ht
    obtain ⟨Y, hy, rfl⟩ := mem_image.mp ht
    rw [s.shadow]
    exact mem_biUnion.mpr ⟨Y, (mem_filter.mp hy).1, mem_powersetCard.mpr ⟨sdiff_subset, three⟩⟩
  have dis : Disjoint F (linkFamily E {p}) := by
    refine disjoint_left.mpr fun T hf ht => ?_
    have pt := singleton_subset_iff.mp (mem_filter.mp hf).2
    exact (mem_nbr.mp ((opp T ht).1 pt)).1 rfl
  have inc : F ∪ linkFamily E {p} ⊆ H.filter (fun T => Disjoint T B) := by
    intro T ht
    have hit : T ∈ H ∧ T ⊆ V \ B := by
      rcases mem_union.mp ht with h | h
      · obtain ⟨mem, pt⟩ := mem_filter.mp h
        exact ⟨mem, (s.host_nbr mem (singleton_subset_iff.mp pt)).trans (insert_subset hp miss)⟩
      exact ⟨(opp T h).2, (opp T h).1.trans miss⟩
    exact mem_filter.mpr ⟨hit.1, (subset_sdiff.mp hit.2).2⟩
  have size := card_le_card inc
  rw [card_union_of_disjoint dis, linkFamily_card, degree] at size
  change 9 ≤ F.card at need
  omega

/-- Count a triple with no high point twice, one with a single high
point once, and allow one extra incidence for each all-high triple. -/
theorem few_single (s : Setup E H V) (ten : V.card = 10)
    (four : B.card = 4) (full : ∀ x ∈ B, linkDegree H {x} = 11)
    (avoid : 15 ≤ (H.filter fun T => Disjoint T B).card) :
    (H.filter fun T => (T ∩ B).card = 1).card ≤ 2 := by
  have bound := sum_le_sum (s := V) (fun x _ => s.cap x)
  rw [degree_sum s.host_uniform s.host_inside, sum_const, ten, smul_eq_mul] at bound
  have inc : (∑ T ∈ H, (T ∩ B).card) = 44 := by
    have eq : (∑ x ∈ B, linkDegree H {x}) = ∑ T ∈ H, (T ∩ B).card := by
      simp only [linkDegree, card_filter, singleton_subset_iff]
      rw [sum_comm]
      simp only [← card_filter, filter_mem_eq_inter, inter_comm B]
    rw [← eq, sum_congr rfl full, sum_const, four, smul_eq_mul]
  have few : (H.filter (· ⊆ B)).card ≤ 4 := by
    have sub : H.filter (· ⊆ B) ⊆ powersetCard 3 B := fun T h =>
      mem_powersetCard.mpr ⟨(mem_filter.mp h).2, s.host_uniform T (mem_filter.mp h).1⟩
    exact (card_le_card sub).trans (by rw [card_powersetCard, four]; decide)
  have cost (T) (ht : T ∈ H) :
      (T ∩ B).card + (if (T ∩ B).card = 1 then 1 else 0) +
        2 * (if Disjoint T B then 1 else 0) ≤ 2 + (if T ⊆ B then 1 else 0) := by
    have sz := s.host_uniform T ht
    have upper := card_le_card (show T ∩ B ⊆ T from inter_subset_left)
    have inside (h : 3 ≤ (T ∩ B).card) : T ⊆ B :=
      inter_eq_left.mp (eq_of_subset_of_card_le inter_subset_left (by omega))
    by_cases dis : Disjoint T B
    · rw [ite_eq_left dis, disjoint_iff_inter_eq_empty.mp dis, card_empty]
      rw [ite_eq_right (show ¬(0 : ℕ) = 1 by decide)]
      exact Nat.le_add_right 2 _
    rw [ite_eq_right dis]
    by_cases sub : T ⊆ B
    · rw [ite_eq_left sub, inter_eq_left.mpr sub, sz]
      decide
    have strict : (T ∩ B).card < 3 := lt_of_not_ge (fun h => sub (inside h))
    rw [ite_eq_right sub]
    split_ifs <;> omega
  have total := sum_le_sum cost
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, inc, ← card_filter,
    ← card_filter, ← card_filter, sum_const, smul_eq_mul] at total
  omega

end Stars.Eleven.Light.Low
