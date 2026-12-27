import StarElevenBase

/-!
# Crossing four-sets avoiding the core

Three distinct four-sets through a point require at least six different
triples at that point. For a crossing that misses the core, all three
triples through a point of the exceptional pair leave the block.
-/

namespace Stars.Eleven
open Finset

variable {A : Type*} [DecidableEq A] {E H T : Finset (Finset A)} {x : A}

/-- Five available triples through a vertex can support at most two
four-sets through it. -/
theorem through_five (u : Uniform E 4) (fit : ∀ F ∈ E, x ∈ F → through x F ⊆ T)
    (small : T.card ≤ 5) : (E.filter fun F => x ∈ F).card ≤ 2 := by
  by_contra! large
  obtain ⟨S, sub, sz⟩ := exists_subset_card_eq (show 3 ≤ _ from large)
  obtain ⟨F, G, K, fg, fk, gk, rfl⟩ := card_eq_three.mp sz
  have mem (Y) (h : Y ∈ ({F, G, K} : Finset (Finset A))) :
      Y ∈ E ∧ x ∈ Y := mem_filter.mp (sub h)
  obtain ⟨f, xf⟩ := mem F (by simp)
  obtain ⟨g, xg⟩ := mem G (by simp)
  obtain ⟨k, xk⟩ := mem K (by simp)
  have cover := union_subset (union_subset (fit _ f xf) (fit _ g xg)) (fit _ k xk)
  have cap := (card_le_card cover).trans small
  have hfg := (meet_pair (u _ f) (u _ g) fg xf xg).1
  have hfk := (meet_pair (u _ f) (u _ k) fk xf xk).1
  have hgk := (meet_pair (u _ g) (u _ k) gk xg xk).1
  have pair := card_union_add_card_inter (through x F) (through x G)
  have all := card_union_add_card_inter (through x F ∪ through x G) (through x K)
  rw [through_count xf, through_count xg, u _ f, u _ g] at pair
  rw [union_inter_distrib_right, through_count xk, u _ k] at all
  have := card_union_le (through x F ∩ through x K) (through x G ∩ through x K)
  have : ((4 : ℕ) - 1).choose 2 = 3 := by decide
  omega

variable [Fintype A] {V C : Finset A}

/-- Every crossing that misses the core meets the exceptional pair.
At either point of the pair, five outside triples support at most two
such crossings. -/
theorem avoid_bound (s : Setup E H V) {P : Finset A} (pc : P ⊆ C) (two : P.card = 2)
    (bound : ∀ x ∈ P, (Ten.outside H C x).card ≤ 5) :
    ((Ten.crossing E C).filter fun F => Disjoint F (C \ P)).card ≤ 4 := by
  let B := (Ten.crossing E C).filter fun F => Disjoint F (C \ P)
  have sub : B ⊆ E := (filter_subset _ _).trans (filter_subset _ _)
  have only (F : Finset A) (hf : F ∈ B) : F ∩ C ⊆ P := by
    intro y hy
    obtain ⟨yf, yc⟩ := mem_inter.mp hy
    by_contra hn
    exact disjoint_left.mp (mem_filter.mp hf).2 yf (mem_sdiff.mpr ⟨yc, hn⟩)
  have cover : B ⊆ (P ∩ C).biUnion (fun x => B.filter fun F => x ∈ F) := by
    intro F hf
    obtain ⟨x, xf, xc⟩ := not_disjoint_iff.mp (mem_filter.mp (mem_filter.mp hf).1).2.1
    exact mem_biUnion.mpr ⟨x, mem_inter.mpr ⟨only F hf (mem_inter.mpr ⟨xf, xc⟩), xc⟩,
      mem_filter.mpr ⟨hf, xf⟩⟩
  have atMost (x : A) (hx : x ∈ P ∩ C) : (B.filter fun F => x ∈ F).card ≤ 2 := by
    refine through_five (fun F hf => s.uniform F (sub hf)) ?_ (bound x (mem_inter.mp hx).1)
    intro F hf _ U hU
    obtain ⟨uf, xu⟩ := mem_filter.mp hU
    refine mem_filter.mpr ⟨(mem_filter.mp (s.sub (sub hf))).2 uf,
      singleton_subset_iff.mp xu, ?_⟩
    intro uc
    obtain ⟨inc, three⟩ := mem_powersetCard.mp uf
    have := card_le_card ((subset_inter inc uc).trans (only F hf))
    omega
  refine (card_le_card cover).trans ((card_biUnion_le_card_mul _ _ 2 atMost).trans ?_)
  rw [inter_eq_left.mpr pc, two]

end Stars.Eleven
