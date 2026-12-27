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
such crossings. If four crossings avoid the core, they use every
outside triple through either point of the pair. -/
theorem avoid_saturation (s : Setup E H V) {P : Finset A} (pc : P ⊆ C) (two : P.card = 2)
    (bound : ∀ x ∈ P, (Ten.outside H C x).card ≤ 5) :
    ((Ten.crossing E C).filter fun F => Disjoint F (C \ P)).card ≤ 4 ∧
    (4 ≤ ((Ten.crossing E C).filter fun F => Disjoint F (C \ P)).card →
      ∀ x ∈ P, ∀ T ∈ Ten.outside H C x, Disjoint T (C \ P)) := by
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
  have fit (x : A) (F : Finset A) (hf : F ∈ B) : through x F ⊆ Ten.outside H C x := by
    intro U hU
    obtain ⟨uf, xu⟩ := mem_filter.mp hU
    refine mem_filter.mpr ⟨(mem_filter.mp (s.sub (sub hf))).2 uf,
      singleton_subset_iff.mp xu, ?_⟩
    intro uc
    obtain ⟨inc, three⟩ := mem_powersetCard.mp uf
    have := card_le_card ((subset_inter inc uc).trans (only F hf))
    omega
  rw [inter_eq_left.mpr pc] at cover
  have atMost (x : A) (hx : x ∈ P) : (B.filter fun F => x ∈ F).card ≤ 2 :=
    through_five (fun F hf => s.uniform F (sub hf)) (fun F hf _ => fit x F hf) (bound x hx)
  have total : (∑ _x ∈ P, (2 : ℕ)) = 4 := by simp [two]
  have count := (card_le_card cover).trans card_biUnion_le
  refine ⟨count.trans ((sum_le_sum atMost).trans_eq total), ?_⟩
  intro rich x xp T ht
  change 4 ≤ B.card at rich
  have pair : 1 < (B.filter fun F => x ∈ F).card := by
    by_contra! few
    have := sum_lt_sum atMost ⟨x, xp, by omega⟩
    omega
  obtain ⟨F, hf, G, hg, ne⟩ := one_lt_card.mp pair
  obtain ⟨f, xf⟩ := mem_filter.mp hf
  obtain ⟨g, xg⟩ := mem_filter.mp hg
  have fourF := s.uniform F (sub f)
  have fourG := s.uniform G (sub g)
  have one := (meet_pair fourF fourG ne xf xg).1
  have both := card_union_add_card_inter (through x F) (through x G)
  rw [through_count xf, through_count xg, fourF, fourG,
    show Nat.choose (4-1) 2 = 3 by decide] at both
  have eq := eq_of_subset_of_card_le (union_subset (fit x F f) (fit x G g))
    ((bound x xp).trans (by omega))
  rw [← eq] at ht
  rcases mem_union.mp ht with left | right
  · exact (mem_filter.mp f).2.mono_left (mem_powersetCard.mp (mem_filter.mp left).1).1
  exact (mem_filter.mp g).2.mono_left (mem_powersetCard.mp (mem_filter.mp right).1).1

/-- At most four crossings avoid the core. -/
theorem avoid_bound (s : Setup E H V) {P : Finset A} (pc : P ⊆ C) (two : P.card = 2)
    (bound : ∀ x ∈ P, (Ten.outside H C x).card ≤ 5) :
    ((Ten.crossing E C).filter fun F => Disjoint F (C \ P)).card ≤ 4 :=
  (avoid_saturation s pc two bound).1

end Stars.Eleven
