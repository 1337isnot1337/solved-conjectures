import Conjectures.KaulReinigerGraphPacking.ForestLeaf

/-!
# The classification of equality cases for forests

`forest_classification`: for a forest `H` with `S_b(H) + b ≤ n`, where `b = Δ(G)`, the graphs
`G` and `H` fail to pack exactly in the two families `MatchingException` and `StarException`.
-/

open Finset

namespace KaulReinigerGraphPacking

open SimpleGraph
open scoped Classical

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

lemma topSum_one_le_maxDegree (G : SimpleGraph β) : topSum G 1 ≤ G.maxDegree :=
  topSum_le G fun s hs => by
    refine (sum_le_card_nsmul s _ G.maxDegree fun x _ => G.degree_le_maxDegree x).trans ?_
    rw [smul_eq_mul]
    exact (Nat.mul_le_mul_right _ hs).trans (one_mul _).le

/-- Maximum degree one: the star is spanning. -/
lemma forest_case_one {G : SimpleGraph β} {H : SimpleGraph α}
    (hcard : Fintype.card α = Fintype.card β) (hf : IsDegenerate H 1) (hb : G.maxDegree = 1)
    (hS : topSum H G.maxDegree + G.maxDegree ≤ Fintype.card α) (hn : 0 < Fintype.card α)
    (hno : ¬ Packs G H) : MatchingException G H ∨ StarException G H := by
  set n := Fintype.card α with hnn
  have hne : Nonempty α := Fintype.card_pos_iff.mp hn
  have h5 : n ≤ topSum H 1 + 1 := by
    by_contra h
    refine hno (packs_of_topSum_lt G H hcard 1 hf ?_)
    have := topSum_one_le_maxDegree G
    rw [hb] at this ⊢
    omega
  rw [hb] at hS
  have hn2 : 2 ≤ n := by
    have : Nonempty β := Fintype.card_pos_iff.mp (hcard ▸ hn)
    obtain ⟨p, hp⟩ := G.exists_maximal_degree_vertex
    have := G.degree_lt_card_verts p
    omega
  obtain ⟨c, hc⟩ : ∃ c, n - 1 ≤ H.degree c := by
    by_contra h
    push Not at h
    have : topSum H 1 ≤ n - 2 := topSum_le H fun s hs => by
      refine (sum_le_card_nsmul s _ (n - 2) fun x _ => by have := h x; omega).trans ?_
      rw [smul_eq_mul]
      exact (Nat.mul_le_mul_right _ hs).trans (one_mul _).le
    omega
  have hcn : H.degree c = n - 1 := by
    have := H.degree_lt_card_verts c
    omega
  have hcadj : ∀ x, x ≠ c → H.Adj c x := by
    intro x hx
    have h1 : H.neighborFinset c = univ.erase c := by
      refine eq_of_subset_of_card_le (fun y hy => ?_) ?_
      · rw [mem_neighborFinset] at hy
        exact mem_erase.mpr ⟨hy.ne', mem_univ _⟩
      · rw [card_neighborFinset_eq_degree, card_erase_of_mem (mem_univ _), card_univ]
        omega
    rw [← mem_neighborFinset, h1]
    exact mem_erase.mpr ⟨hx, mem_univ _⟩
  have hothers : ∀ x, x ≠ c → H.degree x = 1 := by
    intro x hx
    rw [← card_neighborFinset_eq_degree, card_eq_one]
    refine ⟨c, eq_singleton_iff_unique_mem.mpr ⟨?_, fun y hy => ?_⟩⟩
    · exact (mem_neighborFinset _ _ _).mpr (hcadj x hx).symm
    rw [mem_neighborFinset] at hy
    by_contra hyc
    exact hf.not_triangle (hcadj x hx) hy (hcadj y hyc)
  have hstar : ∀ x y, H.Adj x y → x = c ∨ y = c := by
    intro x y hxy
    by_contra h
    rw [not_or] at h
    exact hf.not_triangle (hcadj x h.1) hxy (hcadj y h.2)
  -- `G` has no isolated vertex
  have hreg : ∀ p, G.degree p = 1 := by
    intro p
    have h1 := G.degree_le_maxDegree p
    by_contra h
    have h0 : G.degree p = 0 := by omega
    obtain ⟨e⟩ := Fintype.card_eq.mp hcard
    set f := e.trans (Equiv.swap (e c) p) with hf'
    have fc : f c = p := by simp [hf']
    have iso : ∀ q, ¬ G.Adj p q := by
      intro q hq
      have := (G.degree_pos_iff_exists_adj p).mpr ⟨q, hq⟩
      omega
    refine hno ⟨f, fun x y hxy hG => ?_⟩
    rcases hstar x y hxy with rfl | rfl
    · exact iso _ (fc ▸ hG)
    · exact iso _ (fc ▸ hG.symm)
  rcases eq_or_lt_of_le hn2 with h2 | h2
  · -- a single edge in both graphs
    refine Or.inl ⟨fun x => ?_, by omega, Or.inl ?_⟩
    · by_cases hx : x = c
      · subst hx; omega
      · exact hothers x hx
    have : Nonempty β := Fintype.card_pos_iff.mp (hcard ▸ hn)
    obtain ⟨p⟩ := this
    obtain ⟨q, hpq⟩ := (G.degree_pos_iff_exists_adj p).mp (by rw [hreg]; omega)
    refine ⟨{p, q}, ?_, ?_⟩
    · intro a ha a' ha' haa
      simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at ha ha'
      rcases ha with rfl | rfl <;> rcases ha' with rfl | rfl
      exacts [absurd rfl haa, hpq, hpq.symm, absurd rfl haa]
    · rw [card_pair hpq.ne, hb]
  · -- a perfect matching with at least two edges, against a spanning star
    have heven : Even n := by
      rw [hcard, ← card_univ]
      exact even_card_of_matched G univ (fun p _ => hreg p) (fun _ _ _ _ => mem_univ _)
    have h4 : 4 ≤ n := by
      obtain ⟨k, hk⟩ := heven
      omega
    refine Or.inr ⟨⟨fun p => by rw [hreg, hb], fun p q r hpq hqr hpr => ?_⟩, by omega,
      c, by omega, hothers⟩
    have h1 := hreg q
    rw [← card_neighborFinset_eq_degree] at h1
    exact absurd (card_le_one.mp h1.le p ((mem_neighborFinset _ _ _).mpr hpq.symm) r
      ((mem_neighborFinset _ _ _).mpr hqr)) hpr

/-- **The equality classification for forests.** Let `H` be a forest on `n > 0` vertices, `G` a
graph on `n` vertices with maximum degree `b`, and let `S_b(H) + b ≤ n`. Then `G` and `H` do
not pack if and only if `H` is a perfect matching, `n = 2b` and `G` has a clique of order
`b + 1` or `G = K_{b,b}` with `b` odd; or `G` is a disjoint union of at least two cliques of
order `b + 1` and `H` is a star with `n - 2b + 1` leaves together with disjoint edges. -/
theorem forest_classification (G : SimpleGraph β) (H : SimpleGraph α)
    (hcard : Fintype.card α = Fintype.card β) (hH : H.IsAcyclic)
    (hS : topSum H G.maxDegree + G.maxDegree ≤ Fintype.card α) (hn : 0 < Fintype.card α) :
    ¬ Packs G H ↔ MatchingException G H ∨ StarException G H := by
  refine ⟨fun hno => ?_, fun h => h.elim MatchingException.not_packs
    (StarException.not_packs hcard)⟩
  set b := G.maxDegree with hb
  set n := Fintype.card α with hnn
  have hf := isDegenerate_one_of_isAcyclic hH
  rcases Nat.lt_or_ge b 2 with hb2 | hb2
  · rcases Nat.lt_or_ge b 1 with hb0 | hb1
    · exfalso
      obtain ⟨f⟩ := Fintype.card_eq.mp hcard
      refine hno ⟨f, fun x y _ hG => ?_⟩
      have h1 := (G.degree_pos_iff_exists_adj (f x)).mpr ⟨_, hG⟩
      have h2 := G.degree_le_maxDegree (f x)
      omega
    exact forest_case_one hcard hf (by omega) hS hn hno
  obtain ⟨H', hle, hno', hmin⟩ := exists_minimal hno
  have hf' := hf.anti hle
  have hS' : topSum H' b + b = n := by
    refine le_antisymm ((Nat.add_le_add_right (topSum_mono hle b) b).trans hS) ?_
    by_contra h
    refine hno' (packs_of_topSum_lt G H' hcard 1 hf' ?_)
    have := topSum_one_le_maxDegree G
    rw [← hb] at this ⊢
    omega
  -- it remains to see that `H' = H`
  suffices hex : MatchingException G H' ∨
      (IsCliqueUnion G b ∧ 2 * (b + 1) ≤ n ∧ ∃ c, H'.degree c = n - 2 * b + 1 ∧
        ∀ x, x ≠ c → H'.degree x = 1) by
    have hall : ∀ x, 1 ≤ H'.degree x ∧
        ∃ c, 1 ≤ H'.degree c ∧ (x = c ∨ 2 ≤ b) ∧ ∀ y, y ≠ c → H'.degree y = 1 := by
      intro x
      rcases hex with ⟨h1, _, _⟩ | ⟨_, _, c, hc, hothers⟩
      · exact ⟨(h1 x).ge, x, (h1 x).ge, Or.inl rfl, fun y _ => h1 y⟩
      · refine ⟨?_, c, by omega, Or.inr hb2, hothers⟩
        by_cases hx : x = c
        · subst hx; omega
        · exact (hothers x hx).ge
    have heq : H' = H := by
      refine le_antisymm hle fun x y hxy => ?_
      have hdeg : H.degree x ≤ H'.degree x := by
        by_contra hlt
        obtain ⟨_, c, hc1, hxc, hothers⟩ := hall x
        have hbn : b ≤ Fintype.card α := by omega
        obtain ⟨s, _, _, hxs, hsum, _⟩ :=
          topSum_of_one_big H' c hothers hc1 (b := b) (by omega) hbn hxc
        have h1 : ∑ z ∈ s, H'.degree z < ∑ z ∈ s, H.degree z :=
          sum_lt_sum (fun z _ => degree_mono hle z) ⟨x, hxs, by omega⟩
        have h2 := le_topSum H (s := s) (k := b) (by omega)
        omega
      have h1 : H'.neighborFinset x = H.neighborFinset x := by
        refine eq_of_subset_of_card_le (fun z hz => ?_) ?_
        · rw [mem_neighborFinset] at hz ⊢
          exact hle hz
        · rwa [card_neighborFinset_eq_degree, card_neighborFinset_eq_degree]
      rw [← mem_neighborFinset, h1, mem_neighborFinset]
      exact hxy
    subst heq
    rcases hex with h | ⟨h1, h2, h3⟩
    · exact Or.inl h
    · exact Or.inr ⟨h1, h2, h3⟩
  have hsupp : n < (univ.filter (fun x => 1 ≤ H'.degree x)).card + b := by
    by_contra h
    refine hno' (packs_outside (d := 1) (b := b) hcard hf' G.degree_le_maxDegree ∅ ∅ rfl
      (by simp) (by simp) (univ.filter (fun x => 1 ≤ H'.degree x)) (disjoint_empty_left _)
      (fun x _ y _ hxy => ?_) (by rw [compl_empty, card_univ]; omega))
    exact mem_filter.mpr ⟨mem_univ _, (H'.degree_pos_iff_exists_adj x).mpr ⟨y, hxy⟩⟩
  by_cases hdeg : ∀ x, H'.degree x ≤ 1
  · exact Or.inl (matching_case hcard hdeg (by omega) hS'.le hno')
  push Not at hdeg
  obtain ⟨x, hx⟩ := hdeg
  -- a leaf whose neighbour is not a leaf
  obtain ⟨u, v, huv, hu1, hv2⟩ : ∃ u v, H'.Adj u v ∧ H'.degree u = 1 ∧ 2 ≤ H'.degree v := by
    by_contra h
    push Not at h
    refine hf'.no_core (univ.filter (fun y => 2 ≤ H'.degree y))
      ⟨x, mem_filter.mpr ⟨mem_univ _, hx⟩⟩ fun y hy => ?_
    have hy2 := (mem_filter.mp hy).2
    have nb : ∀ z, H'.Adj y z → z ∈ univ.filter (fun y => 2 ≤ H'.degree y) := by
      intro z hyz
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      have h1 := (H'.degree_pos_iff_exists_adj z).mpr ⟨y, hyz.symm⟩
      by_contra h2
      have := h z y hyz.symm (by omega)
      omega
    rw [← card_neighborFinset_eq_degree] at hy2
    obtain ⟨a, ha, a', ha', haa⟩ := one_lt_card.mp hy2
    rw [mem_neighborFinset] at ha ha'
    exact ⟨a, nb a ha, a', nb a' ha', ha, ha', haa⟩
  exact Or.inr (core hcard hf' hb2 hS' hsupp hno' huv hu1 hv2 (hmin u v huv))

end

end KaulReinigerGraphPacking
