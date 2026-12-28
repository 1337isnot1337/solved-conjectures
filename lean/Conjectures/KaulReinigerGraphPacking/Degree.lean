import Conjectures.KaulReinigerGraphPacking.ForestClass

/-!
# Extremal pairs in the degree-sum packing theorem

`degree_sum_classification`: if `H` is `d`-degenerate and `S_b(H) + S_d(G) ≤ n`, where
`b = Δ(G)`, then `G` and `H` fail to pack exactly in the families `MatchingSideException` and
`ForestSideException`.
-/

open Finset

namespace KaulReinigerGraphPacking

open SimpleGraph
open scoped Classical

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-! ## The exceptional families -/

/-- `G` is a perfect matching, `1 ≤ d ≤ n/2`, `Δ(H) = n - d`, and `H` contains `K_{d,n-d}`
with both parts odd, or a `d`-clique with at least `n - 2d + 1` common neighbours. -/
def MatchingSideException (G : SimpleGraph β) (H : SimpleGraph α) (d : ℕ) : Prop :=
  (∀ p, G.degree p = 1) ∧ 1 ≤ d ∧ 2 * d ≤ Fintype.card α ∧
    H.maxDegree = Fintype.card α - d ∧
    ((∃ X : Finset α, X.card = d ∧ Odd d ∧ Odd (Fintype.card α - d) ∧
        ∀ x ∈ X, ∀ y ∉ X, H.Adj x y) ∨
      ∃ X Y : Finset α, X.card = d ∧ (∀ x ∈ X, ∀ x' ∈ X, x ≠ x' → H.Adj x x') ∧
        Disjoint X Y ∧ Y.card = Fintype.card α - 2 * d + 1 ∧ ∀ x ∈ X, ∀ y ∈ Y, H.Adj x y)

/-- `d = 1`, `Δ(G) ≥ 2`, and one of the two exceptional families for forests. -/
def ForestSideException (G : SimpleGraph β) (H : SimpleGraph α) (d : ℕ) : Prop :=
  d = 1 ∧ 2 ≤ G.maxDegree ∧ (MatchingException G H ∨ StarException G H)

lemma Packs.symm {G : SimpleGraph β} {H : SimpleGraph α} (h : Packs G H) : Packs H G := by
  obtain ⟨f, hf⟩ := h
  refine ⟨f.symm, fun x y hG hH => hf (f.symm x) (f.symm y) hH ?_⟩
  simpa using hG

lemma MatchingSideException.not_packs {G : SimpleGraph β} {H : SimpleGraph α} {d : ℕ}
    (h : MatchingSideException G H d) : ¬ Packs G H := by
  obtain ⟨h1, hd1, h2d, _, h⟩ := h
  rintro ⟨f, hf⟩
  rcases h with ⟨X, hX, hodd, _, hc⟩ | ⟨X, Y, hX, hcl, hXY, hY, hc⟩
  · have h2 := even_card_of_matched G (X.map f.toEmbedding) (fun p _ => h1 p)
      (fun p hp q hpq => by
        rw [mem_map_equiv] at hp ⊢
        by_contra hq
        exact hf _ _ (hc _ hp _ hq) (by simpa using hpq))
    rw [card_map, hX] at h2
    exact Nat.not_even_iff_odd.mpr hodd h2
  · have ex : ∀ x : α, ∃ z : α, G.Adj (f x) (f z) := fun x => by
      obtain ⟨q, hq⟩ := (G.degree_pos_iff_exists_adj (f x)).mp (by rw [h1]; omega)
      exact ⟨f.symm q, by simpa using hq⟩
    choose m hm using ex
    have hinj : Set.InjOn m X := by
      intro a _ a' _ e
      have h3 := h1 (f (m a))
      rw [← card_neighborFinset_eq_degree] at h3
      exact f.injective (card_le_one.mp h3.le _ ((mem_neighborFinset _ _ _).mpr (hm a).symm) _
        ((mem_neighborFinset _ _ _).mpr (e ▸ (hm a').symm)))
    have h4 : X.card ≤ (univ \ (X ∪ Y)).card := by
      refine card_le_card_of_injOn m (fun x hx => ?_) hinj
      rw [mem_coe, mem_sdiff, mem_union, not_or]
      refine ⟨mem_univ _, fun h => ?_, fun h => ?_⟩
      · by_cases e : x = m x
        · exact G.irrefl (e ▸ hm x : G.Adj (f (m x)) (f (m x)))
        · exact hf _ _ (hcl x hx _ h e) (hm x)
      · exact hf _ _ (hc x hx _ h) (hm x)
    have h5 := card_sdiff_add_card_eq_card (subset_univ (X ∪ Y))
    rw [card_union_of_disjoint hXY, card_univ] at h5
    omega

lemma ForestSideException.not_packs {G : SimpleGraph β} {H : SimpleGraph α} {d : ℕ}
    (hcard : Fintype.card α = Fintype.card β) (h : ForestSideException G H d) :
    ¬ Packs G H :=
  h.2.2.elim MatchingException.not_packs (StarException.not_packs hcard)

/-! ## Supports -/

/-- Placing few labels: at most `S_d(G)` positions are forbidden by the labels already
placed. -/
lemma greedy_short {G : SimpleGraph β} {H : SimpleGraph α} {d : ℕ}
    (hcard : Fintype.card α = Fintype.card β) (hd : IsDegenerate H d) (M : Finset α)
    (hM : M.card + topSum G d ≤ Fintype.card β) : ∃ g : α → β, PartialPack G H M g := by
  rcases isEmpty_or_nonempty β with hβ | hβ
  · have : IsEmpty α := Fintype.card_eq_zero_iff.mp (hcard.trans Fintype.card_eq_zero)
    exact ⟨fun x => isEmptyElim x, by simp [eq_empty_of_isEmpty M, PartialPack]⟩
  obtain ⟨g, h, _, _⟩ := greedy G H univ ∅ (fun _ => Classical.arbitrary β)
    (PartialPack.empty _ _ _) M (disjoint_empty_left _) (fun r hr hne => by
      obtain ⟨x, hx, hdeg⟩ := hd r hne
      refine ⟨x, hx, fun g' hg' _ _ => exists_free G H univ _ g' x ?_⟩
      rw [empty_union] at hg' ⊢
      have h1 : (r.erase x).filter (H.Adj x) ⊆ r.filter (H.Adj x) :=
        filter_subset_filter _ (erase_subset _ _)
      have h2 : ∑ y ∈ (r.erase x).filter (H.Adj x), G.degree (g' y) ≤ topSum G d := by
        rw [← sum_image (g := g') (f := fun p => G.degree p)]
        · exact le_topSum G (card_image_le.trans ((card_le_card h1).trans hdeg))
        · exact fun a ha b hb e => hg'.1 (mem_filter.mp ha).1 (mem_filter.mp hb).1 e
      have h3 := card_erase_add_one hx
      have h4 := card_le_card hr
      rw [card_univ]
      omega)
  exact ⟨g, by simpa using h⟩

/-- If `G` and `H` do not pack, `G` has more than `S_d(G)` non-isolated vertices. -/
lemma support_target {G : SimpleGraph β} {H : SimpleGraph α} {d : ℕ}
    (hcard : Fintype.card α = Fintype.card β)
    (hS : topSum H G.maxDegree + topSum G d ≤ Fintype.card α) (hno : ¬ Packs G H) :
    topSum G d < (univ.filter (fun p => 0 < G.degree p)).card := by
  by_contra h
  set N := univ.filter (fun p => 0 < G.degree p) with hN
  obtain ⟨g, hg⟩ := greedy_short (G := H) (H := G) (d := G.maxDegree) hcard.symm
    (isDegenerate_maxDegree G) N (by omega)
  have mem : ∀ p q, G.Adj p q → p ∈ N := fun p q hpq =>
    mem_filter.mpr ⟨mem_univ _, (G.degree_pos_iff_exists_adj p).mpr ⟨q, hpq⟩⟩
  obtain ⟨f, hf, _⟩ := hg.extend hcard.symm fun p q hpq => ⟨mem p q hpq, mem q p hpq.symm⟩
  exact hno (Packs.symm ⟨f, hf⟩)

/-- If `G` and `H` do not pack, `H` has more than `S_b(H)` non-isolated vertices. -/
lemma support_source {G : SimpleGraph β} {H : SimpleGraph α} {d : ℕ}
    (hcard : Fintype.card α = Fintype.card β) (hd : IsDegenerate H d)
    (hS : topSum H G.maxDegree + topSum G d ≤ Fintype.card α) (hno : ¬ Packs G H) :
    topSum H G.maxDegree < (univ.filter (fun x => 0 < H.degree x)).card := by
  by_contra h
  set N := univ.filter (fun x => 0 < H.degree x) with hN
  obtain ⟨g, hg⟩ := greedy_short (G := G) hcard hd N (by omega)
  have mem : ∀ x y, H.Adj x y → x ∈ N := fun x y hxy =>
    mem_filter.mpr ⟨mem_univ _, (H.degree_pos_iff_exists_adj x).mpr ⟨y, hxy⟩⟩
  obtain ⟨f, hf, _⟩ := hg.extend hcard fun x y hxy => ⟨mem x y hxy, mem y x hxy.symm⟩
  exact hno ⟨f, hf⟩

/-- A graph with more than `S_k` non-isolated vertices has more than `k` of them. -/
lemma lt_support {J : SimpleGraph α} {k : ℕ}
    (h : topSum J k < (univ.filter (fun x => 0 < J.degree x)).card) :
    k < (univ.filter (fun x => 0 < J.degree x)).card := by
  by_contra hk
  have h1 := le_topSum J (s := univ.filter (fun x => 0 < J.degree x)) (k := k) (by omega)
  have h2 : (univ.filter (fun x => 0 < J.degree x)).card
      ≤ ∑ x ∈ univ.filter (fun x => 0 < J.degree x), J.degree x := by
    rw [card_eq_sum_ones]
    exact sum_le_sum fun x hx => (mem_filter.mp hx).2
  omega

/-- A set of `k` vertices attaining `S_k`, when more than `k` vertices are non-isolated,
consists of non-isolated vertices and dominates all other degrees. -/
lemma max_set {J : SimpleGraph α} {s : Finset α}
    (hsupp : s.card < (univ.filter (fun x => 0 < J.degree x)).card)
    (h : topSum J s.card ≤ ∑ x ∈ s, J.degree x) :
    (∀ t ∈ s, 0 < J.degree t) ∧ ∀ x ∉ s, ∀ t ∈ s, J.degree x ≤ J.degree t := by
  have hmax : ∀ x ∉ s, ∀ t ∈ s, J.degree x ≤ J.degree t := by
    intro x hx t ht
    by_contra hc
    have hxe : x ∉ s.erase t := fun h => hx (mem_of_mem_erase h)
    have h2 := le_topSum J (s := insert x (s.erase t)) (k := s.card) (by
      rw [card_insert_of_notMem hxe, card_erase_add_one ht])
    rw [sum_insert hxe] at h2
    have h3 := sum_erase_add _ (fun y => J.degree y) ht
    omega
  refine ⟨fun t ht => ?_, hmax⟩
  obtain ⟨x, hx, hxs⟩ := exists_mem_notMem_of_card_lt_card hsupp
  exact lt_of_lt_of_le (mem_filter.mp hx).2 (hmax x hxs t ht)

/-! ## The case of a matching on the side of `G` -/

lemma matching_side {G : SimpleGraph β} {H : SimpleGraph α} {d : ℕ}
    (hcard : Fintype.card α = Fintype.card β) (hb : G.maxDegree = 1) (hd : IsDegenerate H d)
    (hS : topSum H G.maxDegree + topSum G d ≤ Fintype.card α) (hno : ¬ Packs G H) :
    MatchingSideException G H d := by
  set n := Fintype.card α with hn
  have hG1 : ∀ p, G.degree p ≤ 1 := fun p => hb ▸ G.degree_le_maxDegree p
  set N := univ.filter (fun p => 0 < G.degree p) with hN
  have hsG := support_target hcard hS hno
  have hsH := support_source hcard hd hS hno
  rw [← hN] at hsG
  have hdN : d < N.card := lt_support hsG
  have hsum : ∀ s ⊆ N, ∑ p ∈ s, G.degree p = s.card := fun s hs => by
    rw [card_eq_sum_ones]
    refine sum_congr rfl fun p hp => ?_
    have := (mem_filter.mp (hs hp)).2
    have := hG1 p
    omega
  have hSd : topSum G d = d := by
    refine le_antisymm (topSum_le G fun s hs => ?_) ?_
    · refine (sum_le_card_nsmul s _ 1 fun p _ => hG1 p).trans ?_
      rw [smul_eq_mul, mul_one]
      exact hs
    · obtain ⟨s, hs, hsc⟩ := exists_subset_card_eq hdN.le
      exact (le_of_eq (hsc.symm.trans (hsum s hs).symm)).trans (le_topSum G hsc.le)
  have hNsum : ∑ p, G.degree p = N.card := by
    rw [← hsum N subset_rfl]
    refine (sum_subset (subset_univ _) fun p _ hp => ?_).symm
    by_contra h
    exact hp (mem_filter.mpr ⟨mem_univ _, Nat.pos_of_ne_zero h⟩)
  set m := G.edgeFinset.card with hm
  have h2m : 2 * m = N.card := by
    rw [← hNsum]; exact (G.sum_degrees_eq_twice_card_edges).symm
  have h2mn : 2 * m ≤ n := by rw [h2m, hcard]; exact card_le_univ _
  -- `H` has maximum degree at most `n - d`
  have hDelta : topSum H 1 = H.maxDegree := by
    refine le_antisymm ?_ ?_
    · refine topSum_le H fun s hs => ?_
      refine (sum_le_card_nsmul s _ H.maxDegree fun x _ => H.degree_le_maxDegree x).trans ?_
      rw [smul_eq_mul]
      exact (Nat.mul_le_mul_right _ hs).trans (one_mul _).le
    · have hne : Nonempty α := by
        have : 0 < n := by omega
        exact Fintype.card_pos_iff.mp this
      obtain ⟨x, hx⟩ := H.exists_maximal_degree_vertex
      rw [hx]
      exact (sum_singleton (fun y => H.degree y) x).symm.le.trans
        (le_topSum H (card_singleton x).le)
  rw [hb, hDelta, hSd] at hS
  obtain ⟨A, hA⟩ := barrier_of_not_packs (G := H) (H := G) hcard.symm hG1
    (fun h => hno h.symm) m (G.sum_degrees_eq_twice_card_edges).symm
  set J := univ \ A with hJ
  set s := A.card with hs
  set comps := GeneralPositionNordhausGaddum.comps Hᶜ J with hcomps
  have hJs : J.card + s = n := card_sdiff_add_card_eq_card (subset_univ A)
  have hoddle : (GeneralPositionNordhausGaddum.oddComps Hᶜ J).card ≤ comps.card :=
    card_le_card (filter_subset _ _)
  have hsumc : ∑ K ∈ comps, K.card = J.card := GeneralPositionNordhausGaddum.sum_card_comps J
  have hpos : ∀ K ∈ comps, 1 ≤ K.card := fun K hK =>
    card_pos.mpr (GeneralPositionNordhausGaddum.comps_nonempty hK)
  have hk : s + n + 2 ≤ comps.card + 2 * m := by rw [← hn] at hA; omega
  obtain ⟨K1, hK1, hmin1⟩ := comps.exists_min_image card (card_pos.mp (by omega))
  obtain ⟨K2, hK2, hmax2⟩ := (comps.erase K1).exists_max_image card (card_pos.mp (by
    rw [card_erase_of_mem hK1]; omega))
  obtain ⟨hne21, hK2c⟩ := mem_erase.mp hK2
  have hmax : ∀ K ∈ comps, K.card ≤ K2.card := by
    intro K hK
    by_cases e : K = K1
    · exact e ▸ hmin1 K2 hK2c
    · exact hmax2 K (mem_erase.mpr ⟨e, hK⟩)
  have cross : ∀ K ∈ comps, ∀ x ∈ K, ∀ y ∈ J, y ∉ K → H.Adj x y := by
    intro K hK x hx y hy hyK
    by_contra hH
    exact hyK (GeneralPositionNordhausGaddum.comps_closed hK hx hy
      ⟨fun e => hyK (e ▸ hx), hH⟩)
  have compJ : ∀ K ∈ comps, K ⊆ J := fun K hK => GeneralPositionNordhausGaddum.comps_subset hK
  have deg_ge : ∀ K ∈ comps, ∀ x ∈ K, J.card ≤ (J.filter (H.Adj x)).card + K.card := by
    intro K hK x hx
    have h1 : J \ K ⊆ J.filter (H.Adj x) := fun y hy => by
      obtain ⟨hyJ, hyK⟩ := mem_sdiff.mp hy
      exact mem_filter.mpr ⟨hyJ, cross K hK x hx y hyJ hyK⟩
    have h2 := card_sdiff_add_card_eq_card (compJ K hK)
    have h3 := card_le_card h1
    omega
  obtain ⟨x1, hx1⟩ := GeneralPositionNordhausGaddum.comps_nonempty hK1
  have hD1 : J.card ≤ H.maxDegree + K1.card := by
    refine (deg_ge K1 hK1 x1 hx1).trans (Nat.add_le_add_right ?_ _)
    refine le_trans (card_le_card fun y hy => ?_) (H.degree_le_maxDegree x1)
    exact (mem_neighborFinset _ _ _).mpr (mem_filter.mp hy).2
  have hD2 : J.card ≤ d + K2.card := by
    obtain ⟨x, hx, hxd⟩ := hd J ⟨x1, compJ K1 hK1 hx1⟩
    have hx' : x ∈ comps.biUnion id := by
      have h1 : comps.biUnion id = J := by
        refine eq_of_subset_of_card_le (fun y hy => ?_) ?_
        · obtain ⟨K, hK, hyK⟩ := mem_biUnion.mp hy
          exact compJ K hK hyK
        · rw [card_biUnion (s := comps) (t := id) fun K hK K' hK' hne =>
            GeneralPositionNordhausGaddum.comps_disjoint hK hK' hne]
          exact hsumc.ge
      rwa [h1]
    obtain ⟨K, hK, hxK⟩ := mem_biUnion.mp hx'
    have := deg_ge K hK x hxK
    have := hmax K hK
    omega
  have hsplit : ∑ K ∈ (comps.erase K1).erase K2, K.card + K2.card + K1.card = J.card := by
    rw [sum_erase_add _ _ hK2, sum_erase_add _ _ hK1, hsumc]
  have hrestc : ((comps.erase K1).erase K2).card + 2 = comps.card := by
    have h1 := card_erase_add_one hK1
    have h2 := card_erase_add_one hK2
    omega
  have hrpos : ((comps.erase K1).erase K2).card
      ≤ ∑ K ∈ (comps.erase K1).erase K2, K.card := by
    rw [card_eq_sum_ones]
    exact sum_le_sum fun K hK => hpos K (mem_of_mem_erase (mem_of_mem_erase hK))
  have e1 : n = 2 * m := by omega
  have e2 : comps.card = s + 2 := by omega
  have e3 : ∑ K ∈ (comps.erase K1).erase K2, K.card = s := by omega
  have e4 : H.maxDegree + K1.card = J.card := by omega
  have e5 : d + K2.card = J.card := by omega
  have e6 : H.maxDegree + d = n := by omega
  have hodd : ∀ K ∈ comps, Odd K.card := by
    have h1 : GeneralPositionNordhausGaddum.oddComps Hᶜ J = comps := by
      refine eq_of_subset_of_card_le (filter_subset _ _) ?_
      rw [← hn] at hA
      omega
    intro K hK
    rw [← h1] at hK
    exact (mem_filter.mp hK).2
  have hGreg : ∀ p, G.degree p = 1 := by
    intro p
    have hNu : N = univ := eq_of_subset_of_card_le (subset_univ _) (by
      rw [card_univ, ← hcard]; omega)
    have : p ∈ N := hNu ▸ mem_univ p
    have := (mem_filter.mp this).2
    have := hG1 p
    omega
  have hK12 := hmin1 K2 hK2c
  have hK1pos := hpos K1 hK1
  have hd1 : 1 ≤ d := by
    by_contra h
    have h0 : d = 0 := by omega
    have : J.card ≤ K2.card := by omega
    have h1 : K2 = J := eq_of_subset_of_card_le (compJ K2 hK2c) this
    have h2 : K1 ⊆ K2 := h1 ▸ compJ K1 hK1
    exact Finset.disjoint_left.mp
      (GeneralPositionNordhausGaddum.comps_disjoint hK1 hK2c (Ne.symm hne21)) hx1 (h2 hx1)
  refine ⟨hGreg, hd1, by omega, by omega, ?_⟩
  rcases Nat.eq_zero_or_pos s with s0 | s0
  · have hrest : (comps.erase K1).erase K2 = ∅ := card_eq_zero.mp (by omega)
    have hJu : J = univ := by rw [hJ, card_eq_zero.mp s0, sdiff_empty]
    rw [hrest, sum_empty, zero_add] at hsplit
    have eK1 : K1.card = d := by omega
    have eK2 : K2.card = n - d := by omega
    refine Or.inl ⟨K1, eK1, eK1 ▸ hodd K1 hK1, eK2 ▸ hodd K2 hK2c, fun x hx y hy => ?_⟩
    exact cross K1 hK1 x hx y (hJu ▸ mem_univ y) hy
  · -- all components but the largest are single vertices
    have hrest : ∀ K ∈ (comps.erase K1).erase K2, 1 = K.card := by
      have h1 : ∑ K ∈ (comps.erase K1).erase K2, 1
          = ∑ K ∈ (comps.erase K1).erase K2, K.card := by
        rw [← card_eq_sum_ones]
        omega
      exact (sum_eq_sum_iff_of_le fun K hK =>
        hpos K (mem_of_mem_erase (mem_of_mem_erase hK))).mp h1
    have eK1 : K1.card = 1 := by
      obtain ⟨K, hK⟩ : ((comps.erase K1).erase K2).Nonempty := card_pos.mp (by omega)
      have h1 := hmin1 K (mem_of_mem_erase (mem_of_mem_erase hK))
      rw [← hrest K hK] at h1
      omega
    have ed : d = s + 1 := by omega
    have hone : ∀ K ∈ comps.erase K2, K.card = 1 := by
      intro K hK
      obtain ⟨hne, hKc⟩ := mem_erase.mp hK
      by_cases e : K = K1
      · rw [e, eK1]
      · exact (hrest K (mem_erase.mpr ⟨hne, mem_erase.mpr ⟨e, hKc⟩⟩)).symm
    set X := (comps.erase K2).biUnion id with hX
    have hXc : X.card = d := by
      rw [hX, card_biUnion (s := comps.erase K2) (t := id) fun K hK K' hK' hne =>
        GeneralPositionNordhausGaddum.comps_disjoint (mem_of_mem_erase hK)
          (mem_of_mem_erase hK') hne]
      simp only [id]
      rw [sum_congr rfl hone, ← card_eq_sum_ones, card_erase_of_mem hK2c]
      omega
    have memX : ∀ x ∈ X, ∃ K ∈ comps, K ≠ K2 ∧ K = {x} ∧ x ∈ J := by
      intro x hx
      obtain ⟨K, hK, hxK⟩ := mem_biUnion.mp hx
      obtain ⟨hne, hKc⟩ := mem_erase.mp hK
      obtain ⟨y, hy⟩ := card_eq_one.mp (hone K hK)
      have : x = y := by simpa [hy] using hxK
      exact ⟨K, hKc, hne, this ▸ hy, compJ K hKc hxK⟩
    refine Or.inr ⟨X, K2, hXc, fun x hx x' hx' hxx => ?_, ?_, by omega, fun x hx y hy => ?_⟩
    · obtain ⟨K, hK, _, hKx, _⟩ := memX x hx
      obtain ⟨_, _, _, _, hx'J⟩ := memX x' hx'
      exact cross K hK x (hKx ▸ mem_singleton_self x) x' hx'J
        (by rw [hKx, mem_singleton]; exact hxx.symm)
    · rw [Finset.disjoint_left]
      intro x hx hx2
      obtain ⟨K, hK, hne, hKx, _⟩ := memX x hx
      exact Finset.disjoint_left.mp (GeneralPositionNordhausGaddum.comps_disjoint hK hK2c hne)
        (hKx ▸ mem_singleton_self x) hx2
    · obtain ⟨K, hK, hne, hKx, _⟩ := memX x hx
      exact cross K hK x (hKx ▸ mem_singleton_self x) y (compJ K2 hK2c hy)
        fun h => Finset.disjoint_left.mp
          (GeneralPositionNordhausGaddum.comps_disjoint hK hK2c hne) h hy

/-! ## Both `Δ(G) ≥ 2` and `d ≥ 2` is impossible -/

lemma exists_perm_mapping (S R D : Finset α) {u x : α} (hu : u ∈ S) (hx : x ∈ S) (hR : R ⊆ S)
    (hD : D ⊆ S) (huR : u ∉ R) (hxD : x ∉ D) (hc : R.card = D.card) :
    ∃ σ : Equiv.Perm α, (∀ z ∉ S, σ z = z) ∧ σ u = x ∧ ∀ z ∈ S, (σ z ∈ D ↔ z ∈ R) := by
  set k : S → Fin 3 := fun z => if z.1 = u then 0 else if z.1 ∈ R then 1 else 2 with hk
  set k' : S → Fin 3 := fun z => if z.1 = x then 0 else if z.1 ∈ D then 1 else 2 with hk'
  have card_fib : ∀ (c : S → Fin 3) (i : Fin 3) (T : Finset α), T ⊆ S →
      (∀ z : S, c z = i ↔ z.1 ∈ T) → Fintype.card {z // c z = i} = T.card := by
    intro c i T hT h
    rw [Fintype.card_subtype, ← card_map (Function.Embedding.subtype _)]
    congr 1
    ext z
    simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact (h w).mp hw
    · intro hz
      exact ⟨⟨z, hT hz⟩, (h _).mpr hz, rfl⟩
  have h0 : Fintype.card {z // k z = 0} = Fintype.card {z // k' z = 0} := by
    rw [card_fib k 0 {u} (singleton_subset_iff.mpr hu) (fun z => ?_),
      card_fib k' 0 {x} (singleton_subset_iff.mpr hx) (fun z => ?_),
      card_singleton, card_singleton]
    · rw [mem_singleton]
      simp only [hk']
      split_ifs with a b <;> simp [a]
    · rw [mem_singleton]
      simp only [hk]
      split_ifs with a b <;> simp [a]
  have h1 : Fintype.card {z // k z = 1} = Fintype.card {z // k' z = 1} := by
    rw [card_fib k 1 R hR (fun z => ?_), card_fib k' 1 D hD (fun z => ?_), hc]
    · simp only [hk']
      split_ifs with a b
      · exact iff_of_false (by decide) (a ▸ hxD)
      · exact iff_of_true rfl b
      · exact iff_of_false (by decide) b
    · simp only [hk]
      split_ifs with a b
      · exact iff_of_false (by decide) (a ▸ huR)
      · exact iff_of_true rfl b
      · exact iff_of_false (by decide) b
  have h2 : Fintype.card {z // k z = 2} = Fintype.card {z // k' z = 2} := by
    have s1 : ∀ c : S → Fin 3, ∑ i : Fin 3, Fintype.card {z // c z = i} = Fintype.card S := by
      intro c
      rw [← Fintype.card_sigma]
      exact Fintype.card_congr (Equiv.sigmaFiberEquiv c)
    have a := s1 k
    have b := s1 k'
    rw [Fin.sum_univ_three] at a b
    omega
  have e : ∀ i, {z // k z = i} ≃ {z // k' z = i} := fun i => by
    refine Fintype.equivOfCardEq ?_
    have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases this with rfl | rfl | rfl
    exacts [h0, h1, h2]
  set τ : Equiv.Perm S := Equiv.ofFiberEquiv e with hτ
  have col : ∀ z : S, k' (τ z) = k z := fun z => Equiv.ofFiberEquiv_map e z
  refine ⟨Equiv.Perm.ofSubtype τ, fun z hz => Equiv.Perm.ofSubtype_apply_of_not_mem τ hz, ?_,
    fun z hz => ?_⟩
  · rw [Equiv.Perm.ofSubtype_apply_of_mem τ hu]
    have h3 := col ⟨u, hu⟩
    have h4 : k ⟨u, hu⟩ = 0 := by simp [hk]
    rw [h4] at h3
    simp only [hk'] at h3
    split_ifs at h3 with a b
    · exact a
    all_goals exact absurd h3 (by decide)
  · rw [Equiv.Perm.ofSubtype_apply_of_mem τ hz]
    have h3 := col ⟨z, hz⟩
    have q1 : ∀ w : S, k' w = 1 ↔ w.1 ∈ D := fun w => by
      simp only [hk']
      split_ifs with a b
      · exact iff_of_false (by decide) (a ▸ hxD)
      · exact iff_of_true rfl b
      · exact iff_of_false (by decide) b
    have q2 : ∀ w : S, k w = 1 ↔ w.1 ∈ R := fun w => by
      simp only [hk]
      split_ifs with a b
      · exact iff_of_false (by decide) (a ▸ huR)
      · exact iff_of_true rfl b
      · exact iff_of_false (by decide) b
    rw [← q1, h3, q2]

/-- A property preserved by exchanging `u` with labels of `S` holds for every permutation
supported on `S`. -/
lemma perm_closure (S : Finset α) {u : α} (hu : u ∈ S) (Q : Equiv.Perm α → Prop) (h1 : Q 1)
    (step : ∀ σ : Equiv.Perm α, (∀ z ∉ S, σ z = z) → Q σ → ∀ x ∈ S, Q (σ * Equiv.swap u x)) :
    ∀ σ : Equiv.Perm α, (∀ z ∉ S, σ z = z) → Q σ := by
  have supp : ∀ (σ : Equiv.Perm α), (∀ z ∉ S, σ z = z) → ∀ x ∈ S, ∀ y ∈ S,
      ∀ z ∉ S, (σ * Equiv.swap x y) z = z := by
    intro σ hσ x hx y hy z hz
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne
      (fun e : z = x => hz (by rw [e]; exact hx)) (fun e : z = y => hz (by rw [e]; exact hy))]
    exact hσ z hz
  have swaps : ∀ σ : Equiv.Perm α, (∀ z ∉ S, σ z = z) → Q σ → ∀ y ∈ S, ∀ z ∈ S, y ≠ z →
      Q (σ * Equiv.swap y z) := by
    intro σ hσ hQ y hy z hz hyz
    by_cases hyu : y = u
    · rw [hyu]; exact step σ hσ hQ z hz
    by_cases hzu : z = u
    · rw [hzu, Equiv.swap_comm]; exact step σ hσ hQ y hy
    have e : Equiv.swap y z = Equiv.swap u y * Equiv.swap u z * Equiv.swap u y := by
      have h := Equiv.swap_apply_apply (Equiv.swap u y) u z
      rwa [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hzu hyz.symm,
        Equiv.swap_inv] at h
    rw [e, ← mul_assoc, ← mul_assoc]
    have s1 := supp σ hσ u hu y hy
    have s2 := supp _ s1 u hu z hz
    exact step _ s2 (step _ s1 (step σ hσ hQ y hy) z hz) y hy
  intro σ
  induction hn : (univ.filter (fun z => σ z ≠ z)).card using Nat.strong_induction_on
    generalizing σ with
  | _ n ih =>
    intro hσ
    by_cases hid : ∀ z, σ z = z
    · have : σ = 1 := Equiv.ext hid
      exact this ▸ h1
    push Not at hid
    obtain ⟨y, hy⟩ := hid
    have hyS : y ∈ S := by
      by_contra h
      exact hy (hσ y h)
    set w := σ.symm y with hw
    have hwS : w ∈ S := by
      by_contra h
      have h2 := hσ w h
      rw [hw, Equiv.apply_symm_apply] at h2
      exact h (by rw [hw, ← h2]; exact hyS)
    have hwy : y ≠ w := fun e => hy (by
      conv_lhs => rw [e]
      rw [hw, Equiv.apply_symm_apply])
    set σ' := σ * Equiv.swap y w with hσ'
    have s' := supp σ hσ y hyS w hwS
    have fix : σ' y = y := by
      rw [hσ', Equiv.Perm.mul_apply, Equiv.swap_apply_left, hw, Equiv.apply_symm_apply]
    have hlt : (univ.filter (fun z => σ' z ≠ z)).card < n := by
      rw [← hn]
      refine card_lt_card ((ssubset_iff_of_subset fun z hz => ?_).mpr
        ⟨y, mem_filter.mpr ⟨mem_univ _, hy⟩, fun h => (mem_filter.mp h).2 fix⟩)
      rw [mem_filter] at hz ⊢
      refine ⟨mem_univ _, fun h => hz.2 ?_⟩
      have hzy : z ≠ y := fun e => hz.2 (by rw [e, fix])
      have hzw : z ≠ w := fun e => by
        rw [e, hw, Equiv.apply_symm_apply] at h
        exact hwy (h.trans hw.symm)
      rw [hσ', Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hzy hzw, h]
    have hQ' := ih _ hlt σ' rfl s'
    have h3 := swaps σ' s' hQ' y hyS w hwS hwy
    have e : σ' * Equiv.swap y w = σ := by
      rw [hσ', mul_assoc, Equiv.swap_mul_self, mul_one]
    rwa [e] at h3

/-- The equalities forced by a state: a sole conflict between a vertex `u` of minimum positive
degree and one of its neighbours. -/
structure DegreeState (G : SimpleGraph β) (H : SimpleGraph α) (d : ℕ) (f : α ≃ β) (u v : α) :
    Prop where
  memC : ∀ x, x ∈ covC G H f u ↔
    (f x ∉ (H.neighborFinset u).biUnion (fun a => G.neighborFinset (f a)) ∧ x ≠ v) ∨ x = u
  notB : f v ∉ (H.neighborFinset u).biUnion (fun a => G.neighborFinset (f a))
  cardB : ((H.neighborFinset u).biUnion (fun a => G.neighborFinset (f a))).card
    = ∑ a ∈ H.neighborFinset u, G.degree (f a)
  disjB : ∀ a ∈ H.neighborFinset u, ∀ a' ∈ H.neighborFinset u, ∀ q, G.Adj (f a) q →
    G.Adj (f a') q → a = a'
  disjC : ∀ t ∈ covT G f u, ∀ t' ∈ covT G f u, ∀ w, H.Adj t w → H.Adj t' w → t = t'
  cardA : (H.neighborFinset u).card = d
  cardT : (covT G f u).card = G.maxDegree
  degA : ∀ a ∈ H.neighborFinset u, 0 < G.degree (f a)
  degT : ∀ t ∈ covT G f u, d ≤ H.degree t
  maxT : ∀ x ∉ covT G f u, ∀ t ∈ covT G f u, H.degree x ≤ H.degree t

lemma degreeState {G : SimpleGraph β} {H : SimpleGraph α} {d : ℕ} {f : α ≃ β} {u v : α}
    (hcard : Fintype.card α = Fintype.card β)
    (hsG : d < (univ.filter (fun p => 0 < G.degree p)).card)
    (hsH : G.maxDegree < (univ.filter (fun x => 0 < H.degree x)).card)
    (hr : H.degree u ≤ d) (hmin : ∀ x, 0 < H.degree x → H.degree u ≤ H.degree x)
    (hS : topSum H G.maxDegree + topSum G d ≤ Fintype.card α) (hno : ¬ Packs G H)
    (h : Sole G H f u v) : DegreeState G H d f u v := by
  set b := G.maxDegree with hb
  set n := Fintype.card α with hn
  set A := H.neighborFinset u with hA
  set B := A.biUnion (fun a => G.neighborFinset (f a)) with hB
  set T := covT G f u with hT
  have vA : v ∈ A := (mem_neighborFinset _ _ _).mpr h.adj
  have memB : ∀ q, q ∈ B ↔ ∃ a ∈ A, G.Adj (f a) q := fun q => by
    simp only [hB, mem_biUnion, mem_neighborFinset]
  have cover : ∀ x, x ≠ u → x ≠ v → f x ∈ B ∨ x ∈ covC G H f u := by
    intro x hxu hxv
    by_contra hc
    rw [not_or] at hc
    obtain ⟨hxB, hxC⟩ := hc
    refine hno ⟨_, h.swap_packing hxu hxv (fun a ha hG => ?_) (fun t ht htx => ?_)⟩
    · exact hxB ((memB _).mpr ⟨a, (mem_neighborFinset _ _ _).mpr ha, hG.symm⟩)
    · exact hxC (mem_covC.mpr ⟨t, ht, htx⟩)
  have uB : f u ∈ B := (memB _).mpr ⟨v, vA, h.conf.symm⟩
  have uC : u ∈ covC G H f u := mem_covC.mpr ⟨v, h.conf, h.adj.symm⟩
  set L := univ.filter (fun x => f x ∈ B) with hL
  have hLc : L.card = B.card := by
    refine card_bij (fun x _ => f x) (fun x hx => (mem_filter.mp hx).2)
      (fun _ _ _ _ e => f.injective e) fun q hq => ?_
    exact ⟨f.symm q, mem_filter.mpr ⟨mem_univ _, by simpa using hq⟩, by simp⟩
  have hsub : univ.erase v ⊆ L ∪ covC G H f u := by
    intro x hx
    rw [mem_union]
    by_cases hxu : x = u
    · exact Or.inr (hxu ▸ uC)
    exact (cover x hxu (ne_of_mem_erase hx)).imp
      (fun h => mem_filter.mpr ⟨mem_univ _, h⟩) id
  have hBle : B.card ≤ ∑ a ∈ A, G.degree (f a) := by
    refine card_biUnion_le.trans_eq ?_
    exact sum_congr rfl fun a _ => G.card_neighborFinset_eq_degree _
  have himg : (A.image f).card = A.card := card_image_of_injective _ f.injective
  have hsumimg : ∑ p ∈ A.image f, G.degree p = ∑ a ∈ A, G.degree (f a) :=
    sum_image fun _ _ _ _ e => f.injective e
  have hAr : A.card = H.degree u := H.card_neighborFinset_eq_degree u
  have hAd : A.card ≤ d := hAr ▸ hr
  have hBS : ∑ a ∈ A, G.degree (f a) ≤ topSum G d :=
    hsumimg ▸ le_topSum G (by omega)
  have hTb : T.card ≤ b := (card_covT_le G f u).trans (G.degree_le_maxDegree _)
  have hCle : (covC G H f u).card ≤ ∑ t ∈ T, H.degree t := by
    refine card_biUnion_le.trans_eq ?_
    exact sum_congr rfl fun a _ => H.card_neighborFinset_eq_degree _
  have hCS := le_topSum H hTb
  have h1 := card_le_card hsub
  rw [card_erase_of_mem (mem_univ _), card_univ, ← hn] at h1
  have h2 := card_union_add_card_inter L (covC G H f u)
  have h3 : 0 < (L ∩ covC G H f u).card :=
    card_pos.mpr ⟨u, mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, uB⟩, uC⟩⟩
  have hn0 : 0 < n := Fintype.card_pos_iff.mpr ⟨u⟩
  have eB : B.card = ∑ a ∈ A, G.degree (f a) := by omega
  have eS : ∑ a ∈ A, G.degree (f a) = topSum G d := by omega
  have eC : (covC G H f u).card = ∑ t ∈ T, H.degree t := by omega
  have eT : ∑ t ∈ T, H.degree t = topSum H b := by omega
  have esum : B.card + (covC G H f u).card = n := by omega
  have cardA : A.card = d := by
    by_contra hne
    obtain ⟨p, hp, hpA⟩ := exists_mem_notMem_of_card_lt_card
      (s := A.image f) (t := univ.filter (fun p => 0 < G.degree p)) (by omega)
    have := sum_degree_lt_topSum (J := G) (k := d) (s := A.image f) (by omega) hpA
      (mem_filter.mp hp).2
    omega
  have cardT : T.card = b := by
    by_contra hne
    obtain ⟨x, hx, hxT⟩ := exists_mem_notMem_of_card_lt_card
      (s := T) (t := univ.filter (fun x => 0 < H.degree x)) (by omega)
    have := sum_degree_lt_topSum (J := H) (k := b) (s := T) (by omega) hxT (mem_filter.mp hx).2
    omega
  obtain ⟨degA, _⟩ := max_set (J := G) (s := A.image f) (by omega) (by
    rw [himg, cardA, hsumimg, eS])
  obtain ⟨degT, maxT⟩ := max_set (J := H) (s := T) (by omega) (by rw [cardT, eT])
  have hint : L ∩ covC G H f u = {u} := by
    refine (eq_of_subset_of_card_le (singleton_subset_iff.mpr
      (mem_inter.mpr ⟨(show u ∈ L from mem_filter.mpr ⟨mem_univ _, uB⟩), uC⟩)) ?_).symm
    rw [card_singleton]
    omega
  have hun : univ.erase v = L ∪ covC G H f u :=
    eq_of_subset_of_card_le hsub (by
      rw [card_erase_of_mem (mem_univ _), card_univ, ← hn]; omega)
  have notB : f v ∉ B := by
    intro hv
    have : v ∈ univ.erase v := hun ▸ mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hv⟩)
    exact ne_of_mem_erase this rfl
  refine ⟨fun x => ?_, notB, eB, ?_, ?_, cardA, cardT,
    fun a ha => degA _ (mem_image_of_mem _ ha), fun t ht => ?_, maxT⟩
  · constructor
    · intro hx
      by_cases hxu : x = u
      · exact Or.inr hxu
      refine Or.inl ⟨fun hxB => hxu ?_, fun e => ?_⟩
      · exact mem_singleton.mp
          (hint ▸ mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hxB⟩, hx⟩)
      · have : x ∈ univ.erase v := hun ▸ mem_union_right _ hx
        exact ne_of_mem_erase this e
    · rintro (⟨hxB, hxv⟩ | rfl)
      · have : x ∈ L ∪ covC G H f u := hun ▸ mem_erase.mpr ⟨hxv, mem_univ _⟩
        exact (mem_union.mp this).resolve_left fun h => hxB (mem_filter.mp h).2
      · exact uC
  · have h5 := pairwise_of_card_biUnion A (fun a => G.neighborFinset (f a)) (by
      simp only [card_neighborFinset_eq_degree]
      exact eB.ge)
    exact fun a ha a' ha' q hq hq' => h5 a ha a' ha' q ((mem_neighborFinset _ _ _).mpr hq)
      ((mem_neighborFinset _ _ _).mpr hq')
  · have h5 := pairwise_of_card_biUnion T (fun t => H.neighborFinset t) (by
      simp only [card_neighborFinset_eq_degree]
      exact eC.ge)
    exact fun t ht t' ht' w hw hw' => h5 t ht t' ht' w ((mem_neighborFinset _ _ _).mpr hw)
      ((mem_neighborFinset _ _ _).mpr hw')
  · have := degT t ht
    have := hmin t this
    by_contra hlt
    omega

set_option maxHeartbeats 1000000 in
-- the permutation argument keeps all states in one context
lemma no_two_two {G : SimpleGraph β} {H : SimpleGraph α} {d : ℕ}
    (hcard : Fintype.card α = Fintype.card β) (hd : IsDegenerate H d) (hb2 : 2 ≤ G.maxDegree)
    (hd2 : 2 ≤ d) (hS : topSum H G.maxDegree + topSum G d ≤ Fintype.card α) (hno : ¬ Packs G H)
    (hminimal : ∀ u v, H.Adj u v → Packs G (H.deleteEdges {s(u, v)})) : False := by
  set b := G.maxDegree with hb
  have hsG := lt_support (support_target hcard hS hno)
  have hsH := lt_support (support_source hcard hd hS hno)
  rw [← hb] at hsH
  -- a vertex of minimum positive degree
  set N := univ.filter (fun x => 0 < H.degree x) with hN
  have hNne : N.Nonempty := card_pos.mp (by omega)
  obtain ⟨u, huN, humin⟩ := N.exists_min_image (fun x => H.degree x) hNne
  have hu0 : 0 < H.degree u := (mem_filter.mp huN).2
  have hmin : ∀ x, 0 < H.degree x → H.degree u ≤ H.degree x := fun x hx =>
    humin x (mem_filter.mpr ⟨mem_univ _, hx⟩)
  have hr : H.degree u ≤ d := by
    obtain ⟨x, hx, hxd⟩ := hd N hNne
    refine (hmin x (mem_filter.mp hx).2).trans (le_trans ?_ hxd)
    rw [← card_neighborFinset_eq_degree]
    refine card_le_card fun y hy => ?_
    rw [mem_neighborFinset] at hy
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,
      (H.degree_pos_iff_exists_adj y).mpr ⟨x, hy.symm⟩⟩, hy⟩
  set A := H.neighborFinset u with hA
  have memA : ∀ a, a ∈ A ↔ H.Adj u a := fun a => mem_neighborFinset _ _ _
  have state : ∀ (g : α ≃ β) (a : α), Sole G H g u a → DegreeState G H d g u a := fun g a h =>
    degreeState hcard hsG hsH hr hmin hS hno h
  obtain ⟨a0, ha0⟩ : A.Nonempty := card_pos.mp (by rw [hA, card_neighborFinset_eq_degree]; omega)
  obtain ⟨f, hf⟩ := exists_sole hno ((memA a0).mp ha0) (hminimal _ _ ((memA a0).mp ha0))
  have S0 := state f a0 hf
  set B := A.biUnion (fun a => G.neighborFinset (f a)) with hB
  have memB : ∀ q, q ∈ B ↔ ∃ a ∈ A, G.Adj (f a) q := fun q => by
    simp only [hB, mem_biUnion, mem_neighborFinset]
  have hAd : A.card = d := S0.cardA
  -- reversing the conflict
  have reverse : ∀ (g : α ≃ β) (a : α), Sole G H g u a →
      Sole G H ((Equiv.swap u a).trans g) u a := by
    intro g a h
    have Sg := state g a h
    have gu : (Equiv.swap u a).trans g u = g a := by simp
    have ga : (Equiv.swap u a).trans g a = g u := by simp
    have go : ∀ c, c ≠ u → c ≠ a → (Equiv.swap u a).trans g c = g c := fun c h1 h2 => by
      simp [Equiv.swap_apply_of_ne_of_ne h1 h2]
    have haC : a ∉ covC G H g u := by
      rw [Sg.memC, not_or]
      exact ⟨fun h => h.2 rfl, h.adj.ne'⟩
    have key1 : ∀ c, H.Adj u c → c ≠ a →
        ¬ G.Adj ((Equiv.swap u a).trans g u) ((Equiv.swap u a).trans g c) := by
      intro c huc hca hG
      rw [gu, go c huc.ne' hca] at hG
      exact Sg.notB (mem_biUnion.mpr ⟨c, (memA c).mpr huc,
        (mem_neighborFinset _ _ _).mpr hG.symm⟩)
    have key2 : ∀ c, H.Adj a c → c ≠ u →
        ¬ G.Adj ((Equiv.swap u a).trans g a) ((Equiv.swap u a).trans g c) := by
      intro c hac hcu hG
      rw [ga, go c hcu hac.ne'] at hG
      exact haC (mem_covC.mpr ⟨c, hG, hac.symm⟩)
    refine ⟨h.adj, by rw [gu, ga]; exact h.conf.symm, fun x y hxy hG => ?_⟩
    by_cases xu : x = u
    · subst xu
      by_cases ya : y = a
      · rw [ya]
      · exact absurd hG (key1 y hxy ya)
    by_cases yu : y = u
    · subst yu
      by_cases xa : x = a
      · rw [xa, Sym2.eq_swap]
      · exact absurd hG.symm (key1 x hxy.symm xa)
    by_cases xa : x = a
    · exact absurd (xa ▸ hG) (key2 y (xa ▸ hxy) yu)
    by_cases ya : y = a
    · exact absurd (ya ▸ hG.symm) (key2 x (ya ▸ hxy.symm) xu)
    rw [go x xu xa, go y yu ya] at hG
    have := h.uniq x y hxy hG
    rw [Sym2.eq_iff] at this
    rcases this with ⟨e, _⟩ | ⟨_, e⟩
    · exact absurd e xu
    · exact absurd e yu
  -- moving `u` to a position of `B`
  have move : ∀ (g : α ≃ β) (a0 : α), Sole G H g u a0 → ∀ (x a : α), a ∈ A →
      G.Adj (g a) (g x) → Sole G H ((Equiv.swap u x).trans g) u a := by
    intro g a0 h x a ha hGa
    have Sg := state g a0 h
    have hua : H.Adj u a := (memA a).mp ha
    have hxa : x ≠ a := fun e => G.irrefl (e ▸ hGa : G.Adj (g a) (g a))
    by_cases hxu : x = u
    · subst hxu
      have := h.uniq x a hua hGa.symm
      rw [Sym2.eq_iff] at this
      have e : a = a0 := by
        rcases this with ⟨_, e⟩ | ⟨_, e⟩
        · exact e
        · exact absurd e hua.ne'
      subst e
      simpa using h
    have hxB : g x ∈ A.biUnion (fun a => G.neighborFinset (g a)) :=
      mem_biUnion.mpr ⟨a, ha, (mem_neighborFinset _ _ _).mpr hGa⟩
    have hx0 : x ≠ a0 := fun e => Sg.notB (e ▸ hxB)
    have hxC : x ∉ covC G H g u := by
      rw [Sg.memC, not_or]
      exact ⟨fun h => h.1 hxB, hxu⟩
    have gu : (Equiv.swap u x).trans g u = g x := by simp
    have gx : (Equiv.swap u x).trans g x = g u := by simp
    have go : ∀ c, c ≠ u → c ≠ x → (Equiv.swap u x).trans g c = g c := fun c h1 h2 => by
      simp [Equiv.swap_apply_of_ne_of_ne h1 h2]
    have key1 : ∀ c, H.Adj u c →
        G.Adj ((Equiv.swap u x).trans g u) ((Equiv.swap u x).trans g c) → c = a := by
      intro c huc hG
      rw [gu] at hG
      by_cases hcx : c = x
      · rw [hcx, gx] at hG
        have := h.uniq u x (hcx ▸ huc) hG.symm
        rw [Sym2.eq_iff] at this
        rcases this with ⟨_, e⟩ | ⟨_, e⟩
        · exact absurd e hx0
        · exact absurd e hxu
      rw [go c huc.ne' hcx] at hG
      exact Sg.disjB c ((memA c).mpr huc) a ha (g x) hG.symm hGa
    have key2 : ∀ c, H.Adj x c → c ≠ u →
        ¬ G.Adj ((Equiv.swap u x).trans g x) ((Equiv.swap u x).trans g c) := by
      intro c hxc hcu hG
      rw [gx, go c hcu hxc.ne'] at hG
      exact hxC (mem_covC.mpr ⟨c, hG, hxc.symm⟩)
    refine ⟨hua, by rw [gu, go a hua.ne' hxa.symm]; exact hGa.symm, fun p q hpq hG => ?_⟩
    by_cases pu : p = u
    · subst pu
      rw [key1 q hpq hG]
    by_cases qu : q = u
    · subst qu
      rw [key1 p hpq.symm hG.symm, Sym2.eq_swap]
    by_cases px : p = x
    · exact absurd (px ▸ hG) (key2 q (px ▸ hpq) qu)
    by_cases qx : q = x
    · exact absurd (qx ▸ hG.symm) (key2 p (qx ▸ hpq.symm) pu)
    rw [go p pu px, go q qu qx] at hG
    have := h.uniq p q hpq hG
    rw [Sym2.eq_iff] at this
    rcases this with ⟨e, _⟩ | ⟨_, e⟩
    · exact absurd e pu
    · exact absurd e qu
  -- the positions next to `u` have full degree
  have covTc : ∀ (g : α ≃ β), (covT G g u).card = G.degree (g u) := by
    intro g
    rw [← card_neighborFinset_eq_degree]
    refine card_bij (fun t _ => g t)
      (fun t ht => (mem_neighborFinset _ _ _).mpr (mem_covT.mp ht))
      (fun _ _ _ _ e => g.injective e) fun q hq => ?_
    exact ⟨g.symm q, mem_covT.mpr (by simpa using hq), by simp⟩
  have fulldeg : ∀ a ∈ A, G.degree (f a) = b := by
    intro a ha
    obtain ⟨q, hq⟩ := (G.degree_pos_iff_exists_adj _).mp (S0.degA a ha)
    have h1 := move f a0 hf (f.symm q) a ha (by simpa using hq)
    have hax : a ≠ f.symm q := fun e => G.irrefl (show G.Adj (f a) (f a) by
      rw [e] at hq ⊢
      simp at hq)
    have h2 := state _ _ (reverse _ _ h1)
    have h3 := h2.cardT
    rw [covTc] at h3
    have e : (Equiv.swap u a).trans ((Equiv.swap u (f.symm q)).trans f) u = f a := by
      rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne ((memA a).mp ha).ne' hax]
    rwa [e] at h3
  have indepA : ∀ a ∈ A, ∀ a' ∈ A, ¬ G.Adj (f a) (f a') := by
    intro a ha a' ha' haa
    obtain ⟨q, hq, hqa⟩ := exists_mem_ne (s := G.neighborFinset (f a))
      (by rw [card_neighborFinset_eq_degree, fulldeg a ha]; omega) (f a')
    rw [mem_neighborFinset] at hq
    have hA' : ∀ c ∈ A, c ≠ f.symm q := by
      intro c hc e
      have hcq : f c = q := by rw [e, Equiv.apply_symm_apply]
      have := S0.disjB c hc a' ha' (f a) (hcq ▸ hq.symm) haa.symm
      exact hqa (hcq ▸ this ▸ rfl)
    have h1 := move f a0 hf (f.symm q) a ha (by simpa using hq)
    have fix : ∀ c ∈ A, (Equiv.swap u (f.symm q)).trans f c = f c := fun c hc => by
      rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne ((memA c).mp hc).ne' (hA' c hc)]
    refine (state _ _ h1).notB (mem_biUnion.mpr ⟨a', ha', (mem_neighborFinset _ _ _).mpr ?_⟩)
    rw [fix a ha, fix a' ha']
    exact haa.symm
  have notBA : ∀ a ∈ A, f a ∉ B := by
    intro a ha h
    obtain ⟨a', ha', h⟩ := (memB _).mp h
    exact indepA a' ha' a ha h
  have hBc : B.card = d * b := by
    rw [hB, S0.cardB, sum_congr rfl fulldeg, sum_const, hAd, smul_eq_mul]
  set S := univ.filter (fun x => f x ∈ B) with hSdef
  have memS : ∀ x, x ∈ S ↔ f x ∈ B := fun x => by simp [hSdef]
  have hSc : S.card = d * b := by
    rw [← hBc]
    refine card_bij (fun x _ => f x) (fun x hx => (memS x).mp hx)
      (fun _ _ _ _ e => f.injective e) fun q hq => ?_
    exact ⟨f.symm q, (memS _).mpr (by simpa using hq), by simp⟩
  have uS : u ∈ S := (memS u).mpr ((memB _).mpr ⟨a0, ha0, hf.conf.symm⟩)
  have AS : ∀ a ∈ A, a ∉ S := fun a ha h => notBA a ha ((memS a).mp h)
  -- permutations supported on `S`
  have keep : ∀ σ : Equiv.Perm α, (∀ z ∉ S, σ z = z) → ∀ z, σ z ∈ S ↔ z ∈ S := by
    intro σ hσ z
    refine ⟨fun h => ?_, fun h => ?_⟩
    · by_contra hz
      rw [hσ z hz] at h
      exact hz h
    · by_contra hz
      have := σ.injective (hσ _ hz)
      rw [this] at hz
      exact hz h
  have fixA : ∀ σ : Equiv.Perm α, (∀ z ∉ S, σ z = z) → ∀ a ∈ A, (σ.trans f) a = f a :=
    fun σ hσ a ha => by rw [Equiv.trans_apply, hσ a (AS a ha)]
  have sameB : ∀ σ : Equiv.Perm α, (∀ z ∉ S, σ z = z) →
      A.biUnion (fun a => G.neighborFinset ((σ.trans f) a)) = B := by
    intro σ hσ
    rw [hB]
    exact biUnion_congr rfl fun a ha => by rw [fixA σ hσ a ha]
  have allstates : ∀ σ : Equiv.Perm α, (∀ z ∉ S, σ z = z) →
      ∃ a ∈ A, Sole G H (σ.trans f) u a := by
    refine perm_closure S uS _ ⟨a0, ha0, hf⟩ fun σ hσ ⟨a1, _, h1⟩ x hx => ?_
    obtain ⟨a, ha, hax⟩ := (memB _).mp ((memS _).mp ((keep σ hσ x).mpr hx))
    refine ⟨a, ha, ?_⟩
    have h2 := move _ a1 h1 x a ha (by rw [fixA σ hσ a ha]; exact hax)
    exact h2
  have partner : ∀ σ : Equiv.Perm α, (∀ z ∉ S, σ z = z) → ∀ a ∈ A, G.Adj (f a) (f (σ u)) →
      Sole G H (σ.trans f) u a := by
    intro σ hσ a ha hadj
    obtain ⟨a1, ha1, h1⟩ := allstates σ hσ
    have h2 := h1.conf
    rw [fixA σ hσ a1 ha1, Equiv.trans_apply] at h2
    rwa [S0.disjB a ha a1 ha1 _ hadj h2.symm]
  have memC : ∀ σ : Equiv.Perm α, (∀ z ∉ S, σ z = z) → ∀ a, Sole G H (σ.trans f) u a →
      ∀ x, x ∈ covC G H (σ.trans f) u ↔ (x ∉ S ∧ x ≠ a) ∨ x = u := by
    intro σ hσ a h x
    rw [(state _ _ h).memC, sameB σ hσ, Equiv.trans_apply, ← memS, keep σ hσ]
  set Z := S.erase u with hZ
  have hZc : Z.card + 1 = d * b := by rw [hZ, card_erase_add_one uS, hSc]
  have hdb : 2 * b ≤ d * b := Nat.mul_le_mul_right _ hd2
  have noZ : ∀ σ : Equiv.Perm α, (∀ z ∉ S, σ z = z) → ∀ a, Sole G H (σ.trans f) u a →
      ∀ t ∈ covT G (σ.trans f) u, ∀ z ∈ Z, ¬ H.Adj t z := by
    intro σ hσ a h t ht z hz htz
    have h1 : z ∈ covC G H (σ.trans f) u := mem_covC.mpr ⟨t, mem_covT.mp ht, htz⟩
    obtain ⟨hzu, hzS⟩ := mem_erase.mp hz
    rcases (memC σ hσ a h z).mp h1 with ⟨h2, _⟩ | h2
    exacts [h2 hzS, hzu h2]
  have AZ : ∀ a ∈ A, ∀ z ∈ Z, ¬ H.Adj a z := by
    intro a ha z hz
    obtain ⟨q, hq⟩ := (G.degree_pos_iff_exists_adj _).mp (S0.degA a ha)
    have hqS : f.symm q ∈ S := (memS _).mpr ((memB _).mpr ⟨a, ha, by simpa using hq⟩)
    have supp : ∀ w ∉ S, Equiv.swap u (f.symm q) w = w := fun w hw =>
      Equiv.swap_apply_of_ne_of_ne (fun e : w = u => hw (by rw [e]; exact uS))
        (fun e : w = f.symm q => hw (by rw [e]; exact hqS))
    have h1 := partner (Equiv.swap u (f.symm q)) supp a ha (by simpa using hq)
    exact noZ _ supp a h1 a (mem_covT.mpr h1.conf) z hz
  -- reversing a freely chosen conflict
  have rev : ∀ a ∈ A, ∀ p, G.Adj (f a) p → ∀ R ⊆ Z, R.card + 1 = b →
      ∃ h : α ≃ β, Sole G H h u a ∧ covT G h u = insert a R ∧ h a = p ∧
        (∀ a' ∈ A, a' ≠ a → h a' = f a') ∧ (∀ z ∈ R, G.Adj (f a) (h z) ∧ h z ≠ p) := by
    intro a ha p hp R hR hRc
    set x := f.symm p with hx
    have fx : f x = p := by simp [hx]
    have hxS : x ∈ S := (memS _).mpr (fx ▸ (memB _).mpr ⟨a, ha, hp⟩)
    set D := S.filter (fun z => G.Adj (f a) (f z)) with hD
    have hDc : D.card = b := by
      rw [← fulldeg a ha, ← card_neighborFinset_eq_degree]
      refine card_bij (fun z _ => f z)
        (fun z hz => (mem_neighborFinset _ _ _).mpr (mem_filter.mp hz).2)
        (fun _ _ _ _ e => f.injective e) fun q hq => ?_
      rw [mem_neighborFinset] at hq
      exact ⟨f.symm q, mem_filter.mpr ⟨(memS _).mpr ((memB _).mpr ⟨a, ha, by simpa using hq⟩),
        by simpa using hq⟩, by simp⟩
    have hxD : x ∈ D := mem_filter.mpr ⟨hxS, fx.symm ▸ hp⟩
    have huR : u ∉ R := fun h => (mem_erase.mp (hR h)).1 rfl
    obtain ⟨σ, hσ, σu, σR⟩ := exists_perm_mapping S R (D.erase x) uS hxS
      (hR.trans (erase_subset _ _)) ((erase_subset _ _).trans (filter_subset _ _)) huR
      (notMem_erase _ _) (by have := card_erase_add_one hxD; omega)
    have h1 := partner σ hσ a ha (by rw [σu, fx]; exact hp)
    have h2 := reverse _ _ h1
    set h := (Equiv.swap u a).trans (σ.trans f) with hh
    have hua : u ≠ a := ((memA a).mp ha).ne
    have hu : h u = f a := by
      rw [hh, Equiv.trans_apply, Equiv.swap_apply_left, fixA σ hσ a ha]
    have haa : h a = p := by
      rw [hh, Equiv.trans_apply, Equiv.swap_apply_right, Equiv.trans_apply, σu, fx]
    have go : ∀ z, z ≠ u → z ≠ a → h z = f (σ z) := fun z h1 h2 => by
      rw [hh, Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.trans_apply]
    have hTh : covT G h u = insert a R := by
      ext z
      rw [mem_covT, hu, mem_insert]
      by_cases hza : z = a
      · subst hza
        rw [haa]
        exact iff_of_true hp (Or.inl rfl)
      by_cases hzu : z = u
      · subst hzu
        rw [hu]
        exact iff_of_false (G.irrefl) (fun h => h.elim hza huR)
      rw [go z hzu hza, or_iff_right hza]
      have hσx : σ z ≠ x := fun e => hzu (σ.injective (e.trans σu.symm))
      constructor
      · intro hadj
        have hzS : z ∈ S := (keep σ hσ z).mp ((memS _).mpr ((memB _).mpr ⟨a, ha, hadj⟩))
        exact (σR z hzS).mp (mem_erase.mpr ⟨hσx, mem_filter.mpr ⟨(keep σ hσ z).mpr hzS, hadj⟩⟩)
      · intro hzR
        have hzS := (mem_erase.mp (hR hzR)).2
        exact (mem_filter.mp (mem_of_mem_erase ((σR z hzS).mpr hzR))).2
    refine ⟨h, h2, hTh, haa, fun a' ha' hne => ?_, fun z hz => ?_⟩
    · have : a' ≠ u := ((memA a').mp ha').ne'
      rw [go a' this hne, hσ a' (AS a' ha')]
    · have hza : z ≠ a := fun e => AS a ha (e ▸ (mem_erase.mp (hR hz)).2)
      have h3 : z ∈ covT G h u := hTh ▸ mem_insert_of_mem hz
      rw [mem_covT, hu] at h3
      exact ⟨h3, fun e => hza (h.injective (e.trans haa.symm))⟩
  obtain ⟨p0, hp0⟩ := (G.degree_pos_iff_exists_adj _).mp (S0.degA a0 ha0)
  have ext : ∀ s ⊆ Z, s.card + 1 ≤ b → ∃ R, s ⊆ R ∧ R ⊆ Z ∧ R.card + 1 = b := by
    intro s hs hsc
    obtain ⟨R, h1, h2, h3⟩ := exists_subsuperset_card_eq hs (n := b - 1) (by omega) (by omega)
    exact ⟨R, h1, h2, by omega⟩
  have Zdeg : ∀ z ∈ Z, d ≤ H.degree z := by
    intro z hz
    obtain ⟨R, h1, h2, h3⟩ := ext {z} (singleton_subset_iff.mpr hz) (by
      rw [card_singleton]; omega)
    obtain ⟨h, hs, hT, _⟩ := rev a0 ha0 p0 hp0 R h2 h3
    exact (state h a0 hs).degT z (hT ▸ mem_insert_of_mem (h1 (mem_singleton_self z)))
  have Zdisj : 3 ≤ b → ∀ z ∈ Z, ∀ z' ∈ Z, ∀ w, H.Adj z w → H.Adj z' w → z = z' := by
    intro hb3 z hz z' hz' w h1w h2w
    obtain ⟨R, h1, h2, h3⟩ := ext {z, z'} (by
      intro y hy
      rw [mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl
      exacts [hz, hz']) ((Nat.add_le_add_right card_le_two 1).trans hb3)
    obtain ⟨h, hs, hT, _⟩ := rev a0 ha0 p0 hp0 R h2 h3
    exact (state h a0 hs).disjC z (hT ▸ mem_insert_of_mem (h1 (mem_insert_self _ _)))
      z' (hT ▸ mem_insert_of_mem (h1 (mem_insert_of_mem (mem_singleton_self _)))) w h1w h2w
  -- the positions `B` are independent
  have indepB : ∀ p ∈ B, ∀ p' ∈ B, ¬ G.Adj p p' := by
    intro p hp p' hp' hpp
    obtain ⟨a, ha, hap⟩ := (memB p).mp hp
    set x := f.symm p with hx
    have fx : f x = p := by simp [hx]
    have hxS : x ∈ S := (memS _).mpr (fx.symm ▸ hp)
    set σ := Equiv.swap u x with hσdef
    have hσ : ∀ w ∉ S, σ w = w := fun w hw =>
      Equiv.swap_apply_of_ne_of_ne (fun e : w = u => hw (by rw [e]; exact uS))
        (fun e : w = x => hw (by rw [e]; exact hxS))
    have σu : σ u = x := Equiv.swap_apply_left _ _
    have h1 := partner σ hσ a ha (by rw [σu, fx]; exact hap)
    have S1 := state _ _ h1
    set T := covT G (σ.trans f) u with hT
    have gu : (σ.trans f) u = p := by rw [Equiv.trans_apply, σu, fx]
    have aT : a ∈ T := mem_covT.mpr h1.conf
    have aZ : a ∉ Z := fun h => AS a ha (mem_of_mem_erase h)
    set K := T ∩ Z with hK
    have hKne : K.Nonempty := by
      set z := (σ.trans f).symm p' with hz
      have gz : (σ.trans f) z = p' := by simp [hz]
      have zT : z ∈ T := mem_covT.mpr (by rw [gu, gz]; exact hpp)
      refine ⟨z, mem_inter.mpr ⟨zT, mem_erase.mpr ⟨fun e => ?_, ?_⟩⟩⟩
      · rw [e, gu] at gz
        exact hpp.ne gz
      · refine (keep σ hσ z).mp ((memS _).mpr ?_)
        rw [← Equiv.trans_apply, gz]
        exact hp'
    have hKc : K.card + 1 ≤ b := by
      have h2 : K ⊆ T.erase a := fun w hw => by
        obtain ⟨h3, h4⟩ := mem_inter.mp hw
        exact mem_erase.mpr ⟨fun e => aZ (e ▸ h4), h3⟩
      have h3 := card_le_card h2
      have h4 := card_erase_add_one aT
      have := S1.cardT
      rw [← hT, ← hb] at this
      omega
    have hZK : (Z \ K).Nonempty := by
      rw [sdiff_nonempty]
      intro h
      have := card_le_card h
      omega
    have exch : ∀ z ∈ K, ∀ z' ∈ Z \ K, ∀ w, H.Adj z w ↔ H.Adj z' w := by
      intro z hz z' hz' w
      obtain ⟨zT, zZ⟩ := mem_inter.mp hz
      obtain ⟨z'Z, z'K⟩ := mem_sdiff.mp hz'
      have z'T : z' ∉ T := fun h => z'K (mem_inter.mpr ⟨h, z'Z⟩)
      have hzz : z ≠ z' := fun e => z'T (e ▸ zT)
      obtain ⟨zu, zS⟩ := mem_erase.mp zZ
      obtain ⟨z'u, z'S⟩ := mem_erase.mp z'Z
      set σ' := σ * Equiv.swap z z' with hσ'def
      have hσ' : ∀ y ∉ S, σ' y = y := fun y hy => by
        rw [hσ'def, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne
          (fun e : y = z => hy (by rw [e]; exact zS))
          (fun e : y = z' => hy (by rw [e]; exact z'S))]
        exact hσ y hy
      have σ'u : σ' u = x := by
        rw [hσ'def, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne zu.symm z'u.symm, σu]
      have h2 := partner σ' hσ' a ha (by rw [σ'u, fx]; exact hap)
      have S2 := state _ _ h2
      have memT' : ∀ y, y ∈ covT G (σ'.trans f) u ↔ Equiv.swap z z' y ∈ T := by
        intro y
        rw [hT, mem_covT, mem_covT]
        have e1 : (σ'.trans f) u = (σ.trans f) u := by
          rw [Equiv.trans_apply, Equiv.trans_apply, σ'u, σu]
        have e2 : (σ'.trans f) y = (σ.trans f) (Equiv.swap z z' y) := rfl
        rw [e1, e2]
      have sameC : ∀ y, y ∈ covC G H (σ'.trans f) u ↔ y ∈ covC G H (σ.trans f) u := fun y => by
        rw [memC σ' hσ' a h2, memC σ hσ a h1]
      have zC : ∀ y, H.Adj z y → y ∈ covC G H (σ.trans f) u := fun y hy =>
        mem_covC.mpr ⟨z, mem_covT.mp zT, hy⟩
      have z'T' : z' ∈ covT G (σ'.trans f) u := (memT' z').mpr (by
        rw [Equiv.swap_apply_right]; exact zT)
      constructor
      · intro hzw
        obtain ⟨t, ht, htw⟩ := mem_covC.mp ((sameC w).mpr (zC w hzw))
        have ht' : t ∈ covT G (σ'.trans f) u := mem_covT.mpr ht
        by_cases e : t = z'
        · exact e ▸ htw
        have h3 := (memT' t).mp ht'
        by_cases e2 : t = z
        · rw [e2, Equiv.swap_apply_left] at h3
          exact absurd h3 z'T
        rw [Equiv.swap_apply_of_ne_of_ne e2 e] at h3
        exact absurd (S1.disjC t h3 z zT w htw hzw) e2
      · intro hz'w
        have h3 : w ∈ covC G H (σ'.trans f) u := mem_covC.mpr ⟨z', mem_covT.mp z'T', hz'w⟩
        obtain ⟨t, ht, htw⟩ := mem_covC.mp ((sameC w).mp h3)
        have htT : t ∈ T := mem_covT.mpr ht
        by_cases e : t = z
        · exact e ▸ htw
        have e2 : t ≠ z' := fun e2 => z'T (e2 ▸ htT)
        have h4 : t ∈ covT G (σ'.trans f) u := (memT' t).mpr (by
          rw [Equiv.swap_apply_of_ne_of_ne e e2]; exact htT)
        exact absurd (S2.disjC t h4 z' z'T' w htw hz'w) e2
    obtain ⟨k, hk⟩ := hKne
    obtain ⟨o, ho⟩ := hZK
    have same : ∀ z ∈ Z, ∀ w, H.Adj z w ↔ H.Adj k w := by
      intro z hz w
      by_cases h : z ∈ K
      · exact (exch z h o ho w).trans (exch k hk o ho w).symm
      · exact (exch k hk z (mem_sdiff.mpr ⟨hz, h⟩) w).symm
    have kZ : k ∈ Z := (mem_inter.mp hk).2
    obtain ⟨m, hm⟩ := (H.degree_pos_iff_exists_adj k).mp (by have := Zdeg k kZ; omega)
    rcases eq_or_lt_of_le hb2 with hb3 | hb3
    swap
    · have oZ : o ∈ Z := (mem_sdiff.mp ho).1
      have ko : k ≠ o := fun e => (mem_sdiff.mp ho).2 (e ▸ hk)
      exact ko (Zdisj hb3 k kZ o oZ m hm ((same o oZ m).mpr hm))
    have hdb2 : d * b = 2 * d := by rw [← hb3, mul_comm]
    set M := H.neighborFinset k with hM
    have memM : ∀ y, y ∈ M ↔ H.Adj k y := fun y => mem_neighborFinset _ _ _
    have MZ : ∀ y ∈ M, y ∉ Z := fun y hy hyZ => by
      exact H.irrefl ((same y hyZ y).mpr ((memM y).mp hy))
    have big : ∀ y ∈ M, ∀ s : Finset α, Z ⊆ s → d < (s.filter (H.Adj y)).card := by
      intro y hy s hs
      have h2 : Z ⊆ s.filter (H.Adj y) := fun z hz =>
        mem_filter.mpr ⟨hs hz, ((same z hz y).mpr ((memM y).mp hy)).symm⟩
      have := card_le_card h2
      omega
    have hMd : M.card = d := by
      refine le_antisymm ?_ (by rw [hM, card_neighborFinset_eq_degree]; exact Zdeg k kZ)
      obtain ⟨y, hy, hyd⟩ := hd (M ∪ Z) ⟨k, mem_union_right _ kZ⟩
      rcases mem_union.mp hy with hyM | hyZ
      · have := big y hyM (M ∪ Z) subset_union_right
        omega
      refine (card_le_card fun z hz => ?_).trans hyd
      exact mem_filter.mpr ⟨mem_union_left _ hz, (same y hyZ z).mpr ((memM z).mp hz)⟩
    obtain ⟨R, h1R, h2R, h3R⟩ := ext {k} (singleton_subset_iff.mpr kZ) (by
      rw [card_singleton]; omega)
    have hRk : R = {k} := (eq_of_subset_of_card_le h1R (by rw [card_singleton]; omega)).symm
    obtain ⟨h, hs, hTh, _⟩ := rev a0 ha0 p0 hp0 R h2R h3R
    have mM : m ∈ M := (memM m).mpr hm
    have mT : m ∉ covT G h u := by
      rw [hTh, hRk, mem_insert, mem_singleton, not_or]
      refine ⟨fun e => ?_, hm.ne'⟩
      exact AZ a0 ha0 k kZ (e ▸ hm.symm)
    have h2 := (state h a0 hs).maxT m mT k
      (hTh ▸ mem_insert_of_mem (h1R (mem_singleton_self k)))
    have h3 := big m mM univ (subset_univ _)
    rw [← neighborFinset_eq_filter, card_neighborFinset_eq_degree] at h3
    rw [← card_neighborFinset_eq_degree H k, ← hM, hMd] at h2
    omega
  -- every `(b-1)`-subset of `Z` spans a graph without isolated vertices
  have nonisolated : ∀ R ⊆ Z, R.card + 1 = b → ∀ z ∈ R, ∃ t ∈ R, H.Adj t z := by
    intro R hR hRc z hz
    obtain ⟨h, hs, hTh, haa, hother, hRpos⟩ := rev a0 ha0 p0 hp0 R hR hRc
    have Sh := state h a0 hs
    have zZ := hR hz
    have hzC : z ∈ covC G H h u := by
      rw [Sh.memC]
      refine Or.inl ⟨fun hB' => ?_, fun e => AS a0 ha0 (e ▸ mem_of_mem_erase zZ)⟩
      obtain ⟨a', ha', h1⟩ := mem_biUnion.mp hB'
      rw [mem_neighborFinset] at h1
      by_cases e : a' = a0
      · rw [e, haa] at h1
        exact indepB p0 ((memB _).mpr ⟨a0, ha0, hp0⟩) (h z)
          ((memB _).mpr ⟨a0, ha0, (hRpos z hz).1⟩) h1
      · rw [hother a' ha' e] at h1
        exact e (S0.disjB a' ha' a0 ha0 _ h1 (hRpos z hz).1)
    obtain ⟨t, ht, htz⟩ := mem_covC.mp hzC
    have htT : t ∈ covT G h u := mem_covT.mpr ht
    rw [hTh, mem_insert] at htT
    rcases htT with e | htR
    · exact absurd (e ▸ htz) (AZ a0 ha0 z zZ)
    · exact ⟨t, htR, htz⟩
  obtain ⟨z0, hz0⟩ : Z.Nonempty := card_pos.mp (by omega)
  rcases eq_or_lt_of_le hb2 with hb3 | hb3
  · obtain ⟨t, ht, htz⟩ := nonisolated {z0} (singleton_subset_iff.mpr hz0)
      (by rw [card_singleton]; omega) z0 (mem_singleton_self _)
    rw [mem_singleton] at ht
    exact H.irrefl (ht ▸ htz)
  set Y := Z.filter (H.Adj z0) with hY
  have hY1 : Y.card ≤ 1 := card_le_one.mpr fun y hy y' hy' => by
    obtain ⟨h1, h2⟩ := mem_filter.mp hy
    obtain ⟨h3, h4⟩ := mem_filter.mp hy'
    exact Zdisj hb3 y h1 y' h3 z0 h2.symm h4.symm
  have hz0Y : z0 ∈ Z \ Y := mem_sdiff.mpr ⟨hz0, fun h => H.irrefl (mem_filter.mp h).2⟩
  have hsize : b - 1 ≤ (Z \ Y).card := by
    have := card_sdiff_add_card_eq_card (show Y ⊆ Z from filter_subset _ _)
    omega
  obtain ⟨R, h1, h2, h3⟩ := exists_subsuperset_card_eq (singleton_subset_iff.mpr hz0Y)
    (n := b - 1) (by rw [card_singleton]; omega) hsize
  obtain ⟨t, ht, htz⟩ := nonisolated R (h2.trans sdiff_subset) (by omega) z0
    (h1 (mem_singleton_self _))
  obtain ⟨htZ, htY⟩ := mem_sdiff.mp (h2 ht)
  exact htY (mem_filter.mpr ⟨htZ, htz.symm⟩)

/-! ## The classification -/

lemma topSum_one (G : SimpleGraph β) [Nonempty β] : topSum G 1 = G.maxDegree := by
  refine le_antisymm (topSum_one_le_maxDegree G) ?_
  obtain ⟨p, hp⟩ := G.exists_maximal_degree_vertex
  rw [hp]
  exact (sum_singleton (fun q => G.degree q) p).symm.le.trans (le_topSum G (card_singleton p).le)

/-- **Extremal pairs in the degree-sum packing theorem** (Kaul–Reiniger, Question 6). Let `G`
and `H` have `n` vertices, `b = Δ(G)`, let `H` be `d`-degenerate and `S_b(H) + S_d(G) ≤ n`.
Then `G` and `H` do not pack if and only if they belong to one of the two exceptional families. -/
theorem degree_sum_classification (G : SimpleGraph β) (H : SimpleGraph α)
    (hcard : Fintype.card α = Fintype.card β) (d : ℕ) (hd : IsDegenerate H d)
    (hS : topSum H G.maxDegree + topSum G d ≤ Fintype.card α) :
    ¬ Packs G H ↔ MatchingSideException G H d ∨ ForestSideException G H d := by
  refine ⟨fun hno => ?_, fun h => h.elim MatchingSideException.not_packs
    (ForestSideException.not_packs hcard)⟩
  -- both graphs have edges
  have noedge : (∀ x y, ¬ H.Adj x y) → False := fun h => by
    obtain ⟨f⟩ := Fintype.card_eq.mp hcard
    exact hno ⟨f, fun x y hxy => absurd hxy (h x y)⟩
  have hb0 : G.maxDegree ≠ 0 := by
    intro h0
    obtain ⟨f⟩ := Fintype.card_eq.mp hcard
    refine hno ⟨f, fun x y _ hG => ?_⟩
    have h1 := (G.degree_pos_iff_exists_adj (f x)).mpr ⟨_, hG⟩
    have h2 := G.degree_le_maxDegree (f x)
    omega
  have hd0 : d ≠ 0 := by
    intro h0
    refine noedge fun x y hxy => ?_
    obtain ⟨z, hz, hzd⟩ := hd {x, y} ⟨x, mem_insert_self _ _⟩
    have : (({x, y} : Finset α).filter (H.Adj z)).Nonempty := by
      rw [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact ⟨y, mem_filter.mpr ⟨mem_insert_of_mem (mem_singleton_self _), hxy⟩⟩
      · exact ⟨x, mem_filter.mpr ⟨mem_insert_self _ _, hxy.symm⟩⟩
    have := card_pos.mpr this
    omega
  rcases eq_or_lt_of_le (Nat.one_le_iff_ne_zero.mpr hb0) with hb1 | hb2
  · exact Or.inl (matching_side hcard hb1.symm hd hS hno)
  have hb2' : 2 ≤ G.maxDegree := hb2
  have hne : Nonempty β := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact hb0 (Nat.le_zero.mp (maxDegree_le_of_forall_degree_le _ _ fun p => isEmptyElim p))
  rcases eq_or_lt_of_le (Nat.one_le_iff_ne_zero.mpr hd0) with hd1 | hd2
  · subst hd1
    rw [topSum_one] at hS
    have hn : 0 < Fintype.card α := hcard ▸ Fintype.card_pos
    exact Or.inr ⟨rfl, hb2', (forest_classification G H hcard
      (isAcyclic_of_isDegenerate_one hd) hS hn).mp hno⟩
  obtain ⟨H', hle, hno', hmin⟩ := exists_minimal hno
  exact (no_two_two hcard (hd.anti hle) hb2' hd2
    ((Nat.add_le_add_right (topSum_mono hle _) _).trans hS) hno' hmin).elim

/-- Every exceptional pair attains equality in the hypothesis. -/
theorem degree_sum_equality (G : SimpleGraph β) (H : SimpleGraph α)
    (hcard : Fintype.card α = Fintype.card β) (d : ℕ) (hd : IsDegenerate H d)
    (hS : topSum H G.maxDegree + topSum G d ≤ Fintype.card α)
    (h : MatchingSideException G H d ∨ ForestSideException G H d) :
    topSum H G.maxDegree + topSum G d = Fintype.card α := by
  refine le_antisymm hS (not_lt.mp fun hlt => ?_)
  exact (degree_sum_classification G H hcard d hd hS).mpr h
    (packs_of_topSum_lt G H hcard d hd hlt)

/-- **Equality still packs for `b, d ≥ 2`.** -/
theorem packs_of_topSum_le (G : SimpleGraph β) (H : SimpleGraph α)
    (hcard : Fintype.card α = Fintype.card β) (d : ℕ) (hd : IsDegenerate H d)
    (hb : 2 ≤ G.maxDegree) (hd2 : 2 ≤ d)
    (hS : topSum H G.maxDegree + topSum G d ≤ Fintype.card α) : Packs G H := by
  by_contra hno
  rcases (degree_sum_classification G H hcard d hd hS).mp hno with h | h
  · have : G.maxDegree ≤ 1 := G.maxDegree_le_of_forall_degree_le 1 fun p => (h.1 p).le
    omega
  · have := h.1
    omega

end

end KaulReinigerGraphPacking
