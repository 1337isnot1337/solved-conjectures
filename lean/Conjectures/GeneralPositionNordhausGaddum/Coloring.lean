import Conjectures.GeneralPositionNordhausGaddum.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The mixed inequality `χ_{gp,i}(G) + χ(Ḡ) ≤ n + 1`, assuming the matching lemma

This file carries out the colouring construction of `PROOF.md` ("Assembling the colouring in the
original graph metric"), taking the matching lemma for vertex-critical graphs with connected
complements as a hypothesis (`MatchingProperty`); the matching lemma is proved in later files.
-/

open Finset

namespace GeneralPositionNordhausGaddum

open SimpleGraph

noncomputable section

open Classical

set_option linter.unusedSectionVars false

variable {V : Type*} [DecidableEq V]

/-- `J[C]` is vertex-critical. -/
def Critical (J : SimpleGraph V) (C : Finset V) : Prop :=
  ∀ v ∈ C, chiOn J (C.erase v) < chiOn J C

/-- The complement of `J[C]` is connected. -/
def CoConnected (J : SimpleGraph V) (C : Finset V) : Prop :=
  ∀ u ∈ C, ∀ v ∈ C, ReachIn Jᶜ C u v

/-- The conclusion of the matching lemma for `J[C]`: for every `x ∈ C`, `J[C - x]` has a matching
with `χ(J[C]) - 1` edges. -/
def MatchingProperty (J : SimpleGraph V) (C : Finset V) : Prop :=
  ∀ x ∈ C, ∃ M, IsMatchingOn J (C.erase x) M ∧ 2 * (chiOn J C - 1) ≤ (covered M (C.erase x)).card

/-! ## The nearest-unused ordering -/

/-- Greedy (nearest-unused) property of a list. -/
def Greedy (δ : V → V → ℕ) (U : Finset V) (l : List V) : Prop :=
  ∀ i (hi : i + 1 < l.length), ∀ b ∈ U, δ l[i] b < δ l[i] l[i + 1] → b ∈ l.take (i + 1)

lemma greedy_aux (δ : V → V → ℕ) (U : Finset V) : ∀ n, n ≤ U.card →
    ∃ l : List V, l.length = n ∧ l.Nodup ∧ (∀ v ∈ l, v ∈ U) ∧ Greedy δ U l := by
  intro n
  induction n with
  | zero => intro _; exact ⟨[], rfl, List.nodup_nil, by simp, fun i hi => by simp at hi⟩
  | succ n ih =>
    intro hn
    obtain ⟨l, hlen, hnd, hsub, hgr⟩ := ih (by omega)
    set R := U.filter (fun v => v ∉ l) with hR
    have hRne : R.Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty] at h
      have : U ⊆ l.toFinset := by
        intro v hv
        by_contra hv'
        have : v ∈ R := mem_filter.mpr ⟨hv, by simpa using hv'⟩
        rw [h] at this; simp at this
      have := card_le_card this
      rw [List.toFinset_card_of_nodup hnd] at this
      omega
    by_cases hn0 : n = 0
    · subst hn0
      obtain ⟨a, ha⟩ := hRne
      refine ⟨[a], by simp, List.nodup_singleton a, ?_, fun i hi => by simp at hi⟩
      intro v hv; simp at hv; subst hv; exact (mem_filter.mp ha).1
    · have hlpos : n - 1 < l.length := by omega
      obtain ⟨a, haR, hamin⟩ := exists_min_image R (δ l[n - 1]) hRne
      have haU := (mem_filter.mp haR).1
      have hal := (mem_filter.mp haR).2
      refine ⟨l ++ [a], by simp [hlen], ?_, ?_, ?_⟩
      · rw [List.nodup_append]
        exact ⟨hnd, List.nodup_singleton a, by simp; intro x hx hxa; subst hxa; exact hal hx⟩
      · intro v hv
        simp only [List.mem_append, List.mem_singleton] at hv
        rcases hv with hv | rfl
        · exact hsub v hv
        · exact haU
      · intro i hi b hb hlt
        simp only [List.length_append, List.length_singleton] at hi
        by_cases hi' : i + 1 < l.length
        · rw [List.getElem_append_left (by omega), List.getElem_append_left hi'] at hlt
          rw [List.take_append_of_le_length (by omega)]
          exact hgr i hi' b hb hlt
        · have hieq : i = n - 1 := by omega
          subst hieq
          rw [List.getElem_append_left (by omega)] at hlt
          have h2 : (l ++ [a])[n - 1 + 1]'(by simp; omega) = a := by
            rw [List.getElem_append_right (by omega)]; simp
          rw [h2] at hlt
          rw [List.take_append_of_le_length (by omega), show n - 1 + 1 = l.length by omega,
            List.take_length]
          by_contra hbl
          have : b ∈ R := mem_filter.mpr ⟨hb, hbl⟩
          exact absurd (hamin b this) (not_le.mpr hlt)

lemma exists_greedy_list (δ : V → V → ℕ) (U : Finset V) :
    ∃ l : List V, l.Nodup ∧ l.toFinset = U ∧ Greedy δ U l := by
  obtain ⟨l, hlen, hnd, hsub, hgr⟩ := greedy_aux δ U U.card le_rfl
  refine ⟨l, hnd, ?_, hgr⟩
  apply eq_of_subset_of_card_le
  · intro v hv; exact hsub v (List.mem_toFinset.mp hv)
  · rw [List.toFinset_card_of_nodup hnd, hlen]

/-! ## Leaving a component of `G[W]` -/

lemma exists_exit {G : SimpleGraph V} {W C : Finset V} (hC : C ∈ comps G W) {x u : V}
    (p : G.Walk x u) (hx : x ∈ C) (hu : u ∉ W) :
    ∃ b c, b ∉ W ∧ c ∈ C ∧ G.Adj c b ∧ ∃ q : G.Walk b u, q.length < p.length := by
  induction p with
  | nil => exact absurd (comps_subset hC hx) hu
  | @cons x y u h p ih =>
    by_cases hy : y ∈ W
    · obtain ⟨b, c, hb, hc, hcb, q, hq⟩ := ih (comps_closed hC hx hy h) hu
      exact ⟨b, c, hb, hc, hcb, q, by simp; omega⟩
    · exact ⟨y, x, hy, hx, h, p, by simp⟩

/-! ## Minimal chromatic subsets -/

lemma critical_of_minimal {G : SimpleGraph V} {K W : Finset V}
    (hWchi : chiOn Gᶜ W = chiOn Gᶜ K) (hWK : W ⊆ K)
    (hmin : ∀ W' ⊆ K, chiOn Gᶜ W' = chiOn Gᶜ K → W.card ≤ W'.card)
    {C : Finset V} (hC : C ∈ comps G W) : Critical Gᶜ C := by
  intro v hv
  by_contra hcon
  push Not at hcon
  have hCW := comps_subset hC
  have hvW := hCW hv
  -- `W - v = (C - v) ∪ (W \ C)`, joined in the complement
  have hjoin : ∀ a ∈ C.erase v, ∀ b ∈ W \ C, Gᶜ.Adj a b := by
    intro a ha b hb
    have haC := (mem_erase.mp ha).2
    have hbW := (mem_sdiff.mp hb).1
    have hbC := (mem_sdiff.mp hb).2
    rw [compl_adj]
    refine ⟨fun h => hbC (h ▸ haC), fun hab => hbC (comps_closed hC haC hbW hab)⟩
  have hdisj : Disjoint (C.erase v) (W \ C) := by
    rw [Finset.disjoint_left]; intro a ha hb; exact (mem_sdiff.mp hb).2 (mem_erase.mp ha).2
  have h1 := chiOn_join hdisj hjoin
  have hunion : C.erase v ∪ W \ C = W.erase v := by
    ext a; simp only [mem_union, mem_erase, mem_sdiff]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, hCW h2⟩
      · exact ⟨fun h => h2 (h ▸ hv), h1⟩
    · rintro ⟨h1, h2⟩
      by_cases h : a ∈ C
      · left; exact ⟨h1, h⟩
      · right; exact ⟨h2, h⟩
  rw [hunion] at h1
  have h2 : chiOn Gᶜ W ≤ chiOn Gᶜ C + chiOn Gᶜ (W \ C) := by
    have := chiOn_union_le (J := Gᶜ) C (W \ C)
    rwa [union_sdiff_of_subset hCW] at this
  have h3 : chiOn Gᶜ (W.erase v) ≤ chiOn Gᶜ W := chiOn_mono (erase_subset v W)
  have heq : chiOn Gᶜ (W.erase v) = chiOn Gᶜ K := by omega
  have := hmin (W.erase v) ((erase_subset v W).trans hWK) heq
  rw [card_erase_of_mem hvW] at this
  have : 0 < W.card := card_pos.mpr ⟨v, hvW⟩
  omega

lemma coConnected_of_comps {G : SimpleGraph V} {W C : Finset V} (hC : C ∈ comps G W) :
    CoConnected Gᶜ C := by
  intro u hu v hv
  rw [compl_compl]
  exact comps_reachIn hC hu hv

/-! ## Assembling the colouring -/

/-- The counting and pair-class part of the construction, for given roots and colours of the
"special" vertices (outside `W`, or roots). -/
lemma assembly (G : SimpleGraph V)
    (hML : ∀ C : Finset V, Critical Gᶜ C → CoConnected Gᶜ C → MatchingProperty Gᶜ C)
    (K W : Finset V) (hWK : W ⊆ K) (hWchi : chiOn Gᶜ W = chiOn Gᶜ K)
    (hcrit : ∀ C ∈ comps G W, Critical Gᶜ C)
    (root : Finset V → V) (hroot : ∀ C ∈ comps G W, root C ∈ C) (rc : V → ℕ)
    (hrc : ∀ v ∈ K, (v ∉ W ∨ v = root (compOf G W v)) → rc v ≤ (K \ W).card)
    (hind : ∀ v ∈ K, ∀ w ∈ K, (v ∉ W ∨ v = root (compOf G W v)) →
      (w ∉ W ∨ w = root (compOf G W w)) → rc v = rc w → ¬ G.Adj v w)
    (hmet : ∀ x ∈ K, ∀ y ∈ K, ∀ z ∈ K, (x ∉ W ∨ x = root (compOf G W x)) →
      (y ∉ W ∨ y = root (compOf G W y)) → (z ∉ W ∨ z = root (compOf G W z)) →
      rc x = rc y → rc y = rc z → x ≠ y → y ≠ z → x ≠ z →
      G.dist x z ≠ G.dist x y + G.dist y z) :
    ∃ c : V → Sym2 V ⊕ ℕ, (∀ v ∈ K, ∀ w ∈ K, c v = c w → ¬ G.Adj v w) ∧
      (∀ x ∈ K, ∀ y ∈ K, ∀ z ∈ K, c x = c y → c y = c z → x ≠ y → y ≠ z → x ≠ z →
        G.dist x z ≠ G.dist x y + G.dist y z) ∧
      (K.image c).card + chiOn Gᶜ K ≤ K.card + 1 := by
  set CS := comps G W with hCS
  have hcoc : ∀ C ∈ CS, CoConnected Gᶜ C := fun C hC => coConnected_of_comps hC
  -- the matchings
  have hMex : ∀ C ∈ CS, ∃ M, IsMatchingOn Gᶜ (C.erase (root C)) M ∧
      2 * (chiOn Gᶜ C - 1) ≤ (covered M (C.erase (root C))).card :=
    fun C hC => hML C (hcrit C hC) (hcoc C hC) (root C) (hroot C hC)
  let Mf : Finset V → SimpleGraph V := fun C => if h : C ∈ CS then (hMex C h).choose else ⊥
  have hMf : ∀ C ∈ CS, IsMatchingOn Gᶜ (C.erase (root C)) (Mf C) ∧
      2 * (chiOn Gᶜ C - 1) ≤ (covered (Mf C) (C.erase (root C))).card := by
    intro C hC; simp only [Mf, hC, ↓reduceDIte]; exact (hMex C hC).choose_spec
  let M : SimpleGraph V :=
    { Adj := fun u v => ∃ C ∈ CS, (Mf C).Adj u v
      symm := ⟨fun u v ⟨C, hC, h⟩ => ⟨C, hC, h.symm⟩⟩
      loopless := ⟨fun u ⟨C, _, h⟩ => (Mf C).loopless.1 u h⟩ }
  -- the non-root vertices of `W`
  set X := W.filter (fun v => v ≠ root (compOf G W v)) with hX
  have hMadj : ∀ {u v}, M.Adj u v → ∃ C ∈ CS, u ∈ C.erase (root C) ∧ v ∈ C.erase (root C) ∧
      (Mf C).Adj u v := by
    rintro u v ⟨C, hC, h⟩
    exact ⟨C, hC, (hMf C hC).1.mem h, (hMf C hC).1.mem' h, h⟩
  have hmemX : ∀ C ∈ CS, ∀ u ∈ C.erase (root C), u ∈ X := by
    intro C hC u hu
    have huC := (mem_erase.mp hu).2
    refine mem_filter.mpr ⟨comps_subset hC huC, ?_⟩
    rw [← comps_eq_compOf hC huC]; exact (mem_erase.mp hu).1
  have hM : IsMatchingOn Gᶜ X M := by
    refine ⟨fun u v h => ?_, fun u v h => ?_, fun u v w h1 h2 => ?_⟩
    · obtain ⟨C, hC, _, _, h⟩ := hMadj h; exact (hMf C hC).1.le h
    · obtain ⟨C, hC, hu, _, _⟩ := hMadj h; exact hmemX C hC u hu
    · obtain ⟨C, hC, hu, _, h1⟩ := hMadj h1
      obtain ⟨C', hC', hu', _, h2⟩ := hMadj h2
      have : C = C' := by
        by_contra hne
        exact Finset.disjoint_left.mp (comps_disjoint hC hC' hne) (mem_erase.mp hu).2
          (mem_erase.mp hu').2
      subst this
      exact (hMf C hC).1.uniq h1 h2
  -- counting the pair colours
  have hXcl : ∀ v ∈ X, ∀ w, M.Adj v w → w ∈ X := by
    intro v _ w h; obtain ⟨C, hC, _, hw, _⟩ := hMadj h; exact hmemX C hC w hw
  have hcount := hM.two_mul_card_image_pairColor_le X hXcl
  have hcovsum : ∑ C ∈ CS, 2 * (chiOn Gᶜ C - 1) ≤ (X.filter (fun v => ∃ w, M.Adj v w)).card := by
    calc ∑ C ∈ CS, 2 * (chiOn Gᶜ C - 1) ≤ ∑ C ∈ CS, (covered (Mf C) (C.erase (root C))).card :=
          sum_le_sum fun C hC => (hMf C hC).2
      _ = (CS.biUnion fun C => covered (Mf C) (C.erase (root C))).card := by
          rw [card_biUnion]
          intro C hC C' hC' hne
          exact Finset.disjoint_of_subset_left ((filter_subset _ _).trans (erase_subset _ _))
            (Finset.disjoint_of_subset_right ((filter_subset _ _).trans (erase_subset _ _))
              (comps_disjoint hC hC' hne))
      _ ≤ _ := by
          apply card_le_card
          intro v hv
          simp only [mem_biUnion, covered, mem_filter] at hv
          obtain ⟨C, hC, hv, w, hw⟩ := hv
          exact mem_filter.mpr ⟨hmemX C hC v hv, w, ⟨C, hC, hw⟩⟩
  -- `|X| = |W| - #components`
  have hXcard : X.card + CS.card = W.card := by
    have hroots : W.filter (fun v => v = root (compOf G W v)) = CS.image root := by
      ext v; simp only [mem_filter, mem_image]
      constructor
      · rintro ⟨hv, he⟩; exact ⟨compOf G W v, compOf_mem_comps hv, he.symm⟩
      · rintro ⟨C, hC, rfl⟩
        have h := hroot C hC
        exact ⟨comps_subset hC h, by rw [← comps_eq_compOf hC h]⟩
    have hinj : (CS.image root).card = CS.card := by
      apply card_image_of_injOn
      intro C hC C' hC' he
      by_contra hne
      exact Finset.disjoint_left.mp (comps_disjoint hC hC' hne) (hroot C hC)
        (show root C ∈ C' from he ▸ hroot C' hC')
    rw [← hinj, ← hroots, hX, add_comm]
    have := card_filter_add_card_filter_not (s := W) (fun v => v = root (compOf G W v))
    omega
  have hchiW : chiOn Gᶜ W ≤ ∑ C ∈ CS, chiOn Gᶜ C := by
    have : CS.biUnion id = W := by
      ext v; simp only [mem_biUnion, id]
      constructor
      · rintro ⟨C, hC, hv⟩; exact comps_subset hC hv
      · intro hv; exact ⟨_, compOf_mem_comps hv, self_mem_compOf hv⟩
    have h := chiOn_biUnion_le (J := Gᶜ) CS id
    rwa [this] at h
  have hpos : ∀ C ∈ CS, 1 ≤ chiOn Gᶜ C := fun C hC => chiOn_pos (comps_nonempty hC)
  have hsum2 : ∑ C ∈ CS, 2 * (chiOn Gᶜ C - 1) + 2 * CS.card = 2 * ∑ C ∈ CS, chiOn Gᶜ C := by
    rw [card_eq_sum_ones, mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl; intro C hC; have := hpos C hC; omega
  -- the colouring
  let special : V → Prop := fun v => v ∉ W ∨ v = root (compOf G W v)
  let c : V → Sym2 V ⊕ ℕ := fun v => if special v then Sum.inr (rc v) else Sum.inl (pairColor M v)
  have hcX : ∀ v, ¬ special v ↔ v ∈ X := by
    intro v; simp only [special, hX, mem_filter, not_or, not_not]
  refine ⟨c, ?_, ?_, ?_⟩
  · -- independence
    intro v hv w hw hc hadj
    by_cases hsv : special v <;> by_cases hsw : special w <;>
      simp only [c, hsv, hsw, ↓reduceIte, reduceCtorEq, Sum.inr.injEq, Sum.inl.injEq] at hc
    · exact hind v hv w hw hsv hsw hc hadj
    · have hvw : v ≠ w := G.ne_of_adj hadj
      have := hM.le (hM.adj_of_pairColor_eq hvw hc)
      exact ((compl_adj _ _ _).mp this).2 hadj
  · -- general position
    intro x hx y hy z hz hxy hyz hxy' hyz' hxz'
    by_cases hsx : special x <;> by_cases hsy : special y <;>
      simp only [c, hsx, hsy, ↓reduceIte, reduceCtorEq, Sum.inr.injEq, Sum.inl.injEq] at hxy
    · by_cases hsz : special z <;>
        simp only [c, hsy, hsz, ↓reduceIte, reduceCtorEq, Sum.inr.injEq] at hyz
      exact hmet x hx y hy z hz hsx hsy hsz hxy hyz hxy' hyz' hxz'
    · by_cases hsz : special z <;>
        simp only [c, hsy, hsz, ↓reduceIte, reduceCtorEq, Sum.inl.injEq] at hyz
      have h1 := hM.adj_of_pairColor_eq hxy' hxy
      have h2 := hM.adj_of_pairColor_eq hyz' hyz
      exact absurd (hM.uniq h1.symm h2) (by intro h; exact hxz' h)
  · -- counting
    have hsub : K.image c ⊆ (X.image (pairColor M)).map Function.Embedding.inl ∪
        (range ((K \ W).card + 1)).map Function.Embedding.inr := by
      intro a ha
      simp only [mem_image] at ha
      obtain ⟨v, hv, rfl⟩ := ha
      simp only [c, mem_union, mem_map, mem_image, mem_range, Function.Embedding.inl_apply,
        Function.Embedding.inr_apply]
      by_cases hs : special v
      · right; exact ⟨rc v, by have := hrc v hv hs; omega, by simp [hs]⟩
      · left; exact ⟨pairColor M v, ⟨v, (hcX v).mp hs, rfl⟩, by simp [hs]⟩
    have h1 := (card_le_card hsub).trans (card_union_le _ _)
    simp only [card_map, card_range] at h1
    have hKW : (K \ W).card + W.card = K.card := card_sdiff_add_card_eq_card hWK
    rw [← hWchi]
    omega


lemma reachIn_of_closed {G : SimpleGraph V} {K : Finset V}
    (hcl : ∀ v ∈ K, ∀ w, G.Adj v w → w ∈ K) {v w : V} (hv : v ∈ K) (p : G.Walk v w) :
    ReachIn G K v w := by
  induction p with
  | nil => exact Relation.ReflTransGen.refl
  | @cons a b c h p ih =>
    exact Relation.ReflTransGen.head ⟨hv, hcl a hv b h, h⟩ (ih (hcl a hv b h))

lemma dist_eq_two {G : SimpleGraph V} {v w a : V} (hne : v ≠ w) (hnadj : ¬ G.Adj v w)
    (hv : G.Adj a v) (hw : G.Adj a w) : G.dist v w = 2 := by
  apply le_antisymm
  · have := G.dist_le (Walk.cons hv.symm (Walk.cons hw Walk.nil)); simpa using this
  · exact (Reachable.one_lt_dist_of_ne_of_not_adj (hv.symm.reachable.trans hw.reachable) hne
      hnadj)

/-- The colouring construction inside one connected component `K` of `G`. -/
theorem component_coloring (G : SimpleGraph V)
    (hML : ∀ C : Finset V, Critical Gᶜ C → CoConnected Gᶜ C → MatchingProperty Gᶜ C)
    (K : Finset V) (hKne : K.Nonempty) (hcl : ∀ v ∈ K, ∀ w, G.Adj v w → w ∈ K)
    (hconn : ∀ v ∈ K, ∀ w ∈ K, G.Reachable v w) :
    ∃ c : V → Sym2 V ⊕ ℕ, (∀ v ∈ K, ∀ w ∈ K, c v = c w → ¬ G.Adj v w) ∧
      (∀ x ∈ K, ∀ y ∈ K, ∀ z ∈ K, c x = c y → c y = c z → x ≠ y → y ≠ z → x ≠ z →
        G.dist x z ≠ G.dist x y + G.dist y z) ∧
      (K.image c).card + chiOn Gᶜ K ≤ K.card + 1 := by
  -- a minimal subset carrying the chromatic number of the complement
  set F := K.powerset.filter (fun W => chiOn Gᶜ W = chiOn Gᶜ K) with hF
  obtain ⟨W, hWF, hWmin⟩ := exists_min_image F card ⟨K, by simp [hF]⟩
  have hWK : W ⊆ K := mem_powerset.mp (mem_filter.mp hWF).1
  have hWchi : chiOn Gᶜ W = chiOn Gᶜ K := (mem_filter.mp hWF).2
  have hmin : ∀ W' ⊆ K, chiOn Gᶜ W' = chiOn Gᶜ K → W.card ≤ W'.card :=
    fun W' h1 h2 => hWmin W' (mem_filter.mpr ⟨mem_powerset.mpr h1, h2⟩)
  have hcrit : ∀ C ∈ comps G W, Critical Gᶜ C := fun C hC => critical_of_minimal hWchi hWK hmin hC
  by_cases hU : K \ W = ∅
  · -- `W = K`: a single component
    have hWeq : W = K := by
      apply le_antisymm hWK; intro v hv; by_contra h
      have : v ∈ K \ W := mem_sdiff.mpr ⟨hv, h⟩
      rw [hU] at this; simp at this
    subst hWeq
    obtain ⟨x0, hx0⟩ := hKne
    have hcomp : ∀ v ∈ W, compOf G W v = W := by
      intro v hv; apply le_antisymm (compOf_subset W v)
      intro w hw
      obtain ⟨p⟩ := hconn v hv w hw
      exact mem_compOf.mpr ⟨hw, reachIn_of_closed hcl hv p⟩
    refine assembly G hML W W le_rfl rfl hcrit (fun _ => x0) ?_ (fun _ => 0) ?_ ?_ ?_
    · intro C hC; obtain ⟨v, hv, rfl⟩ := mem_comps.mp hC; rw [hcomp v hv]; exact hx0
    · intro _ _ _; exact Nat.zero_le _
    · intro v hv w hw hsv hsw _
      simp only [hv, hw, not_true_eq_false, false_or] at hsv hsw
      rw [hsv, hsw]; exact G.loopless.1 x0
    · intro x hx y hy z hz hsx hsy _ _ _ hxy _ _
      simp only [hx, hy, not_true_eq_false, false_or] at hsx hsy
      exact absurd (hsx.trans hsy.symm) hxy
  · -- `U = K \ W` is nonempty: use the nearest-unused order of `U`
    set U := K \ W with hUdef
    obtain ⟨l, hnd, hlU, hgr⟩ := exists_greedy_list G.dist U
    have hmemU : ∀ v, v ∈ l ↔ v ∈ U := fun v => by rw [← hlU, List.mem_toFinset]
    have hlen : l.length = U.card := by rw [← hlU, List.toFinset_card_of_nodup hnd]
    let P : Finset V → ℕ → Prop := fun C j => ∃ h : j < l.length, ∃ c ∈ C, G.Adj l[j] c
    have hPex : ∀ C ∈ comps G W, ∃ j, P C j := by
      intro C hC
      obtain ⟨x, hx⟩ := comps_nonempty hC
      obtain ⟨u, hu⟩ := nonempty_iff_ne_empty.mpr hU
      have huK := (mem_sdiff.mp hu).1
      have huW := (mem_sdiff.mp hu).2
      obtain ⟨p⟩ := hconn x (hWK (comps_subset hC hx)) u huK
      obtain ⟨b, c, hbW, hcC, hcb, _⟩ := exists_exit hC p hx huW
      have hbU : b ∈ U := mem_sdiff.mpr ⟨hcl c (hWK (comps_subset hC hcC)) b hcb, hbW⟩
      have hbl := (hmemU b).mpr hbU
      refine ⟨l.idxOf b, List.idxOf_lt_length_of_mem hbl, c, hcC, ?_⟩
      rw [List.getElem_idxOf]; exact hcb.symm
    let anchor : Finset V → ℕ := fun C => if h : ∃ j, P C j then Nat.find h else 0
    have hanchor : ∀ C ∈ comps G W, P C (anchor C) := by
      intro C hC; simp only [anchor, hPex C hC, ↓reduceDIte]; exact Nat.find_spec (hPex C hC)
    have hanchor_min : ∀ C ∈ comps G W, ∀ j, P C j → anchor C ≤ j := by
      intro C hC j hj; simp only [anchor, hPex C hC, ↓reduceDIte]; exact Nat.find_min' _ hj
    obtain ⟨x0, _⟩ := hKne
    let root : Finset V → V := fun C =>
      if h : ∃ c ∈ C, ∃ hj : anchor C < l.length, G.Adj l[anchor C] c then h.choose else x0
    have hroot' : ∀ C ∈ comps G W, ∃ hj : anchor C < l.length, root C ∈ C ∧
        G.Adj l[anchor C] (root C) := by
      intro C hC
      obtain ⟨hj, c, hc, hadj⟩ := hanchor C hC
      have h : ∃ c ∈ C, ∃ hj : anchor C < l.length, G.Adj l[anchor C] c := ⟨c, hc, hj, hadj⟩
      simp only [root, h, ↓reduceDIte]
      obtain ⟨h1, h2, h3⟩ := h.choose_spec
      exact ⟨h2, h1, h3⟩
    have hroot : ∀ C ∈ comps G W, root C ∈ C := fun C hC => (hroot' C hC).2.1
    let rc : V → ℕ := fun v => if v ∈ W then anchor (compOf G W v) else l.idxOf v + 1
    -- facts about the special vertices
    have hrootW : ∀ v ∈ W, v = root (compOf G W v) →
        ∃ hj : anchor (compOf G W v) < l.length, G.Adj l[anchor (compOf G W v)] v := by
      intro v hv he
      obtain ⟨hj, _, hadj⟩ := hroot' _ (compOf_mem_comps hv)
      refine ⟨hj, ?_⟩
      rw [← he] at hadj; exact hadj
    -- a vertex of `U` adjacent to a component comes no earlier than its anchor
    have hanchor_le : ∀ C ∈ comps G W, ∀ b ∈ U, ∀ c ∈ C, G.Adj b c → anchor C ≤ l.idxOf b := by
      intro C hC b hb c hc hbc
      have hbl := (hmemU b).mpr hb
      apply hanchor_min C hC
      refine ⟨List.idxOf_lt_length_of_mem hbl, c, hc, ?_⟩
      rw [List.getElem_idxOf]; exact hbc
    -- distance from the previous vertex of the order to a root
    have hdist : ∀ u ∈ U, ∀ v ∈ W, v = root (compOf G W v) →
        ∀ hj : l.idxOf u + 1 < l.length, anchor (compOf G W v) = l.idxOf u + 1 →
        G.dist u v = G.dist u l[l.idxOf u + 1] + 1 := by
      intro u hu v hv hroot_v hj hanc
      have hul := (hmemU u).mpr hu
      have hlu : l[l.idxOf u]'(List.idxOf_lt_length_of_mem hul) = u := List.getElem_idxOf _
      set a := l[l.idxOf u + 1] with ha
      obtain ⟨hj', hadj⟩ := hrootW v hv hroot_v
      have hadj' : G.Adj a v := by
        have : l[anchor (compOf G W v)] = a := by simp only [ha, hanc]
        rw [← this]; exact hadj
      have huK := (mem_sdiff.mp hu).1
      have hvK := hWK hv
      apply le_antisymm
      · have := (hconn u huK a (hcl v hvK a hadj'.symm)).dist_triangle_left v
        rw [dist_eq_one_iff_adj.mpr hadj'] at this; exact this
      · by_contra hlt
        push Not at hlt
        have hle : G.dist u v ≤ G.dist u a := by omega
        obtain ⟨p, hp⟩ := (hconn v hvK u huK).exists_walk_length_eq_dist
        obtain ⟨b, c, hbW, hcC, hcb, q, hq⟩ :=
          exists_exit (compOf_mem_comps hv) p (self_mem_compOf hv) (mem_sdiff.mp hu).2
        have hcK : c ∈ K := hWK (compOf_subset W v hcC)
        have hbU : b ∈ U := mem_sdiff.mpr ⟨hcl c hcK b hcb, hbW⟩
        have hdb : G.dist u b < G.dist u a := by
          have := G.dist_le q
          rw [G.dist_comm] at hp
          rw [G.dist_comm]; omega
        have hgreedy := hgr (l.idxOf u) hj b hbU (by rw [hlu]; exact hdb)
        have hbl := (hmemU b).mpr hbU
        rw [List.mem_take_iff_idxOf_lt hbl] at hgreedy
        have := hanchor_le _ (compOf_mem_comps hv) b hbU c hcC hcb.symm
        omega
    refine assembly G hML K W hWK hWchi hcrit root hroot rc ?_ ?_ ?_
    · intro v hv hs
      simp only [rc]
      split_ifs with hvW
      · obtain ⟨hj, _⟩ := hrootW v hvW (hs.resolve_left (not_not.mpr hvW))
        rw [← hlen]; omega
      · have := List.idxOf_lt_length_of_mem ((hmemU v).mpr (mem_sdiff.mpr ⟨hv, hvW⟩))
        rw [← hlen]; omega
    · intro v hv w hw hsv hsw hrc hadj
      simp only [rc] at hrc
      by_cases hvW : v ∈ W <;> by_cases hwW : w ∈ W <;> simp only [hvW, hwW, ↓reduceIte] at hrc
      · -- two roots
        have hv' := hsv.resolve_left (not_not.mpr hvW)
        have hw' := hsw.resolve_left (not_not.mpr hwW)
        have hwC : w ∈ compOf G W v := comps_closed (compOf_mem_comps hvW) (self_mem_compOf hvW)
          hwW hadj
        rw [compOf_eq hwC] at hw'
        exact G.loopless.1 v (by rw [hv', ← hw'] at hadj ⊢; exact hadj)
      · -- root and vertex of `U`
        have := hanchor_le _ (compOf_mem_comps hvW) w (mem_sdiff.mpr ⟨hw, hwW⟩) v
          (self_mem_compOf hvW) hadj.symm
        omega
      · have := hanchor_le _ (compOf_mem_comps hwW) v (mem_sdiff.mpr ⟨hv, hvW⟩) w
          (self_mem_compOf hwW) hadj
        omega
      · have : v = w := (List.idxOf_inj ((hmemU v).mpr (mem_sdiff.mpr ⟨hv, hvW⟩))).mp (by omega)
        subst this; exact G.loopless.1 v hadj
    · intro x hx y hy z hz hsx hsy hsz hxy hyz hne1 hne2 hne3
      -- distances between two roots with the same anchor
      have hroots : ∀ v ∈ W, ∀ w ∈ W, v = root (compOf G W v) → w = root (compOf G W w) →
          v ≠ w → anchor (compOf G W v) = anchor (compOf G W w) → G.dist v w = 2 := by
        intro v hv w hw hv' hw' hne hanc
        obtain ⟨hj, hadjv⟩ := hrootW v hv hv'
        obtain ⟨hj', hadjw⟩ := hrootW w hw hw'
        have hnadj : ¬ G.Adj v w := by
          intro hadj
          have hwC : w ∈ compOf G W v := comps_closed (compOf_mem_comps hv) (self_mem_compOf hv)
            hw hadj
          rw [compOf_eq hwC] at hw'
          exact hne (hv'.trans hw'.symm)
        have : l[anchor (compOf G W w)] = l[anchor (compOf G W v)] := by simp only [hanc]
        rw [this] at hadjw
        exact dist_eq_two hne hnadj hadjv hadjw
      -- distance from a vertex of `U` to a root whose anchor follows it
      have hUroot : ∀ u ∈ K, u ∉ W → ∀ v ∈ W, v = root (compOf G W v) →
          l.idxOf u + 1 = anchor (compOf G W v) →
          ∃ D, 1 ≤ D ∧ G.dist u v = D + 1 := by
        intro u hu huW v hv hv' hanc
        obtain ⟨hj, _⟩ := hrootW v hv hv'
        have huU : u ∈ U := mem_sdiff.mpr ⟨hu, huW⟩
        have hj2 : l.idxOf u + 1 < l.length := by omega
        refine ⟨G.dist u l[l.idxOf u + 1], ?_, hdist u huU v hv hv' hj2 hanc.symm⟩
        have hul := (hmemU u).mpr huU
        have hne : u ≠ l[l.idxOf u + 1] := by
          intro h
          have h2 : l.idxOf (l[l.idxOf u + 1]) = l.idxOf u + 1 := List.Nodup.idxOf_getElem hnd _ _
          rw [← h] at h2; omega
        exact (hconn u hu _ (by
          have := List.getElem_mem hj2
          exact (mem_sdiff.mp ((hmemU _).mp this)).1)).pos_dist_of_ne hne
      simp only [rc] at hxy hyz
      by_cases hxW : x ∈ W <;> by_cases hyW : y ∈ W <;> by_cases hzW : z ∈ W <;>
        simp only [hxW, hyW, hzW, ↓reduceIte] at hxy hyz
      · -- three roots
        have hx' := hsx.resolve_left (not_not.mpr hxW)
        have hy' := hsy.resolve_left (not_not.mpr hyW)
        have hz' := hsz.resolve_left (not_not.mpr hzW)
        rw [hroots x hxW z hzW hx' hz' hne3 (hxy.trans hyz), hroots x hxW y hyW hx' hy' hne1 hxy,
          hroots y hyW z hzW hy' hz' hne2 hyz]
        omega
      · -- `z ∈ U`
        have hx' := hsx.resolve_left (not_not.mpr hxW)
        have hy' := hsy.resolve_left (not_not.mpr hyW)
        obtain ⟨D, _, hD⟩ := hUroot z hz hzW x hxW hx' (by omega)
        obtain ⟨D', _, hD'⟩ := hUroot z hz hzW y hyW hy' (by omega)
        rw [hroots x hxW y hyW hx' hy' hne1 hxy, SimpleGraph.dist_comm (G := G) (u := x) (v := z),
          SimpleGraph.dist_comm (G := G) (u := y) (v := z), hD, hD']
        have : D = D' := by
          have h1 := hdist z (mem_sdiff.mpr ⟨hz, hzW⟩) x hxW hx'
          have h2 := hdist z (mem_sdiff.mpr ⟨hz, hzW⟩) y hyW hy'
          obtain ⟨hj, _⟩ := hrootW x hxW hx'
          have e1 := h1 (by omega) (by omega)
          have e2 := h2 (by omega) (by omega)
          omega
        omega
      · -- `y ∈ U`
        have hx' := hsx.resolve_left (not_not.mpr hxW)
        have hz' := hsz.resolve_left (not_not.mpr hzW)
        obtain ⟨D, hD1, hD⟩ := hUroot y hy hyW x hxW hx' (by omega)
        obtain ⟨D', hD1', hD'⟩ := hUroot y hy hyW z hzW hz' (by omega)
        rw [hroots x hxW z hzW hx' hz' hne3 (by omega), SimpleGraph.dist_comm (G := G) (u := x) (v := y), hD, hD']
        omega
      · have : y = z := (List.idxOf_inj ((hmemU y).mpr (mem_sdiff.mpr ⟨hy, hyW⟩))).mp (by omega)
        exact absurd this hne2
      · -- `x ∈ U`
        have hy' := hsy.resolve_left (not_not.mpr hyW)
        have hz' := hsz.resolve_left (not_not.mpr hzW)
        obtain ⟨D, _, hD⟩ := hUroot x hx hxW y hyW hy' (by omega)
        obtain ⟨D', _, hD'⟩ := hUroot x hx hxW z hzW hz' (by omega)
        rw [hroots y hyW z hzW hy' hz' hne2 hyz, hD, hD']
        have : D = D' := by
          have h1 := hdist x (mem_sdiff.mpr ⟨hx, hxW⟩) y hyW hy'
          have h2 := hdist x (mem_sdiff.mpr ⟨hx, hxW⟩) z hzW hz'
          obtain ⟨hj, _⟩ := hrootW y hyW hy'
          have e1 := h1 (by omega) (by omega)
          have e2 := h2 (by omega) (by omega)
          omega
        omega
      · have : x = z := (List.idxOf_inj ((hmemU x).mpr (mem_sdiff.mpr ⟨hx, hxW⟩))).mp (by omega)
        exact absurd this hne3
      · have : x = y := (List.idxOf_inj ((hmemU x).mpr (mem_sdiff.mpr ⟨hx, hxW⟩))).mp (by omega)
        exact absurd this hne1
      · have : x = y := (List.idxOf_inj ((hmemU x).mpr (mem_sdiff.mpr ⟨hx, hxW⟩))).mp (by omega)
        exact absurd this hne1


/-- Inequality (1) of `PROOF.md`, assuming the matching lemma for all vertex-critical
subgraphs of the complement with connected complement:
`χ_{gp,i}(G) + χ(Ḡ) ≤ n + 1`. -/
theorem igp_add_chiOn_compl_le_of_matching [Fintype V] (G : SimpleGraph V)
    (hML : ∀ C : Finset V, Critical Gᶜ C → CoConnected Gᶜ C → MatchingProperty Gᶜ C) :
    igpChromaticNumber G + chiOn Gᶜ univ ≤ Fintype.card V + 1 := by
  set CS := comps G (univ : Finset V) with hCS
  have hcomp : ∀ K ∈ CS, ∃ c : V → Sym2 V ⊕ ℕ, (∀ v ∈ K, ∀ w ∈ K, c v = c w → ¬ G.Adj v w) ∧
      (∀ x ∈ K, ∀ y ∈ K, ∀ z ∈ K, c x = c y → c y = c z → x ≠ y → y ≠ z → x ≠ z →
        G.dist x z ≠ G.dist x y + G.dist y z) ∧
      (K.image c).card + chiOn Gᶜ K ≤ K.card + 1 := by
    intro K hK
    refine component_coloring G hML K (comps_nonempty hK) ?_ ?_
    · intro v hv w hvw; exact comps_closed hK hv (mem_univ w) hvw
    · intro v hv w hw
      exact (comps_reachIn hK hv hw).reachable
  let cK : Finset V → V → Sym2 V ⊕ ℕ := fun K => if h : K ∈ CS then (hcomp K h).choose else
    fun _ => Sum.inr 0
  have hcK : ∀ K ∈ CS, (∀ v ∈ K, ∀ w ∈ K, cK K v = cK K w → ¬ G.Adj v w) ∧
      (∀ x ∈ K, ∀ y ∈ K, ∀ z ∈ K, cK K x = cK K y → cK K y = cK K z → x ≠ y → y ≠ z → x ≠ z →
        G.dist x z ≠ G.dist x y + G.dist y z) ∧
      (K.image (cK K)).card + chiOn Gᶜ K ≤ K.card + 1 := by
    intro K hK; simp only [cK, hK, ↓reduceDIte]; exact (hcomp K hK).choose_spec
  let idx : Finset V → V → ℕ := fun K v =>
    if h : v ∈ K then ((K.image (cK K)).equivFin ⟨cK K v, mem_image_of_mem _ h⟩ : ℕ) else 0
  have hidx_lt : ∀ K, ∀ v ∈ K, idx K v < (K.image (cK K)).card := by
    intro K v hv; simp only [idx, hv, ↓reduceDIte]; exact Fin.isLt _
  have hidx_eq : ∀ K, ∀ v ∈ K, ∀ w ∈ K, idx K v = idx K w → cK K v = cK K w := by
    intro K v hv w hw h
    simp only [idx, hv, hw, ↓reduceDIte] at h
    have := (K.image (cK K)).equivFin.injective (Fin.ext h)
    simpa using this
  let comp : V → Finset V := compOf G univ
  have hcompmem : ∀ v, comp v ∈ CS := fun v => compOf_mem_comps (mem_univ v)
  have hself : ∀ v, v ∈ comp v := fun v => self_mem_compOf (mem_univ v)
  have hsame : ∀ v w, G.Reachable v w → comp w = comp v := by
    intro v w hr
    apply compOf_eq
    obtain ⟨p⟩ := hr
    exact mem_compOf.mpr ⟨mem_univ w, reachIn_of_closed (fun a _ b _ => mem_univ b)
      (mem_univ v) p⟩
  let g : V → ℕ := fun v => idx (comp v) v
  have hg : IsIGPColoring G g := by
    intro a
    constructor
    · intro v hv w hw _ hadj
      simp only [Set.mem_ofPred_eq, g] at hv hw
      have hc := hsame v w hadj.reachable
      rw [hc] at hw
      have := hidx_eq (comp v) v (hself v) w (hc ▸ hself w) (hv.trans hw.symm)
      exact (hcK _ (hcompmem v)).1 v (hself v) w (hc ▸ hself w) this hadj
    · apply isGPSet_of_metric
      intro x hx y hy z hz hxy hyz hxz hr he
      simp only [Set.mem_ofPred_eq, g] at hx hy hz
      have hxzpos := hr.pos_dist_of_ne hxz
      have hry : G.Reachable x y := by
        by_contra hnr
        have h1 : G.dist x y = 0 := dist_eq_zero_of_not_reachable hnr
        have h2 : G.dist y z = 0 :=
          dist_eq_zero_of_not_reachable (fun h => hnr (hr.trans h.symm))
        omega
      have hcy := hsame x y hry
      have hcz := hsame x z hr
      rw [hcy] at hy; rw [hcz] at hz
      have hyK : y ∈ comp x := hcy ▸ hself y
      have hzK : z ∈ comp x := hcz ▸ hself z
      exact (hcK _ (hcompmem x)).2.1 x (hself x) y hyK z hzK
        (hidx_eq _ x (hself x) y hyK (hx.trans hy.symm))
        (hidx_eq _ y hyK z hzK (hy.trans hz.symm)) hxy hyz hxz he
  -- counting
  set B := ∑ K ∈ CS, (K.card - chiOn Gᶜ K) + 1 with hB
  have hbound : ∀ K ∈ CS, (K.image (cK K)).card ≤ B := by
    intro K hK
    have h1 := (hcK K hK).2.2
    have h2 : K.card - chiOn Gᶜ K ≤ ∑ K ∈ CS, (K.card - chiOn Gᶜ K) :=
      single_le_sum (f := fun K => K.card - chiOn Gᶜ K) (fun _ _ => Nat.zero_le _) hK
    omega
  have himg : univ.image g ⊆ range B := by
    intro a ha
    simp only [mem_image] at ha
    obtain ⟨v, _, rfl⟩ := ha
    exact mem_range.mpr ((hidx_lt _ v (hself v)).trans_le (hbound _ (hcompmem v)))
  have h1 := (igpChromaticNumber_le_card_image g hg).trans
    ((card_le_card himg).trans (card_range B).le)
  have hunion : CS.biUnion id = univ := by
    ext v; simp only [mem_biUnion, id, mem_univ, iff_true]; exact ⟨_, hcompmem v, hself v⟩
  have h2 : chiOn Gᶜ univ ≤ ∑ K ∈ CS, chiOn Gᶜ K := by
    have := chiOn_biUnion_le (J := Gᶜ) CS id; rwa [hunion] at this
  have h3 : ∑ K ∈ CS, (K.card - chiOn Gᶜ K) + ∑ K ∈ CS, chiOn Gᶜ K = Fintype.card V := by
    rw [← sum_add_distrib]
    have : ∀ K ∈ CS, K.card - chiOn Gᶜ K + chiOn Gᶜ K = K.card := by
      intro K _; have := chiOn_le_card (J := Gᶜ) K; omega
    rw [sum_congr rfl this, hCS, sum_card_comps, card_univ]
  omega


end

end GeneralPositionNordhausGaddum
