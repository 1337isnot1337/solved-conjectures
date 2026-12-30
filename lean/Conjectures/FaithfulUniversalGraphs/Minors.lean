import Conjectures.FaithfulUniversalGraphs.Basic
import Conjectures.ApexForestBlowups.Paths
import Mathlib.Combinatorics.Hall.Basic

/-!
# Two lemmas on complete minors

`Link G a q P R` says that `P` and `R` are disjoint cliques with `q` vertices that are joined like the cliques
of the graph `B(M)` for a matrix `M` with properties 2 and 3 of the written proof.

* `lemma_four`: many pairs in `P × R` are not edges.
* `lemma_five`: in a chain of linked cliques every inner clique and fewer than `κ` further vertices separate the
  two sides. Menger's theorem is `ApexForestBlowups.Linked.exists_linkage`.
-/

namespace FaithfulUniversalGraphs

open Finset SimpleGraph
open scoped Classical

universe u

open PathwidthFourBlowups KrillMinorClass ApexForestBlowups

variable {V : Type u} {G : SimpleGraph V} {t κ q a β : ℕ} {P R : Finset V}

/-- The inequalities between the parameters that Sections 3 and 4 of the written proof use. -/
structure Params (t κ q a β : ℕ) : Prop where
  t_eq : q + κ = t
  a_pos : 1 ≤ a
  a_le : a ≤ κ
  kappa_le : 20 * κ ≤ q
  beta_le : 4 * (κ * β) ≤ q
  pow_le : 8 * κ ≤ 2 ^ (13 * β)

/-- `P` and `R` are disjoint cliques with `q` vertices. Every set of `a` vertices of one of them has
neighbours among all but fewer than `a` vertices of the other one, and every vertex of one of them has at least
`2 q / 5` neighbours in the other one. -/
structure Link (G : SimpleGraph V) (a q : ℕ) (P R : Finset V) : Prop where
  card_left : P.card = q
  card_right : R.card = q
  clique_left : G.IsClique (P : Set V)
  clique_right : G.IsClique (R : Set V)
  disj : Disjoint P R
  right : ∀ X ⊆ P, a ≤ X.card → (R.filter fun r => ∀ x ∈ X, ¬ G.Adj x r).card < a
  left : ∀ X ⊆ R, a ≤ X.card → (P.filter fun r => ∀ x ∈ X, ¬ G.Adj x r).card < a
  deg_left : ∀ p ∈ P, 2 * q ≤ 5 * (R.filter (G.Adj p)).card
  deg_right : ∀ r ∈ R, 2 * q ≤ 5 * (P.filter (G.Adj r)).card

lemma Link.symm (h : Link G a q P R) : Link G a q R P :=
  ⟨h.2, h.1, h.4, h.3, h.5.symm, h.7, h.6, h.9, h.8⟩

/-- A nonempty part of a clique is connected. -/
lemma conn_of_isClique {S : Set V} (h : G.IsClique S) (hS : S.Nonempty) : Conn G S := by
  refine (connected_iff_cut _ _).2 ⟨hS, ?_⟩
  rintro A ⟨x, hx, hxA⟩ ⟨y, hy, hyA⟩
  exact ⟨x, hx, hxA, y, hy, hyA, h hx hy fun e => hyA (e ▸ hxA)⟩

lemma conn_pair {x y : V} (h : G.Adj x y) : Conn G {x, y} := by
  rw [Set.insert_eq]
  exact (conn_singleton x).union (conn_singleton y) ⟨x, rfl, y, rfl, .inr h⟩

/-- A matching between a part `F` of `P` and a part `O` of `R`, by Hall's theorem. -/
lemma Link.exists_matching (h : Link G a q P R) {F O : Finset V} (hF : F ⊆ P) (hO : O ⊆ R)
    (h1 : F.card + a ≤ O.card + 1) (h2 : 5 * (a + (q - O.card)) ≤ 2 * q) :
    ∃ o : V → V, (∀ p ∈ F, o p ∈ O ∧ G.Adj p (o p)) ∧ Set.InjOn o F := by
  have hall : ∀ s : Finset F, s.card ≤ (s.biUnion fun p => O.filter (G.Adj p.1)).card := by
    intro s
    rcases s.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
    · simp
    by_cases hs : a ≤ s.card
    · have h3 := h.right (s.map (Function.Embedding.subtype _))
        (fun x hx => by
          obtain ⟨y, -, rfl⟩ := mem_map.1 hx
          exact hF y.2) (by rwa [card_map])
      have h4 : O ⊆ (s.biUnion fun p => O.filter (G.Adj p.1)) ∪
          R.filter fun r => ∀ x ∈ s.map (Function.Embedding.subtype _), ¬ G.Adj x r := by
        intro r hr
        by_cases hc : ∃ x ∈ s, G.Adj x.1 r
        · obtain ⟨x, hx, hxr⟩ := hc
          exact mem_union_left _ (mem_biUnion.2 ⟨x, hx, mem_filter.2 ⟨hr, hxr⟩⟩)
        · push Not at hc
          refine mem_union_right _ (mem_filter.2 ⟨hO hr, fun x hx => ?_⟩)
          obtain ⟨y, hy, rfl⟩ := mem_map.1 hx
          exact hc y hy
      have h5 := (card_le_card h4).trans (card_union_le _ _)
      have h6 : s.card ≤ F.card := by simpa using card_le_univ s
      omega
    · have h3 := h.deg_left p (hF p.2)
      have h4 : R.filter (G.Adj p.1) ⊆ O.filter (G.Adj p.1) ∪ (R \ O) := by
        intro r hr
        obtain ⟨hr1, hr2⟩ := mem_filter.1 hr
        by_cases hrO : r ∈ O
        · exact mem_union_left _ (mem_filter.2 ⟨hrO, hr2⟩)
        · exact mem_union_right _ (mem_sdiff.2 ⟨hr1, hrO⟩)
      have h5 := (card_le_card h4).trans (card_union_le _ _)
      rw [card_sdiff_of_subset hO, h.card_right] at h5
      have h6 : (O.filter (G.Adj p.1)).card ≤ (s.biUnion fun p => O.filter (G.Adj p.1)).card :=
        card_le_card (subset_biUnion_of_mem (fun p : F => O.filter (G.Adj p.1)) hp)
      omega
  obtain ⟨f, hf, hf'⟩ := (all_card_le_biUnion_card_iff_exists_injective _).1 hall
  refine ⟨fun p => if hp : p ∈ F then f ⟨p, hp⟩ else p, fun p hp => ?_, fun p hp p' hp' hpp => ?_⟩
  · simp only [hp, dite_true]
    exact mem_filter.1 (hf' ⟨p, hp⟩)
  · simp only [mem_coe] at hp hp'
    simp only [hp, hp', dite_true] at hpp
    exact congrArg Subtype.val (hf hpp)

/-! ## Lemma 4 -/

/-- Some vertex of a large part of `R` is adjacent to almost all vertices of `U`. -/
lemma exists_good_vertex {U O : Finset V} (hq : 0 < q)
    (hU : ∀ p ∈ U, 2 ^ 14 * (O.filter fun r => ¬ G.Adj p r).card ≤ q)
    (hO : 3 * q ≤ 4 * O.card) : ∃ r ∈ O, 2 ^ 13 * (U.filter fun p => ¬ G.Adj p r).card ≤ U.card := by
  by_contra! hc
  have hne : O.Nonempty := card_pos.1 (by omega)
  have h1 : O.card * U.card < 2 ^ 13 * ∑ r ∈ O, (U.filter fun p => ¬ G.Adj p r).card := by
    rw [mul_sum, ← smul_eq_mul (a := O.card), ← sum_const]
    exact sum_lt_sum_of_nonempty hne hc
  have h2 : ∑ r ∈ O, (U.filter fun p => ¬ G.Adj p r).card = ∑ p ∈ U, (O.filter fun r => ¬ G.Adj p r).card := by
    simp only [card_filter]
    exact sum_comm
  have h3 : 2 ^ 14 * ∑ p ∈ U, (O.filter fun r => ¬ G.Adj p r).card ≤ U.card * q := by
    rw [mul_sum]
    exact sum_le_card_nsmul _ _ _ hU
  rw [h2] at h1
  nlinarith

/-- A set of at most `β` vertices that has neighbours of almost all vertices of `U`. -/
lemma exists_dominating {U : Finset V} (hq : 0 < q) (b : ℕ) : ∀ O : Finset V,
    (∀ p ∈ U, 2 ^ 14 * (O.filter fun r => ¬ G.Adj p r).card ≤ q) → 3 * q + 4 * b ≤ 4 * O.card →
      ∃ S ⊆ O, S.card ≤ b ∧ 2 ^ (13 * b) * (U.filter fun p => ∀ r ∈ S, ¬ G.Adj p r).card ≤ U.card := by
  induction b with
  | zero => exact fun O _ _ => ⟨∅, empty_subset _, by simp, by simp⟩
  | succ b ih =>
    intro O hU hO
    obtain ⟨S, hS, hSb, hSU⟩ := ih O hU (by omega)
    obtain ⟨r, hr, h⟩ := exists_good_vertex (U := U.filter fun p => ∀ r ∈ S, ¬ G.Adj p r) hq
      (fun p hp => hU p (mem_filter.1 hp).1) (by omega : 3 * q ≤ 4 * O.card)
    refine ⟨insert r S, insert_subset hr hS, (card_insert_le _ _).trans (by omega), ?_⟩
    have h1 : (U.filter fun p => ∀ r' ∈ insert r S, ¬ G.Adj p r') ⊆
        (U.filter fun p => ∀ r ∈ S, ¬ G.Adj p r).filter fun p => ¬ G.Adj p r := by
      intro p hp
      obtain ⟨h1, h2⟩ := mem_filter.1 hp
      exact mem_filter.2 ⟨mem_filter.2 ⟨h1, fun r' hr' => h2 r' (mem_insert_of_mem hr')⟩,
        h2 r (mem_insert_self _ _)⟩
    calc _ ≤ 2 ^ (13 * (b + 1)) * _ := Nat.mul_le_mul_left _ (card_le_card h1)
      _ = 2 ^ (13 * b) * (2 ^ 13 * _) := by rw [mul_add, pow_add, mul_one, mul_assoc]
      _ ≤ _ := (Nat.mul_le_mul_left _ h).trans hSU

/-- Disjoint sets `S_0, …, S_{j-1}` as in the proof of Lemma 4. -/
lemma exists_dominating_family {U : Finset V} (hq : 0 < q)
    (hU : ∀ p ∈ U, 2 ^ 14 * (R.filter fun r => ¬ G.Adj p r).card ≤ q) (hR : R.card = q)
    (hβ : 4 * (κ * β) ≤ q) (j : ℕ) : j ≤ κ → ∃ S : ℕ → Finset V, (∀ i < j, S i ⊆ R ∧ (S i).card ≤ β ∧
      2 ^ (13 * β) * (U.filter fun p => ∀ r ∈ S i, ¬ G.Adj p r).card ≤ U.card) ∧
      ∀ i < j, ∀ i' < j, i ≠ i' → Disjoint (S i) (S i') := by
  induction j with
  | zero => exact fun _ => ⟨fun _ => ∅, by simp, by simp⟩
  | succ j ih =>
    intro hj
    obtain ⟨S, hS, hd⟩ := ih (by omega)
    let O := R \ (range j).biUnion S
    have hOc : q ≤ O.card + j * β := by
      have h1 : ((range j).biUnion S).card ≤ j * β := by
        have := card_biUnion_le_card_mul (range j) S β fun i hi => (hS i (mem_range.1 hi)).2.1
        rwa [card_range] at this
      have h2 := le_card_sdiff ((range j).biUnion S) R
      change _ ≤ (R \ _).card + _
      omega
    have hjβ : j * β + β ≤ κ * β := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hj
    obtain ⟨T, hT, hTc, hTU⟩ := exists_dominating (U := U) hq β O
      (fun p hp => (Nat.mul_le_mul_left _ (card_le_card (filter_subset_filter _ sdiff_subset))).trans
        (hU p hp)) (by omega)
    have hTd : ∀ i < j, Disjoint T (S i) := fun i hi => disjoint_left.2 fun x hx hx' =>
      (mem_sdiff.1 (hT hx)).2 (mem_biUnion.2 ⟨i, mem_range.2 hi, hx'⟩)
    refine ⟨Function.update S j T, fun i hi => ?_, fun i hi i' hi' hii => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
      · rw [Function.update_of_ne h.ne]; exact hS i h
      · rw [Function.update_self]; exact ⟨hT.trans sdiff_subset, hTc, hTU⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl <;>
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi' with h' | rfl
      · rw [Function.update_of_ne h.ne, Function.update_of_ne h'.ne]; exact hd i h i' h' hii
      · rw [Function.update_of_ne h.ne, Function.update_self]; exact (hTd i h).symm
      · rw [Function.update_of_ne h'.ne, Function.update_self]; exact hTd i' h'
      · exact absurd rfl hii

/-- **Lemma 4.** At least `ε q ^ 2` of the pairs in `P × R` are not edges, where `ε = 2 ^ (-16)`. -/
theorem lemma_four (hp : Params t κ q a β) (hG : NoMinor t G) (h : Link G a q P R) :
    q ^ 2 ≤ 2 ^ 16 * ((P ×ˢ R).filter fun x => ¬ G.Adj x.1 x.2).card := by
  by_contra! hc
  obtain ⟨ht, ha, haκ, hκ, hβ, hpow⟩ := hp
  have hq : 0 < q := by omega
  let d : V → ℕ := fun p => (R.filter fun r => ¬ G.Adj p r).card
  let bad := P.filter fun p => q < 2 ^ 14 * d p
  have hsum : ((P ×ˢ R).filter fun x => ¬ G.Adj x.1 x.2).card = ∑ p ∈ P, d p := by
    rw [card_filter, sum_product]
    exact sum_congr rfl fun p _ => (card_filter _ _).symm
  have hbad : 4 * bad.card ≤ q := by
    have h1 : bad.card * q ≤ 2 ^ 14 * ∑ p ∈ P, d p := by
      rw [mul_sum]
      calc bad.card * q = ∑ _p ∈ bad, q := by rw [sum_const, smul_eq_mul]
        _ ≤ ∑ p ∈ bad, 2 ^ 14 * d p := sum_le_sum fun p hp => (mem_filter.1 hp).2.le
        _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)
    rw [hsum] at hc
    have : 4 * bad.card * q ≤ q * q := by nlinarith
    exact Nat.le_of_mul_le_mul_right this hq
  let U := P \ bad
  have hU : ∀ p ∈ U, 2 ^ 14 * d p ≤ q := fun p hp => by
    obtain ⟨h1, h2⟩ := mem_sdiff.1 hp
    by_contra h3
    exact h2 (mem_filter.2 ⟨h1, not_le.1 h3⟩)
  obtain ⟨S, hS, hSd⟩ := exists_dominating_family (U := U) hq hU h.card_right hβ κ le_rfl
  let F := bad ∪ (range κ).biUnion fun i => U.filter fun p => ∀ r ∈ S i, ¬ G.Adj p r
  have hFP : F ⊆ P := union_subset (filter_subset _ _) (biUnion_subset.2 fun i _ =>
    (filter_subset _ _).trans sdiff_subset)
  have hFc : 8 * F.card ≤ 3 * q := by
    have h1 : 2 ^ (13 * β) * ((range κ).biUnion fun i => U.filter fun p => ∀ r ∈ S i, ¬ G.Adj p r).card ≤
        κ * q := by
      calc _ ≤ 2 ^ (13 * β) * ∑ i ∈ range κ, (U.filter fun p => ∀ r ∈ S i, ¬ G.Adj p r).card :=
            Nat.mul_le_mul_left _ card_biUnion_le
        _ ≤ ∑ _i ∈ range κ, q := by
            rw [mul_sum]
            exact sum_le_sum fun i hi => (hS i (mem_range.1 hi)).2.2.trans
              ((card_le_card sdiff_subset).trans h.card_left.le)
        _ = _ := by simp
    have h2 := card_union_le bad ((range κ).biUnion fun i => U.filter fun p => ∀ r ∈ S i, ¬ G.Adj p r)
    have h3 : 8 * ((range κ).biUnion fun i => U.filter fun p => ∀ r ∈ S i, ¬ G.Adj p r).card ≤ q := by
      refine Nat.le_of_mul_le_mul_left ?_ (by omega : 0 < κ)
      calc _ = 8 * κ * _ := by ring
        _ ≤ _ := (Nat.mul_le_mul_right _ hpow).trans h1
    change 8 * (bad ∪ _).card ≤ _
    omega
  have hadj : ∀ p ∈ P, p ∉ F → ∀ i < κ, ∃ r ∈ S i, G.Adj p r := by
    intro p hp hpF i hi
    by_contra! h1
    refine hpF (mem_union.2 (or_iff_not_imp_left.2 fun h2 => mem_biUnion.2 ⟨i, mem_range.2 hi,
      mem_filter.2 ⟨mem_sdiff.2 ⟨hp, h2⟩, h1⟩⟩))
  have hSne : ∀ i < κ, (S i).Nonempty := fun i hi => by
    obtain ⟨p, hp, hpF⟩ : ∃ p ∈ P, p ∉ F := by
      by_contra! h1
      have := card_le_card h1
      have := h.card_left
      omega
    obtain ⟨r, hr, -⟩ := hadj p hp hpF i hi
    exact ⟨r, hr⟩
  let O := R \ (range κ).biUnion S
  have hOc : 3 * q ≤ 4 * O.card := by
    have h1 := card_biUnion_le_card_mul (range κ) S β fun i hi => (hS i (mem_range.1 hi)).2.1
    rw [card_range] at h1
    have h2 := le_card_sdiff ((range κ).biUnion S) R
    have h3 := h.card_right
    change 3 * q ≤ 4 * (R \ _).card
    omega
  have hO1 : F.card + a ≤ O.card + 1 := by omega
  have hO2 : 5 * (a + (q - O.card)) ≤ 2 * q := by omega
  obtain ⟨o, ho, hoi⟩ := h.exists_matching hFP sdiff_subset hO1 hO2
  have hoS : ∀ p ∈ F, ∀ i < κ, o p ∉ S i := fun p hp i hi hx =>
    (mem_sdiff.1 (ho p hp).1).2 (mem_biUnion.2 ⟨i, mem_range.2 hi, hx⟩)
  have hoR : ∀ p ∈ F, o p ∈ R := fun p hp => (mem_sdiff.1 (ho p hp).1).1
  have hPR : ∀ x ∈ P, x ∉ R := fun x h1 h2 => disjoint_left.1 h.disj h1 h2
  let T : P → Set V := fun p => if p.1 ∈ F then {p.1, o p.1} else {p.1}
  have hT : ∀ p : P, p.1 ∈ T p := fun p => by simp only [T]; split_ifs <;> simp
  have hT' : ∀ (p : P) x, x ∈ T p → x = p.1 ∨ p.1 ∈ F ∧ x = o p.1 := fun p x hx => by
    simp only [T] at hx
    split_ifs at hx with h1
    · exact hx.imp id fun h2 => ⟨h1, h2⟩
    · exact .inl hx
  have hST : ∀ (i : Fin κ) (p : P), Disjoint (S i : Set V) (T p) := fun i p =>
    Set.disjoint_left.2 fun x hx hx' => by
      rcases hT' p x hx' with rfl | ⟨h1, rfl⟩
      · exact hPR _ p.2 ((hS i i.2).1 hx)
      · exact hoS _ h1 i i.2 hx
  have hSTa : ∀ (i : Fin κ) (p : P), ∃ r ∈ (S i : Set V), ∃ b ∈ T p, G.Adj r b := fun i p => by
    by_cases h1 : p.1 ∈ F
    · obtain ⟨r, hr⟩ := hSne i i.2
      refine ⟨r, hr, o p.1, by simp [T, h1], h.clique_right ((hS i i.2).1 hr) (hoR _ h1) ?_⟩
      exact fun h2 => hoS _ h1 i i.2 (h2 ▸ hr)
    · obtain ⟨r, hr, h2⟩ := hadj p p.2 h1 i i.2
      exact ⟨r, hr, p, hT p, h2.symm⟩
  refine not_noMinor (ι := Fin κ ⊕ P) (by simp [h.card_left]; omega)
    (Sum.elim (fun i => (S i : Set V)) T) ?_ ?_ ?_ hG
  · rintro (i | p)
    · exact conn_of_isClique (h.clique_right.subset (coe_subset.2 (hS i i.2).1)) (hSne i i.2)
    · simp only [Sum.elim_inr, T]
      split_ifs with h1
      exacts [conn_pair (ho _ h1).2, conn_singleton _]
  · rintro (i | p) (j | p') hij
    · exact disjoint_coe.2 (hSd i i.2 j j.2 fun h1 => hij (by rw [Fin.ext h1]))
    · exact hST i p'
    · exact (hST j p).symm
    · have hne : p.1 ≠ p'.1 := fun h1 => hij (by rw [Subtype.ext h1])
      refine Set.disjoint_left.2 fun x hx hx' => ?_
      rcases hT' p x hx with rfl | ⟨h1, rfl⟩ <;> rcases hT' p' _ hx' with h2 | ⟨h2, h3⟩
      · exact hne h2
      · exact hPR _ p.2 (h3 ▸ hoR _ h2)
      · exact hPR _ p'.2 (h2 ▸ hoR _ h1)
      · exact hne (hoi h1 h2 h3)
  · rintro (i | p) (j | p') hij
    · obtain ⟨r, hr⟩ := hSne i i.2
      obtain ⟨r', hr'⟩ := hSne j j.2
      refine ⟨r, hr, r', hr', h.clique_right ((hS i i.2).1 hr) ((hS j j.2).1 hr') fun h1 => ?_⟩
      exact disjoint_left.1 (hSd i i.2 j j.2 fun h1 => hij (by rw [Fin.ext h1])) hr (h1 ▸ hr')
    · exact hSTa i p'
    · obtain ⟨r, hr, b, hb, h1⟩ := hSTa j p
      exact ⟨b, hb, r, hr, h1.symm⟩
    · exact ⟨p, hT p, p', hT p', h.clique_left p.2 p'.2 fun h1 => hij (by rw [Subtype.ext h1])⟩

/-! ## Lemma 5 -/

/-- The sets `Q 0, …, Q m` are pairwise disjoint and consecutive ones are linked. -/
structure Chain (G : SimpleGraph V) (a q m : ℕ) (Q : ℕ → Finset V) : Prop where
  link : ∀ i < m, Link G a q (Q i) (Q (i + 1))
  disj : ∀ i ≤ m, ∀ j ≤ m, i ≠ j → Disjoint (Q i) (Q j)

lemma Chain.card {m : ℕ} {Q : ℕ → Finset V} (h : Chain G a q m Q) (hm : 0 < m) {i : ℕ} (hi : i ≤ m) :
    (Q i).card = q := by
  rcases hi.lt_or_eq with h1 | rfl
  · exact (h.link i h1).card_left
  · have h1 := (h.link (i - 1) (by omega)).card_right
    rwa [Nat.sub_add_cancel hm] at h1

lemma Chain.isClique {m : ℕ} {Q : ℕ → Finset V} (h : Chain G a q m Q) (hm : 0 < m) {i : ℕ} (hi : i ≤ m) :
    G.IsClique (Q i : Set V) := by
  rcases hi.lt_or_eq with h1 | rfl
  · exact (h.link i h1).clique_left
  · have h1 := (h.link (i - 1) (by omega)).clique_right
    rwa [Nat.sub_add_cancel hm] at h1

/-- A path that is given as a list spans a connected set. -/
lemma conn_list : ∀ l : List V, l ≠ [] → l.IsChain G.Adj → Conn G {v | v ∈ l}
  | [], h, _ => absurd rfl h
  | [x], _, _ => by
    have : {v | v ∈ [x]} = {x} := by ext; simp
    rw [this]; exact conn_singleton x
  | x :: y :: l, _, h => by
    obtain ⟨h1, h2⟩ := List.isChain_cons_cons.1 h
    have : {v | v ∈ x :: y :: l} = {x} ∪ {v | v ∈ y :: l} := by ext; simp
    rw [this]
    exact (conn_singleton x).union (conn_list (y :: l) (by simp) h2)
      ⟨x, rfl, y, by simp, .inr h1⟩

/-- A shortest part of a path from `S` to `T` that still joins `S` to `T` meets each of them once. -/
lemma exists_crossing {S T : Set V} {l : List V} (hl : l.IsChain G.Adj) (hS : ∃ s ∈ S, l.head? = some s)
    (hT : ∃ t ∈ T, l.getLast? = some t) : ∃ C : Set V, C ⊆ {v | v ∈ l} ∧ Conn G C ∧
      (∃ s ∈ S, C ∩ S = {s}) ∧ ∃ t ∈ T, C ∩ T = {t} := by
  let p : ℕ → Prop := fun n => ∃ l' : List V, l'.length = n ∧ l'.IsChain G.Adj ∧ (∀ v ∈ l', v ∈ l) ∧
    (∃ s ∈ S, l'.head? = some s) ∧ ∃ t ∈ T, l'.getLast? = some t
  have hp : ∃ n, p n := ⟨_, l, rfl, hl, fun _ h => h, hS, hT⟩
  obtain ⟨l', hn, h1, h2, ⟨s, hs, h3⟩, t, ht, h4⟩ := Nat.find_spec hp
  have hmin := fun m (hm : m < Nat.find hp) => Nat.find_min hp hm
  rw [← hn] at hmin
  have hne : l' ≠ [] := by rintro rfl; simp at h3
  refine ⟨{v | v ∈ l'}, h2, conn_list l' hne h1, ⟨s, hs, ?_⟩, t, ht, ?_⟩
  · refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨List.mem_of_mem_head? h3, hs⟩, ?_⟩
    rintro v ⟨hv, hvS⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hj] at h3
      exact Option.some.inj h3
    · refine absurd ⟨l'.drop j, rfl, h1.drop j, fun v hv => h2 v (List.mem_of_mem_drop hv),
        ⟨_, hvS, ?_⟩, t, ht, ?_⟩ (hmin (l'.drop j).length (by rw [List.length_drop]; omega))
      · rw [List.head?_drop, List.getElem?_eq_getElem hj]
      · rw [List.getLast?_drop, ite_eq_right (by omega), h4]
  · refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨List.mem_of_mem_getLast? h4, ht⟩, ?_⟩
    rintro v ⟨hv, hvT⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
    by_cases hj0 : j + 1 = l'.length
    · rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at h4
      rw [← Option.some.inj h4]
      congr 1; omega
    · refine absurd ⟨l'.take (j + 1), rfl, h1.take (j + 1), fun v hv => h2 v (List.mem_of_mem_take hv),
        ⟨s, hs, ?_⟩, _, hvT, ?_⟩ (hmin (l'.take (j + 1)).length (by rw [List.length_take]; omega))
      · rw [List.head?_take, ite_eq_right (by omega), h3]
      · rw [List.getLast?_take, ite_eq_right (by omega), Nat.add_sub_cancel, List.getElem?_eq_getElem hj]
        rfl

/-- Two linked cliques stay joined after the removal of fewer than `κ` vertices. -/
lemma Link.exists_reach (h : Link G a q P R) (h2 : κ + a ≤ q) {X : Finset V} (hX : X.card < κ) {x : V}
    (hx : x ∈ P) {A : Set V} (hA : ∀ y, y ∈ P ∨ y ∈ R → y ∉ X → y ∈ A) :
    ∃ r ∈ R, r ∉ X ∧ Reach G A x r := by
  have h3 := h.right (P \ X) sdiff_subset (by have := le_card_sdiff X P; have := h.card_left; omega)
  obtain ⟨r, hr, hr'⟩ : ∃ r ∈ R \ X, ∃ p ∈ P \ X, G.Adj p r := by
    by_contra! hc
    have h4 : R \ X ⊆ R.filter fun r => ∀ x ∈ P \ X, ¬ G.Adj x r := fun r hr =>
      mem_filter.2 ⟨(mem_sdiff.1 hr).1, hc r hr⟩
    have := card_le_card h4
    have := le_card_sdiff X R
    have := h.card_right
    omega
  obtain ⟨p, hp, hpr⟩ := hr'
  obtain ⟨hr1, hr2⟩ := mem_sdiff.1 hr
  obtain ⟨hp1, hp2⟩ := mem_sdiff.1 hp
  refine ⟨r, hr1, hr2, ?_⟩
  by_cases hxp : x = p
  · exact .single ⟨hxp ▸ hpr, hA r (.inr hr1) hr2⟩
  · exact .tail (.single ⟨h.clique_left hx hp1 hxp, hA p (.inl hp1) hp2⟩) ⟨hpr, hA r (.inr hr1) hr2⟩

/-- **Lemma 5.** For every inner clique `Q i` of a chain there is a set `J` of fewer than `κ` further vertices
such that every path from `Q 0 ∪ … ∪ Q (i-1)` to `Q (i+1) ∪ … ∪ Q m` meets `Q i ∪ J`. -/
theorem lemma_five [Fintype V] (hp : Params t κ q a β) (hG : NoMinor t G) {m : ℕ} {Q : ℕ → Finset V}
    (h : Chain G a q m Q) {i : ℕ} (hi0 : 0 < i) (him : i < m) :
    ∃ J : Finset V, Disjoint J (Q i) ∧ J.card < κ ∧ ∀ j < i, ∀ l, i < l → l ≤ m → ∀ x ∈ Q j, ∀ y ∈ Q l,
      x ∉ J → ¬ Reach G {v | v ∉ Q i ∧ v ∉ J} x y := by
  by_contra! hc
  obtain ⟨ht, ha, haκ, hκ, -, -⟩ := hp
  have hm : 0 < m := by omega
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi0.ne'
  -- the graph without the clique `Q i`
  let H : SimpleGraph V :=
    { Adj := fun x y => G.Adj x y ∧ x ∉ Q (i + 1) ∧ y ∉ Q (i + 1)
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
      loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
  have hHG : H ≤ G := fun _ _ h => h.1
  have hreach : ∀ {A : Set V} {x y}, x ∉ Q (i + 1) → Reach G {v | v ∉ Q (i + 1) ∧ v ∈ A} x y →
      Reach H A x y := by
    intro A x y hx hxy
    have : y ∉ Q (i + 1) ∧ Reach H A x y := by
      induction hxy with
      | refl => exact ⟨hx, .refl⟩
      | tail _ h ih => exact ⟨h.2.1, ih.2.tail ⟨⟨h.1, ih.1, h.2.1⟩, h.2.2⟩⟩
    exact this.2
  have hlinked : Linked H (Q i : Set V) (Q (i + 1 + 1) : Set V) κ := by
    intro X hX
    obtain ⟨j, hj, l, hl, hlm, x, hx, y, hy, hxJ, hxy⟩ := hc (X \ Q (i + 1)) sdiff_disjoint
      ((card_le_card sdiff_subset).trans_lt hX)
    have hset : {v | v ∉ Q (i + 1) ∧ v ∉ X \ Q (i + 1)} = {v | v ∉ Q (i + 1) ∧ v ∈ {v | v ∉ X}} := by
      ext v; simp only [mem_sdiff, Set.mem_ofPred_eq]; tauto
    rw [hset] at hxy
    have hxi : x ∉ Q (i + 1) := fun h1 => disjoint_left.1 (h.disj j (by omega) (i + 1) him.le (by omega)) hx h1
    have hyi : y ∉ Q (i + 1) := fun h1 => disjoint_left.1 (h.disj l hlm (i + 1) him.le (by omega)) hy h1
    have hxX : x ∉ X := fun h1 => hxJ (mem_sdiff.2 ⟨h1, hxi⟩)
    have hxy' := hreach hxi hxy
    have hyX : y ∉ X := Reach.mem hxy' hxX
    -- walk from `x` up to `Q i`
    have hup : ∀ d x, x ∈ Q (i - d) → x ∉ X → ∃ s ∈ Q i, s ∉ X ∧ Reach H {v | v ∉ X} x s := by
      intro d
      induction d with
      | zero => exact fun x hx hxX => ⟨x, hx, hxX, .refl⟩
      | succ d ih =>
        intro x hx hxX
        by_cases hd : i ≤ d
        · rw [show i - (d + 1) = i - d by omega] at hx; exact ih x hx hxX
        have h1 := h.link (i - (d + 1)) (by omega)
        rw [show i - (d + 1) + 1 = i - d by omega] at h1
        obtain ⟨r, hr, hrX, hxr⟩ := h1.exists_reach (κ := κ) (by omega) hX hx
          (A := {v | v ∉ Q (i + 1) ∧ v ∈ {v | v ∉ X}}) (by
            rintro y (hy | hy) hyX
            · exact ⟨fun h1 => disjoint_left.1 (h.disj _ (by omega) (i + 1) him.le (by omega)) hy h1, hyX⟩
            · exact ⟨fun h1 => disjoint_left.1 (h.disj _ (by omega) (i + 1) him.le (by omega)) hy h1, hyX⟩)
        obtain ⟨s, hs, hsX, hrs⟩ := ih r hr hrX
        exact ⟨s, hs, hsX, (hreach (fun h1 => disjoint_left.1
          (h.disj _ (by omega) (i + 1) him.le (by omega)) hx h1) hxr).trans hrs⟩
    have hdown : ∀ d y, i + 1 + 1 + d ≤ m → y ∈ Q (i + 1 + 1 + d) → y ∉ X →
        ∃ s ∈ Q (i + 1 + 1), s ∉ X ∧ Reach H {v | v ∉ X} y s := by
      intro d
      induction d with
      | zero => exact fun x _ hx hxX => ⟨x, hx, hxX, .refl⟩
      | succ d ih =>
        intro x hdm hx hxX
        obtain ⟨r, hr, hrX, hxr⟩ := (h.link (i + 1 + 1 + d) (by omega)).symm.exists_reach (κ := κ)
          (by omega) hX hx (A := {v | v ∉ Q (i + 1) ∧ v ∈ {v | v ∉ X}}) (by
            rintro y (hy | hy) hyX
            · exact ⟨fun h1 => disjoint_left.1 (h.disj _ hdm (i + 1) him.le (by omega)) hy h1, hyX⟩
            · exact ⟨fun h1 => disjoint_left.1 (h.disj _ (by omega) (i + 1) him.le (by omega)) hy h1, hyX⟩)
        obtain ⟨s, hs, hsX, hrs⟩ := ih r (by omega) hr hrX
        exact ⟨s, hs, hsX, (hreach (fun h1 => disjoint_left.1
          (h.disj _ hdm (i + 1) him.le (by omega)) hx h1) hxr).trans hrs⟩
    obtain ⟨s, hs, hsX, hxs⟩ := hup (i - j) x (by rwa [show i - (i - j) = j by omega]) hxX
    obtain ⟨r, hr, hrX, hyr⟩ := hdown (l - (i + 1 + 1)) y (by omega)
      (by rwa [show i + 1 + 1 + (l - (i + 1 + 1)) = l by omega]) hyX
    exact ⟨s, hs, hsX, r, hr, ((Reach.symm hxs hxX).trans hxy').trans hyr⟩
  obtain ⟨p, hp⟩ := hlinked.exists_linkage
  choose C hCl hCc hCS hCT using fun j => exists_crossing (hp.chain j) (hp.head j) (hp.last j)
  choose s hs hsC using hCS
  choose r hr hrC using hCT
  have hsC' : ∀ j, s j ∈ C j := fun j => (hsC j ▸ Set.mem_singleton (s j) : s j ∈ C j ∩ _).1
  have hrC' : ∀ j, r j ∈ C j := fun j => (hrC j ▸ Set.mem_singleton (r j) : r j ∈ C j ∩ _).1
  have hCd : ∀ j j' v, v ∈ C j → v ∈ C j' → j = j' := fun j j' v h1 h2 =>
    hp.disj j j' v (hCl j h1) (hCl j' h2)
  have hsi : Function.Injective s := fun j j' h1 => hCd j j' _ (hsC' j) (h1 ▸ hsC' j')
  have hri : Function.Injective r := fun j j' h1 => hCd j j' _ (hrC' j) (h1 ▸ hrC' j')
  have hdPQ := h.disj i (by omega) (i + 1) (by omega) (by omega)
  have hdRQ := h.disj (i + 1 + 1) (by omega) (i + 1) (by omega) (by omega)
  have hdPR := h.disj i (by omega) (i + 1 + 1) (by omega) (by omega)
  have hCQ : ∀ j, ∀ v ∈ C j, v ∉ Q (i + 1) := by
    intro j v hv hvQ
    have h1 : v ≠ s j := fun e => disjoint_left.1 hdPQ (hs j) (e ▸ hvQ)
    obtain ⟨a, -, ha, b, -, hb, hab⟩ := Conn.exists_adj (hCc j) (A := {v}) ⟨v, hv, rfl⟩
      ⟨s j, hsC' j, fun e => h1 e.symm⟩
    exact hab.2.1 (Set.mem_singleton_iff.1 ha ▸ hvQ)
  let Rs := Q (i + 1 + 1) \ univ.image r
  let Ps := Q i \ univ.image s
  have hRsc : Rs.card = q - κ := by
    rw [card_sdiff_of_subset (image_subset_iff.2 fun j _ => hr j), card_image_of_injective _ hri,
      card_univ, Fintype.card_fin, h.card hm (by omega)]
  have hPsc : Ps.card = q - κ := by
    rw [card_sdiff_of_subset (image_subset_iff.2 fun j _ => hs j), card_image_of_injective _ hsi,
      card_univ, Fintype.card_fin, h.card hm (by omega)]
  have hRsC : ∀ v ∈ Rs, ∀ j, v ∉ C j := fun v hv j hj => by
    obtain ⟨h1, h2⟩ := mem_sdiff.1 hv
    have : v ∈ C j ∩ (Q (i + 1 + 1) : Set V) := ⟨hj, h1⟩
    rw [hrC j] at this
    exact h2 (mem_image.2 ⟨j, mem_univ _, this.symm⟩)
  have hPsC : ∀ v ∈ Ps, ∀ j, v ∉ C j := fun v hv j hj => by
    obtain ⟨h1, h2⟩ := mem_sdiff.1 hv
    have : v ∈ C j ∩ (Q i : Set V) := ⟨hj, h1⟩
    rw [hsC j] at this
    exact h2 (mem_image.2 ⟨j, mem_univ _, this.symm⟩)
  have hQc : (Q (i + 1)).card = q := h.card hm (by omega)
  obtain ⟨f, hf, hfi⟩ := (h.link (i + 1) him).symm.exists_matching (sdiff_subset : Rs ⊆ _)
    (subset_rfl : Q (i + 1) ⊆ _) (by rw [hRsc, hQc]; omega) (by rw [hQc]; omega)
  let D := Q (i + 1) \ Rs.image f
  have hDc : D.card = κ := by
    rw [card_sdiff_of_subset (image_subset_iff.2 fun v hv => (hf v hv).1), card_image_of_injOn hfi,
      hRsc, hQc]
    omega
  obtain ⟨g, hg, hgi⟩ := (h.link i (by omega)).symm.exists_matching (sdiff_subset : D ⊆ _)
    (sdiff_subset : Ps ⊆ _) (by rw [hPsc, hDc]; omega) (by rw [hPsc]; omega)
  -- the partner of each vertex of `Q i`
  have hpart : ∀ z : Q (i + 1), ∃ y, G.Adj z.1 y ∧ (y ∈ Rs ∧ f y = z.1 ∨ z.1 ∈ D ∧ y ∈ Ps ∧ y = g z.1) := by
    rintro ⟨z, hz⟩
    by_cases h1 : z ∈ Rs.image f
    · obtain ⟨y, hy, rfl⟩ := mem_image.1 h1
      exact ⟨y, (hf y hy).2.symm, .inl ⟨hy, rfl⟩⟩
    · have h2 : z ∈ D := mem_sdiff.2 ⟨hz, h1⟩
      exact ⟨g z, (hg z h2).2, .inr ⟨h2, (hg z h2).1, rfl⟩⟩
  choose y hzy hy using hpart
  have hyQ : ∀ z, y z ∉ Q (i + 1) := fun z h1 => by
    rcases hy z with ⟨h2, -⟩ | ⟨-, h2, -⟩
    · exact disjoint_left.1 hdRQ (mem_sdiff.1 h2).1 h1
    · exact disjoint_left.1 hdPQ (mem_sdiff.1 h2).1 h1
  have hyi : Function.Injective y := fun z z' h1 => by
    apply Subtype.ext
    rcases hy z with ⟨h2, h3⟩ | ⟨h2, h3, h4⟩ <;> rcases hy z' with ⟨h2', h3'⟩ | ⟨h2', h3', h4'⟩
    · rw [← h3, ← h3', h1]
    · exact absurd (mem_sdiff.1 h2).1 (disjoint_left.1 hdPR (h1 ▸ (mem_sdiff.1 h3').1))
    · exact absurd (mem_sdiff.1 h2').1 (disjoint_left.1 hdPR (h1 ▸ (mem_sdiff.1 h3).1))
    · exact hgi h2 h2' (h4 ▸ h4' ▸ h1)
  have hyC : ∀ z j, y z ∉ C j := fun z j => by
    rcases hy z with ⟨h2, -⟩ | ⟨-, h2, -⟩
    exacts [hRsC _ h2 j, hPsC _ h2 j]
  have hCyadj : ∀ j z, ∃ c ∈ C j, G.Adj c (y z) := fun j z => by
    rcases hy z with ⟨h2, -⟩ | ⟨-, h2, -⟩
    · exact ⟨r j, hrC' j, h.isClique hm (by omega) (hr j) (mem_sdiff.1 h2).1
        fun h3 => hyC z j (h3 ▸ hrC' j)⟩
    · exact ⟨s j, hsC' j, h.isClique hm (by omega) (hs j) (mem_sdiff.1 h2).1
        fun h3 => hyC z j (h3 ▸ hsC' j)⟩
  refine not_noMinor (ι := Fin κ ⊕ Q (i + 1)) (by simp [hQc]; omega)
    (Sum.elim C fun z => {z.1, y z}) ?_ ?_ ?_ hG
  · rintro (j | z)
    · have := connected_image (Hom.ofLE hHG) (hCc j)
      rwa [show (Hom.ofLE hHG : V → V) = id from rfl, Set.image_id] at this
    · exact conn_pair (hzy z)
  · have hCz : ∀ j (z : Q (i + 1)), Disjoint (C j) {z.1, y z} := fun j z =>
      Set.disjoint_left.2 fun x hx hx' => by
        rcases hx' with rfl | rfl
        exacts [hCQ j _ hx z.2, hyC z j hx]
    rintro (j | z) (j' | z') hij
    · exact Set.disjoint_left.2 fun x hx hx' => hij (by rw [hCd j j' x hx hx'])
    · exact hCz j z'
    · exact (hCz j' z).symm
    · have hne : z ≠ z' := fun h1 => hij (by rw [h1])
      refine Set.disjoint_left.2 fun x hx hx' => ?_
      rcases hx with rfl | rfl <;> rcases hx' with h2 | h2
      · exact hne (Subtype.ext h2)
      · exact hyQ z' (h2 ▸ z.2)
      · exact hyQ z (h2 ▸ z'.2)
      · exact hne (hyi h2)
  · rintro (j | z) (j' | z') hij
    · exact ⟨s j, hsC' j, s j', hsC' j', h.isClique hm (by omega) (hs j) (hs j')
        fun h1 => hij (by rw [hsi h1])⟩
    · obtain ⟨c, hc, h1⟩ := hCyadj j z'
      exact ⟨c, hc, _, .inr rfl, h1⟩
    · obtain ⟨c, hc, h1⟩ := hCyadj j' z
      exact ⟨_, .inr rfl, c, hc, h1.symm⟩
    · exact ⟨_, .inl rfl, _, .inl rfl, h.isClique hm (by omega) z.2 z'.2
        fun h1 => hij (by rw [Subtype.ext h1])⟩

end FaithfulUniversalGraphs
