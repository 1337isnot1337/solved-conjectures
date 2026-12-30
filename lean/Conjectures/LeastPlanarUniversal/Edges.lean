import Conjectures.LeastPlanarUniversal.Drawing
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases

/-!
# Edge counts and strong sets

Section 1 of the written proof. `inc G A B` is the number of pairs `(a, b)` of adjacent vertices with
`a ∈ A` and `b ∈ B`. So `inc G X X` is twice the number of edges inside `X`, and for disjoint sets
`inc G X S` is the number of edges between `X` and `S`.

* `inc_self_le`: a graph on `n ≥ 2` vertices without a `K₅` minor has at most `3 n - 5` edges. (Mader's
  bound is `3 n - 6` for `n ≥ 3`. The written proof uses only that planar graphs have at most `3 n` edges.)
* `Strong`: the strong sets of the written proof.
* `exists_strong`, `Strong.insert`, `Strong.of_le`: the three parts of Lemma 1.
-/

namespace LeastPlanarUniversal

open SimpleGraph KrillMinorClass Finset
open scoped Classical

variable {V : Type*} {G : SimpleGraph V}

/-- The number of neighbours of `a` in `B`. -/
noncomputable def deg (G : SimpleGraph V) (a : V) (B : Finset V) : ℕ := (B.filter (G.Adj a)).card

/-- The number of pairs of adjacent vertices in `A × B`. -/
noncomputable def inc (G : SimpleGraph V) (A B : Finset V) : ℕ := ∑ a ∈ A, deg G a B

lemma inc_comm (A B : Finset V) : inc G A B = inc G B A := by
  unfold inc deg
  simp only [card_filter]
  rw [sum_comm]
  exact sum_congr rfl fun b _ => sum_congr rfl fun a _ => by simp only [G.adj_comm]

lemma deg_union [DecidableEq V] (a : V) {B C : Finset V} (h : Disjoint B C) :
    deg G a (B ∪ C) = deg G a B + deg G a C := by
  unfold deg
  rw [filter_union, card_union_of_disjoint (disjoint_filter_filter h)]

lemma inc_union_left [DecidableEq V] {A B : Finset V} (h : Disjoint A B) (C : Finset V) :
    inc G (A ∪ B) C = inc G A C + inc G B C := sum_union h

lemma inc_union_right [DecidableEq V] (C : Finset V) {A B : Finset V} (h : Disjoint A B) :
    inc G C (A ∪ B) = inc G C A + inc G C B := by
  rw [inc_comm, inc_union_left h, inc_comm A, inc_comm B]

lemma deg_mono (a : V) {B C : Finset V} (h : B ⊆ C) : deg G a B ≤ deg G a C :=
  card_le_card (filter_subset_filter _ h)

lemma inc_mono_right (A : Finset V) {B C : Finset V} (h : B ⊆ C) : inc G A B ≤ inc G A C :=
  sum_le_sum fun a _ => deg_mono a h

lemma inc_empty_left (A : Finset V) : inc G ∅ A = 0 := rfl

lemma inc_empty_right (A : Finset V) : inc G A ∅ = 0 := by rw [inc_comm, inc_empty_left]

lemma inc_singleton_left (a : V) (B : Finset V) : inc G {a} B = deg G a B := sum_singleton _ _

lemma inc_singleton_self (a : V) : inc G {a} {a} = 0 := by
  rw [inc_singleton_left]
  simp [deg, filter_singleton]

/-- An injective map that sends edges to edges does not decrease the count. -/
lemma inc_le_image {W : Type*} [DecidableEq V] [DecidableEq W] {H : SimpleGraph W} {f : V → W}
    {A B : Finset V}
    (hf : Set.InjOn f (A ∪ B : Finset V)) (h : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b → H.Adj (f a) (f b)) :
    inc G A B ≤ inc H (A.image f) (B.image f) := by
  unfold inc
  rw [sum_image (hf.mono (by simp))]
  refine sum_le_sum fun a ha => ?_
  unfold deg
  rw [← card_image_of_injOn (s := B.filter (G.Adj a)) (f := f)
    (hf.mono fun x hx => by simp at hx ⊢; exact .inr hx.1)]
  refine card_le_card fun y hy => ?_
  obtain ⟨b, hb, rfl⟩ := mem_image.1 hy
  obtain ⟨hb, hab⟩ := mem_filter.1 hb
  exact mem_filter.2 ⟨mem_image_of_mem _ hb, h a ha b hb hab⟩

/-! ## Graphs without a `K₅` minor -/

lemma connected_singleton (a : V) : (G.induce {a}).Connected :=
  (connected_iff_cut G {a}).2 ⟨⟨a, rfl⟩, by rintro A ⟨_, rfl, h⟩ ⟨_, rfl, h'⟩; exact absurd h h'⟩

lemma connected_insert {A : Set V} (hA : (G.induce A).Connected) {a b : V} (hb : b ∈ A)
    (hab : G.Adj a b) : (G.induce (insert a A)).Connected := by
  rw [connected_iff_cut] at hA ⊢
  refine ⟨⟨a, .inl rfl⟩, ?_⟩
  rintro C ⟨x, hx, hxC⟩ ⟨y, hy, hyC⟩
  by_cases h : (∃ x ∈ A, x ∈ C) ∧ ∃ y ∈ A, y ∉ C
  · obtain ⟨x, hx, hxC, y, hy, hyC, hxy⟩ := hA.2 C h.1 h.2
    exact ⟨x, .inr hx, hxC, y, .inr hy, hyC, hxy⟩
  · by_cases hbC : b ∈ C
    · have : y = a := hy.resolve_right fun hy => h ⟨⟨b, hb, hbC⟩, y, hy, hyC⟩
      exact ⟨b, .inr hb, hbC, a, .inl rfl, this ▸ hyC, hab.symm⟩
    · have : x = a := hx.resolve_right fun hx => h ⟨⟨x, hx, hxC⟩, b, hb, hbC⟩
      exact ⟨a, .inl rfl, this ▸ hxC, b, .inr hb, hbC, hab⟩

/-- Four vertices and a connected set that give a `K₅` minor. -/
lemma isMinor_K5 {x b d e : V} {A : Set V} (hA : (G.induce A).Connected) (hx : x ∉ A) (hb : b ∉ A)
    (hd : d ∉ A) (he : e ∉ A) (hxA : ∃ a ∈ A, G.Adj x a) (hbA : ∃ a ∈ A, G.Adj b a)
    (hdA : ∃ a ∈ A, G.Adj d a) (heA : ∃ a ∈ A, G.Adj e a) (hxb : G.Adj x b) (hxd : G.Adj x d)
    (hxe : G.Adj x e) (hbd : G.Adj b d) (hbe : G.Adj b e) (hde : G.Adj d e) :
    IsMinor (⊤ : SimpleGraph (Fin 5)) G := by
  let B : Fin 5 → Set V := ![A, {x}, {b}, {d}, {e}]
  have hdis : ∀ i j, i < j → Disjoint (B i) (B j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | exact absurd hij (by decide)
      | simp [B, *, hxb.ne, hxd.ne, hxe.ne, hbd.ne, hbe.ne, hde.ne]
  have hedge : ∀ i j, i < j → ∃ a ∈ B i, ∃ b ∈ B j, G.Adj a b := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | exact absurd hij (by decide)
      | (simp only [B]; first
          | exact ⟨_, rfl, _, rfl, by assumption⟩
          | (obtain ⟨a, ha, h⟩ := hxA; exact ⟨a, ha, _, rfl, h.symm⟩)
          | (obtain ⟨a, ha, h⟩ := hbA; exact ⟨a, ha, _, rfl, h.symm⟩)
          | (obtain ⟨a, ha, h⟩ := hdA; exact ⟨a, ha, _, rfl, h.symm⟩)
          | (obtain ⟨a, ha, h⟩ := heA; exact ⟨a, ha, _, rfl, h.symm⟩))
  refine ⟨B, ⟨fun i => ?_, fun i j hij => ?_, fun i j hij => ?_⟩⟩
  · fin_cases i
    exacts [hA, connected_singleton _, connected_singleton _, connected_singleton _,
      connected_singleton _]
  · rcases hij.lt_or_gt with h | h
    exacts [hdis _ _ h, (hdis _ _ h).symm]
  · rcases (top_adj _ _ |>.1 hij).lt_or_gt with h | h
    · exact hedge _ _ h
    · obtain ⟨a, ha, b, hb, h⟩ := hedge _ _ h
      exact ⟨b, hb, a, ha, h.symm⟩

/-- A vertex `x` such that at most five vertices are adjacent to `x`, and each of these has at least three
common neighbours with `x`, gives a `K₅` minor. -/
lemma isMinor_K5_of_nbhd {x : V} {N : Finset V} (hN : ∀ y ∈ N, G.Adj x y) (h0 : N.Nonempty)
    (h5 : N.card ≤ 5) (h3 : ∀ y ∈ N, 3 ≤ deg G y N) : IsMinor (⊤ : SimpleGraph (Fin 5)) G := by
  have hxN : x ∉ N := fun h => (hN x h).ne rfl
  have hns : ∀ y ∈ N, N.filter (G.Adj y) ⊆ N.erase y := fun y _ z hz =>
    mem_erase.2 ⟨fun h => (mem_filter.1 hz).2.ne h.symm, (mem_filter.1 hz).1⟩
  have h4 : 4 ≤ N.card := by
    obtain ⟨y, hy⟩ := h0
    have := card_le_card (hns y hy)
    rw [card_erase_of_mem hy] at this
    have := h3 y hy
    unfold deg at this
    omega
  by_cases hc : ∀ a ∈ N, ∀ b ∈ N, a ≠ b → G.Adj a b
  · obtain ⟨M, hM, hM4⟩ := exists_subset_card_eq h4
    obtain ⟨a, b, d, e, hab, had, hae, hbd, hbe, hde, rfl⟩ := card_eq_four.1 hM4
    have ha : a ∈ N := hM (by simp)
    have hb : b ∈ N := hM (by simp)
    have hd : d ∈ N := hM (by simp)
    have he : e ∈ N := hM (by simp)
    exact isMinor_K5 (A := {a}) (connected_singleton a)
      (fun h => hxN (by rwa [Set.mem_singleton_iff.1 h])) hab.symm had.symm hae.symm
      ⟨a, rfl, hN a ha⟩ ⟨a, rfl, hc _ hb _ ha hab.symm⟩ ⟨a, rfl, hc _ hd _ ha had.symm⟩
      ⟨a, rfl, hc _ he _ ha hae.symm⟩ (hN b hb) (hN d hd) (hN e he) (hc _ hb _ hd hbd)
      (hc _ hb _ he hbe) (hc _ hd _ he hde)
  push Not at hc
  obtain ⟨a, ha, b, hb, hab, hnab⟩ := hc
  let T := (N.erase a).erase b
  have hbN : b ∈ N.erase a := mem_erase.2 ⟨hab.symm, hb⟩
  have hTc : T.card = N.card - 2 := by
    rw [card_erase_of_mem hbN, card_erase_of_mem ha]; omega
  have hall : ∀ y ∈ N, ∀ z ∈ N, y ≠ z → ¬ G.Adj y z → ∀ t ∈ (N.erase y).erase z, G.Adj y t := by
    intro y hy z hz hyz hn t ht
    have hsub : N.filter (G.Adj y) ⊆ (N.erase y).erase z := fun u hu =>
      mem_erase.2 ⟨fun h => hn (h ▸ (mem_filter.1 hu).2), hns y hy hu⟩
    have hc : ((N.erase y).erase z).card ≤ (N.filter (G.Adj y)).card := by
      rw [card_erase_of_mem (mem_erase.2 ⟨hyz.symm, hz⟩), card_erase_of_mem hy]
      have := h3 y hy
      unfold deg at this
      omega
    exact (mem_filter.1 ((eq_of_subset_of_card_le hsub hc).symm ▸ ht)).2
  have haT : ∀ t ∈ T, G.Adj a t := hall a ha b hb hab hnab
  have hbT : ∀ t ∈ T, G.Adj b t := fun t ht =>
    hall b hb a ha hab.symm (fun h => hnab h.symm) t (by rwa [erase_right_comm])
  have hT3 : T.card = 3 := by
    have h1 : N.filter (G.Adj a) ⊆ T := fun u hu =>
      mem_erase.2 ⟨fun h => hnab (h ▸ (mem_filter.1 hu).2), hns a ha hu⟩
    have := card_le_card h1
    have := h3 a ha
    unfold deg at this
    omega
  have hTN : T ⊆ N := (erase_subset _ _).trans (erase_subset _ _)
  have hTa : a ∉ T := fun h => (haT a h).ne rfl
  have hTb : b ∉ T := fun h => (hbT b h).ne rfl
  -- a vertex of `T` has a neighbour in `T`
  have hTT : ∀ t ∈ T, ∃ u ∈ T, G.Adj t u := by
    intro t ht
    by_contra! hc
    have h1 : N.filter (G.Adj t) ⊆ {a, b} := by
      intro u hu
      obtain ⟨hu, htu⟩ := mem_filter.1 hu
      by_contra h
      simp only [mem_insert, mem_singleton, not_or] at h
      exact hc u (mem_erase.2 ⟨h.2, mem_erase.2 ⟨h.1, hu⟩⟩) htu
    have := (card_le_card h1).trans card_le_two
    have := h3 t (hTN ht)
    unfold deg at this
    omega
  -- finish, with the pair `{a, c}` and the path `d e c` or a relabelling
  have fin : ∀ c d e, c ∈ T → d ∈ T → e ∈ T → c ≠ d → G.Adj c e → G.Adj d e →
      IsMinor (⊤ : SimpleGraph (Fin 5)) G := by
    intro c d e hc hd he hcd hce hde
    have hne : ∀ t ∈ T, t ≠ a := fun t ht h => hTa (h ▸ ht)
    refine isMinor_K5 (x := x) (b := b) (d := d) (e := e) (A := insert a {c})
      (connected_insert (connected_singleton c) rfl (haT c hc)) ?_ ?_ ?_ ?_
      ⟨a, .inl rfl, hN a ha⟩ ⟨c, .inr rfl, hbT c hc⟩ ⟨a, .inl rfl, (haT d hd).symm⟩
      ⟨a, .inl rfl, (haT e he).symm⟩ (hN b hb) (hN d (hTN hd)) (hN e (hTN he)) (hbT d hd) (hbT e he) hde
    · rintro (h | h)
      · exact hxN (h ▸ ha)
      · exact hxN (h ▸ hTN hc)
    · rintro (h | h)
      · exact hab h.symm
      · exact hTb (h ▸ hc)
    · rintro (h | h)
      · exact hne d hd h
      · exact hcd h.symm
    · rintro (h | h)
      · exact hne e he h
      · exact hce.ne h.symm
  obtain ⟨c, d, e, hcd, hce, hde, hT⟩ := card_eq_three.1 hT3
  have hc : c ∈ T := by rw [hT]; simp
  have hd : d ∈ T := by rw [hT]; simp
  have he : e ∈ T := by rw [hT]; simp
  obtain ⟨u, hu, hcu⟩ := hTT c hc
  rw [hT] at hu
  simp only [mem_insert, mem_singleton] at hu
  rcases hu with rfl | rfl | rfl
  · exact absurd hcu G.irrefl
  · obtain ⟨w, hw, hew⟩ := hTT e he
    rw [hT] at hw
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact fin u e w hd he hc hde hcu.symm hew
    · exact fin c e w hc he hd hce hcu hew
    · exact absurd hew G.irrefl
  · obtain ⟨w, hw, hdw⟩ := hTT d hd
    rw [hT] at hw
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact fin u d w he hd hc hde.symm hcu.symm hdw
    · exact absurd hdw G.irrefl
    · exact fin c d w hc hd he hcd hcu hdw

/-- The graph obtained from `G` by contracting the edge `xy` to `x`. The vertex `y` becomes isolated. -/
def contract (G : SimpleGraph V) (x y : V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ u ≠ y ∧ v ≠ y ∧ (G.Adj u v ∨ (u = x ∧ G.Adj y v) ∨ (v = x ∧ G.Adj y u))
  symm := ⟨fun _ _ ⟨h1, h2, h3, h4⟩ => ⟨h1.symm, h3, h2, by
    rcases h4 with h | h | h
    exacts [.inl h.symm, .inr (.inr h), .inr (.inl h)]⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma isMinor_of_contract {x y : V} (hxy : G.Adj x y)
    (h : IsMinor (⊤ : SimpleGraph (Fin 5)) (contract G x y)) :
    IsMinor (⊤ : SimpleGraph (Fin 5)) G := by
  obtain ⟨B, hB⟩ := h
  have hy : ∀ i, y ∉ B i := by
    intro i hi
    have h1 : ∀ z ∈ B i, z = y := by
      intro z hz
      refine subset_of_no_cut (A := {y}) (hB.connected i) ⟨y, hi, rfl⟩ ?_ hz
      rintro a - rfl b - hab
      exact absurd rfl hab.2.1
    obtain ⟨j, hj⟩ : ∃ j : Fin 5, i ≠ j := ⟨i + 1, by omega⟩
    obtain ⟨a, ha, b, -, hab⟩ := hB.edge i j hj
    exact hab.2.1 (h1 a ha)
  let B' : Fin 5 → Set V := fun i => {z | z ∈ B i ∨ (z = y ∧ x ∈ B i)}
  have key : ∀ i a b, a ∈ B i → (contract G x y).Adj a b → (∀ j, b ∈ B j →
      ∃ a' ∈ B' i, ∃ b' ∈ B' j, G.Adj a' b' ∧ (a' = a ∨ (a = x ∧ a' = y)) ∧
        (b' = b ∨ (b = x ∧ b' = y))) := by
    rintro i a b ha ⟨-, -, -, h | ⟨rfl, h⟩ | ⟨rfl, h⟩⟩ j hb
    · exact ⟨a, .inl ha, b, .inl hb, h, .inl rfl, .inl rfl⟩
    · exact ⟨y, .inr ⟨rfl, ha⟩, b, .inl hb, h, .inr ⟨rfl, rfl⟩, .inl rfl⟩
    · exact ⟨a, .inl ha, y, .inr ⟨rfl, hb⟩, h.symm, .inl rfl, .inr ⟨rfl, rfl⟩⟩
  refine ⟨B', fun i => ?_, fun i j hij => ?_, fun i j hij => ?_⟩
  · have hc := (connected_iff_cut _ _).1 (hB.connected i)
    rw [connected_iff_cut]
    refine ⟨hc.1.mono fun z hz => .inl hz, fun C hC hC' => ?_⟩
    by_cases hx : x ∈ B i
    · by_cases hxC : x ∈ C
      · by_cases hyC : y ∈ C
        · obtain ⟨b, hb, hbC⟩ := hC'
          have hb' : b ∈ B i := hb.resolve_right fun h => hbC (h.1 ▸ hyC)
          obtain ⟨a, ha, haC, b, hb, hbC, hab⟩ := hc.2 C ⟨x, hx, hxC⟩ ⟨b, hb', hbC⟩
          obtain ⟨a', ha', b', hb', h, h1, h2⟩ := key i a b ha hab i hb
          refine ⟨a', ha', ?_, b', hb', ?_, h⟩
          · rcases h1 with rfl | ⟨-, rfl⟩ <;> assumption
          · rcases h2 with rfl | ⟨rfl, -⟩
            exacts [hbC, absurd hxC hbC]
        · exact ⟨x, .inl hx, hxC, y, .inr ⟨rfl, hx⟩, hyC, hxy⟩
      · by_cases hyC : y ∈ C
        · exact ⟨y, .inr ⟨rfl, hx⟩, hyC, x, .inl hx, hxC, hxy.symm⟩
        · obtain ⟨b, hb, hbC⟩ := hC
          have hb' : b ∈ B i := hb.resolve_right fun h => hyC (h.1 ▸ hbC)
          obtain ⟨a, ha, haC, b, hb, hbC, hab⟩ := hc.2 C ⟨b, hb', hbC⟩ ⟨x, hx, hxC⟩
          obtain ⟨a', ha', b', hb', h, h1, h2⟩ := key i a b ha hab i hb
          refine ⟨a', ha', ?_, b', hb', ?_, h⟩
          · rcases h1 with rfl | ⟨rfl, -⟩
            exacts [haC, absurd haC hxC]
          · rcases h2 with rfl | ⟨-, rfl⟩ <;> assumption
    · have e : ∀ z ∈ B' i, z ∈ B i := fun z hz => hz.resolve_right fun h => hx h.2
      obtain ⟨a, ha, haC⟩ := hC
      obtain ⟨b, hb, hbC⟩ := hC'
      obtain ⟨a, ha, haC, b, hb, hbC, hab⟩ := hc.2 C ⟨a, e a ha, haC⟩ ⟨b, e b hb, hbC⟩
      obtain ⟨a', ha', b', hb', h, h1, h2⟩ := key i a b ha hab i hb
      refine ⟨a', ha', ?_, b', hb', ?_, h⟩
      · rcases h1 with rfl | ⟨rfl, -⟩
        exacts [haC, absurd ‹_› hx]
      · rcases h2 with rfl | ⟨rfl, -⟩
        exacts [hbC, absurd ‹_› hx]
  · rw [Set.disjoint_left]
    rintro z (h | ⟨rfl, h⟩) (h' | ⟨h', h''⟩)
    · exact Set.disjoint_left.1 (hB.disjoint i j hij) h h'
    · exact hy i (h' ▸ h)
    · exact hy j h'
    · exact Set.disjoint_left.1 (hB.disjoint i j hij) h h''
  · obtain ⟨a, ha, b, hb, hab⟩ := hB.edge i j hij
    obtain ⟨a', ha', b', hb', h, -⟩ := key i a b ha hab j hb
    exact ⟨a', ha', b', hb', h⟩

lemma deg_le_contract {x y : V} (S : Finset V) {u : V} (hux : u ≠ x) (huy : u ≠ y) (hx : x ∈ S) :
    deg G u S ≤ deg (contract G x y) u (S.erase y) + if G.Adj x u ∧ G.Adj y u then 1 else 0 := by
  unfold deg
  have h1 : (S.filter (G.Adj u)).erase y ⊆ (S.erase y).filter ((contract G x y).Adj u) := by
    intro v hv
    obtain ⟨hvy, hv⟩ := mem_erase.1 hv
    obtain ⟨hv, huv⟩ := mem_filter.1 hv
    exact mem_filter.2 ⟨mem_erase.2 ⟨hvy, hv⟩, huv.ne, huy, hvy, .inl huv⟩
  by_cases hy : G.Adj y u
  · by_cases hxu : G.Adj x u
    · rw [ite_eq_left ⟨hxu, hy⟩]
      have := card_le_card h1
      have := pred_card_le_card_erase (s := S.filter (G.Adj u)) (a := y)
      omega
    · rw [ite_eq_right fun h => hxu h.1]
      have h2 : insert x ((S.filter (G.Adj u)).erase y) ⊆
          (S.erase y).filter ((contract G x y).Adj u) := by
        intro v hv
        rcases mem_insert.1 hv with rfl | hv
        · by_cases hvy : v = y
          · exact absurd hy (hvy ▸ hxu)
          · exact mem_filter.2 ⟨mem_erase.2 ⟨hvy, hx⟩, hux, huy, hvy, .inr (.inr ⟨rfl, hy⟩)⟩
        · exact h1 hv
      have := card_le_card h2
      rw [card_insert_of_notMem fun h => hxu (mem_filter.1 (mem_erase.1 h).2).2.symm] at this
      have := pred_card_le_card_erase (s := S.filter (G.Adj u)) (a := y)
      omega
  · rw [erase_eq_of_notMem fun h => hy (mem_filter.1 h).2.symm] at h1
    have := card_le_card h1
    omega

lemma deg_add_deg_le_contract {x y : V} (S : Finset V) (hxy : G.Adj x y) (hx : x ∈ S) (hy : y ∈ S) :
    deg G x S + deg G y S ≤ deg (contract G x y) x (S.erase y) + 2 +
      (S.filter fun u => G.Adj x u ∧ G.Adj y u).card := by
  unfold deg
  have h1 : ((S.filter (G.Adj x) ∪ S.filter (G.Adj y)).erase x).erase y ⊆
      (S.erase y).filter ((contract G x y).Adj x) := by
    intro v hv
    obtain ⟨hvy, hv⟩ := mem_erase.1 hv
    obtain ⟨hvx, hv⟩ := mem_erase.1 hv
    rcases mem_union.1 hv with hv | hv <;> obtain ⟨hv, h⟩ := mem_filter.1 hv
    · exact mem_filter.2 ⟨mem_erase.2 ⟨hvy, hv⟩, Ne.symm hvx, hxy.ne, hvy, .inl h⟩
    · exact mem_filter.2 ⟨mem_erase.2 ⟨hvy, hv⟩, Ne.symm hvx, hxy.ne, hvy, .inr (.inl ⟨rfl, h⟩)⟩
  have h2 := card_le_card h1
  rw [card_erase_of_mem, card_erase_of_mem] at h2
  · have h3 := card_union_add_card_inter (S.filter (G.Adj x)) (S.filter (G.Adj y))
    rw [← filter_and] at h3
    omega
  · exact mem_union_right _ (mem_filter.2 ⟨hx, hxy.symm⟩)
  · exact mem_erase.2 ⟨hxy.ne.symm, mem_union_left _ (mem_filter.2 ⟨hy, hxy⟩)⟩

lemma inc_le_contract {x y : V} (S : Finset V) (hxy : G.Adj x y) (hx : x ∈ S) (hy : y ∈ S) :
    inc G S S ≤ inc (contract G x y) (S.erase y) (S.erase y) + 2 +
      2 * (S.filter fun u => G.Adj x u ∧ G.Adj y u).card := by
  have hx' : x ∈ S.erase y := mem_erase.2 ⟨hxy.ne, hx⟩
  have h1 : ∀ f : V → ℕ, ∑ u ∈ S, f u = f y + (f x + ∑ u ∈ (S.erase y).erase x, f u) := fun f => by
    rw [add_sum_erase _ f hx', add_sum_erase _ f hy]
  have h2 : ∑ u ∈ (S.erase y).erase x, deg G u S ≤ ∑ u ∈ (S.erase y).erase x,
      (deg (contract G x y) u (S.erase y) + if G.Adj x u ∧ G.Adj y u then 1 else 0) :=
    sum_le_sum fun u hu => deg_le_contract S (mem_erase.1 hu).1
      (mem_erase.1 (mem_erase.1 hu).2).1 hx
  have h3 : ∑ u ∈ (S.erase y).erase x, (if G.Adj x u ∧ G.Adj y u then 1 else 0) ≤
      (S.filter fun u => G.Adj x u ∧ G.Adj y u).card := by
    rw [← card_filter]
    exact card_le_card (filter_subset_filter _ ((erase_subset _ _).trans (erase_subset _ _)))
  have h4 := deg_add_deg_le_contract S hxy hx hy
  rw [sum_add_distrib] at h2
  have h5 : inc (contract G x y) (S.erase y) (S.erase y) = deg (contract G x y) x (S.erase y) +
      ∑ u ∈ (S.erase y).erase x, deg (contract G x y) u (S.erase y) :=
    (add_sum_erase _ _ hx').symm
  rw [h5]
  unfold inc
  rw [h1]
  omega

/-- The graph without the edge `xy`. -/
def removeEdge (G : SimpleGraph V) (x y : V) : SimpleGraph V := G.deleteEdges {s(x, y)}

lemma removeEdge_adj {x y u v : V} :
    (removeEdge G x y).Adj u v ↔ G.Adj u v ∧ s(u, v) ≠ s(x, y) := deleteEdges_adj

/-- Deleting an edge inside `S` lowers the count by at most two. -/
lemma inc_le_delete {x y : V} (S : Finset V) (hx : x ∈ S) (hy : y ∈ S) (hxy : G.Adj x y) :
    inc G S S ≤ inc (removeEdge G x y) S S + 2 ∧
      inc (removeEdge G x y) S S < inc G S S := by
  have h1 : ∀ u, deg G u S ≤ deg (removeEdge G x y) u S + if u = x ∨ u = y then 1 else 0 := by
    intro u
    unfold deg
    split_ifs with hu
    · obtain ⟨w, hw⟩ : ∃ w, ∀ v, s(u, v) = s(x, y) → v = w := by
        rcases hu with rfl | rfl
        · exact ⟨y, fun v h => Sym2.congr_right.1 h⟩
        · exact ⟨x, fun v h => Sym2.congr_right.1 (h.trans Sym2.eq_swap)⟩
      have : (S.filter (G.Adj u)).erase w ⊆ S.filter ((removeEdge G x y).Adj u) := by
        intro v hv
        obtain ⟨hvw, hv⟩ := mem_erase.1 hv
        obtain ⟨hv, huv⟩ := mem_filter.1 hv
        exact mem_filter.2 ⟨hv, removeEdge_adj.2 ⟨huv, fun h => hvw (hw v h)⟩⟩
      have := card_le_card this
      have := pred_card_le_card_erase (s := S.filter (G.Adj u)) (a := w)
      omega
    · refine card_le_card fun v hv => ?_
      obtain ⟨hv, huv⟩ := mem_filter.1 hv
      refine mem_filter.2 ⟨hv, removeEdge_adj.2 ⟨huv, fun h => hu ?_⟩⟩
      rcases Sym2.eq_iff.1 (Set.mem_singleton_iff.1 h) with h | h
      exacts [.inl h.1, .inr h.1]
  have hle : ∀ u, deg (removeEdge G x y) u S ≤ deg G u S := fun u =>
    card_le_card (monotone_filter_right S fun v _ h => (removeEdge_adj.1 h).1)
  constructor
  · refine (sum_le_sum fun u _ => h1 u).trans ?_
    rw [sum_add_distrib, ← card_filter]
    have : (S.filter fun u => u = x ∨ u = y).card ≤ 2 :=
      (card_le_card fun u hu => by simpa using (mem_filter.1 hu).2).trans (card_le_two (a := x) (b := y))
    unfold inc
    omega
  · refine sum_lt_sum (fun u _ => hle u) ⟨x, hx, ?_⟩
    refine card_lt_card ⟨monotone_filter_right S fun v _ h => (removeEdge_adj.1 h).1, fun h => ?_⟩
    have := (mem_filter.1 (h (mem_filter.2 ⟨hy, hxy⟩))).2
    exact (removeEdge_adj.1 this).2 rfl

/-- A graph without a `K₅` minor has at most `3 n - 5` edges on any `n ≥ 2` vertices. -/
theorem inc_self_le_of_two_le (n : ℕ) : ∀ (G : SimpleGraph V) (S : Finset V), S.card = n → 2 ≤ n →
    ¬ IsMinor (⊤ : SimpleGraph (Fin 5)) G → inc G S S + 10 ≤ 6 * n := by
  induction n with
  | zero => intro _ _ _ h; omega
  | succ n ih =>
    intro G S hS hn hG
    by_contra hlt
    -- remove edges until the count is just above the bound
    obtain ⟨G, hG, h1, h2⟩ : ∃ G : SimpleGraph V, ¬ IsMinor (⊤ : SimpleGraph (Fin 5)) G ∧
        6 * (n + 1) < inc G S S + 10 ∧ inc G S S + 10 ≤ 6 * (n + 1) + 2 := by
      clear ih
      induction hk : inc G S S using Nat.strong_induction_on generalizing G with
      | _ k ih =>
        by_cases hk' : k + 10 ≤ 6 * (n + 1) + 2
        · exact ⟨G, hG, by omega, by omega⟩
        · have : ∃ x ∈ S, ∃ y ∈ S, G.Adj x y := by
            by_contra! h
            have : inc G S S = 0 := sum_eq_zero fun x hx =>
              card_eq_zero.2 (filter_eq_empty_iff.2 fun y hy => h x hx y hy)
            omega
          obtain ⟨x, hx, y, hy, hxy⟩ := this
          obtain ⟨h1, h2⟩ := inc_le_delete S hx hy hxy
          exact ih _ (hk ▸ h2) (removeEdge G x y)
            (fun h => hG (h.mono (IsContained.of_le (deleteEdges_le _))))
            (by omega) rfl
    have hdeg : ∀ x ∈ S, deg G x S ≤ n := by
      intro x hx
      have : S.filter (G.Adj x) ⊆ S.erase x := fun u hu =>
        mem_erase.2 ⟨fun h => (mem_filter.1 hu).2.ne h.symm, (mem_filter.1 hu).1⟩
      have := card_le_card this
      rwa [card_erase_of_mem hx, hS] at this
    have hn2 : 2 ≤ n := by
      by_contra h
      have h3 : inc G S S ≤ S.card * n := by
        rw [← smul_eq_mul]
        exact sum_le_card_nsmul _ _ _ hdeg
      obtain rfl : n = 1 := by omega
      rw [hS] at h3
      omega
    obtain ⟨x, hx, hx5⟩ : ∃ x ∈ S, deg G x S ≤ 5 := by
      by_contra! h
      have h3 : S.card * 6 ≤ inc G S S := by
        rw [← smul_eq_mul]
        exact card_nsmul_le_sum _ _ _ h
      rw [hS] at h3
      omega
    by_cases h0 : (S.filter (G.Adj x)).Nonempty
    · refine hG (isMinor_K5_of_nbhd (x := x) (N := S.filter (G.Adj x)) (fun y hy => (mem_filter.1 hy).2)
        h0 hx5 fun y hy => ?_)
      obtain ⟨hy, hxy⟩ := mem_filter.1 hy
      have h3 := inc_le_contract S hxy hx hy
      have h4 := ih (contract G x y) (S.erase y) (by rw [card_erase_of_mem hy]; omega) hn2
        fun h => hG (isMinor_of_contract hxy h)
      unfold deg
      rw [filter_filter]
      omega
    · have h3 : deg G x S = 0 := by
        unfold deg
        rw [not_nonempty_iff_eq_empty.1 h0, card_empty]
      have h4 := ih G (S.erase x) (by rw [card_erase_of_mem hx]; omega) hn2 hG
      have h5 : S = {x} ∪ S.erase x := by rw [← insert_eq, insert_erase hx]
      have hd : Disjoint {x} (S.erase x) := by simp
      have h6 : inc G S S = inc G {x} S + inc G (S.erase x) S := by
        conv_lhs => rw [h5, inc_union_left hd, ← h5]
      have h7 : inc G (S.erase x) S = inc G {x} (S.erase x) + inc G (S.erase x) (S.erase x) := by
        conv_lhs => rw [inc_comm, h5, inc_union_left hd, ← h5]
      have h8 := inc_mono_right (G := G) {x} (erase_subset x S)
      rw [inc_singleton_left x S] at h6 h8
      omega

/-- A graph without a `K₅` minor has at most `3 n` edges on any `n` vertices. -/
theorem inc_self_le (hG : MinorFree G) (S : Finset V) : inc G S S ≤ 6 * S.card := by
  by_cases h : 2 ≤ S.card
  · have := inc_self_le_of_two_le _ G S rfl h hG.1
    omega
  · rcases Nat.lt_or_ge S.card 1 with h1 | h1
    · rw [card_eq_zero.1 (by omega : S.card = 0), inc_empty_left]; omega
    · obtain ⟨a, rfl⟩ := card_eq_one.1 (by omega : S.card = 1)
      rw [inc_singleton_self]; omega

/-! ## Strong sets -/

/-- A finite set `S` is strong in `G` if `e(X) + e(X, S) ≤ 3 |X|` for every finite set `X` outside `S`.
The inequality is multiplied by two, because `inc G X X` counts every edge inside `X` twice. -/
def Strong (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ X : Finset V, Disjoint X S → inc G X X + 2 * inc G X S ≤ 6 * X.card

lemma strong_empty (hG : MinorFree G) : Strong G ∅ := fun X _ => by
  rw [inc_empty_right]
  exact inc_self_le hG X

lemma inc_union_self [DecidableEq V] {A B : Finset V} (h : Disjoint A B) :
    inc G (A ∪ B) (A ∪ B) = inc G A A + 2 * inc G A B + inc G B B := by
  rw [inc_union_left h, inc_union_right _ h, inc_union_right _ h, inc_comm B A]
  omega

/-- **Lemma 1(1).** In a planar graph every finite set of vertices lies in a strong set. -/
theorem exists_strong (hG : MinorFree G) (T : Finset V) : ∃ S, T ⊆ S ∧ Strong G S := by
  have h1 : ∃ k, ∃ S, T ⊆ S ∧ 6 * S.card - inc G S S = k := ⟨_, T, Subset.rfl, rfl⟩
  obtain ⟨S, hTS, hS⟩ := Nat.find_spec h1
  refine ⟨S, hTS, fun X hX => ?_⟩
  have h2 := Nat.find_min' h1 ⟨X ∪ S, hTS.trans subset_union_right, rfl⟩
  have h3 := inc_self_le hG S
  have h4 := inc_self_le hG (X ∪ S)
  rw [← hS, inc_union_self hX, card_union_of_disjoint hX] at h2
  rw [inc_union_self hX, card_union_of_disjoint hX] at h4
  omega

/-- **Lemma 1(2).** A strong set stays strong if a vertex with exactly three neighbours in it is added.
(At least three neighbours are enough. A strong set has no more.) -/
theorem Strong.insert [DecidableEq V] {S : Finset V} (hS : Strong G S) {x : V} (hx : x ∉ S)
    (h3 : 3 ≤ deg G x S) :
    Strong G (insert x S) := by
  intro Y hY
  rw [disjoint_insert_right] at hY
  have h1 : Disjoint Y {x} := by simpa using hY.1
  have h2 : Disjoint {x} S := by simpa using hx
  have h3' := hS (Y ∪ {x}) (disjoint_union_left.2 ⟨hY.2, h2⟩)
  rw [inc_union_self h1, inc_singleton_self, inc_union_left h1, inc_singleton_left,
    card_union_of_disjoint h1, card_singleton] at h3'
  rw [insert_eq, inc_union_right _ h2]
  omega

/-- **Lemma 1(3).** A strong set of `G` is strong in every subgraph of `G`. Here the subgraph has the same
vertices, since isolated vertices do not matter. -/
theorem Strong.of_le {H : SimpleGraph V} {S : Finset V} (hS : Strong G S) (h : H ≤ G) :
    Strong H S := by
  have h1 : ∀ A B : Finset V, inc H A B ≤ inc G A B := fun A B => sum_le_sum fun a _ =>
    card_le_card (monotone_filter_right B fun _ _ h' => h h')
  intro X hX
  have := hS X hX
  have := h1 X X
  have := h1 X S
  omega

end LeastPlanarUniversal
