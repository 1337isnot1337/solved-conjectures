import Conjectures.KaulReinigerGraphPacking.LeafPack

/-!
# The balanced bipartite component in the sharpness theorem for the leaf bound

`bipartite_case`: the packing used when no sole conflict at a chosen leaf can be reversed.
-/

open Finset

namespace KaulReinigerGraphPacking

open SimpleGraph
open scoped Classical

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- Placing a star, with centre `c`, inside a set of positions `O`. -/
lemma exists_star_place {G : SimpleGraph β} {H : SimpleGraph α} (M : Finset α) (O : Finset β)
    (hM : M.card ≤ O.card) (c : α) (hc : c ∈ M)
    (hstar : ∀ x ∈ M, ∀ y ∈ M, H.Adj x y → x = c ∨ y = c) (q : β) (hq : q ∈ O)
    (hdeg : (M.filter (H.Adj c)).card + G.degree q + 1 ≤ O.card) (g0 : α → β) :
    ∃ g : α → β, PartialPack G H M g ∧ ∀ x ∈ M, g x ∈ O := by
  set L := M.filter (H.Adj c) with hL
  set N := (O.erase q).filter (fun r => ¬ G.Adj q r) with hN
  have hLN : L.card ≤ N.card := by
    have h1 := card_filter_add_card_filter_not (s := O.erase q) (fun r => ¬ G.Adj q r)
    have h2 : ((O.erase q).filter (fun r => ¬ ¬ G.Adj q r)).card ≤ G.degree q :=
      card_le_card fun r hr => by
        rw [mem_neighborFinset]
        exact not_not.mp (mem_filter.mp hr).2
    have h3 := card_erase_add_one hq
    rw [← hN] at h1
    omega
  obtain ⟨g1, inj1, mem1⟩ := exists_injOn L N hLN g0
  have cL : c ∉ L := fun h => H.irrefl (mem_filter.mp h).2
  set g2 : α → β := fun x => if x = c then q else g1 x with hg2
  have g2c : g2 c = q := ite_eq_left rfl
  have g2L : ∀ x ∈ L, g2 x = g1 x := fun x hx =>
    ite_eq_right fun (e : x = c) => cL (by rw [← e]; exact hx)
  have hsub : insert c L ⊆ M := insert_subset hc (filter_subset _ _)
  have memN : ∀ x ∈ L, g1 x ∈ O ∧ g1 x ≠ q ∧ ¬ G.Adj q (g1 x) := fun x hx => by
    obtain ⟨h1, h2⟩ := mem_filter.mp (mem1 x hx)
    exact ⟨mem_of_mem_erase h1, ne_of_mem_erase h1, h2⟩
  obtain ⟨g, inj, mem, fix⟩ := exists_place (insert c L) M O g2 hsub (by
      intro x hx y hy hxy
      rcases mem_insert.mp hx with ex | hx <;> rcases mem_insert.mp hy with ey | hy
      · rw [ex, ey]
      · rw [ex, g2c, g2L y hy] at hxy
        exact absurd hxy.symm (memN y hy).2.1
      · rw [ey, g2c, g2L x hx] at hxy
        exact absurd hxy (memN x hx).2.1
      · rw [g2L x hx, g2L y hy] at hxy
        exact inj1 hx hy hxy)
    (fun x hx => by
      rcases mem_insert.mp hx with ex | hx
      · rw [ex, g2c]; exact hq
      · rw [g2L x hx]; exact (memN x hx).1)
    hM
  have gc : g c = q := (fix c (mem_insert_self _ _)).trans g2c
  have key : ∀ y ∈ M, H.Adj c y → ¬ G.Adj q (g y) := by
    intro y hy h
    have hyL : y ∈ L := mem_filter.mpr ⟨hy, h⟩
    rw [fix y (mem_insert_of_mem hyL), g2L y hyL]
    exact (memN y hyL).2.2
  refine ⟨g, ⟨inj, fun x hx y hy h hG => ?_⟩, mem⟩
  rcases hstar x hx y hy h with e | e
  · rw [e] at h hG
    rw [gc] at hG
    exact key y hy h hG
  · rw [e] at h hG
    rw [gc] at hG
    exact key x hx h.symm hG.symm

/-- Placing an independent set of labels inside a set of positions. -/
lemma exists_indep_place {G : SimpleGraph β} {H : SimpleGraph α} (M : Finset α) (O : Finset β)
    (hM : M.card ≤ O.card) (hind : ∀ x ∈ M, ∀ y ∈ M, ¬ H.Adj x y) (g0 : α → β) :
    ∃ g : α → β, PartialPack G H M g ∧ ∀ x ∈ M, g x ∈ O := by
  obtain ⟨g, inj, mem⟩ := exists_injOn M O hM g0
  exact ⟨g, ⟨inj, fun x hx y hy h => absurd h (hind x hx y hy)⟩, mem⟩

/-- Two adjacent centres with leaves, and one more vertex `p` attached to a leaf `x`, pack with
a graph having a `K_{2,2}` component and maximum degree two. -/
lemma two_centres {G : SimpleGraph β} {H : SimpleGraph α}
    (hcard : Fintype.card α = Fintype.card β) (hb : ∀ q, G.degree q ≤ 2)
    (X Y : Finset β) (hXc : X.card = 2) (hYc : Y.card = 2) (hXY : Disjoint X Y)
    (hX : ∀ p ∈ X, ∀ q ∈ X, ¬ G.Adj p q) (hY : ∀ p ∈ Y, ∀ q ∈ Y, ¬ G.Adj p q)
    (hcl : ∀ p q, G.Adj p q → (p ∈ X ∪ Y ↔ q ∈ X ∪ Y))
    (c1 c2 x p : α) (L1 L2 : Finset α) (hc12 : c1 ≠ c2) (hc1p : c1 ≠ p) (hc2p : c2 ≠ p)
    (h11 : c1 ∉ L1) (h12 : c1 ∉ L2) (h21 : c2 ∉ L1) (h22 : c2 ∉ L2) (hp1 : p ∉ L1)
    (hp2 : p ∉ L2) (hL : Disjoint L1 L2)
    (hall : ∀ z, z = c1 ∨ z = c2 ∨ z = p ∨ z ∈ L1 ∨ z ∈ L2) (hx : x ∈ L1) (hL2 : L2.Nonempty)
    (hH : ∀ a a', H.Adj a a' → s(a, a') = s(c1, c2) ∨ (∃ l ∈ L1, s(a, a') = s(c1, l)) ∨
      (∃ l ∈ L2, s(a, a') = s(c2, l)) ∨ s(a, a') = s(x, p)) :
    Packs G H := by
  have g0 : α → β := Fintype.equivOfCardEq hcard
  set n := Fintype.card α with hn
  set O := (X ∪ Y)ᶜ with hO
  have hnL : n = L1.card + L2.card + 3 := by
    have h1 : univ = insert c1 (insert c2 (insert p (L1 ∪ L2))) := by
      refine (eq_univ_of_forall fun z => ?_).symm
      simp only [mem_insert, mem_union]
      exact hall z
    rw [hn, ← card_univ, h1, card_insert_of_notMem, card_insert_of_notMem,
      card_insert_of_notMem, card_union_of_disjoint hL]
    · rw [mem_union, not_or]; exact ⟨hp1, hp2⟩
    · rw [mem_insert, mem_union, not_or, not_or]; exact ⟨hc2p, h21, h22⟩
    · rw [mem_insert, mem_insert, mem_union, not_or, not_or, not_or]
      exact ⟨hc12, hc1p, h11, h12⟩
  have hOc : O.card + 4 = n := by
    have h1 := card_add_card_compl (X ∪ Y)
    rw [card_union_of_disjoint hXY, ← hO, ← hcard] at h1
    omega
  -- which pairs can be adjacent
  have nbr : ∀ a a', H.Adj a a' → (a = c1 ∨ a = c2 ∨ a = x ∨ a = p) ∨
      (a' = c1 ∨ a' = c2 ∨ a' = x ∨ a' = p) := by
    intro a a' h
    rcases hH a a' h with e | ⟨l, _, e⟩ | ⟨l, _, e⟩ | e <;> rw [Sym2.eq_iff] at e <;>
      rcases e with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> tauto
  have l1 : ∀ z ∈ L1, z ≠ c1 ∧ z ≠ c2 ∧ z ≠ p ∧ z ∉ L2 := fun z hz =>
    ⟨fun e => h11 (e ▸ hz), fun e => h21 (e ▸ hz), fun e => hp1 (e ▸ hz),
      Finset.disjoint_left.mp hL hz⟩
  have l2 : ∀ z ∈ L2, z ≠ c1 ∧ z ≠ c2 ∧ z ≠ p ∧ z ∉ L1 := fun z hz =>
    ⟨fun e => h12 (e ▸ hz), fun e => h22 (e ▸ hz), fun e => hp2 (e ▸ hz),
      Finset.disjoint_right.mp hL hz⟩
  -- the edges at a vertex
  have atc2 : ∀ z, H.Adj c2 z → z = c1 ∨ z ∈ L2 := by
    intro z h
    obtain ⟨xc1, xc2, xp, _⟩ := l1 x hx
    rcases hH c2 z h with e | ⟨l, hl, e⟩ | ⟨l, hl, e⟩ | e <;> rw [Sym2.eq_iff] at e <;>
      rcases e with ⟨e1, e2⟩ | ⟨e1, e2⟩
    exacts [absurd e1 hc12.symm, Or.inl e2, absurd e1 hc12.symm,
      absurd (l1 l hl).2.1 (not_not.mpr e1.symm), Or.inr (e2 ▸ hl),
      absurd (l2 l hl).2.1 (not_not.mpr e1.symm), absurd e1 xc2.symm, absurd e1 hc2p]
  have atx : ∀ z, H.Adj x z → z = c1 ∨ z = p := by
    intro z h
    obtain ⟨xc1, xc2, xp, x2⟩ := l1 x hx
    rcases hH x z h with e | ⟨l, hl, e⟩ | ⟨l, hl, e⟩ | e <;> rw [Sym2.eq_iff] at e <;>
      rcases e with ⟨e1, e2⟩ | ⟨e1, e2⟩
    exacts [absurd e1 xc1, absurd e1 xc2, absurd e1 xc1, Or.inl e2, absurd e1 xc2,
      absurd (e1 ▸ hl) x2, Or.inr e2, absurd e1 xp]
  have atp : ∀ z, H.Adj p z → z = x := by
    intro z h
    obtain ⟨xc1, xc2, xp, x2⟩ := l1 x hx
    rcases hH p z h with e | ⟨l, hl, e⟩ | ⟨l, hl, e⟩ | e <;> rw [Sym2.eq_iff] at e <;>
      rcases e with ⟨e1, e2⟩ | ⟨e1, e2⟩
    exacts [absurd e1 hc1p.symm, absurd e1 hc2p.symm, absurd e1 hc1p.symm,
      absurd (e1 ▸ hl) hp1, absurd e1 hc2p.symm, absurd (e1 ▸ hl) hp2, absurd e1 xp.symm, e2]
  have atc1 : ∀ z, H.Adj c1 z → z = c2 ∨ z ∈ L1 := by
    intro z h
    obtain ⟨xc1, xc2, xp, _⟩ := l1 x hx
    rcases hH c1 z h with e | ⟨l, hl, e⟩ | ⟨l, hl, e⟩ | e <;> rw [Sym2.eq_iff] at e <;>
      rcases e with ⟨e1, e2⟩ | ⟨e1, e2⟩
    exacts [Or.inl e2, absurd e1 hc12, Or.inr (e2 ▸ hl), absurd (e1 ▸ hl) h11,
      absurd e1 hc12, absurd (e1 ▸ hl) h12, absurd e1 xc1.symm, absurd e1 hc1p]
  -- the two sides and the rest
  have finish : ∀ A B : Finset α, A.card = 2 → B.card = 2 → Disjoint A B →
      (∀ a ∈ A, ∀ b ∈ B, ¬ H.Adj a b) →
      (∀ M : Finset α, M = (A ∪ B)ᶜ → M.card ≤ O.card →
        ∃ g : α → β, PartialPack G H M g ∧ ∀ z ∈ M, g z ∈ O) → Packs G H := by
    intro A B hA hB hAB hno hplace
    have hM : (A ∪ B)ᶜ.card ≤ O.card := by
      have h1 := card_add_card_compl (A ∪ B)
      rw [card_union_of_disjoint hAB, ← hn] at h1
      omega
    obtain ⟨g, hg, hmem⟩ := hplace _ rfl hM
    exact packs_sides hcard X Y hXY hX hY hcl A B hAB (by omega) (by omega) hno g hg
      fun z hz => mem_compl.mp (hmem z (mem_compl.mpr hz))
  obtain ⟨z2, hz2⟩ := hL2
  obtain ⟨xc1, xc2, xp, x2⟩ := l1 x hx
  obtain ⟨zc1, zc2, zp, z1⟩ := l2 z2 hz2
  have zx : z2 ≠ x := fun e => z1 (e ▸ hx)
  have L1pos : 0 < L1.card := card_pos.mpr ⟨x, hx⟩
  have L2pos : 0 < L2.card := card_pos.mpr ⟨z2, hz2⟩
  have indep : ∀ M : Finset α, (∀ a ∈ M, ∀ b ∈ M, ¬ H.Adj a b) → M.card ≤ O.card →
      ∃ g : α → β, PartialPack G H M g ∧ ∀ z ∈ M, g z ∈ O :=
    fun M h1 h2 => exists_indep_place M O h2 h1 g0
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt L1pos) with h1 | h1
  · -- only one leaf at `c1`
    have L1x : ∀ z ∈ L1, z = x := fun z hz => card_le_one.mp (by omega) z hz x hx
    refine finish {x, p} {c2, z2} (card_pair xp) (card_pair zc2.symm) ?_ ?_ fun M hM hMc =>
      indep M (fun a ha b hb h => ?_) hMc
    · simp only [disjoint_insert_left, disjoint_singleton_left, mem_insert, mem_singleton,
        not_or]
      exact ⟨⟨xc2, zx.symm⟩, hc2p.symm, zp.symm⟩
    · intro a ha b hb h
      rw [mem_insert, mem_singleton] at ha hb
      rcases ha with e | e <;> rw [e] at h
      · rcases atx b h with e' | e' <;> rcases hb with e'' | e'' <;> rw [e'] at e''
        exacts [hc12 e'', zc1 e''.symm, hc2p e''.symm, zp e''.symm]
      · have := atp b h
        rcases hb with e'' | e'' <;> rw [this] at e''
        exacts [xc2 e'', zx e''.symm]
    · have key : ∀ e, e ∈ M → e ≠ x ∧ e ≠ p ∧ e ≠ c2 ∧ e ≠ z2 := fun e he => by
        rw [hM, mem_compl, mem_union, mem_insert, mem_singleton, mem_insert,
          mem_singleton] at he
        tauto
      have mem2 : ∀ e, e ∈ M → e = c1 ∨ e ∈ L2 := fun e he => by
        obtain ⟨k1, k2, k3, _⟩ := key e he
        rcases hall e with h | h | h | h | h
        exacts [Or.inl h, absurd h k3, absurd h k2, absurd (L1x e h) k1, Or.inr h]
      have noc1 : ∀ e ∈ M, ¬ H.Adj c1 e := fun e he h => by
        rcases atc1 e h with h' | h'
        exacts [(key e he).2.2.1 h', (key e he).1 (L1x e h')]
      rcases mem2 a ha with e | haL <;> rcases mem2 b hb with e' | hbL
      · rw [e, e'] at h; exact H.irrefl h
      · exact noc1 b hb (e ▸ h)
      · exact noc1 a ha (e' ▸ h.symm)
      · obtain ⟨a1, a2, a3, a4⟩ := l2 a haL
        obtain ⟨b1, b2, b3, b4⟩ := l2 b hbL
        have ax : a ≠ x := fun e => a4 (e ▸ hx)
        have bx : b ≠ x := fun e => b4 (e ▸ hx)
        rcases nbr a b h with h | h <;> tauto
  obtain ⟨y, hy, hyx⟩ := exists_mem_ne h1 x
  obtain ⟨yc1, yc2, yp, y2⟩ := l1 y hy
  have zy : z2 ≠ y := fun e => z1 (e ▸ hy)
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt L2pos) with h2 | h2
  · -- only one leaf at `c2`
    have L2z : ∀ z ∈ L2, z = z2 := fun z hz => card_le_one.mp (by omega) z hz z2 hz2
    refine finish {c1, y} {p, z2} (card_pair yc1.symm) (card_pair zp.symm) ?_ ?_ fun M hM hMc =>
      indep M (fun a ha b hb h => ?_) hMc
    · simp only [disjoint_insert_left, disjoint_singleton_left, mem_insert, mem_singleton,
        not_or]
      exact ⟨⟨hc1p, zc1.symm⟩, yp, zy.symm⟩
    · intro a ha b hb h
      rw [mem_insert, mem_singleton] at ha hb
      rcases ha with e | e <;> rw [e] at h
      · rcases atc1 b h with e' | e' <;> rcases hb with e'' | e''
        exacts [hc2p (e'.symm.trans e''), zc2 (e''.symm.trans e'), hp1 (e'' ▸ e'),
          z1 (e'' ▸ e')]
      · rcases hb with e'' | e'' <;> rw [e''] at h
        · exact hyx (atp y h.symm)
        · rcases hH y z2 h with e | ⟨l, hl, e⟩ | ⟨l, hl, e⟩ | e <;> rw [Sym2.eq_iff] at e <;>
            rcases e with ⟨e1, e2⟩ | ⟨e1, e2⟩
          exacts [yc1 e1, yc2 e1, yc1 e1, zc1 e2, yc2 e1, zc2 e2, hyx e1, yp e1]
    · have key : ∀ e, e ∈ M → e ≠ c1 ∧ e ≠ y ∧ e ≠ p ∧ e ≠ z2 := fun e he => by
        rw [hM, mem_compl, mem_union, mem_insert, mem_singleton, mem_insert,
          mem_singleton] at he
        tauto
      have mem1 : ∀ e, e ∈ M → e = c2 ∨ e ∈ L1 := fun e he => by
        obtain ⟨k1, _, k3, k4⟩ := key e he
        rcases hall e with h | h | h | h | h
        exacts [absurd h k1, Or.inl h, absurd h k3, Or.inr h, absurd (L2z e h) k4]
      have noc2 : ∀ e ∈ M, ¬ H.Adj c2 e := fun e he h => by
        rcases atc2 e h with h' | h'
        exacts [(key e he).1 h', (key e he).2.2.2 (L2z e h')]
      rcases mem1 a ha with e | haL <;> rcases mem1 b hb with e' | hbL
      · rw [e, e'] at h; exact H.irrefl h
      · exact noc2 b hb (e ▸ h)
      · exact noc2 a ha (e' ▸ h.symm)
      · obtain ⟨a1, a2, a3, a4⟩ := l1 a haL
        obtain ⟨b1, b2, b3, b4⟩ := l1 b hbL
        have : a = x ∨ b = x := by rcases nbr a b h with h | h <;> tauto
        rcases this with e | e
        · rw [e] at h
          rcases atx b h with h' | h'
          exacts [b1 h', b3 h']
        · rw [e] at h
          rcases atx a h.symm with h' | h'
          exacts [a1 h', a3 h']
  · -- several leaves at both centres
    refine finish {x, p} {c2, y} (card_pair xp) (card_pair yc2.symm) ?_ ?_ fun M hM hMc => ?_
    · simp only [disjoint_insert_left, disjoint_singleton_left, mem_insert, mem_singleton,
        not_or]
      exact ⟨⟨xc2, hyx.symm⟩, hc2p.symm, yp.symm⟩
    · intro a ha b hb h
      rw [mem_insert, mem_singleton] at ha hb
      rcases ha with e | e <;> rw [e] at h
      · rcases atx b h with e' | e' <;> rcases hb with e'' | e''
        exacts [hc12 (e'.symm.trans e''), yc1 (e''.symm.trans e'), hc2p (e''.symm.trans e'),
          yp (e''.symm.trans e')]
      · have := atp b h
        rcases hb with e'' | e''
        exacts [xc2 (this.symm.trans e''), hyx (e''.symm.trans this)]
    · have key : ∀ e, e ∈ M ↔ e ≠ x ∧ e ≠ p ∧ e ≠ c2 ∧ e ≠ y := fun e => by
        rw [hM, mem_compl, mem_union, mem_insert, mem_singleton, mem_insert, mem_singleton]
        tauto
      have c1M : c1 ∈ M := (key c1).mpr ⟨xc1.symm, hc1p, hc12, yc1.symm⟩
      obtain ⟨q, hq⟩ : O.Nonempty := card_pos.mp (by
        have := card_pos.mpr ⟨c1, c1M⟩
        omega)
      refine exists_star_place M O hMc c1 c1M (fun a ha b hb h => ?_) q hq ?_ g0
      · by_contra hc
        rw [not_or] at hc
        obtain ⟨a1, a2, a3, _⟩ := (key a).mp ha
        obtain ⟨b1, b2, b3, _⟩ := (key b).mp hb
        have := nbr a b h
        tauto
      · have h3 : M.filter (H.Adj c1) ⊆ L1 \ {x, y} := by
          intro e he
          obtain ⟨heM, h⟩ := mem_filter.mp he
          obtain ⟨k1, _, k3, k4⟩ := (key e).mp heM
          rw [mem_sdiff, mem_insert, mem_singleton, not_or]
          exact ⟨(atc1 e h).resolve_left k3, k1, k4⟩
        have h4 : {x, y} ⊆ L1 := insert_subset hx (singleton_subset_iff.mpr hy)
        have h5 := card_sdiff_add_card_eq_card h4
        rw [card_pair hyx.symm] at h5
        have := card_le_card h3
        have := hb q
        omega

/-- A matched set contains closed subsets of every even size. -/
lemma exists_pairs {H : SimpleGraph α} (S : Finset α)
    (hS : ∀ z ∈ S, (S.filter (H.Adj z)).card = 1) (k : ℕ) (hk : 2 * k ≤ S.card) :
    ∃ M ⊆ S, M.card = 2 * k ∧ ∀ z ∈ M, ∀ w ∈ S, H.Adj z w → w ∈ M := by
  induction k with
  | zero => exact ⟨∅, empty_subset _, rfl, by simp⟩
  | succ k ih =>
    obtain ⟨M, hMS, hMc, hMcl⟩ := ih (by omega)
    obtain ⟨z, hz⟩ : (S \ M).Nonempty := by
      rw [sdiff_nonempty]
      intro h
      have := card_le_card h
      omega
    obtain ⟨hzS, hzM⟩ := mem_sdiff.mp hz
    obtain ⟨w, hw⟩ := card_eq_one.mp (hS z hzS)
    obtain ⟨hwS, hzw⟩ := mem_filter.mp (hw ▸ mem_singleton_self w)
    have uniq : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, H.Adj a b → H.Adj a c → b = c := by
      intro a ha b hb c hc h1 h2
      exact card_le_one.mp (hS a ha).le b (mem_filter.mpr ⟨hb, h1⟩) c (mem_filter.mpr ⟨hc, h2⟩)
    have hwM : w ∉ M := fun h => hzM (hMcl w h z hzS hzw.symm)
    refine ⟨insert z (insert w M), insert_subset hzS (insert_subset hwS hMS), ?_,
      fun a ha b hb hab => ?_⟩
    · rw [card_insert_of_notMem, card_insert_of_notMem hwM, hMc]
      · omega
      · rw [mem_insert, not_or]
        exact ⟨hzw.ne, hzM⟩
    · rw [mem_insert, mem_insert] at ha ⊢
      rcases ha with e | e | ha
      · exact Or.inr (Or.inl (uniq z hzS b hb w hwS (e ▸ hab) hzw))
      · exact Or.inl (uniq w hwS b hb z hzS (e ▸ hab) hzw.symm)
      · exact Or.inr (Or.inr (hMcl a ha b hb hab))

set_option maxHeartbeats 1000000 in
-- one context for the packings around the bipartite component
/-- The packing around a `K_{b,b}` component whose label sides `D`, `T` induce a perfect
matching on `T` and a single edge between them. -/
lemma bipartite_case {G : SimpleGraph β} {H : SimpleGraph α} {b : ℕ}
    (hcard : Fintype.card α = Fintype.card β) (hf : IsDegenerate H 1)
    (hb : ∀ p, G.degree p ≤ b) (hb2 : 2 ≤ b) (g : α ≃ β) (D T : Finset α)
    (hDc : D.card = b) (hTc : T.card = b) (hDT : Disjoint D T)
    (hadj : ∀ y ∈ D, ∀ t ∈ T, G.Adj (g y) (g t)) {u v t0 : α} (huD : u ∈ D) (hvT : v ∈ T)
    (ht0 : t0 ∈ T) (hvt : H.Adj v t0) (huv : H.Adj u v) (hu1 : H.degree u = 1)
    (hmatch : ∀ z ∈ T, (T.filter (H.Adj z)).card = 1)
    (hcross : ∀ x ∈ D, ∀ z ∈ T, H.Adj x z → x = u ∧ z = v)
    (hout : ∀ x ∉ D ∪ T, (T.filter (H.Adj x)).card = 1)
    (hdout : ∀ x ∉ T, H.degree x ≤ 2) (hdT : ∀ z ∈ T, 2 ≤ H.degree z)
    (hg : ∀ x y, x ∉ D ∪ T → y ∉ D ∪ T → H.Adj x y → ¬ G.Adj (g x) (g y)) : Packs G H := by
  set X := D.image g with hX
  set Y := T.image g with hY
  have hXc : X.card = b := by rw [hX, card_image_of_injective _ g.injective, hDc]
  have hYc : Y.card = b := by rw [hY, card_image_of_injective _ g.injective, hTc]
  have hXY : Disjoint X Y := (disjoint_image g.injective).mpr hDT
  have nbX : ∀ y ∈ D, G.neighborFinset (g y) = Y := by
    intro y hy
    refine (eq_of_subset_of_card_le (fun q hq => ?_) ?_).symm
    · obtain ⟨t, ht, rfl⟩ := mem_image.mp hq
      exact (mem_neighborFinset _ _ _).mpr (hadj y hy t ht)
    · rw [card_neighborFinset_eq_degree, hYc]; exact hb _
  have nbY : ∀ t ∈ T, G.neighborFinset (g t) = X := by
    intro t ht
    refine (eq_of_subset_of_card_le (fun q hq => ?_) ?_).symm
    · obtain ⟨y, hy, rfl⟩ := mem_image.mp hq
      exact (mem_neighborFinset _ _ _).mpr (hadj y hy t ht).symm
    · rw [card_neighborFinset_eq_degree, hXc]; exact hb _
  have nX : ∀ p ∈ X, ∀ q, G.Adj p q → q ∈ Y := by
    intro p hp q h
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hp
    exact nbX y hy ▸ (mem_neighborFinset _ _ _).mpr h
  have nY : ∀ p ∈ Y, ∀ q, G.Adj p q → q ∈ X := by
    intro p hp q h
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hp
    exact nbY t ht ▸ (mem_neighborFinset _ _ _).mpr h
  have indX : ∀ p ∈ X, ∀ q ∈ X, ¬ G.Adj p q := fun p hp q hq h =>
    Finset.disjoint_left.mp hXY hq (nX p hp q h)
  have indY : ∀ p ∈ Y, ∀ q ∈ Y, ¬ G.Adj p q := fun p hp q hq h =>
    Finset.disjoint_left.mp hXY (nY p hp q h) hq
  have hcl : ∀ p q, G.Adj p q → (p ∈ X ∪ Y ↔ q ∈ X ∪ Y) := by
    have key : ∀ p q, G.Adj p q → p ∈ X ∪ Y → q ∈ X ∪ Y := by
      intro p q h hp
      rcases mem_union.mp hp with hp | hp
      · exact mem_union_right _ (nX p hp q h)
      · exact mem_union_left _ (nY p hp q h)
    exact fun p q h => ⟨key p q h, key q p h.symm⟩
  have outXY : ∀ x ∉ D ∪ T, g x ∉ X ∪ Y := by
    intro x hx h
    rw [hX, hY, ← image_union] at h
    obtain ⟨z, hz, e⟩ := mem_image.mp h
    exact hx (g.injective e ▸ hz)
  have uv : u ≠ v := huv.ne
  have vD : v ∉ D := Finset.disjoint_right.mp hDT hvT
  have t0D : t0 ∉ D := Finset.disjoint_right.mp hDT ht0
  have uT : u ∉ T := Finset.disjoint_left.mp hDT huD
  have uonly : ∀ z, H.Adj u z → z = v := by
    intro z h
    rw [← card_neighborFinset_eq_degree] at hu1
    exact card_le_one.mp hu1.le z ((mem_neighborFinset _ _ _).mpr h) v
      ((mem_neighborFinset _ _ _).mpr huv)
  have tuniq : ∀ z ∈ T, ∀ a ∈ T, ∀ a' ∈ T, H.Adj z a → H.Adj z a' → a = a' :=
    fun z hz a ha a' ha' h1 h2 => card_le_one.mp (hmatch z hz).le a (mem_filter.mpr ⟨ha, h1⟩)
      a' (mem_filter.mpr ⟨ha', h2⟩)
  have outuniq : ∀ x ∉ D ∪ T, ∀ a ∈ T, ∀ a' ∈ T, H.Adj x a → H.Adj x a' → a = a' :=
    fun x hx a ha a' ha' h1 h2 => card_le_one.mp (hout x hx).le a (mem_filter.mpr ⟨ha, h1⟩)
      a' (mem_filter.mpr ⟨ha', h2⟩)
  have outnbr : ∀ x ∉ D ∪ T, ∃ r ∈ T, H.Adj x r := by
    intro x hx
    obtain ⟨r, hr⟩ := card_eq_one.mp (hout x hx)
    obtain ⟨h1, h2⟩ := mem_filter.mp (hr ▸ mem_singleton_self r)
    exact ⟨r, h1, h2⟩
  have beven : Even b := by
    set J : SimpleGraph α := ⟨fun x y => H.Adj x y ∧ x ∈ T ∧ y ∈ T,
      ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩, ⟨fun _ h => H.irrefl h.1⟩⟩ with hJ
    rw [← hTc]
    refine even_card_of_matched J T (fun x hx => ?_) (fun x _ y h => h.2.2)
    rw [← card_neighborFinset_eq_degree, ← hmatch x hx]
    refine congrArg card (Finset.ext fun y => ?_)
    rw [mem_neighborFinset, mem_filter]
    exact ⟨fun h => ⟨h.2.2, h.1⟩, fun h => ⟨h.2, hx, h.1⟩⟩
  have t0v : t0 ≠ v := hvt.ne'
  rcases eq_or_lt_of_le hb2 with h2 | h2
  · -- `b = 2`
    have Tv : T = {v, t0} := (eq_of_subset_of_card_le
      (insert_subset hvT (singleton_subset_iff.mpr ht0))
      (by rw [card_pair t0v.symm]; omega)).symm
    obtain ⟨p, hpD, hpu⟩ := exists_mem_ne (s := D) (by omega) u
    have Du : D = {u, p} := (eq_of_subset_of_card_le
      (insert_subset huD (singleton_subset_iff.mpr hpD))
      (by rw [card_pair hpu.symm]; omega)).symm
    have memT : ∀ z, z ∈ T ↔ z = v ∨ z = t0 := fun z => by
      rw [Tv, mem_insert, mem_singleton]
    have memD : ∀ z, z ∈ D ↔ z = u ∨ z = p := fun z => by
      rw [Du, mem_insert, mem_singleton]
    have pT : p ∉ T := Finset.disjoint_left.mp hDT hpD
    have pv : p ≠ v := fun e => pT (e ▸ hvT)
    have pt0 : p ≠ t0 := fun e => pT (e ▸ ht0)
    have pout : ∀ z, H.Adj p z → z ∉ D ∪ T := by
      intro z h hz
      rcases mem_union.mp hz with hz | hz
      · rcases (memD z).mp hz with e | e
        · exact pv (uonly p (e ▸ h.symm))
        · exact H.irrefl (e ▸ h)
      · exact hpu (hcross p hpD z hz h).1
    have inZ : ∀ z, z ∉ D ∪ T → z ≠ u ∧ z ≠ p ∧ z ≠ v ∧ z ≠ t0 := by
      intro z hz
      rw [mem_union, not_or, memD, memT] at hz
      tauto
    have vtadj : ∀ a ∈ T, ∀ a' ∈ T, a ≠ a' → H.Adj a a' := by
      intro a ha a' ha' h
      rcases (memT a).mp ha with e | e <;> rcases (memT a').mp ha' with e' | e'
      exacts [absurd (e.trans e'.symm) h, e ▸ e' ▸ hvt, e ▸ e' ▸ hvt.symm,
        absurd (e.trans e'.symm) h]
    -- no two outside vertices are adjacent
    have noZ : ∀ z z', z ∉ D ∪ T → z' ∉ D ∪ T → ¬ H.Adj z z' := by
      intro z z' hz hz' h
      obtain ⟨r, hr, hzr⟩ := outnbr z hz
      obtain ⟨r', hr', hzr'⟩ := outnbr z' hz'
      have zr' : ∀ a ∈ T, z ≠ a ∧ z' ≠ a := fun a ha =>
        ⟨fun e => hz (e ▸ mem_union_right _ ha), fun e => hz' (e ▸ mem_union_right _ ha)⟩
      by_cases e : r = r'
      · exact hf.not_triangle h (e ▸ hzr') hzr
      have rr := vtadj r hr r' hr' e
      refine hf.no_core {z, z', r, r'} ⟨z, mem_insert_self _ _⟩ fun a ha => ?_
      rw [mem_insert, mem_insert, mem_insert, mem_singleton] at ha
      have m1 : z ∈ ({z, z', r, r'} : Finset α) := by simp
      have m2 : z' ∈ ({z, z', r, r'} : Finset α) := by simp
      have m3 : r ∈ ({z, z', r, r'} : Finset α) := by simp
      have m4 : r' ∈ ({z, z', r, r'} : Finset α) := by simp
      rcases ha with e' | e' | e' | e' <;> rw [e']
      · exact ⟨z', m2, r, m3, h, hzr, (zr' r hr).2⟩
      · exact ⟨z, m1, r', m4, h.symm, hzr', (zr' r' hr').1⟩
      · exact ⟨z, m1, r', m4, hzr.symm, rr, (zr' r' hr').1⟩
      · exact ⟨z', m2, r, m3, hzr'.symm, rr.symm, (zr' r hr).2⟩
    -- `p` has at most one neighbour
    have pone : ∀ z z', H.Adj p z → H.Adj p z' → z = z' := by
      intro z z' h h'
      by_contra hne
      have hz := pout z h
      have hz' := pout z' h'
      obtain ⟨r, hr, hzr⟩ := outnbr z hz
      obtain ⟨r', hr', hzr'⟩ := outnbr z' hz'
      have pr : ∀ a ∈ T, p ≠ a := fun a ha e => pT (e ▸ ha)
      by_cases e : r = r'
      · refine hf.no_core {p, z, z', r} ⟨p, mem_insert_self _ _⟩ fun a ha => ?_
        rw [mem_insert, mem_insert, mem_insert, mem_singleton] at ha
        have m1 : p ∈ ({p, z, z', r} : Finset α) := by simp
        have m2 : z ∈ ({p, z, z', r} : Finset α) := by simp
        have m3 : z' ∈ ({p, z, z', r} : Finset α) := by simp
        have m4 : r ∈ ({p, z, z', r} : Finset α) := by simp
        rcases ha with e' | e' | e' | e' <;> rw [e']
        · exact ⟨z, m2, z', m3, h, h', hne⟩
        · exact ⟨p, m1, r, m4, h.symm, hzr, pr r hr⟩
        · exact ⟨p, m1, r, m4, h'.symm, e ▸ hzr', pr r hr⟩
        · exact ⟨z, m2, z', m3, hzr.symm, e ▸ hzr'.symm, hne⟩
      have rr := vtadj r hr r' hr' e
      refine hf.no_core {p, z, z', r, r'} ⟨p, mem_insert_self _ _⟩ fun a ha => ?_
      rw [mem_insert, mem_insert, mem_insert, mem_insert, mem_singleton] at ha
      have m1 : p ∈ ({p, z, z', r, r'} : Finset α) := by simp
      have m2 : z ∈ ({p, z, z', r, r'} : Finset α) := by simp
      have m3 : z' ∈ ({p, z, z', r, r'} : Finset α) := by simp
      have m4 : r ∈ ({p, z, z', r, r'} : Finset α) := by simp
      have m5 : r' ∈ ({p, z, z', r, r'} : Finset α) := by simp
      rcases ha with e' | e' | e' | e' | e' <;> rw [e']
      · exact ⟨z, m2, z', m3, h, h', hne⟩
      · exact ⟨p, m1, r, m4, h.symm, hzr, pr r hr⟩
      · exact ⟨p, m1, r', m5, h'.symm, hzr', pr r' hr'⟩
      · exact ⟨z, m2, r', m5, hzr.symm, rr, fun e => hz (e ▸ mem_union_right _ hr')⟩
      · exact ⟨z', m3, r, m4, hzr'.symm, rr.symm, fun e => hz' (e ▸ mem_union_right _ hr)⟩
    -- name the centres so that `p` hangs on a leaf of the first
    obtain ⟨c1, c2, x, hcc, hx1, hxT, hpx⟩ : ∃ c1 c2 x : α,
        ((c1 = v ∧ c2 = t0) ∨ (c1 = t0 ∧ c2 = v)) ∧ H.Adj c1 x ∧ x ∉ T ∧
          (∀ z, H.Adj p z → z = x) := by
      by_cases hp : ∃ z, H.Adj p z
      · obtain ⟨z, hz⟩ := hp
        have hzZ := pout z hz
        obtain ⟨r, hr, hzr⟩ := outnbr z hzZ
        have zT : z ∉ T := fun h => hzZ (mem_union_right _ h)
        rcases (memT r).mp hr with e | e
        · exact ⟨v, t0, z, Or.inl ⟨rfl, rfl⟩, e ▸ hzr.symm, zT, fun z' h => pone z' z h hz⟩
        · exact ⟨t0, v, z, Or.inr ⟨rfl, rfl⟩, e ▸ hzr.symm, zT, fun z' h => pone z' z h hz⟩
      · exact ⟨v, t0, u, Or.inl ⟨rfl, rfl⟩, huv.symm, uT, fun z h => absurd ⟨z, h⟩ hp⟩
    have c12 : c1 ≠ c2 := by
      rcases hcc with ⟨e, e'⟩ | ⟨e, e'⟩ <;> rw [e, e']
      exacts [t0v.symm, t0v]
    have c1T : c1 ∈ T := by
      rcases hcc with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> assumption
    have c2T : c2 ∈ T := by
      rcases hcc with ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e] <;> assumption
    have TT : ∀ z, z ∈ T ↔ z = c1 ∨ z = c2 := fun z => by
      rw [memT]
      rcases hcc with ⟨e, e'⟩ | ⟨e, e'⟩ <;> rw [e, e']
      exact or_comm
    set L1 := (H.neighborFinset c1).erase c2 with hL1
    set L2 := (H.neighborFinset c2).erase c1 with hL2
    have mem1 : ∀ z, z ∈ L1 ↔ z ≠ c2 ∧ H.Adj c1 z := fun z => by
      rw [hL1, mem_erase, mem_neighborFinset]
    have mem2 : ∀ z, z ∈ L2 ↔ z ≠ c1 ∧ H.Adj c2 z := fun z => by
      rw [hL2, mem_erase, mem_neighborFinset]
    have pc : ∀ c ∈ T, ¬ H.Adj c p := fun c hc h => hpu (hcross p hpD c hc h.symm).1
    have hall : ∀ z, z = c1 ∨ z = c2 ∨ z = p ∨ z ∈ L1 ∨ z ∈ L2 := by
      intro z
      by_cases hzT : z ∈ T
      · exact ((TT z).mp hzT).elim Or.inl fun h => Or.inr (Or.inl h)
      by_cases hzp : z = p
      · exact Or.inr (Or.inr (Or.inl hzp))
      refine Or.inr (Or.inr (Or.inr ?_))
      have zc : z ≠ c1 ∧ z ≠ c2 := ⟨fun e => hzT (e ▸ c1T), fun e => hzT (e ▸ c2T)⟩
      obtain ⟨r, hr, hrz⟩ : ∃ r ∈ T, H.Adj r z := by
        by_cases hzu : z = u
        · exact ⟨v, hvT, hzu ▸ huv.symm⟩
        have hzZ : z ∉ D ∪ T := by
          rw [mem_union, not_or, memD]
          exact ⟨fun h => h.elim hzu hzp, hzT⟩
        obtain ⟨r, hr, h⟩ := outnbr z hzZ
        exact ⟨r, hr, h.symm⟩
      rcases (TT r).mp hr with e | e <;> rw [e] at hrz
      exacts [Or.inl ((mem1 z).mpr ⟨zc.2, hrz⟩), Or.inr ((mem2 z).mpr ⟨zc.1, hrz⟩)]
    have L12 : Disjoint L1 L2 := by
      rw [Finset.disjoint_left]
      intro z h1 h2
      obtain ⟨_, a1⟩ := (mem1 z).mp h1
      obtain ⟨_, a2⟩ := (mem2 z).mp h2
      have cc := vtadj c1 c1T c2 c2T c12
      exact hf.not_triangle cc a2 a1
    have hxL : x ∈ L1 := (mem1 x).mpr ⟨fun e => hxT (e ▸ c2T), hx1⟩
    have L2ne : L2.Nonempty := by
      rw [← card_pos, hL2, card_erase_of_mem ((mem_neighborFinset _ _ _).mpr
        (vtadj c2 c2T c1 c1T c12.symm)), card_neighborFinset_eq_degree]
      have := hdT c2 c2T
      omega
    refine two_centres hcard (fun q => h2 ▸ hb q) X Y (by omega) (by omega) hXY indX indY hcl
      c1 c2 x p L1 L2 c12 (fun e => pT (e ▸ c1T)) (fun e => pT (e ▸ c2T))
      (fun h => H.irrefl ((mem1 _).mp h).2) (fun h => ((mem2 _).mp h).1 rfl)
      (fun h => ((mem1 _).mp h).1 rfl) (fun h => H.irrefl ((mem2 _).mp h).2)
      (fun h => pc c1 c1T ((mem1 _).mp h).2) (fun h => pc c2 c2T ((mem2 _).mp h).2)
      L12 hall hxL L2ne (fun a a' h => ?_)
    have key : ∀ r z, r ∈ T → H.Adj r z → s(r, z) = s(c1, c2) ∨ (∃ l ∈ L1, s(r, z) = s(c1, l)) ∨
        (∃ l ∈ L2, s(r, z) = s(c2, l)) ∨ s(r, z) = s(x, p) := by
      intro r z hr h
      rcases (TT r).mp hr with e | e <;> rw [e] at h ⊢
      · by_cases hz : z = c2
        · exact Or.inl (by rw [hz])
        exact Or.inr (Or.inl ⟨z, (mem1 z).mpr ⟨hz, h⟩, rfl⟩)
      · by_cases hz : z = c1
        · exact Or.inl (by rw [hz, Sym2.eq_swap])
        exact Or.inr (Or.inr (Or.inl ⟨z, (mem2 z).mpr ⟨hz, h⟩, rfl⟩))
    by_cases ha : a ∈ T
    · exact key a a' ha h
    by_cases ha' : a' ∈ T
    · rw [Sym2.eq_swap]
      exact key a' a ha' h.symm
    -- an edge avoiding the centres joins `p` to `x`
    refine Or.inr (Or.inr (Or.inr ?_))
    by_cases hap : a = p
    · rw [hap] at h ⊢
      rw [hpx a' h, Sym2.eq_swap]
    by_cases ha'p : a' = p
    · rw [ha'p] at h ⊢
      rw [hpx a h.symm]
    exfalso
    by_cases hau : a = u
    · exact ha' (uonly a' (hau ▸ h) ▸ hvT)
    by_cases ha'u : a' = u
    · exact ha (uonly a (ha'u ▸ h.symm) ▸ hvT)
    exact noZ a a' (by rw [mem_union, not_or, memD]; exact ⟨fun h => h.elim hau hap, ha⟩)
      (by rw [mem_union, not_or, memD]; exact ⟨fun h => h.elim ha'u ha'p, ha'⟩) h
  -- `b ≥ 4`
  have b4 : 4 ≤ b := by
    obtain ⟨k, hk⟩ := beven
    omega
  set P := D.erase u with hP
  have hPc : P.card + 1 = b := by rw [hP, card_erase_add_one huD, hDc]
  have PD : ∀ x ∈ P, x ∈ D ∧ x ≠ u := fun x hx =>
    ⟨mem_of_mem_erase hx, ne_of_mem_erase hx⟩
  have PT : ∀ x ∈ P, x ∉ T := fun x hx => Finset.disjoint_left.mp hDT (PD x hx).1
  set S := (T.erase v).erase t0 with hS
  have t0e : t0 ∈ T.erase v := mem_erase.mpr ⟨t0v, ht0⟩
  have hSc : S.card + 2 = b := by
    have h1 := card_erase_add_one hvT
    have h3 := card_erase_add_one t0e
    rw [← hS] at h3
    omega
  have memS : ∀ z, z ∈ S ↔ z ≠ t0 ∧ z ≠ v ∧ z ∈ T := fun z => by
    rw [hS, mem_erase, mem_erase]
  have Smatch : ∀ z ∈ S, ∀ w ∈ T, H.Adj z w → w ∈ S := by
    intro z hz w hw h
    obtain ⟨z0, zv, zT⟩ := (memS z).mp hz
    refine (memS w).mpr ⟨fun e => ?_, fun e => ?_, hw⟩
    · exact zv (tuniq t0 ht0 z zT v hvT (e ▸ h.symm) hvt.symm)
    · exact z0 (tuniq v hvT z zT t0 ht0 (e ▸ h.symm) hvt)
  have Sone : ∀ z ∈ S, (S.filter (H.Adj z)).card = 1 := by
    intro z hz
    rw [← hmatch z ((memS z).mp hz).2.2]
    refine congrArg card (Finset.ext fun w => ?_)
    rw [mem_filter, mem_filter]
    exact ⟨fun h => ⟨((memS w).mp h.1).2.2, h.2⟩,
      fun h => ⟨Smatch z hz w h.1 h.2, h.2⟩⟩
  have DTc : (D ∪ T).card = 2 * b := by rw [card_union_of_disjoint hDT]; omega
  have place : ∀ A : Finset α, ∀ Q : Finset α, A ⊆ Q → Q.card = 2 * b → A.card = b →
      (∀ a ∈ A, ∀ a' ∈ Q, a' ∉ A → ¬ H.Adj a a') → ∀ g₂ : α → β, PartialPack G H Qᶜ g₂ →
      (∀ z ∉ Q, g₂ z ∉ X ∪ Y) → Packs G H := by
    intro A Q hAQ hQ hA hno g₂ h2 m2
    have hu : A ∪ (Q \ A) = Q := union_sdiff_of_subset hAQ
    refine packs_sides hcard X Y hXY indX indY hcl A (Q \ A) disjoint_sdiff (by omega) ?_
      (fun a ha a' ha' => hno a ha a' (mem_sdiff.mp ha').1 (mem_sdiff.mp ha').2) g₂
      (by rwa [hu]) (by rwa [hu])
    have := card_sdiff_add_card_eq_card hAQ
    omega
  by_cases hodd : ∃ K ∈ GeneralPositionNordhausGaddum.comps H P, Odd K.card ∧ K.card + 3 ≤ b
  · -- a short odd component of the forest on `P`
    obtain ⟨K, hK, hKodd, hKc⟩ := hodd
    have KP : K ⊆ P := GeneralPositionNordhausGaddum.comps_subset hK
    have Kcl : ∀ x ∈ K, ∀ y ∈ P, H.Adj x y → y ∈ K := fun x hx y hy h =>
      GeneralPositionNordhausGaddum.comps_closed hK hx hy h
    have heven : Even (b - K.card - 3) := by
      obtain ⟨i, hi⟩ := beven
      obtain ⟨j, hj⟩ := hKodd
      exact ⟨i - j - 2, by omega⟩
    obtain ⟨k, hk⟩ := heven
    obtain ⟨M, hMS, hMc, hMcl⟩ := exists_pairs S Sone k (by omega)
    set A := K ∪ {u, v, t0} ∪ M with hA
    have m3 : ({u, v, t0} : Finset α).card = 3 := by
      rw [card_insert_of_notMem, card_pair t0v.symm]
      rw [mem_insert, mem_singleton, not_or]
      exact ⟨uv, fun e => uT (e ▸ ht0)⟩
    have hAQ : A ⊆ D ∪ T := by
      refine union_subset (union_subset (fun x hx => mem_union_left _ (PD x (KP hx)).1) ?_)
        (fun x hx => mem_union_right _ ((memS x).mp (hMS hx)).2.2)
      intro x hx
      rw [mem_insert, mem_insert, mem_singleton] at hx
      rcases hx with e | e | e <;> rw [e]
      exacts [mem_union_left _ huD, mem_union_right _ hvT, mem_union_right _ ht0]
    have hAc : A.card = b := by
      rw [hA, card_union_of_disjoint, card_union_of_disjoint, m3, hMc]
      · omega
      · rw [Finset.disjoint_left]
        intro x hx h
        rw [mem_insert, mem_insert, mem_singleton] at h
        obtain ⟨xD, xu⟩ := PD x (KP hx)
        rcases h with e | e | e
        exacts [xu e, vD (e ▸ xD), t0D (e ▸ xD)]
      · rw [Finset.disjoint_left]
        intro x hx h
        obtain ⟨x0, xv, xT⟩ := (memS x).mp (hMS h)
        rcases mem_union.mp hx with hx | hx
        · exact PT x (KP hx) xT
        rw [mem_insert, mem_insert, mem_singleton] at hx
        rcases hx with e | e | e
        exacts [uT (e ▸ xT), xv e, x0 e]
    refine place A (D ∪ T) hAQ DTc hAc (fun a ha a' ha' hna h => hna ?_) g
      ⟨g.injective.injOn, fun x hx y hy => hg x y (mem_compl.mp hx) (mem_compl.mp hy)⟩ outXY
    have inK : ∀ z ∈ K, z ∈ A := fun z hz => mem_union_left _ (mem_union_left _ hz)
    have in3 : ∀ z, z = u ∨ z = v ∨ z = t0 → z ∈ A := fun z hz =>
      mem_union_left _ (mem_union_right _ (by rwa [mem_insert, mem_insert, mem_singleton]))
    have inM : ∀ z ∈ M, z ∈ A := fun z hz => mem_union_right _ hz
    rcases mem_union.mp ha with ha | haM
    · rcases mem_union.mp ha with haK | ha3
      · obtain ⟨aD, au⟩ := PD a (KP haK)
        rcases mem_union.mp ha' with h' | h'
        · by_cases e : a' = u
          · exact in3 a' (Or.inl e)
          exact inK a' (Kcl a haK a' (mem_erase.mpr ⟨e, h'⟩) h)
        · exact absurd (hcross a aD a' h' h).1 au
      · rw [mem_insert, mem_insert, mem_singleton] at ha3
        rcases ha3 with e | e | e <;> rw [e] at h
        · exact in3 a' (Or.inr (Or.inl (uonly a' h)))
        · rcases mem_union.mp ha' with h' | h'
          · exact in3 a' (Or.inl (hcross a' h' v hvT h.symm).1)
          · exact in3 a' (Or.inr (Or.inr (tuniq v hvT a' h' t0 ht0 h hvt)))
        · rcases mem_union.mp ha' with h' | h'
          · exact absurd (hcross a' h' t0 ht0 h.symm).2 t0v
          · exact in3 a' (Or.inr (Or.inl (tuniq t0 ht0 a' h' v hvT h hvt.symm)))
    · obtain ⟨a0, av, aT⟩ := (memS a).mp (hMS haM)
      rcases mem_union.mp ha' with h' | h'
      · exact absurd (hcross a' h' a aT h.symm).2 av
      · exact inM a' (hMcl a haM a' (Smatch a (hMS haM) a' h' h) h)
  -- otherwise the forest on `P` is a path
  have conn : ∀ Q ⊆ P, Q.Nonempty → (∀ x ∈ Q, ∀ y ∈ P, H.Adj x y → y ∈ Q) → Q = P := by
    intro Q hQP ⟨q, hq⟩ hQ
    have hqP := hQP hq
    set K := GeneralPositionNordhausGaddum.compOf H P q with hK
    have hKm : K ∈ GeneralPositionNordhausGaddum.comps H P :=
      GeneralPositionNordhausGaddum.compOf_mem_comps hqP
    have KP : K ⊆ P := GeneralPositionNordhausGaddum.comps_subset hKm
    -- every component is all of `P`
    have all : ∀ K ∈ GeneralPositionNordhausGaddum.comps H P, K = P := by
      have hsum := GeneralPositionNordhausGaddum.sum_card_comps (J := H) P
      obtain ⟨K1, hK1, hK1o⟩ : ∃ K ∈ GeneralPositionNordhausGaddum.comps H P, Odd K.card := by
        by_contra h
        push Not at h
        have : Even P.card := by
          rw [← hsum]
          exact Finset.even_sum _ fun K hK => Nat.not_odd_iff_even.mp (h K hK)
        obtain ⟨i, hi⟩ := this
        obtain ⟨j, hj⟩ := beven
        omega
      have h1 : P.card ≤ K1.card := by
        have h2 : b < K1.card + 3 := by
          by_contra h
          exact hodd ⟨K1, hK1, hK1o, by omega⟩
        have h3 := card_le_card (GeneralPositionNordhausGaddum.comps_subset hK1)
        obtain ⟨i, hi⟩ := hK1o
        obtain ⟨j, hj⟩ := beven
        omega
      have e1 : K1 = P := eq_of_subset_of_card_le
        (GeneralPositionNordhausGaddum.comps_subset hK1) h1
      intro K2 hK2
      by_contra hne
      have h2 := GeneralPositionNordhausGaddum.comps_disjoint hK2 hK1 (e1 ▸ hne)
      obtain ⟨z, hz⟩ := GeneralPositionNordhausGaddum.comps_nonempty hK2
      exact Finset.disjoint_left.mp h2 hz
        (e1.symm ▸ GeneralPositionNordhausGaddum.comps_subset hK2 hz)
    refine subset_antisymm hQP ?_
    rw [← all K hKm]
    intro z hz
    have : ∀ z, GeneralPositionNordhausGaddum.ReachIn H P q z → z ∈ Q := by
      intro z h
      induction h with
      | refl => exact hq
      | tail _ h ih => exact hQ _ ih _ h.2.1 h.2.2
    exact this z (GeneralPositionNordhausGaddum.mem_compOf.mp hz).2
  set dP : α → ℕ := fun x => (P.filter (H.Adj x)).card with hdP
  have dP1 : ∀ x ∈ P, 1 ≤ dP x := by
    intro x hx
    by_contra h
    have h0 : P.filter (H.Adj x) = ∅ := card_eq_zero.mp (by simp only [hdP] at h; omega)
    have h1 := conn {x} (singleton_subset_iff.mpr hx) (singleton_nonempty _) (by
      intro z hz y hy hzy
      rw [mem_singleton] at hz
      have : y ∈ P.filter (H.Adj x) := mem_filter.mpr ⟨hy, hz ▸ hzy⟩
      rw [h0] at this
      exact absurd this (notMem_empty _))
    have h2 := congrArg card h1
    rw [card_singleton] at h2
    omega
  have dPd : ∀ x, dP x ≤ H.degree x := fun x => filter_adj_card_le_degree H P x
  have dP2 : ∀ x ∈ P, H.degree x ≤ 2 := fun x hx => hdout x (PT x hx)
  set E := P.filter (fun x => dP x = 1) with hE
  have hE2 : 1 < E.card := by
    have h1 := hf.forest_sum_le P (card_pos.mp (by omega))
    have h2 : 2 * P.card ≤ ∑ x ∈ P, dP x + E.card := by
      rw [hE, card_filter, ← sum_add_distrib, mul_comm, ← smul_eq_mul, ← sum_const]
      refine sum_le_sum fun x hx => ?_
      have := dP1 x hx
      split_ifs <;> omega
    change ∑ x ∈ P, dP x + 2 ≤ 2 * P.card at h1
    omega
  have EP : ∀ a ∈ E, a ∈ P ∧ dP a = 1 := fun a ha => mem_filter.mp ha
  -- neighbours of vertices of `P` lie in `P` or outside the component
  have Pnbr : ∀ x ∈ P, ∀ y, H.Adj x y → y ∈ P ∨ y ∉ D ∪ T := by
    intro x hx y h
    obtain ⟨xD, xu⟩ := PD x hx
    by_cases hy : y ∈ D ∪ T
    swap
    · exact Or.inr hy
    rcases mem_union.mp hy with hy | hy
    · by_cases e : y = u
      · exact absurd (uonly x (e ▸ h.symm)) (fun e => vD (e ▸ xD))
      · exact Or.inl (mem_erase.mpr ⟨e, hy⟩)
    · exact absurd (hcross x xD y hy h).1 xu
  have two : ∀ x, H.degree x ≤ 2 → ∀ p q r, H.Adj x p → H.Adj x q → H.Adj x r → p ≠ q →
      r = p ∨ r = q := by
    intro x hx p q r hp hq hr hpq
    by_contra hc
    rw [not_or] at hc
    have h3 : ({r, p, q} : Finset α) ⊆ H.neighborFinset x := by
      intro z hz
      rw [mem_insert, mem_insert, mem_singleton] at hz
      rw [mem_neighborFinset]
      rcases hz with e | e | e <;> rw [e] <;> assumption
    have h4 := card_le_card h3
    rw [card_insert_of_notMem, card_pair hpq, card_neighborFinset_eq_degree] at h4
    · omega
    · rw [mem_insert, mem_singleton, not_or]
      exact hc
  have interior : ∀ x ∈ P, x ∉ E → ∀ y, H.Adj x y → y ∈ P := by
    intro x hx hxE y h
    have h1 : dP x = 2 := by
      have h2 := dP1 x hx
      have h3 := (dPd x).trans (dP2 x hx)
      have h4 : dP x ≠ 1 := fun e => hxE (mem_filter.mpr ⟨hx, e⟩)
      omega
    have h2 : P.filter (H.Adj x) = H.neighborFinset x := by
      refine eq_of_subset_of_card_le (fun z hz => (mem_neighborFinset _ _ _).mpr
        (mem_filter.mp hz).2) ?_
      rw [card_neighborFinset_eq_degree]
      change H.degree x ≤ dP x
      have := dP2 x hx
      omega
    exact (mem_filter.mp (h2 ▸ (mem_neighborFinset _ _ _).mpr h)).1
  have pnb : ∀ a ∈ P, ∃ p ∈ P, H.Adj a p := by
    intro a ha
    obtain ⟨p, hp⟩ := card_pos.mp (dP1 a ha)
    exact ⟨p, (mem_filter.mp hp).1, (mem_filter.mp hp).2⟩
  have notPout : ∀ p ∈ P, ∀ w ∉ D ∪ T, p ≠ w := fun p hp w hw e =>
    hw (e ▸ mem_union_left _ (PD p hp).1)
  -- choose an end `a` of the path and an outside vertex `w` to exchange with it
  obtain ⟨a, haE, w, hw, r, hr, hwr, hanb, hwP, hb4⟩ : ∃ a ∈ E, ∃ w ∉ D ∪ T, ∃ r ∈ T,
      H.Adj w r ∧ (∀ y, H.Adj a y → y ∈ P ∨ y = w) ∧ (∀ y ∈ P, H.Adj w y → y = a) ∧
      (b = 4 → r = v ∨ r = t0) := by
    have wdeg : ∀ w ∉ D ∪ T, H.degree w ≤ 2 := fun w hw =>
      hdout w fun h => hw (mem_union_right _ h)
    have only : ∀ a ∈ E, ∀ w ∉ D ∪ T, H.Adj a w → ∀ y, H.Adj a y → y ∈ P ∨ y = w := by
      intro a ha w hw haw y hay
      obtain ⟨p, hp, hap⟩ := pnb a (EP a ha).1
      rcases two a (dP2 a (EP a ha).1) p w y hap haw hay (notPout p hp w hw) with e | e
      · exact Or.inl (e ▸ hp)
      · exact Or.inr e
    by_cases hi : ∃ a ∈ E, ∃ w ∉ D ∪ T, H.Adj a w ∧ ∃ r ∈ T, H.Adj w r ∧
        (b = 4 → r = v ∨ r = t0)
    · obtain ⟨a, ha, w, hw, haw, r, hr, hwr, h4⟩ := hi
      refine ⟨a, ha, w, hw, r, hr, hwr, only a ha w hw haw, fun y hy h => ?_, h4⟩
      have rP : r ≠ a := fun e => PT a (EP a ha).1 (e ▸ hr)
      rcases two w (wdeg w hw) r a y hwr haw.symm h rP with e | e
      · exact absurd (e ▸ hr) (PT y hy)
      · exact e
    · obtain ⟨a, ha, hanone⟩ : ∃ a ∈ E, ∀ y, H.Adj a y → y ∈ P := by
        by_contra hc
        have ex : ∀ a ∈ E, ∃ w ∉ D ∪ T, H.Adj a w := by
          intro a ha
          by_contra h
          push Not at h
          refine hc ⟨a, ha, fun y hy => ?_⟩
          rcases Pnbr a (EP a ha).1 y hy with h' | h'
          exacts [h', absurd hy (h y h')]
        have b4' : b = 4 := by
          by_contra hne
          obtain ⟨a, ha⟩ := card_pos.mp (lt_trans Nat.zero_lt_one hE2)
          obtain ⟨w, hw, haw⟩ := ex a ha
          obtain ⟨r, hr, hwr⟩ := outnbr w hw
          exact hi ⟨a, ha, w, hw, haw, r, hr, hwr, fun h => absurd h hne⟩
        set Wo := (D ∪ T)ᶜ.filter (fun w => ∃ a ∈ E, H.Adj a w) with hWo
        have memW : ∀ w, w ∈ Wo ↔ w ∉ D ∪ T ∧ ∃ a ∈ E, H.Adj a w := fun w => by
          rw [hWo, mem_filter, mem_compl]
        have WoS : ∀ w ∈ Wo, ∃ r ∈ S, H.Adj w r := by
          intro w hw
          obtain ⟨hwo, a, ha, haw⟩ := (memW w).mp hw
          obtain ⟨r, hr, hwr⟩ := outnbr w hwo
          refine ⟨r, (memS r).mpr ⟨fun e => ?_, fun e => ?_, hr⟩, hwr⟩
          · exact hi ⟨a, ha, w, hwo, haw, r, hr, hwr, fun _ => Or.inr e⟩
          · exact hi ⟨a, ha, w, hwo, haw, r, hr, hwr, fun _ => Or.inl e⟩
        set C := P ∪ Wo ∪ S with hC
        have d1 : Disjoint P Wo := Finset.disjoint_left.mpr fun p hp h =>
          notPout p hp p ((memW p).mp h).1 rfl
        have d2 : Disjoint (P ∪ Wo) S := by
          rw [Finset.disjoint_left]
          intro z hz h
          have zT := ((memS z).mp h).2.2
          rcases mem_union.mp hz with hz | hz
          · exact PT z hz zT
          · exact ((memW z).mp hz).1 (mem_union_right _ zT)
        have PC : P ⊆ C := subset_union_left.trans subset_union_left
        have WC : Wo ⊆ C := subset_union_right.trans subset_union_left
        have SC : S ⊆ C := subset_union_right
        have pair : ∀ z, ∀ p ∈ C, ∀ q ∈ C, H.Adj z p → H.Adj z q → p ≠ q →
            2 ≤ (C.filter (H.Adj z)).card := fun z p hp q hq h1 h2 h =>
          one_lt_card.mpr ⟨p, mem_filter.mpr ⟨hp, h1⟩, q, mem_filter.mpr ⟨hq, h2⟩, h⟩
        have sP : 2 * P.card ≤ ∑ x ∈ P, (C.filter (H.Adj x)).card := by
          rw [mul_comm, ← smul_eq_mul, ← sum_const]
          refine sum_le_sum fun x hx => ?_
          by_cases hxE : x ∈ E
          · obtain ⟨p, hp, hxp⟩ := pnb x hx
            obtain ⟨w, hw, hxw⟩ := ex x hxE
            exact pair x p (PC hp) w (WC ((memW w).mpr ⟨hw, x, hxE, hxw⟩)) hxp hxw
              (notPout p hp w hw)
          · have h2 : 2 ≤ dP x := by
              have h2 := dP1 x hx
              have h4 : dP x ≠ 1 := fun e => hxE (mem_filter.mpr ⟨hx, e⟩)
              omega
            exact h2.trans (card_le_card (filter_subset_filter _ PC))
        have sW : 2 * Wo.card ≤ ∑ x ∈ Wo, (C.filter (H.Adj x)).card := by
          rw [mul_comm, ← smul_eq_mul, ← sum_const]
          refine sum_le_sum fun w hw => ?_
          obtain ⟨_, a, ha, haw⟩ := (memW w).mp hw
          obtain ⟨r, hr, hwr⟩ := WoS w hw
          exact pair w a (PC (EP a ha).1) r (SC hr) haw.symm hwr
            fun e => PT a (EP a ha).1 (e ▸ ((memS r).mp hr).2.2)
        obtain ⟨a, ha⟩ := card_pos.mp (lt_trans Nat.zero_lt_one hE2)
        obtain ⟨w, hwo, haw⟩ := ex a ha
        have wW : w ∈ Wo := (memW w).mpr ⟨hwo, a, ha, haw⟩
        obtain ⟨r, hr, hwr⟩ := WoS w wW
        have sS : S.card + 1 ≤ ∑ x ∈ S, (C.filter (H.Adj x)).card := by
          have mate : ∀ z ∈ S, ∃ m ∈ S, H.Adj z m := fun z hz => by
            obtain ⟨m, hm⟩ := card_eq_one.mp (Sone z hz)
            obtain ⟨h1, h2⟩ := mem_filter.mp (hm ▸ mem_singleton_self m)
            exact ⟨m, h1, h2⟩
          rw [show S.card = ∑ _x ∈ S, 1 from card_eq_sum_ones S]
          refine Nat.succ_le_of_lt (sum_lt_sum (fun z hz => ?_) ⟨r, hr, ?_⟩)
          · obtain ⟨m, hm, hzm⟩ := mate z hz
            exact card_pos.mpr ⟨m, mem_filter.mpr ⟨SC hm, hzm⟩⟩
          · obtain ⟨m, hm, hrm⟩ := mate r hr
            exact pair r m (SC hm) w (WC wW) hrm hwr.symm
              fun (e : m = w) => hwo (by rw [← e]; exact mem_union_right _ ((memS m).mp hm).2.2)
        have h1 := hf.forest_sum_le C ⟨a, PC (EP a ha).1⟩
        rw [hC, sum_union d2, sum_union d1, card_union_of_disjoint d2,
          card_union_of_disjoint d1, ← hC] at h1
        omega
      obtain ⟨w, hw, ht0w⟩ : ∃ w ∉ D ∪ T, H.Adj t0 w := by
        obtain ⟨w, hw, hwv⟩ := exists_mem_ne (s := H.neighborFinset t0)
          (by rw [card_neighborFinset_eq_degree]; exact hdT t0 ht0) v
        rw [mem_neighborFinset] at hw
        refine ⟨w, fun h => ?_, hw⟩
        rcases mem_union.mp h with h | h
        · exact t0v (hcross w h t0 ht0 hw.symm).2
        · exact hwv (tuniq t0 ht0 w h v hvT hw hvt.symm)
      refine ⟨a, ha, w, hw, t0, ht0, ht0w.symm, fun y hy => Or.inl (hanone y hy),
        fun y hy h => ?_, fun _ => Or.inr rfl⟩
      exfalso
      by_cases hyE : y ∈ E
      · exact hi ⟨y, hyE, w, hw, h.symm, t0, ht0, ht0w.symm, fun _ => Or.inr rfl⟩
      · exact hw (mem_union_left _ (PD w (interior y hy hyE w h.symm)).1)
  -- the matching edge used with the rest of the path
  obtain ⟨M, hMS, hMc, hMcl, hrM⟩ : ∃ M ⊆ S, M.card = 2 ∧
      (∀ z ∈ M, ∀ y ∈ S, H.Adj z y → y ∈ M) ∧ r ∉ M := by
    by_cases hrS : r ∈ S
    swap
    · obtain ⟨M, h1, h2, h3⟩ := exists_pairs S Sone 1 (by omega)
      exact ⟨M, h1, h2, h3, fun h => hrS (h1 h)⟩
    have h6 : 6 ≤ b := by
      have : b ≠ 4 := fun h => by
        obtain ⟨r0, rv, _⟩ := (memS r).mp hrS
        exact (hb4 h).elim rv r0
      obtain ⟨i, hi⟩ := beven
      omega
    obtain ⟨mr, hmr⟩ := card_eq_one.mp (Sone r hrS)
    obtain ⟨mrS, rmr⟩ := mem_filter.mp (hmr ▸ mem_singleton_self mr)
    set S' := (S.erase r).erase mr with hS'
    have memS' : ∀ z, z ∈ S' ↔ z ≠ mr ∧ z ≠ r ∧ z ∈ S := fun z => by
      rw [hS', mem_erase, mem_erase]
    have S'cl : ∀ z ∈ S', ∀ y ∈ S, H.Adj z y → y ∈ S' := by
      intro z hz y hy h
      obtain ⟨z1, z2, z3⟩ := (memS' z).mp hz
      have zT := ((memS z).mp z3).2.2
      refine (memS' y).mpr ⟨fun e => ?_, fun e => ?_, hy⟩
      · exact z2 (tuniq mr ((memS mr).mp mrS).2.2 z zT r hr (e ▸ h.symm) rmr.symm)
      · exact z1 (tuniq r hr z zT mr ((memS mr).mp mrS).2.2 (e ▸ h.symm) rmr)
    have S'one : ∀ z ∈ S', (S'.filter (H.Adj z)).card = 1 := by
      intro z hz
      rw [← Sone z ((memS' z).mp hz).2.2]
      refine congrArg card (Finset.ext fun y => ?_)
      rw [mem_filter, mem_filter]
      exact ⟨fun h => ⟨((memS' y).mp h.1).2.2, h.2⟩, fun h => ⟨S'cl z hz y h.1 h.2, h.2⟩⟩
    have S'c : 2 ≤ S'.card := by
      have h1 := card_erase_add_one hrS
      have h2 := card_erase_add_one (mem_erase.mpr ⟨rmr.ne', mrS⟩ : mr ∈ S.erase r)
      rw [← hS'] at h2
      omega
    obtain ⟨M, h1, h2, h3⟩ := exists_pairs S' S'one 1 (by omega)
    refine ⟨M, fun z hz => ((memS' z).mp (h1 hz)).2.2, h2, fun z hz y hy h => ?_,
      fun h => ((memS' r).mp (h1 h)).2.1 rfl⟩
    exact h3 z hz y (S'cl z (h1 hz) y hy h) h
  have haP := (EP a haE).1
  have aDT : a ∈ D ∪ T := mem_union_left _ (PD a haP).1
  have wa : w ≠ a := fun e => hw (e ▸ aDT)
  set Q := insert w ((D ∪ T).erase a) with hQ
  set A := P.erase a ∪ M with hA
  have PQ : ∀ z ∈ P, z ≠ a → z ∈ Q := fun z hz h =>
    mem_insert_of_mem (mem_erase.mpr ⟨h, mem_union_left _ (PD z hz).1⟩)
  have hQc : Q.card = 2 * b := by
    rw [hQ, card_insert_of_notMem (fun h => hw (mem_of_mem_erase h)),
      card_erase_add_one aDT, DTc]
  have hAQ : A ⊆ Q := by
    refine union_subset (fun z hz => PQ z (mem_of_mem_erase hz) (ne_of_mem_erase hz))
      fun z hz => ?_
    have zT := ((memS z).mp (hMS hz)).2.2
    exact mem_insert_of_mem (mem_erase.mpr ⟨fun e => PT a haP (e ▸ zT), mem_union_right _ zT⟩)
  have hAc : A.card = b := by
    rw [hA, card_union_of_disjoint, card_erase_of_mem haP, hMc]
    · omega
    · exact Finset.disjoint_left.mpr fun z hz h =>
        PT z (mem_of_mem_erase hz) ((memS z).mp (hMS h)).2.2
  set g' := (Equiv.swap a w).trans g with hg'
  have g'a : g' a = g w := by simp [hg']
  have g'o : ∀ z, z ≠ a → z ≠ w → g' z = g z := fun z h1 h2 => by
    simp [hg', Equiv.swap_apply_of_ne_of_ne h1 h2]
  have compl : ∀ z, z ∉ Q → z = a ∨ (z ≠ a ∧ z ≠ w ∧ z ∉ D ∪ T) := by
    intro z hz
    by_cases e : z = a
    · exact Or.inl e
    rw [hQ, mem_insert, mem_erase, not_or] at hz
    exact Or.inr ⟨e, hz.1, fun h => hz.2 ⟨e, h⟩⟩
  have aout : ∀ z, z ∉ Q → ¬ H.Adj a z := by
    intro z hz h
    rcases hanb z h with h' | h'
    · exact hz (PQ z h' h.ne')
    · exact hz (h' ▸ mem_insert_self _ _)
  refine place A Q hAQ hQc hAc (fun x hx y hy hny h => hny ?_) g'
    ⟨g'.injective.injOn, fun x hx y hy hxy hG => ?_⟩ fun z hz => ?_
  · rcases mem_union.mp hx with hx | hx
    · have hxP := mem_of_mem_erase hx
      obtain ⟨xD, xu⟩ := PD x hxP
      rcases mem_insert.mp hy with e | hy
      · exact absurd (hwP x hxP (e ▸ h.symm)) (ne_of_mem_erase hx)
      obtain ⟨ya, hy⟩ := mem_erase.mp hy
      rcases mem_union.mp hy with hy | hy
      · by_cases e : y = u
        · exact absurd (uonly x (e ▸ h.symm)) fun e => vD (e ▸ xD)
        exact mem_union_left _ (mem_erase.mpr ⟨ya, mem_erase.mpr ⟨e, hy⟩⟩)
      · exact absurd (hcross x xD y hy h).1 xu
    · obtain ⟨x0, xv, xT⟩ := (memS x).mp (hMS hx)
      rcases mem_insert.mp hy with e | hy
      · have := outuniq w hw x xT r hr (e ▸ h.symm) hwr
        exact absurd (this ▸ hx) hrM
      obtain ⟨_, hy⟩ := mem_erase.mp hy
      rcases mem_union.mp hy with hy | hy
      · exact absurd (hcross y hy x xT h.symm).2 xv
      · exact mem_union_right _ (hMcl x hx y (Smatch x (hMS hx) y hy h) h)
  · rw [mem_compl] at hx hy
    rcases compl x hx with e | ⟨xa, xw, xDT⟩
    · exact aout y hy (e ▸ hxy)
    rcases compl y hy with e | ⟨ya, yw, yDT⟩
    · exact aout x hx (e ▸ hxy.symm)
    rw [g'o x xa xw, g'o y ya yw] at hG
    exact hg x y xDT yDT hxy hG
  · rcases compl z hz with e | ⟨za, zw, zDT⟩
    · rw [e, g'a]; exact outXY w hw
    · rw [g'o z za zw]; exact outXY z zDT

end

end KaulReinigerGraphPacking
