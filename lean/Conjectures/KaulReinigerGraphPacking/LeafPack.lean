import Conjectures.KaulReinigerGraphPacking.ForestClass

/-!
# Packings used in the sharpness theorem for the leaf bound

Placement lemmas, the packing around a clique component (`clique_case`), and the packing around
a balanced bipartite component when the matched centres cannot be reversed (`bipartite_case`).
-/

open Finset

namespace KaulReinigerGraphPacking

open SimpleGraph
open scoped Classical

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- The leaf excess `ℓ*(H)`: the sum of `(d(z) - 2)₊`. -/
def leafExcess (H : SimpleGraph α) : ℕ := ∑ z, (H.degree z - 2)

/-- A star with centre `c` whose leaves are all vertices but `c, x, y`, and the edge `xy`. -/
def StarEdge (H : SimpleGraph α) (c x y : α) : Prop :=
  ∀ a b, H.Adj a b ↔
    a ≠ b ∧ (s(a, b) = s(x, y) ∨ ∃ z, z ≠ c ∧ z ≠ x ∧ z ≠ y ∧ s(a, b) = s(c, z))

/-- As `StarEdge`, with a further edge from the star leaf `w` to the end `x`. -/
def StarEdgeJoined (H : SimpleGraph α) (c x y w : α) : Prop :=
  ∀ a b, H.Adj a b ↔
    a ≠ b ∧ (s(a, b) = s(x, y) ∨ s(a, b) = s(w, x) ∨
      ∃ z, z ≠ c ∧ z ≠ x ∧ z ≠ y ∧ s(a, b) = s(c, z))

/-- The two exceptional forests: a star with `n - 3` leaves together with a single edge, or the
tree obtained from it by joining one star leaf to an end of the single edge. -/
def TriangleForest (H : SimpleGraph α) : Prop :=
  ∃ c x y, c ≠ x ∧ c ≠ y ∧ x ≠ y ∧
    (StarEdge H c x y ∨ ∃ w, w ≠ c ∧ w ≠ x ∧ w ≠ y ∧ StarEdgeJoined H c x y w)

/-! ## Placement lemmas -/

lemma exists_injOn (s : Finset α) (t : Finset β) (h : s.card ≤ t.card) (g0 : α → β) :
    ∃ g : α → β, Set.InjOn g s ∧ ∀ x ∈ s, g x ∈ t := by
  obtain ⟨t', ht, hc⟩ := exists_subset_card_eq h
  let e := Finset.equivOfCardEq hc.symm
  refine ⟨fun x => if hx : x ∈ s then (e ⟨x, hx⟩).1 else g0 x, fun a ha b hb hab => ?_,
    fun x hx => ?_⟩
  · simp only [dite_eq_left (mem_coe.mp ha), dite_eq_left (mem_coe.mp hb)] at hab
    exact congrArg Subtype.val (e.injective (Subtype.ext hab))
  · simp only [dite_eq_left hx]
    exact ht (e ⟨x, hx⟩).2

/-- Extend a placement of `s` injectively to `M`. -/
lemma exists_place (s M : Finset α) (P : Finset β) (g0 : α → β) (hs : s ⊆ M)
    (h0 : Set.InjOn g0 s) (h1 : ∀ x ∈ s, g0 x ∈ P) (hc : M.card ≤ P.card) :
    ∃ g : α → β, Set.InjOn g M ∧ (∀ x ∈ M, g x ∈ P) ∧ ∀ x ∈ s, g x = g0 x := by
  obtain ⟨h, hinj, hmem⟩ := exists_injOn (M \ s) (P \ s.image g0) (by
    have e1 := card_sdiff_add_card_eq_card hs
    have e2 := card_sdiff_add_card_eq_card (show s.image g0 ⊆ P from fun p hp => by
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hp
      exact h1 x hx)
    rw [card_image_of_injOn h0] at e2
    omega) g0
  have key : ∀ x ∈ M, x ∉ s → h x ∈ P ∧ ∀ y ∈ s, h x ≠ g0 y := fun x hx hxs => by
    obtain ⟨h2, h3⟩ := mem_sdiff.mp (hmem x (mem_sdiff.mpr ⟨hx, hxs⟩))
    exact ⟨h2, fun y hy e => h3 (mem_image.mpr ⟨y, hy, e.symm⟩)⟩
  refine ⟨fun x => if x ∈ s then g0 x else h x, fun a ha b hb hab => ?_, fun x hx => ?_,
    fun x hx => ite_eq_left hx⟩
  · by_cases has : a ∈ s <;> by_cases hbs : b ∈ s <;> simp only [has, hbs, ite_true,
      ite_false] at hab
    · exact h0 has hbs hab
    · exact absurd hab.symm ((key b hb hbs).2 a has)
    · exact absurd hab ((key a ha has).2 b hbs)
    · exact hinj (mem_sdiff.mpr ⟨ha, has⟩) (mem_sdiff.mpr ⟨hb, hbs⟩) hab
  · by_cases hxs : x ∈ s
    · simp only [ite_eq_left hxs]; exact h1 x hxs
    · simp only [ite_eq_right hxs]; exact (key x hx hxs).1

/-- Put `A` on one side and `B` on the other side of a bipartite union of components. -/
lemma packs_sides {G : SimpleGraph β} {H : SimpleGraph α}
    (hcard : Fintype.card α = Fintype.card β) (X Y : Finset β) (hXY : Disjoint X Y)
    (hX : ∀ p ∈ X, ∀ q ∈ X, ¬ G.Adj p q) (hY : ∀ p ∈ Y, ∀ q ∈ Y, ¬ G.Adj p q)
    (hcl : ∀ p q, G.Adj p q → (p ∈ X ∪ Y ↔ q ∈ X ∪ Y))
    (A B : Finset α) (hAB : Disjoint A B) (hA : A.card = X.card) (hB : B.card = Y.card)
    (hno : ∀ a ∈ A, ∀ b ∈ B, ¬ H.Adj a b) (g₂ : α → β)
    (h2 : PartialPack G H (A ∪ B)ᶜ g₂) (m2 : ∀ x ∉ A ∪ B, g₂ x ∉ X ∪ Y) : Packs G H := by
  have g0 : α → β := Fintype.equivOfCardEq hcard
  obtain ⟨a, ainj, amem⟩ := exists_injOn A X hA.le g0
  obtain ⟨b, binj, bmem⟩ := exists_injOn B Y hB.le g0
  set g₁ : α → β := fun x => if x ∈ A then a x else b x with hg
  have eA : ∀ x ∈ A, g₁ x = a x := fun x hx => ite_eq_left hx
  have eB : ∀ x ∈ B, g₁ x = b x := fun x hx =>
    ite_eq_right (Finset.disjoint_right.mp hAB hx)
  have p1 : PartialPack G H (A ∪ B) g₁ := by
    constructor
    · intro x hx y hy hxy
      rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
      · rw [eA x hx, eA y hy] at hxy
        exact ainj hx hy hxy
      · rw [eA x hx, eB y hy] at hxy
        exact absurd (hxy ▸ bmem y hy) (Finset.disjoint_left.mp hXY (amem x hx))
      · rw [eB x hx, eA y hy] at hxy
        exact absurd (hxy ▸ bmem x hx) (Finset.disjoint_left.mp hXY (amem y hy))
      · rw [eB x hx, eB y hy] at hxy
        exact binj hx hy hxy
    · intro x hx y hy hxy
      rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
      · rw [eA x hx, eA y hy]
        exact hX _ (amem x hx) _ (amem y hy)
      · exact absurd hxy (hno x hx y hy)
      · exact absurd hxy.symm (hno y hy x hx)
      · rw [eB x hx, eB y hy]
        exact hY _ (bmem x hx) _ (bmem y hy)
  refine packs_glue hcard (A ∪ B) (X ∪ Y) hcl g₁ g₂ p1 h2 (fun x hx => ?_) m2
  rcases mem_union.mp hx with hx | hx
  · rw [eA x hx]; exact mem_union_left _ (amem x hx)
  · rw [eB x hx]; exact mem_union_right _ (bmem x hx)

/-- A disjoint union of triangles has order divisible by three. -/
lemma three_dvd_card {G : SimpleGraph β} (h : IsCliqueUnion G 2) : 3 ∣ Fintype.card β := by
  have key : ∀ s : Finset β, (∀ p ∈ s, ∀ q, G.Adj p q → q ∈ s) → 3 ∣ s.card := by
    intro s
    induction s using Finset.strongInduction with
    | _ s ih =>
      intro hc
      rcases s.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
      · simp
      set N := insert p (G.neighborFinset p) with hN
      have hNc : N.card = 3 := by
        rw [card_insert_of_notMem (by simp), card_neighborFinset_eq_degree, h.1]
      have hNs : N ⊆ s := insert_subset hp fun q hq => hc p hp q
        ((mem_neighborFinset _ _ _).mp hq)
      have h1 := ih (s \ N) (ssubset_iff_of_subset sdiff_subset |>.mpr
        ⟨p, hp, fun h => (mem_sdiff.mp h).2 (mem_insert_self _ _)⟩) (fun q hq r hqr => by
          obtain ⟨hqs, hqN⟩ := mem_sdiff.mp hq
          refine mem_sdiff.mpr ⟨hc q hqs r hqr, fun hr => hqN ?_⟩
          rw [hN, mem_insert, mem_neighborFinset] at hr ⊢
          rcases hr with rfl | hr
          · exact Or.inr hqr.symm
          · by_cases e : q = p
            · exact Or.inl e
            · exact Or.inr (h.2 p r q hr hqr.symm (Ne.symm e)))
      have h2 := card_sdiff_add_card_eq_card hNs
      omega
  rw [← card_univ]
  exact key univ fun _ _ _ _ => mem_univ _

/-! ## Which graphs with a triangle component avoid the exceptional forests -/

/-- If `G` has a triangle component and does not pack with a subgraph of the joined exceptional
forest, then `G` is a disjoint union of triangles. -/
lemma cliqueUnion_of_not_packs {G : SimpleGraph β} {H : SimpleGraph α}
    (hcard : Fintype.card α = Fintype.card β) (hb : ∀ p, G.degree p ≤ 2)
    (U : Finset β) (hUc : U.card = 3) (hU : ∀ p ∈ U, ∀ q ∈ U, p ≠ q → G.Adj p q)
    (h6 : 6 ≤ Fintype.card α) {c x y w : α} (hcx : c ≠ x) (hcy : c ≠ y) (hxy : x ≠ y)
    (hwc : w ≠ c) (hwx : w ≠ x) (hwy : w ≠ y)
    (hH : ∀ a a', H.Adj a a' → s(a, a') = s(x, y) ∨ s(a, a') = s(w, x) ∨
      ∃ z, z ≠ c ∧ z ≠ x ∧ z ≠ y ∧ s(a, a') = s(c, z))
    (hno : ¬ Packs G H) : IsCliqueUnion G 2 := by
  set n := Fintype.card α with hn
  have hUcl := clique_closed hb hU hUc
  have hUn : Uᶜ.card + 3 = n := by rw [hcard, ← hUc, add_comm, card_add_card_compl]
  set Lv : Finset α := univ \ {c, x, y} with hLv
  have memL : ∀ z, z ∈ Lv ↔ z ≠ c ∧ z ≠ x ∧ z ≠ y := fun z => by simp [hLv]
  have Lc : Lv.card + 3 = n := by
    have h1 := card_sdiff_add_card_eq_card (subset_univ {c, x, y})
    rw [← hLv, card_insert_of_notMem (by simp [hcx, hcy]), card_pair hxy, card_univ] at h1
    exact h1
  have wL : w ∈ Lv := (memL w).mpr ⟨hwc, hwx, hwy⟩
  -- the edges of `H`
  have edge : ∀ a a', H.Adj a a' → a ∈ Lv → a' ∈ Lv → False := by
    intro a a' h ha ha'
    obtain ⟨a1, a2, a3⟩ := (memL a).mp ha
    obtain ⟨b1, b2, b3⟩ := (memL a').mp ha'
    rcases hH a a' h with e | e | ⟨z, _, _, _, e⟩ <;> rw [Sym2.eq_iff] at e <;>
      rcases e with ⟨e, e'⟩ | ⟨e, e'⟩
    exacts [a2 e, a3 e, b2 e', a2 e, a1 e, b1 e']
  have cnbr : ∀ z, H.Adj c z → z ∈ Lv := by
    intro z h
    rcases hH c z h with e | e | ⟨z', z1, z2, z3, e⟩ <;> rw [Sym2.eq_iff] at e
    · rcases e with ⟨e, _⟩ | ⟨e, _⟩
      exacts [absurd e hcx, absurd e hcy]
    · rcases e with ⟨e, _⟩ | ⟨e, _⟩
      exacts [absurd e hwc.symm, absurd e hcx]
    · rcases e with ⟨_, e⟩ | ⟨e, _⟩
      · exact (memL z).mpr (e ▸ ⟨z1, z2, z3⟩)
      · exact absurd e z1.symm
  by_cases hlow : ∃ p ∉ U, G.degree p ≤ 1
  · exfalso
    obtain ⟨p, hp, hpd⟩ := hlow
    obtain ⟨l, hl, hlw⟩ := exists_mem_ne (s := Lv) (by omega) w
    obtain ⟨hlc, hlx, hly⟩ := (memL l).mp hl
    set I : Finset α := {y, w, l} with hI
    have hIc : I.card = U.card := by
      rw [hI, card_insert_of_notMem, card_pair hlw.symm, hUc]
      rw [mem_insert, mem_singleton, not_or]
      exact ⟨hwy.symm, hly.symm⟩
    have noy : ∀ z ∈ Lv, ¬ H.Adj y z := by
      intro z hz h
      obtain ⟨z1, z2, z3⟩ := (memL z).mp hz
      rcases hH y z h with e | e | ⟨z', z'1, z'2, z'3, e⟩ <;> rw [Sym2.eq_iff] at e <;>
        rcases e with ⟨e, e'⟩ | ⟨e, e'⟩
      exacts [hxy e.symm, z2 e', hwy e.symm, hxy e.symm, hcy e.symm, z'3 e.symm]
    have hIi : ∀ a ∈ I, ∀ a' ∈ I, ¬ H.Adj a a' := by
      intro a ha a' ha' h
      rw [hI, mem_insert, mem_insert, mem_singleton] at ha ha'
      rcases ha with e | e | e <;> rcases ha' with e' | e' | e' <;> rw [e, e'] at h
      exacts [H.irrefl h, noy w wL h, noy l hl h, noy w wL h.symm, H.irrefl h, edge w l h wL hl,
        noy l hl h.symm, edge l w h hl wL, H.irrefl h]
    have cI : c ∉ I := by
      rw [hI, mem_insert, mem_insert, mem_singleton, not_or, not_or]
      exact ⟨hcy, hwc.symm, hlc.symm⟩
    refine hno (packs_outside_star hcard I U hIc hIi hUcl c cI (fun a ha a' ha' h => ?_) p hp ?_)
    · have ay : a ≠ y := fun e => ha (e ▸ mem_insert_self _ _)
      have a'y : a' ≠ y := fun e => ha' (e ▸ mem_insert_self _ _)
      have aw : a ≠ w := fun e => ha (e ▸ mem_insert_of_mem (mem_insert_self _ _))
      have a'w : a' ≠ w := fun e => ha' (e ▸ mem_insert_of_mem (mem_insert_self _ _))
      rcases hH a a' h with e | e | ⟨z, _, _, _, e⟩ <;> rw [Sym2.eq_iff] at e
      · rcases e with ⟨_, e⟩ | ⟨e, _⟩
        exacts [absurd e a'y, absurd e ay]
      · rcases e with ⟨e, _⟩ | ⟨_, e⟩
        exacts [absurd e aw, absurd e a'w]
      · rcases e with ⟨e, _⟩ | ⟨_, e⟩
        exacts [Or.inl e, Or.inr e]
    · have h1 : Iᶜ.filter (H.Adj c) ⊆ Lv \ {w, l} := by
        intro z hz
        obtain ⟨hzI, hcz⟩ := mem_filter.mp hz
        rw [mem_compl] at hzI
        rw [mem_sdiff, mem_insert, mem_singleton, not_or]
        exact ⟨cnbr z hcz, fun e => hzI (e ▸ mem_insert_of_mem (mem_insert_self _ _)),
          fun e => hzI (e ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))⟩
      have h2 : {w, l} ⊆ Lv := by
        intro z hz
        rw [mem_insert, mem_singleton] at hz
        rcases hz with e | e <;> rw [e]
        exacts [wL, hl]
      have h3 := card_sdiff_add_card_eq_card h2
      rw [card_pair hlw.symm] at h3
      have := card_le_card h1
      omega
  push Not at hlow
  have full : ∀ p ∉ U, G.degree p = 2 := fun p hp => by
    have h1 := hlow p hp
    have h2 := hb p
    omega
  have nbU : ∀ p ∉ U, ∀ q, G.Adj p q → q ∉ U := fun p hp q h hq => hp ((hUcl p q h).mpr hq)
  have cliq : ∀ p ∉ U, ∀ q1 q2, G.Adj p q1 → G.Adj p q2 → q1 ≠ q2 → G.Adj q1 q2 := by
    intro p hp q1 q2 h1 h2 h12
    by_contra hq
    have q1U := nbU p hp q1 h1
    have q2U := nbU p hp q2 h2
    obtain ⟨L, hL, hLc⟩ := exists_subset_card_eq (s := Lv.erase w) (n := 2) (by
      rw [card_erase_of_mem wL]; omega)
    obtain ⟨l1, l2, hl12, hLe⟩ := card_eq_two.mp hLc
    have m1 := mem_erase.mp (hL (hLe ▸ mem_insert_self l1 {l2}))
    have m2 := mem_erase.mp (hL (hLe ▸ mem_insert_of_mem (mem_singleton_self l2)))
    set I : Finset α := {w, l1, l2} with hI
    have hIc : I.card = U.card := by
      rw [hI, card_insert_of_notMem, card_pair hl12, hUc]
      rw [mem_insert, mem_singleton, not_or]
      exact ⟨m1.1.symm, m2.1.symm⟩
    have IL : ∀ a ∈ I, a ∈ Lv := by
      intro a ha
      rw [hI, mem_insert, mem_insert, mem_singleton] at ha
      rcases ha with e | e | e <;> rw [e]
      exacts [wL, m1.2, m2.2]
    have hIi : ∀ a ∈ I, ∀ a' ∈ I, ¬ H.Adj a a' := fun a ha a' ha' h =>
      edge a a' h (IL a ha) (IL a' ha')
    have notI : ∀ z, z ∉ Lv → z ∉ I := fun z hz h => hz (IL z h)
    have cI : c ∉ I := notI c (by simp [memL])
    have xI : x ∉ I := notI x (by simp [memL])
    have yI : y ∉ I := notI y (by simp [memL])
    -- place `c` at `p`, and `x, y` at its two neighbours
    set g0 : α → β := fun z => if z = c then p else if z = x then q1 else q2 with hg0
    have g0c : g0 c = p := ite_eq_left rfl
    have g0x : g0 x = q1 := by simp [hg0, hcx.symm]
    have g0y : g0 y = q2 := by simp [hg0, hcy.symm, hxy.symm]
    have sM : {c, x, y} ⊆ Iᶜ := by
      intro z hz
      rw [mem_insert, mem_insert, mem_singleton] at hz
      rw [mem_compl]
      rcases hz with e | e | e <;> rw [e]
      exacts [cI, xI, yI]
    have cases3 : ∀ z, z ∈ ({c, x, y} : Finset α) → z = c ∨ z = x ∨ z = y :=
      fun z hz => by rwa [mem_insert, mem_insert, mem_singleton] at hz
    obtain ⟨g2, g2inj, g2mem, g2fix⟩ := exists_place {c, x, y} Iᶜ Uᶜ g0 sM (by
        intro a ha a' ha' h
        rcases cases3 a ha with e | e | e <;> rcases cases3 a' ha' with e' | e' | e' <;>
          rw [e, e'] at h ⊢ <;> simp only [g0c, g0x, g0y] at h
        exacts [absurd h h1.ne, absurd h h2.ne, absurd h h1.ne', absurd h h12,
          absurd h h2.ne', absurd h h12.symm])
      (fun z hz => by
        rcases cases3 z hz with e | e | e <;> rw [e, mem_compl]
        · rw [g0c]; exact hp
        · rw [g0x]; exact q1U
        · rw [g0y]; exact q2U)
      (by
        have h1 := card_add_card_compl I
        have h2 := card_add_card_compl U
        omega)
    have gc : g2 c = p := (g2fix c (mem_insert_self _ _)).trans g0c
    have gx : g2 x = q1 := (g2fix x (mem_insert_of_mem (mem_insert_self _ _))).trans g0x
    have gy : g2 y = q2 :=
      (g2fix y (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))).trans g0y
    have pNq : ∀ q, G.Adj p q → q = q1 ∨ q = q2 := by
      intro q hq'
      have h3 : {q1, q2} = G.neighborFinset p := by
        refine eq_of_subset_of_card_le (fun z hz => ?_) ?_
        · rw [mem_insert, mem_singleton] at hz
          rw [mem_neighborFinset]
          rcases hz with rfl | rfl
          exacts [h1, h2]
        · rw [card_neighborFinset_eq_degree, full p hp, card_pair h12]
      have : q ∈ ({q1, q2} : Finset β) := h3 ▸ (mem_neighborFinset _ _ _).mpr hq'
      rwa [mem_insert, mem_singleton] at this
    have leaf : ∀ z ∈ Iᶜ, z ∈ Lv → ¬ G.Adj p (g2 z) := by
      intro z hz hzL h
      obtain ⟨_, zx, zy⟩ := (memL z).mp hzL
      rcases pNq _ h with e | e
      · exact zx (g2inj (mem_coe.mpr hz) (mem_coe.mpr (mem_compl.mpr xI)) (e.trans gx.symm))
      · exact zy (g2inj (mem_coe.mpr hz) (mem_coe.mpr (mem_compl.mpr yI)) (e.trans gy.symm))
    have hpart : PartialPack G H Iᶜ g2 := by
      refine ⟨g2inj, fun a ha a' ha' h hG => ?_⟩
      have wI : w ∈ I := mem_insert_self _ _
      rcases hH a a' h with e | e | ⟨z, z1, z2, z3, e⟩ <;> rw [Sym2.eq_iff] at e
      · rcases e with ⟨e, e'⟩ | ⟨e, e'⟩ <;> rw [e, e', gx, gy] at hG
        exacts [hq hG, hq hG.symm]
      · rcases e with ⟨e, _⟩ | ⟨_, e⟩
        · exact mem_compl.mp ha (e ▸ wI)
        · exact mem_compl.mp ha' (e ▸ wI)
      · have zL : z ∈ Lv := (memL z).mpr ⟨z1, z2, z3⟩
        rcases e with ⟨e, e'⟩ | ⟨e, e'⟩
        · rw [e, e', gc] at hG
          exact leaf z (e' ▸ ha') zL hG
        · rw [e, e', gc] at hG
          exact leaf z (e ▸ ha) zL hG.symm
    exact hno (packs_of_rest hcard I U hIc hIi hUcl Iᶜ disjoint_compl_right
      (fun a ha _ _ _ => mem_compl.mpr ha) g2 hpart fun a ha => mem_compl.mp (g2mem a ha))
  refine ⟨fun p => ?_, fun p q r hpq hqr hpr => ?_⟩
  · by_cases hp : p ∈ U
    swap
    · exact full p hp
    refine le_antisymm (hb p) ?_
    have h1 : U.erase p ⊆ G.neighborFinset p := fun q hq => by
      rw [mem_neighborFinset]
      exact hU p hp q (mem_of_mem_erase hq) (ne_of_mem_erase hq).symm
    have h2 := card_le_card h1
    rw [card_erase_of_mem hp, hUc, card_neighborFinset_eq_degree] at h2
    omega
  · by_cases hq : q ∈ U
    · exact hU p ((hUcl p q hpq).mpr hq) r ((hUcl q r hqr).mp hq) hpr
    · exact cliq q hq p r hpq.symm hqr hpr

/-! ## Packing around a clique component -/

set_option maxHeartbeats 1000000 in
-- the case analysis on the centres shares one long context
lemma clique_case {G : SimpleGraph β} {H : SimpleGraph α} {b μ : ℕ} {u v : α}
    (hcard : Fintype.card α = Fintype.card β) (hf : IsDegenerate H 1)
    (hb : ∀ p, G.degree p ≤ b) (hb2 : 2 ≤ b)
    (U : Finset β) (hUc : U.card = b + 1) (hU : ∀ p ∈ U, ∀ q ∈ U, p ≠ q → G.Adj p q)
    (T : Finset α) (hTc : T.card = b) (hvT : v ∈ T)
    (hTind : ∀ t ∈ T, ∀ t' ∈ T, ¬ H.Adj t t') (hcover : ∀ x ∉ T, ∃ t ∈ T, H.Adj t x)
    (hμ : ∑ t ∈ T, H.degree t = Tᶜ.card + μ)
    (hbud : μ + ∑ t ∈ T, (2 - H.degree t) + ∑ z ∈ Tᶜ, (H.degree z - 2) ≤ 1)
    (huv : H.Adj u v) (hu1 : H.degree u = 1) (hv2 : 2 ≤ H.degree v)
    (g : α ≃ β) (hgU : ∀ x, g x ∈ U ↔ x ∈ insert u T)
    (hg : ∀ x y, x ∉ insert u T → y ∉ insert u T → H.Adj x y → ¬ G.Adj (g x) (g y))
    (hno : ¬ Packs G H) :
    b = 2 ∧ IsCliqueUnion G 2 ∧ 6 ≤ Fintype.card α ∧ TriangleForest H := by
  set n := Fintype.card α with hn
  have hUcl := clique_closed hb hU hUc
  have hnT : b + Tᶜ.card = n := by rw [← hTc]; exact card_add_card_compl T
  have hUn : Uᶜ.card + (b + 1) = n := by rw [hcard, ← hUc, add_comm, card_add_card_compl]
  have nbr : ∀ t x, H.Adj t x → x ∈ H.neighborFinset t := fun t x h =>
    (mem_neighborFinset _ _ _).mpr h
  have outdeg : 1 ≤ μ + ∑ t ∈ T, (2 - H.degree t) → ∀ z ∉ T, H.degree z ≤ 2 := by
    intro hw z hz
    have := single_le_sum (f := fun z => H.degree z - 2) (fun _ _ => Nat.zero_le _)
      (mem_compl.mpr hz)
    omega
  -- a centre of degree two with no shared neighbour gives a packing
  have two : ∀ t ∈ T, H.degree t = 2 → (∀ x, H.Adj t x → ∀ t' ∈ T, H.Adj t' x → t' = t) →
      False := by
    intro t ht ht2 huns
    obtain ⟨w1, w2, h12, hN⟩ := card_eq_two.mp
      (show (H.neighborFinset t).card = 2 by rw [card_neighborFinset_eq_degree, ht2])
    have h1 : H.Adj t w1 := (mem_neighborFinset _ _ _).mp (hN ▸ mem_insert_self _ _)
    have h2 : H.Adj t w2 := (mem_neighborFinset _ _ _).mp
      (hN ▸ mem_insert_of_mem (mem_singleton_self _))
    have hNw : ∀ x, H.Adj t x → x = w1 ∨ x = w2 := fun x hx => by
      have := nbr t x hx
      rwa [hN, mem_insert, mem_singleton] at this
    set I := insert w1 (insert w2 (T.erase t)) with hI
    have w1T : w1 ∉ T := fun h => hTind t ht w1 h h1
    have w2T : w2 ∉ T := fun h => hTind t ht w2 h h2
    have hIc : I.card = U.card := by
      have m2 : w2 ∉ T.erase t := fun h => w2T (mem_of_mem_erase h)
      have m1 : w1 ∉ insert w2 (T.erase t) := by
        rw [mem_insert, not_or]
        exact ⟨h12, fun h => w1T (mem_of_mem_erase h)⟩
      rw [card_insert_of_notMem m1, card_insert_of_notMem m2, card_erase_of_mem ht, hUc, hTc]
      omega
    have noT : ∀ w, H.Adj t w → ∀ t' ∈ T.erase t, ¬ H.Adj w t' := fun w hw t' ht' h =>
      (mem_erase.mp ht').1 (huns w hw t' (mem_erase.mp ht').2 h.symm)
    have hIi : ∀ x ∈ I, ∀ y ∈ I, ¬ H.Adj x y := by
      have noW : ¬ H.Adj w1 w2 := fun h => hf.not_triangle h1 h h2
      intro x hx y hy hxy
      rw [hI, mem_insert, mem_insert] at hx hy
      rcases hx with rfl | rfl | hx <;> rcases hy with rfl | rfl | hy
      · exact H.irrefl hxy
      · exact noW hxy
      · exact noT _ h1 y hy hxy
      · exact noW hxy.symm
      · exact H.irrefl hxy
      · exact noT _ h2 y hy hxy
      · exact noT _ h1 x hx hxy.symm
      · exact noT _ h2 x hx hxy.symm
      · exact hTind x (mem_of_mem_erase hx) y (mem_of_mem_erase hy) hxy
    set M := Iᶜ \ insert u T with hM
    have hp : PartialPack G H M g := ⟨g.injective.injOn, fun x hx y hy h =>
      hg x y (mem_sdiff.mp hx).2 (mem_sdiff.mp hy).2 h⟩
    -- the displaced labels have no neighbour outside `I`
    have disp : ∀ x, x ∉ I → x ∈ insert u T → ∀ y, H.Adj x y → y ∈ I := by
      intro x hx hxU y hxy
      have hTI : ∀ z ∈ T, z ≠ t → z ∈ I := fun z hz hzt =>
        mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨hzt, hz⟩))
      have wI : ∀ z, H.Adj t z → z ∈ I := fun z hz => by
        rcases hNw z hz with rfl | rfl
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (mem_insert_self _ _)
      rcases mem_insert.mp hxU with e | hxT
      · have hyv : y = v := by
          rw [← card_neighborFinset_eq_degree] at hu1
          exact card_le_one.mp hu1.le y (nbr _ _ (e ▸ hxy)) v (nbr _ _ huv)
        rw [hyv]
        by_cases hvt : v = t
        · exact absurd (wI u (hvt ▸ huv.symm)) (e ▸ hx)
        · exact hTI v hvT hvt
      · by_cases hxt : x = t
        · exact wI y (hxt ▸ hxy)
        · exact absurd (hTI x hxT hxt) hx
    refine hno (packs_of_rest hcard I U hIc hIi hUcl M
      (Finset.disjoint_left.mpr fun x hx h => mem_compl.mp (mem_sdiff.mp h).1 hx)
      (fun x hx y hy hxy => mem_sdiff.mpr ⟨mem_compl.mpr hx, fun h => hy (disp x hx h y hxy)⟩)
      g hp fun x hx h => (mem_sdiff.mp hx).2 ((hgU x).mp h))
  -- packing around a centre `t` with no shared neighbour, using two of its leaves
  have big : ∀ t ∈ T, (∀ x, H.Adj t x → ∀ t' ∈ T, H.Adj t' x → t' = t) → ∀ w1 w2, H.Adj t w1 →
      H.Adj t w2 → w1 ≠ w2 →
      ∑ x ∈ Tᶜ \ {w1, w2}, ((Tᶜ \ {w1, w2}).filter (H.Adj x)).card + b + μ
        ≤ ∑ t' ∈ T.erase t, H.degree t' → False := by
    intro t ht huns w1 w2 h1 h2 h12 hineq
    set J := Tᶜ \ {w1, w2} with hJ
    set I := insert w1 (insert w2 (T.erase t)) with hI
    have w1T : w1 ∉ T := fun h => hTind t ht w1 h h1
    have w2T : w2 ∉ T := fun h => hTind t ht w2 h h2
    have hIc : I.card = U.card := by
      have m2 : w2 ∉ T.erase t := fun h => w2T (mem_of_mem_erase h)
      have m1 : w1 ∉ insert w2 (T.erase t) := by
        rw [mem_insert, not_or]
        exact ⟨h12, fun h => w1T (mem_of_mem_erase h)⟩
      rw [card_insert_of_notMem m1, card_insert_of_notMem m2, card_erase_of_mem ht, hUc, hTc]
      omega
    have noT : ∀ w, H.Adj t w → ∀ t' ∈ T.erase t, ¬ H.Adj w t' := fun w hw t' ht' h =>
      (mem_erase.mp ht').1 (huns w hw t' (mem_erase.mp ht').2 h.symm)
    have hIi : ∀ x ∈ I, ∀ y ∈ I, ¬ H.Adj x y := by
      have noW : ¬ H.Adj w1 w2 := fun h => hf.not_triangle h1 h h2
      intro x hx y hy hxy
      rw [hI, mem_insert, mem_insert] at hx hy
      rcases hx with rfl | rfl | hx <;> rcases hy with rfl | rfl | hy
      · exact H.irrefl hxy
      · exact noW hxy
      · exact noT _ h1 y hy hxy
      · exact noW hxy.symm
      · exact H.irrefl hxy
      · exact noT _ h2 y hy hxy
      · exact noT _ h1 x hx hxy.symm
      · exact noT _ h2 x hx hxy.symm
      · exact hTind x (mem_of_mem_erase hx) y (mem_of_mem_erase hy) hxy
    set E := J.filter (fun x => ∃ y ∈ J, H.Adj x y) with hE
    set L := H.neighborFinset t \ {w1, w2} with hL
    set M := insert t (L ∪ E) with hM
    have hEc : E.card ≤ ∑ x ∈ J, (J.filter (H.Adj x)).card := by
      rw [card_eq_sum_ones]
      refine (sum_le_sum fun x hx => ?_).trans (sum_le_sum_of_subset (filter_subset _ J))
      obtain ⟨_, y, hy, hxy⟩ := mem_filter.mp hx
      exact card_pos.mpr ⟨y, mem_filter.mpr ⟨hy, hxy⟩⟩
    have hLc : L.card + 2 = H.degree t := by
      have hs : {w1, w2} ⊆ H.neighborFinset t := by
        intro x hx
        rw [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        exacts [nbr _ _ h1, nbr _ _ h2]
      have := card_sdiff_add_card_eq_card hs
      rwa [card_pair h12, card_neighborFinset_eq_degree] at this
    have hwI : ∀ x ∉ I, x ∉ ({w1, w2} : Finset α) := fun x hx h => by
      rw [mem_insert, mem_singleton] at h
      rcases h with rfl | rfl
      · exact hx (mem_insert_self _ _)
      · exact hx (mem_insert_of_mem (mem_insert_self _ _))
    have htE := sum_erase_add T (fun t => H.degree t) ht
    refine hno (packs_outside (d := 1) (b := b) hcard hf hb I U hIc hIi hUcl M ?_ ?_ ?_)
    · rw [Finset.disjoint_left]
      intro x hx hxM
      rw [hI, mem_insert, mem_insert] at hx
      rcases mem_insert.mp hxM with rfl | hxM
      · rcases hx with h | h | h
        · exact h1.ne h
        · exact h2.ne h
        · exact (mem_erase.mp h).1 rfl
      rcases mem_union.mp hxM with hxL | hxE
      · obtain ⟨hxN, hxw⟩ := mem_sdiff.mp hxL
        rw [mem_insert, mem_singleton, not_or] at hxw
        rcases hx with h | h | h
        · exact hxw.1 h
        · exact hxw.2 h
        exact hTind t ht x (mem_of_mem_erase h) ((mem_neighborFinset _ _ _).mp hxN)
      · obtain ⟨hxT, hxw⟩ := mem_sdiff.mp (mem_filter.mp hxE).1
        rw [mem_insert, mem_singleton, not_or] at hxw
        rcases hx with h | h | h
        · exact hxw.1 h
        · exact hxw.2 h
        exact mem_compl.mp hxT (mem_of_mem_erase h)
    · intro x hx y hy hxy
      by_cases hxt : x = t
      · exact hxt ▸ mem_insert_self _ _
      refine mem_insert_of_mem (mem_union.mpr ?_)
      have hTI : ∀ z, z ∉ I → z ≠ t → z ∉ T := fun z hz hzt hzT =>
        hz (mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨hzt, hzT⟩)))
      by_cases hyt : y = t
      · exact Or.inl (mem_sdiff.mpr ⟨nbr _ _ (hyt ▸ hxy.symm), hwI x hx⟩)
      have hxJ : x ∈ J := mem_sdiff.mpr ⟨mem_compl.mpr (hTI x hx hxt), hwI x hx⟩
      have hyJ : y ∈ J := mem_sdiff.mpr ⟨mem_compl.mpr (hTI y hy hyt), hwI y hy⟩
      exact Or.inr (mem_filter.mpr ⟨hxJ, y, hyJ, hxy⟩)
    · have h3 := (card_insert_le t (L ∪ E)).trans (Nat.add_le_add_right (card_union_le L E) 1)
      rw [← hM] at h3
      omega
  -- the edges outside the centres
  set F : ℕ := ∑ x ∈ Tᶜ, (Tᶜ.filter (H.Adj x)).card with hF
  have htotal : ∑ x, H.degree x = 2 * (∑ t ∈ T, H.degree t) + F := by
    have h1 := sum_add_sum_compl T (fun x => H.degree x)
    have h2 : ∀ x, H.degree x = (T.filter (H.Adj x)).card + (Tᶜ.filter (H.Adj x)).card := by
      intro x
      rw [← card_neighborFinset_eq_degree, ← card_union_of_disjoint
        (disjoint_filter_filter disjoint_compl_right), ← filter_union, union_compl,
        neighborFinset_eq_filter]
    have h4 : ∑ x ∈ Tᶜ, (T.filter (H.Adj x)).card
        = ∑ t ∈ T, (Tᶜ.filter (H.Adj t)).card := by
      simp only [card_filter]
      rw [sum_comm]
      exact sum_congr rfl fun t _ => sum_congr rfl fun x _ => by simp only [H.adj_comm]
    have h3 : ∑ x ∈ Tᶜ, (T.filter (H.Adj x)).card = ∑ t ∈ T, H.degree t := by
      rw [h4]
      refine sum_congr rfl fun t ht => ?_
      rw [h2 t, filter_false_of_mem (hTind t ht), card_empty, zero_add]
    have h5 : ∑ x ∈ Tᶜ, H.degree x = ∑ t ∈ T, H.degree t + F := by
      rw [sum_congr rfl (fun x (_ : x ∈ Tᶜ) => h2 x), sum_add_distrib, h3]
    omega
  have hforest : ∑ x, H.degree x + 2 ≤ 2 * n := by
    have h1 := hf.forest_sum_le univ ⟨u, mem_univ _⟩
    have h2 : ∑ x, (univ.filter (H.Adj x)).card = ∑ x, H.degree x :=
      sum_congr rfl fun x _ => by
        rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
    rwa [h2, card_univ] at h1
  have hFb : F + 2 * μ + 2 ≤ 2 * b := by omega
  have subF : ∀ (s : Finset α) (w1 w2 : α), s = Tᶜ \ {w1, w2} →
      ∑ x ∈ s, (s.filter (H.Adj x)).card ≤ F := by
    rintro s w1 w2 rfl
    refine (sum_le_sum fun x _ => card_le_card (filter_subset_filter _ sdiff_subset)).trans
      (sum_le_sum_of_subset sdiff_subset)
  -- removing a vertex of `Tᶜ` that lies on an edge loses two ordered pairs
  have drop : ∀ (s : Finset α) (w z : α), w ∈ s → z ∈ s → H.Adj w z →
      ∑ x ∈ s.erase w, ((s.erase w).filter (H.Adj x)).card + 2
        ≤ ∑ x ∈ s, (s.filter (H.Adj x)).card := by
    intro s w z hw hz hwz
    have h5 := sum_erase_add s (fun x => (s.filter (H.Adj x)).card) hw
    have h6 : 1 ≤ (s.filter (H.Adj w)).card := card_pos.mpr ⟨z, mem_filter.mpr ⟨hz, hwz⟩⟩
    have h7 : ∑ x ∈ s.erase w, ((s.erase w).filter (H.Adj x)).card + 1
        ≤ ∑ x ∈ s.erase w, (s.filter (H.Adj x)).card := by
      refine sum_lt_sum (fun x _ => card_le_card
        (filter_subset_filter _ (erase_subset _ _)))
        ⟨z, mem_erase.mpr ⟨hwz.ne', hz⟩, card_lt_card ?_⟩
      refine (ssubset_iff_of_subset (filter_subset_filter _ (erase_subset _ _))).mpr
        ⟨w, mem_filter.mpr ⟨hw, hwz.symm⟩, fun h => ?_⟩
      exact (mem_erase.mp (mem_filter.mp h).1).1 rfl
    omega
  have pairsdiff : ∀ w1 w2 : α, Tᶜ \ {w1, w2} = (Tᶜ.erase w1).erase w2 := by
    intro w1 w2
    ext x
    simp only [mem_sdiff, mem_insert, mem_singleton, mem_erase, not_or]
    tauto
  have monoE : ∀ (s t : Finset α), s ⊆ t → ∑ x ∈ s, (s.filter (H.Adj x)).card
      ≤ ∑ x ∈ t, (t.filter (H.Adj x)).card := fun s t h =>
    (sum_le_sum fun x _ => card_le_card (filter_subset_filter _ h)).trans (sum_le_sum_of_subset h)
  have second : ∀ t ∈ T, 2 ≤ H.degree t → ∀ w1, H.Adj t w1 →
      ∃ w2, H.Adj t w2 ∧ w1 ≠ w2 := by
    intro t _ ht w1 _
    obtain ⟨w2, hw2, hne⟩ := exists_mem_ne (s := H.neighborFinset t)
      (by rw [card_neighborFinset_eq_degree]; omega) w1
    exact ⟨w2, (mem_neighborFinset _ _ _).mp hw2, hne.symm⟩
  have edge_of : F ≠ 0 → ∃ x ∈ Tᶜ, ∃ y ∈ Tᶜ, H.Adj x y := by
    intro h
    obtain ⟨x, hx, h1⟩ := exists_ne_zero_of_sum_ne_zero h
    obtain ⟨y, hy⟩ := card_ne_zero.mp h1
    obtain ⟨hy, hxy⟩ := mem_filter.mp hy
    exact ⟨x, hx, y, hy, hxy⟩
  have Feven : Even F := by
    set K : SimpleGraph α := ⟨fun x y => H.Adj x y ∧ x ∉ T ∧ y ∉ T,
      ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩, ⟨fun _ h => H.irrefl h.1⟩⟩ with hK
    have h1 : ∑ x, K.degree x = F := by
      rw [hF]
      refine (sum_subset (subset_univ Tᶜ) fun x _ hx => ?_).symm.trans
        (sum_congr rfl fun x hx => ?_)
      · rw [← card_neighborFinset_eq_degree, card_eq_zero, eq_empty_iff_forall_notMem]
        intro y hy
        rw [mem_neighborFinset] at hy
        exact hx (mem_compl.mpr hy.2.1)
      · rw [← card_neighborFinset_eq_degree]
        refine congrArg card (Finset.ext fun y => ?_)
        rw [mem_neighborFinset, mem_filter, mem_compl]
        exact ⟨fun h => ⟨h.2.2, h.1⟩, fun h => ⟨h.2, mem_compl.mp hx, h.1⟩⟩
    rw [← h1, K.sum_degrees_eq_twice_card_edges]
    exact even_two_mul _
  have defle : ∑ t ∈ T, (2 - H.degree t) ≤ 1 := by omega
  rcases Nat.eq_zero_or_pos μ with μ0 | μ1
  · -- the stars are disjoint
    have disj : ∀ x, ∀ t ∈ T, H.Adj t x → ∀ t' ∈ T, H.Adj t' x → t' = t := by
      intro x t ht htx t' ht' ht'x
      have h5 := pairwise_of_card_biUnion T (fun t => H.neighborFinset t) (by
        simp only [card_neighborFinset_eq_degree]
        rw [hμ, μ0, add_zero]
        refine card_le_card fun y hy => ?_
        obtain ⟨t, ht, hty⟩ := hcover y (mem_compl.mp hy)
        exact mem_biUnion.mpr ⟨t, ht, nbr _ _ hty⟩)
      exact h5 t' ht' t ht x (nbr _ _ ht'x) (nbr _ _ htx)
    have huns : ∀ t ∈ T, ∀ x, H.Adj t x → ∀ t' ∈ T, H.Adj t' x → t' = t :=
      fun t ht x htx => disj x t ht htx
    have ne2 : ∀ t ∈ T, H.degree t ≠ 2 := fun t ht h => two t ht h (huns t ht)
    by_cases hdeg : ∀ t ∈ T, 2 ≤ H.degree t
    · exfalso
      have three : ∀ t ∈ T, 3 ≤ H.degree t := fun t ht => by
        have := hdeg t ht
        have := ne2 t ht
        omega
      obtain ⟨t, ht, w1, w2, h1, h2, h12, hE⟩ : ∃ t ∈ T, ∃ w1 w2, H.Adj t w1 ∧ H.Adj t w2 ∧
          w1 ≠ w2 ∧ ∑ x ∈ Tᶜ \ {w1, w2}, ((Tᶜ \ {w1, w2}).filter (H.Adj x)).card + 4
            ≤ 2 * b := by
        by_cases h0 : F = 0
        · obtain ⟨w1, hw1⟩ := (H.degree_pos_iff_exists_adj v).mp (by omega)
          obtain ⟨w2, hw2, h12⟩ := second v hvT hv2 w1 hw1
          have := subF _ w1 w2 rfl
          exact ⟨v, hvT, w1, w2, hw1, hw2, h12, by omega⟩
        · obtain ⟨x, hx, y, hy, hxy⟩ := edge_of h0
          obtain ⟨t, ht, htx⟩ := hcover x (mem_compl.mp hx)
          obtain ⟨w2, hw2, h12⟩ := second t ht (hdeg t ht) x htx
          refine ⟨t, ht, x, w2, htx, hw2, h12, ?_⟩
          have h3 := drop Tᶜ x y hx hy hxy
          have h4 := monoE _ _ (erase_subset w2 (Tᶜ.erase x))
          rw [pairsdiff]
          omega
      refine big t ht (huns t ht) w1 w2 h1 h2 h12 ?_
      have : (T.erase t).card • 3 ≤ ∑ t' ∈ T.erase t, H.degree t' :=
        card_nsmul_le_sum _ _ _ fun t' ht' => three t' (mem_of_mem_erase ht')
      rw [card_erase_of_mem ht, hTc, smul_eq_mul] at this
      omega
    · -- one centre has degree one
      push Not at hdeg
      obtain ⟨c1, hc1, hc1d⟩ := hdeg
      have hc1' : H.degree c1 = 1 := by
        have := single_le_sum (f := fun t => 2 - H.degree t) (fun _ _ => Nat.zero_le _) hc1
        omega
      have def1 : 1 ≤ μ + ∑ t ∈ T, (2 - H.degree t) := by
        have := single_le_sum (f := fun t => 2 - H.degree t) (fun _ _ => Nat.zero_le _) hc1
        omega
      have others : ∀ t ∈ T, t ≠ c1 → 3 ≤ H.degree t := by
        intro t ht hne
        have h2 : 2 ≤ H.degree t := by
          by_contra h
          have h3 := sum_le_sum_of_subset (f := fun t => 2 - H.degree t)
            (show {c1, t} ⊆ T from insert_subset hc1 (singleton_subset_iff.mpr ht))
          rw [sum_pair hne.symm] at h3
          omega
        have := ne2 t ht
        omega
      have hvc1 : v ≠ c1 := fun e => by rw [e] at hv2; omega
      obtain ⟨x1, hx1⟩ := card_eq_one.mp
        (show (H.neighborFinset c1).card = 1 by rw [card_neighborFinset_eq_degree, hc1'])
      have hx1c : H.Adj c1 x1 := (mem_neighborFinset _ _ _).mp (hx1 ▸ mem_singleton_self _)
      have only : ∀ y, H.Adj c1 y → y = x1 := fun y hy => by
        have := nbr _ _ hy
        rwa [hx1, mem_singleton] at this
      rcases eq_or_lt_of_le hb2 with hb3 | hb3
      · -- `b = 2`: the exceptional forests
        have hTv : T = {v, c1} := (eq_of_subset_of_card_le
          (insert_subset hvT (singleton_subset_iff.mpr hc1))
          (by rw [card_pair hvc1]; omega)).symm
        have memT : ∀ z, z ∈ T ↔ z = v ∨ z = c1 := fun z => by
          rw [hTv, mem_insert, mem_singleton]
        have hvd : H.degree v + 3 = n := by
          rw [hTv, sum_pair hvc1, hc1', ← hTv] at hμ
          omega
        have hv3 : 3 ≤ H.degree v := others v hvT hvc1
        have x1T : x1 ∉ T := fun h => hTind c1 hc1 x1 h hx1c
        have hvx1 : ¬ H.Adj v x1 := fun h => hvc1 (disj x1 c1 hc1 hx1c v hvT h)
        have hx1v : x1 ≠ v := fun e => x1T (e ▸ hvT)
        -- the neighbours of `v` are all vertices but `v`, `x1` and `c1`
        have hNv : ∀ z, H.Adj v z ↔ z ≠ v ∧ z ≠ x1 ∧ z ≠ c1 := by
          intro z
          constructor
          · intro h
            exact ⟨h.ne', fun e => hvx1 (e ▸ h), fun e => hTind v hvT c1 hc1 (e ▸ h)⟩
          · rintro ⟨h1, h2, h3⟩
            have hzT : z ∉ T := fun h => ((memT z).mp h).elim h1 h3
            obtain ⟨t, ht, htz⟩ := hcover z hzT
            rcases (memT t).mp ht with rfl | rfl
            · exact htz
            · exact absurd (only z htz) h2
        have c1edge : ∀ z, H.Adj c1 z ↔ z = x1 := fun z =>
          ⟨only z, fun e => e ▸ hx1c⟩
        -- an edge outside the centres joins `x1` to a neighbour of `v`
        have outedge : ∀ a a', a ∉ T → a' ∉ T → H.Adj a a' → a = x1 ∨ a' = x1 := by
          intro a a' ha ha' h
          by_contra hc
          rw [not_or] at hc
          have av : H.Adj v a := (hNv a).mpr ⟨fun e => ha (e ▸ hvT), hc.1,
            fun e => ha (e ▸ hc1)⟩
          have a'v : H.Adj v a' := (hNv a').mpr ⟨fun e => ha' (e ▸ hvT), hc.2,
            fun e => ha' (e ▸ hc1)⟩
          exact hf.not_triangle av h a'v
        have onejoin : ∀ w w', H.Adj v w → H.Adj v w' → H.Adj w x1 → H.Adj w' x1 → w = w' := by
          intro w w' hw hw' h1 h2
          by_contra hne
          have x1d := outdeg def1 x1 x1T
          rw [← card_neighborFinset_eq_degree] at x1d
          have h3 : ({w, w', c1} : Finset α) ⊆ H.neighborFinset x1 := by
            intro z hz
            rw [mem_insert, mem_insert, mem_singleton] at hz
            rcases hz with rfl | rfl | rfl
            exacts [nbr _ _ h1.symm, nbr _ _ h2.symm, nbr _ _ hx1c.symm]
          have h4 := card_le_card h3
          rw [card_insert_of_notMem, card_pair] at h4
          · omega
          · exact fun e => ((hNv w').mp hw').2.2 e
          · rw [mem_insert, mem_singleton, not_or]
            exact ⟨hne, ((hNv w).mp hw).2.2⟩
        have base : ∀ a a', (a ≠ a' ∧ (s(a, a') = s(x1, c1) ∨
            ∃ z, z ≠ v ∧ z ≠ x1 ∧ z ≠ c1 ∧ s(a, a') = s(v, z))) → H.Adj a a' := by
          rintro a a' ⟨_, h | ⟨z, z1, z2, z3, h⟩⟩
          · rw [Sym2.eq_iff] at h
            rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            exacts [hx1c.symm, hx1c]
          · have := (hNv z).mpr ⟨z1, z2, z3⟩
            rw [Sym2.eq_iff] at h
            rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            exacts [this, this.symm]
        have classify : ∀ a a', H.Adj a a' → a ≠ a' ∧ (s(a, a') = s(x1, c1) ∨
            (∃ w, H.Adj v w ∧ H.Adj w x1 ∧ s(a, a') = s(w, x1)) ∨
            ∃ z, z ≠ v ∧ z ≠ x1 ∧ z ≠ c1 ∧ s(a, a') = s(v, z)) := by
          intro a a' h
          refine ⟨h.ne, ?_⟩
          by_cases av : a = v
          · subst av
            have := (hNv a').mp h
            exact Or.inr (Or.inr ⟨a', this.1, this.2.1, this.2.2, rfl⟩)
          by_cases a'v : a' = v
          · subst a'v
            have := (hNv a).mp h.symm
            exact Or.inr (Or.inr ⟨a, this.1, this.2.1, this.2.2, Sym2.eq_swap⟩)
          by_cases ac : a = c1
          · subst ac
            rw [only a' h]
            exact Or.inl Sym2.eq_swap
          by_cases a'c : a' = c1
          · subst a'c
            rw [only a h.symm]
            exact Or.inl rfl
          have haT : a ∉ T := fun h => ((memT a).mp h).elim av ac
          have ha'T : a' ∉ T := fun h => ((memT a').mp h).elim a'v a'c
          refine Or.inr (Or.inl ?_)
          rcases outedge a a' haT ha'T h with e | e
          · rw [e] at h ⊢
            have hw : H.Adj v a' := (hNv a').mpr ⟨a'v, h.ne', a'c⟩
            exact ⟨a', hw, h.symm, Sym2.eq_swap⟩
          · rw [e] at h ⊢
            have hw : H.Adj v a := (hNv a).mpr ⟨av, h.ne, ac⟩
            exact ⟨a, hw, h, rfl⟩
        have tri : TriangleForest H := by
          refine ⟨v, x1, c1, hx1v.symm, hvc1, hx1c.ne', ?_⟩
          by_cases hj : ∃ w, H.Adj v w ∧ H.Adj w x1
          · obtain ⟨w, hw, hwx⟩ := hj
            obtain ⟨w1, w2, w3⟩ := (hNv w).mp hw
            refine Or.inr ⟨w, w1, w2, w3, fun a a' => ⟨fun h => ?_, fun h => ?_⟩⟩
            · obtain ⟨hne, h1 | ⟨w', hw', hw'x, h1⟩ | h1⟩ := classify a a' h
              · exact ⟨hne, Or.inl h1⟩
              · rw [onejoin w' w hw' hw hw'x hwx] at h1
                exact ⟨hne, Or.inr (Or.inl h1)⟩
              · exact ⟨hne, Or.inr (Or.inr h1)⟩
            · obtain ⟨hne, h1 | h1 | h1⟩ := h
              · exact base a a' ⟨hne, Or.inl h1⟩
              · rw [Sym2.eq_iff] at h1
                rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                exacts [hwx, hwx.symm]
              · exact base a a' ⟨hne, Or.inr h1⟩
          · refine Or.inl fun a a' => ⟨fun h => ?_, base a a'⟩
            obtain ⟨hne, h1 | ⟨w, hw, hwx, _⟩ | h1⟩ := classify a a' h
            · exact ⟨hne, Or.inl h1⟩
            · exact absurd ⟨w, hw, hwx⟩ hj
            · exact ⟨hne, Or.inr h1⟩
        -- `G` must be a union of triangles
        have h6 : 6 ≤ n := by omega
        refine ⟨hb3.symm, ?_, h6, tri⟩
        have hb' : b = 2 := hb3.symm
        -- choose a leaf of `v` which is the joined one if there is a joined leaf
        obtain ⟨w, hw, hwj⟩ : ∃ w, H.Adj v w ∧ ∀ w', H.Adj v w' → H.Adj w' x1 → w' = w := by
          by_cases hj : ∃ w, H.Adj v w ∧ H.Adj w x1
          · obtain ⟨w, hw, hwx⟩ := hj
            exact ⟨w, hw, fun w' hw' hw'x => onejoin w' w hw' hw hw'x hwx⟩
          · obtain ⟨w, hw⟩ := (H.degree_pos_iff_exists_adj v).mp (by omega)
            exact ⟨w, hw, fun w' hw' hw'x => absurd ⟨w', hw', hw'x⟩ hj⟩
        obtain ⟨hwv, hwx1, hwc1⟩ := (hNv w).mp hw
        refine cliqueUnion_of_not_packs hcard (hb' ▸ hb) U (by omega) hU h6 hx1v.symm hvc1
          hx1c.ne' hwv hwx1 hwc1 (fun a a' h => ?_) hno
        obtain ⟨_, h1 | ⟨w', hw', hw'x, h1⟩ | h1⟩ := classify a a' h
        · exact Or.inl h1
        · rw [hwj w' hw' hw'x] at h1
          exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr h1)
      · -- `b ≥ 3`: there is a packing
        exfalso
        obtain ⟨t, ht, w1, w2, h1, h2, h12, htc, hE⟩ : ∃ t ∈ T, ∃ w1 w2, H.Adj t w1 ∧
            H.Adj t w2 ∧ w1 ≠ w2 ∧ t ≠ c1 ∧
            ∑ x ∈ Tᶜ \ {w1, w2}, ((Tᶜ \ {w1, w2}).filter (H.Adj x)).card + 6 ≤ 2 * b := by
          have edge_away : ∀ x y, x ∈ Tᶜ → y ∈ Tᶜ → H.Adj x y →
              ∃ t ∈ T, t ≠ c1 ∧ ∃ a ∈ Tᶜ, ∃ a' ∈ Tᶜ, H.Adj t a ∧ H.Adj a a' := by
            intro x y hx hy hxy
            obtain ⟨t, ht, htx⟩ := hcover x (mem_compl.mp hx)
            by_cases e : t = c1
            swap
            · exact ⟨t, ht, e, x, hx, y, hy, htx, hxy⟩
            obtain ⟨t', ht', ht'y⟩ := hcover y (mem_compl.mp hy)
            refine ⟨t', ht', fun e' => ?_, y, hy, x, hx, ht'y, hxy.symm⟩
            have a1 := only x (e ▸ htx)
            have a2 := only y (e' ▸ ht'y)
            exact hxy.ne (a1.trans a2.symm)
          rcases lt_or_ge (F + 4) (2 * b) with hlt | hge
          · obtain ⟨w1, hw1⟩ := (H.degree_pos_iff_exists_adj v).mp (by omega)
            obtain ⟨w2, hw2, h12⟩ := second v hvT hv2 w1 hw1
            have := subF _ w1 w2 rfl
            obtain ⟨k, hk⟩ := Feven
            exact ⟨v, hvT, w1, w2, hw1, hw2, h12, hvc1, by omega⟩
          rcases lt_or_ge (F + 2) (2 * b) with hlt | hge2
          · obtain ⟨x, hx, y, hy, hxy⟩ := edge_of (by omega)
            obtain ⟨t, ht, htc, a, ha, a', ha', hta, haa⟩ := edge_away x y hx hy hxy
            obtain ⟨w2, hw2, h12⟩ := second t ht (by have := others t ht htc; omega) a hta
            refine ⟨t, ht, a, w2, hta, hw2, h12, htc, ?_⟩
            have h3 := drop Tᶜ a a' ha ha' haa
            have h4 := monoE _ _ (erase_subset w2 (Tᶜ.erase a))
            rw [pairsdiff]
            obtain ⟨k, hk⟩ := Feven
            omega
          -- `b - 1` outside edges: some centre other than `c1` meets two of them
          set e : α → ℕ := fun t => ∑ x ∈ H.neighborFinset t, (Tᶜ.filter (H.Adj x)).card
            with he
          have hsum : F ≤ ∑ t ∈ T, e t := by
            refine (sum_le_sum_of_subset (show Tᶜ ⊆ T.biUnion fun t => H.neighborFinset t from
              fun y hy => ?_)).trans ?_
            · obtain ⟨t, ht, hty⟩ := hcover y (mem_compl.mp hy)
              exact mem_biUnion.mpr ⟨t, ht, nbr _ _ hty⟩
            · rw [sum_biUnion]
              intro t ht t' ht' hne
              rw [Function.onFun, Finset.disjoint_left]
              intro x hx hx'
              rw [mem_neighborFinset] at hx hx'
              exact hne (disj x t' ht' hx' t ht hx)
          have x1T : x1 ∉ T := fun h => hTind c1 hc1 x1 h hx1c
          have out1 : ∀ a ∉ T, ∀ t ∈ T, H.Adj t a → (Tᶜ.filter (H.Adj a)).card ≤ 1 := by
            intro a ha t ht hta
            have h1 := outdeg def1 a ha
            have h2 : Tᶜ.filter (H.Adj a) ⊆ (H.neighborFinset a).erase t := by
              intro z hz
              obtain ⟨hz, haz⟩ := mem_filter.mp hz
              exact mem_erase.mpr ⟨fun e => mem_compl.mp hz (e ▸ ht), nbr _ _ haz⟩
            have h3 := card_le_card h2
            rw [card_erase_of_mem (nbr _ _ hta.symm), card_neighborFinset_eq_degree] at h3
            omega
          have ec1 : e c1 ≤ 1 := by
            rw [he]
            dsimp only
            rw [hx1, sum_singleton]
            exact out1 x1 x1T c1 hc1 hx1c
          obtain ⟨t, ht, ht2⟩ : ∃ t ∈ T.erase c1, 1 < e t := by
            refine exists_lt_of_sum_lt (f := fun _ => 1) ?_
            have h1 := sum_erase_add T e hc1
            rw [← card_eq_sum_ones, card_erase_of_mem hc1, hTc]
            omega
          obtain ⟨htc, htT⟩ := mem_erase.mp ht
          obtain ⟨x, hx, x', hx', hxx, hx0, hx'0⟩ : ∃ x ∈ H.neighborFinset t,
              ∃ x' ∈ H.neighborFinset t, x ≠ x' ∧ (Tᶜ.filter (H.Adj x)).card ≠ 0 ∧
                (Tᶜ.filter (H.Adj x')).card ≠ 0 := by
            set Z := (H.neighborFinset t).filter (fun x => (Tᶜ.filter (H.Adj x)).card ≠ 0)
              with hZ
            have h1 : e t ≤ Z.card := by
              have h2 : e t = ∑ x ∈ Z, (Tᶜ.filter (H.Adj x)).card :=
                (sum_filter_ne_zero _).symm
              rw [h2, card_eq_sum_ones]
              refine sum_le_sum fun x hx => ?_
              have hx := (mem_filter.mp hx).1
              rw [mem_neighborFinset] at hx
              exact out1 x (fun h => hTind t htT x h hx) t htT hx
            obtain ⟨x, hx, x', hx', hne⟩ := one_lt_card.mp (lt_of_lt_of_le ht2 h1)
            obtain ⟨a1, a2⟩ := mem_filter.mp hx
            obtain ⟨b1, b2⟩ := mem_filter.mp hx'
            exact ⟨x, a1, x', b1, hne, a2, b2⟩
          rw [mem_neighborFinset] at hx hx'
          obtain ⟨y, hy⟩ := card_ne_zero.mp hx0
          obtain ⟨y', hy'⟩ := card_ne_zero.mp hx'0
          obtain ⟨hy, hxy⟩ := mem_filter.mp hy
          obtain ⟨hy', hx'y'⟩ := mem_filter.mp hy'
          refine ⟨t, htT, x, x', hx, hx', hxx, htc, ?_⟩
          have xT : x ∈ Tᶜ := mem_compl.mpr fun h => hTind t htT x h hx
          have x'T : x' ∈ Tᶜ := mem_compl.mpr fun h => hTind t htT x' h hx'
          have h3 := drop Tᶜ x y xT hy hxy
          have hy'x : y' ≠ x := fun e => hf.not_triangle hx (e ▸ hx'y').symm hx'
          have h4 := drop (Tᶜ.erase x) x' y' (mem_erase.mpr ⟨hxx.symm, x'T⟩)
            (mem_erase.mpr ⟨hy'x, hy'⟩) hx'y'
          rw [pairsdiff]
          omega
        refine big t ht (huns t ht) w1 w2 h1 h2 h12 ?_
        have h3 : H.degree c1 + ((T.erase t).erase c1).card • 3
            ≤ ∑ t' ∈ T.erase t, H.degree t' := by
          rw [← add_sum_erase (T.erase t) _ (mem_erase.mpr ⟨htc.symm, hc1⟩)]
          exact Nat.add_le_add_left (card_nsmul_le_sum _ _ _ fun t' ht' =>
            others t' (mem_of_mem_erase (mem_of_mem_erase ht')) (ne_of_mem_erase ht')) _
        rw [card_erase_of_mem (mem_erase.mpr ⟨htc.symm, hc1⟩), card_erase_of_mem ht, hTc,
          hc1', smul_eq_mul] at h3
        omega
  · -- exactly one vertex is shared
    have hμ1 : μ = 1 := by omega
    have deg2 : ∀ t ∈ T, 2 ≤ H.degree t := by
      intro t ht
      have := single_le_sum (f := fun t => 2 - H.degree t) (fun _ _ => Nat.zero_le _) ht
      omega
    have hsub : Tᶜ ⊆ T.biUnion fun t => H.neighborFinset t := fun y hy => by
      obtain ⟨t, ht, hty⟩ := hcover y (mem_compl.mp hy)
      exact mem_biUnion.mpr ⟨t, ht, nbr _ _ hty⟩
    have hUnion : (T.biUnion fun t => H.neighborFinset t) = Tᶜ := by
      refine (subset_antisymm hsub fun y hy => ?_).symm
      obtain ⟨t, ht, hty⟩ := mem_biUnion.mp hy
      exact mem_compl.mpr fun h => hTind t ht y h ((mem_neighborFinset _ _ _).mp hty)
    -- two centres with a common neighbour
    obtain ⟨a, ha, a', ha', haa, w0, hw0, hw0'⟩ : ∃ a ∈ T, ∃ a' ∈ T, a ≠ a' ∧ ∃ w,
        H.Adj a w ∧ H.Adj a' w := by
      by_contra h
      have h1 : (T.biUnion fun t => H.neighborFinset t).card = ∑ t ∈ T, H.degree t := by
        rw [card_biUnion]
        · exact sum_congr rfl fun t _ => card_neighborFinset_eq_degree _ _
        · intro t ht t' ht' hne
          rw [Function.onFun, Finset.disjoint_left]
          intro x hx hx'
          rw [mem_neighborFinset] at hx hx'
          exact h ⟨t, ht, t', ht', hne, x, hx, hx'⟩
      rw [hUnion] at h1
      omega
    -- the other centres share nothing
    have huns : ∀ t ∈ T, t ≠ a → t ≠ a' → ∀ x, H.Adj t x → ∀ t' ∈ T, H.Adj t' x → t' = t := by
      intro t ht hta hta' x htx t' ht' ht'x
      by_contra hne
      have hxw : x ≠ w0 := by
        intro e
        rw [e] at htx
        have h3 := outdeg (by omega) w0 (fun h => hTind a ha w0 h hw0)
        rw [← card_neighborFinset_eq_degree] at h3
        have h4 : ({a, a', t} : Finset α) ⊆ H.neighborFinset w0 := by
          intro z hz
          rw [mem_insert, mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          exacts [nbr _ _ hw0.symm, nbr _ _ hw0'.symm, nbr _ _ htx.symm]
        have h5 := card_le_card h4
        rw [card_insert_of_notMem, card_pair hta'.symm] at h5
        · omega
        · rw [mem_insert, mem_singleton, not_or]
          exact ⟨haa, hta.symm⟩
      -- two excess incidences
      set E : Finset (α × α) := {(a', w0), (t', x)} with hE
      set Fp := (T ×ˢ univ).filter (fun p => H.Adj p.1 p.2) with hFp
      have hFc : Fp.card = ∑ t ∈ T, H.degree t := by
        rw [card_filter, sum_product]
        refine sum_congr rfl fun t _ => ?_
        rw [← card_filter, ← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
      have hEF : E ⊆ Fp := by
        intro p hp
        rw [hE, mem_insert, mem_singleton] at hp
        rcases hp with rfl | rfl
        · exact mem_filter.mpr ⟨mem_product.mpr ⟨ha', mem_univ _⟩, hw0'⟩
        · exact mem_filter.mpr ⟨mem_product.mpr ⟨ht', mem_univ _⟩, ht'x⟩
      have hW : Tᶜ ⊆ (Fp \ E).image Prod.snd := by
        intro y hy
        have key : ∀ s ∈ T, H.Adj s y → (s, y) ∉ E → y ∈ (Fp \ E).image Prod.snd :=
          fun s hs hsy hE => mem_image.mpr ⟨(s, y), mem_sdiff.mpr ⟨mem_filter.mpr
            ⟨mem_product.mpr ⟨hs, mem_univ _⟩, hsy⟩, hE⟩, rfl⟩
        have notE : ∀ s, (y = w0 → s ≠ a') → (y = x → s ≠ t') → (s, y) ∉ E := by
          intro s h1 h2 h
          rw [hE, mem_insert, mem_singleton, Prod.mk.injEq, Prod.mk.injEq] at h
          rcases h with ⟨e, e'⟩ | ⟨e, e'⟩
          exacts [h1 e' e, h2 e' e]
        by_cases hyw : y = w0
        · subst hyw
          exact key a ha hw0 (notE a (fun _ => haa) fun e => absurd e.symm hxw)
        by_cases hyx : y = x
        · subst hyx
          exact key t ht htx (notE t (fun e => absurd e hyw) fun _ => Ne.symm hne)
        obtain ⟨s, hs, hsy⟩ := hcover y (mem_compl.mp hy)
        exact key s hs hsy (notE s (fun e => absurd e hyw) fun e => absurd e hyx)
      have h1 := (card_le_card hW).trans card_image_le
      have h2 := card_sdiff_add_card_eq_card hEF
      have h3 : E.card = 2 := by
        rw [hE, card_pair]
        intro e
        exact hxw (congrArg Prod.snd e).symm
      omega
    rcases eq_or_lt_of_le hb2 with hb3 | hb3
    · -- `b = 2`: two stars sharing one leaf
      have hTa : T = {a, a'} := (eq_of_subset_of_card_le
        (insert_subset ha (singleton_subset_iff.mpr ha')) (by rw [card_pair haa]; omega)).symm
      have memT : ∀ z, z ∈ T ↔ z = a ∨ z = a' := fun z => by
        rw [hTa, mem_insert, mem_singleton]
      have hb' : b = 2 := hb3.symm
      have F0 : F = 0 := by omega
      have noout : ∀ x y, x ∉ T → y ∉ T → ¬ H.Adj x y := by
        intro x y hx hy h
        have h1 := sum_eq_zero_iff.mp F0 x (mem_compl.mpr hx)
        rw [card_eq_zero] at h1
        have : y ∈ Tᶜ.filter (H.Adj x) := mem_filter.mpr ⟨mem_compl.mpr hy, h⟩
        rw [h1] at this
        exact notMem_empty _ this
      have haa' : ¬ H.Adj a a' := hTind a ha a' ha'
      have hsumd : H.degree a + H.degree a' + 1 = n := by
        rw [hTa, sum_pair haa, ← hTa] at hμ
        omega
      have common : ∀ x, H.Adj a x → H.Adj a' x → x = w0 := by
        intro x h1 h2
        by_contra hne
        refine hf.no_core {a, x, a', w0} ⟨a, mem_insert_self _ _⟩ fun z hz => ?_
        rw [mem_insert, mem_insert, mem_insert, mem_singleton] at hz
        have m1 : a ∈ ({a, x, a', w0} : Finset α) := by simp
        have m2 : x ∈ ({a, x, a', w0} : Finset α) := by simp
        have m3 : a' ∈ ({a, x, a', w0} : Finset α) := by simp
        have m4 : w0 ∈ ({a, x, a', w0} : Finset α) := by simp
        rcases hz with e | e | e | e <;> rw [e]
        · exact ⟨x, m2, w0, m4, h1, hw0, hne⟩
        · exact ⟨a, m1, a', m3, h1.symm, h2.symm, haa⟩
        · exact ⟨x, m2, w0, m4, h2, hw0', hne⟩
        · exact ⟨a, m1, a', m3, hw0.symm, hw0'.symm, haa⟩
      have cov' : ∀ x, x ≠ a → x ≠ a' → H.Adj a x ∨ H.Adj a' x := by
        intro x h1 h2
        obtain ⟨t, ht, htx⟩ := hcover x (fun h => ((memT x).mp h).elim h1 h2)
        rcases (memT t).mp ht with e | e <;> rw [e] at htx
        exacts [Or.inl htx, Or.inr htx]
      -- both centres have degree at least two, one of them exactly two
      have sym : ∀ c c' : α, (c = a ∧ c' = a') ∨ (c = a' ∧ c' = a) → 3 ≤ H.degree c →
          3 ≤ H.degree c' → False := by
        intro c c' hcc hc3 hc'3
        have hcT : c ∈ T := by
          rcases hcc with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> assumption
        have hc'T : c' ∈ T := by
          rcases hcc with ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e] <;> assumption
        have hcc' : c ≠ c' := by
          rcases hcc with ⟨e, e'⟩ | ⟨e, e'⟩ <;> rw [e, e']
          exacts [haa, haa.symm]
        have hcw : H.Adj c w0 := by
          rcases hcc with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> assumption
        have hsd : H.degree c + H.degree c' + 1 = n := by
          rcases hcc with ⟨e, e'⟩ | ⟨e, e'⟩ <;> rw [e, e'] <;> omega
        have TT : ∀ z, z ∈ T → z = c ∨ z = c' := fun z hz => by
          rcases hcc with ⟨e, e'⟩ | ⟨e, e'⟩ <;> rw [e, e'] <;>
            exact (memT z).mp hz |>.imp id id |> fun h => by tauto
        obtain ⟨L, hL, hLc⟩ := exists_subset_card_eq
          (s := (H.neighborFinset c').erase w0) (n := 2) (by
            have := pred_card_le_card_erase (a := w0) (s := H.neighborFinset c')
            rw [card_neighborFinset_eq_degree] at this
            omega)
        obtain ⟨l1, l2, hl12, hLe⟩ := card_eq_two.mp hLc
        have m1 := mem_erase.mp (hL (hLe ▸ mem_insert_self l1 {l2}))
        have m2 := mem_erase.mp (hL (hLe ▸ mem_insert_of_mem (mem_singleton_self l2)))
        have hl1 : H.Adj c' l1 := (mem_neighborFinset _ _ _).mp m1.2
        have hl2 : H.Adj c' l2 := (mem_neighborFinset _ _ _).mp m2.2
        have notc : ∀ l, l ≠ w0 → H.Adj c' l → ¬ H.Adj c l := by
          intro l hl h1 h2
          rcases hcc with ⟨e, e'⟩ | ⟨e, e'⟩ <;> rw [e] at h2 <;> rw [e'] at h1
          exacts [hl (common l h2 h1), hl (common l h1 h2)]
        set I : Finset α := {c, l1, l2} with hI
        have l1c : c ≠ l1 := fun e => hTind c' hc'T c hcT (e ▸ hl1)
        have l2c : c ≠ l2 := fun e => hTind c' hc'T c hcT (e ▸ hl2)
        have hIc : I.card = U.card := by
          rw [hI, card_insert_of_notMem, card_pair hl12, hUc, hb']
          rw [mem_insert, mem_singleton, not_or]
          exact ⟨l1c, l2c⟩
        have hIi : ∀ z ∈ I, ∀ z' ∈ I, ¬ H.Adj z z' := by
          intro z hz z' hz' h
          rw [hI, mem_insert, mem_insert, mem_singleton] at hz hz'
          have n1 := notc l1 m1.1 hl1
          have n2 := notc l2 m2.1 hl2
          have n12 : ¬ H.Adj l1 l2 := fun h => hf.not_triangle hl1 h hl2
          rcases hz with e | e | e <;> rcases hz' with e' | e' | e' <;> rw [e, e'] at h
          exacts [H.irrefl h, n1 h, n2 h, n1 h.symm, H.irrefl h, n12 h, n2 h.symm, n12 h.symm,
            H.irrefl h]
        have c'I : c' ∉ I := by
          rw [hI, mem_insert, mem_insert, mem_singleton, not_or, not_or]
          exact ⟨hcc'.symm, hl1.ne, hl2.ne⟩
        obtain ⟨p, hp⟩ : Uᶜ.Nonempty := card_pos.mp (by omega)
        refine hno (packs_outside_star hcard I U hIc hIi hUcl c' c'I (fun z hz z' hz' h => ?_) p
          (mem_compl.mp hp) ?_)
        · have zc : z ≠ c := fun e => hz (e ▸ mem_insert_self _ _)
          have z'c : z' ≠ c := fun e => hz' (e ▸ mem_insert_self _ _)
          by_contra hc
          rw [not_or] at hc
          exact noout z z' (fun h => (TT z h).elim zc hc.1) (fun h => (TT z' h).elim z'c hc.2) h
        · have h1 : Iᶜ.filter (H.Adj c') ⊆ H.neighborFinset c' \ {l1, l2} := by
            intro z hz
            obtain ⟨hzI, hz⟩ := mem_filter.mp hz
            rw [mem_compl] at hzI
            rw [mem_sdiff, mem_neighborFinset, mem_insert, mem_singleton, not_or]
            exact ⟨hz, fun e => hzI (by rw [e]; exact mem_insert_of_mem (mem_insert_self _ _)),
              fun e => hzI (by
                rw [e]
                exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))⟩
          have h2 : {l1, l2} ⊆ H.neighborFinset c' := by
            intro z hz
            rw [mem_insert, mem_singleton] at hz
            rcases hz with rfl | rfl
            exacts [nbr _ _ hl1, nbr _ _ hl2]
          have h3 := card_sdiff_add_card_eq_card h2
          rw [card_pair hl12, card_neighborFinset_eq_degree] at h3
          have := card_le_card h1
          have := hb p
          omega
      -- hence one centre has degree exactly two
      obtain ⟨c, c', hcc, hc2⟩ : ∃ c c' : α, ((c = a ∧ c' = a') ∨ (c = a' ∧ c' = a)) ∧
          H.degree c = 2 := by
        by_cases h3 : 3 ≤ H.degree a
        · by_cases h3' : 3 ≤ H.degree a'
          · exact (sym a a' (Or.inl ⟨rfl, rfl⟩) h3 h3').elim
          · have := deg2 a' ha'
            exact ⟨a', a, Or.inr ⟨rfl, rfl⟩, by omega⟩
        · have := deg2 a ha
          exact ⟨a, a', Or.inl ⟨rfl, rfl⟩, by omega⟩
      have hcT : c ∈ T := by
        rcases hcc with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> assumption
      have hc'T : c' ∈ T := by
        rcases hcc with ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e] <;> assumption
      have hcc' : c ≠ c' := by
        rcases hcc with ⟨e, e'⟩ | ⟨e, e'⟩ <;> rw [e, e']
        exacts [haa, haa.symm]
      have hcw : H.Adj c w0 := by
        rcases hcc with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> assumption
      have hc'w : H.Adj c' w0 := by
        rcases hcc with ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e] <;> assumption
      have hsd : H.degree c + H.degree c' + 1 = n := by
        rcases hcc with ⟨e, e'⟩ | ⟨e, e'⟩ <;> rw [e, e'] <;> omega
      have TT : ∀ z, z ∈ T ↔ z = c ∨ z = c' := fun z => by
        rw [memT]
        rcases hcc with ⟨e, e'⟩ | ⟨e, e'⟩ <;> rw [e, e']
        exact or_comm
      obtain ⟨l, hl, hlw⟩ := exists_mem_ne (s := H.neighborFinset c)
        (by rw [card_neighborFinset_eq_degree]; omega) w0
      rw [mem_neighborFinset] at hl
      have Nc : ∀ z, H.Adj c z → z = w0 ∨ z = l := by
        intro z hz
        have h1 : {w0, l} = H.neighborFinset c := by
          refine eq_of_subset_of_card_le (fun y hy => ?_) ?_
          · rw [mem_insert, mem_singleton] at hy
            rcases hy with e | e <;> rw [e]
            exacts [nbr _ _ hcw, nbr _ _ hl]
          · rw [card_neighborFinset_eq_degree, hc2, card_pair hlw.symm]
        have := h1 ▸ nbr _ _ hz
        rwa [mem_insert, mem_singleton] at this
      have lT : l ∉ T := fun h => hTind c hcT l h hl
      have w0T : w0 ∉ T := fun h => hTind c hcT w0 h hcw
      have lc : l ≠ c := hl.ne'
      have lc' : l ≠ c' := fun e => lT (e ▸ hc'T)
      have c'l : ¬ H.Adj c' l := by
        intro h
        refine hlw ?_
        rcases hcc with ⟨e, e'⟩ | ⟨e, e'⟩ <;> rw [e] at hl <;> rw [e'] at h
        exacts [common l hl h, common l h hl]
      -- if the other centre also has degree two, `H` is a path on five vertices
      have hc'3 : 3 ≤ H.degree c' := by
        have h2 := deg2 c' hc'T
        by_contra h
        have hn5 : n = 5 := by omega
        have h1 := card_add_card_compl T
        refine hno (packs_outside (d := 1) (b := b) hcard hf hb Tᶜ U (by omega)
          (fun z hz z' hz' h => noout z z' (mem_compl.mp hz) (mem_compl.mp hz') h) hUcl ∅
          (disjoint_empty_right _) (fun z hz z' hz' h => ?_) (by
            rw [card_empty]; omega))
        rw [mem_compl, not_not] at hz hz'
        exact absurd h (hTind z hz z' hz')
      have h6 : 6 ≤ n := by omega
      -- the neighbours of `c'` are all vertices but `c'`, `c` and `l`
      have Nc' : ∀ z, H.Adj c' z ↔ z ≠ c' ∧ z ≠ c ∧ z ≠ l := by
        have h1 : H.neighborFinset c' = univ \ {c', c, l} := by
          refine eq_of_subset_of_card_le (fun y hy => ?_) ?_
          · rw [mem_neighborFinset] at hy
            simp only [mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton, not_or]
            exact ⟨hy.ne', fun e => hTind c' hc'T c hcT (e ▸ hy), fun e => c'l (e ▸ hy)⟩
          · have h2 := card_sdiff_add_card_eq_card (subset_univ {c', c, l})
            rw [card_insert_of_notMem (by simp [hcc'.symm, lc'.symm]), card_pair lc.symm,
              card_univ] at h2
            rw [card_neighborFinset_eq_degree]
            omega
        intro z
        rw [← mem_neighborFinset, h1]
        simp only [mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton, not_or]
      have w0c' : w0 ≠ c' := hc'w.ne'
      have w0c : w0 ≠ c := hcw.ne'
      have edges : ∀ z z', H.Adj z z' → s(z, z') = s(c, l) ∨ s(z, z') = s(w0, c) ∨
          ∃ y, y ≠ c' ∧ y ≠ c ∧ y ≠ l ∧ s(z, z') = s(c', y) := by
        intro z z' h
        have key : ∀ t y, t ∈ T → H.Adj t y → s(t, y) = s(c, l) ∨ s(t, y) = s(w0, c) ∨
            ∃ y', y' ≠ c' ∧ y' ≠ c ∧ y' ≠ l ∧ s(t, y) = s(c', y') := by
          intro t y ht h
          rcases (TT t).mp ht with e | e <;> rw [e] at h ⊢
          · rcases Nc y h with e' | e' <;> rw [e']
            · exact Or.inr (Or.inl Sym2.eq_swap)
            · exact Or.inl rfl
          · obtain ⟨y1, y2, y3⟩ := (Nc' y).mp h
            exact Or.inr (Or.inr ⟨y, y1, y2, y3, rfl⟩)
        by_cases hz : z ∈ T
        · exact key z z' hz h
        by_cases hz' : z' ∈ T
        · rw [Sym2.eq_swap]
          exact key z' z hz' h.symm
        exact absurd h (noout z z' hz hz')
      have tri : TriangleForest H := by
        refine ⟨c', c, l, hcc'.symm, lc'.symm, lc.symm, Or.inr ⟨w0, w0c', w0c, hlw.symm,
          fun z z' => ⟨fun h => ⟨h.ne, edges z z' h⟩, fun h => ?_⟩⟩⟩
        obtain ⟨_, h | h | ⟨y, y1, y2, y3, h⟩⟩ := h <;> rw [Sym2.eq_iff] at h <;>
          rcases h with ⟨e, e'⟩ | ⟨e, e'⟩ <;> rw [e, e']
        exacts [hl, hl.symm, hcw.symm, hcw, (Nc' y).mpr ⟨y1, y2, y3⟩,
          ((Nc' y).mpr ⟨y1, y2, y3⟩).symm]
      exact ⟨hb', cliqueUnion_of_not_packs hcard (hb' ▸ hb) U (by omega) hU h6 hcc'.symm
        lc'.symm lc.symm w0c' w0c hlw.symm edges hno, h6, tri⟩
    · -- `b ≥ 3`: there is a packing
      exfalso
      obtain ⟨t, ht, htab⟩ : ∃ t ∈ T, t ∉ ({a, a'} : Finset α) :=
        exists_mem_notMem_of_card_lt_card (by rw [card_pair haa, hTc]; omega)
      rw [mem_insert, mem_singleton, not_or] at htab
      have other : ∀ s ∈ T, s ∉ ({a, a'} : Finset α) → 3 ≤ H.degree s := by
        intro s hs hsab
        rw [mem_insert, mem_singleton, not_or] at hsab
        have h1 := deg2 s hs
        have h2 : H.degree s ≠ 2 := fun h => two s hs h (huns s hs hsab.1 hsab.2)
        omega
      have ht3 := other t ht (by rw [mem_insert, mem_singleton, not_or]; exact htab)
      obtain ⟨w1, w2, h1, h2, h12, hE⟩ : ∃ w1 w2, H.Adj t w1 ∧ H.Adj t w2 ∧ w1 ≠ w2 ∧
          ∑ x ∈ Tᶜ \ {w1, w2}, ((Tᶜ \ {w1, w2}).filter (H.Adj x)).card + 6 ≤ 2 * b := by
        rcases lt_or_ge (F + 4) (2 * b) with hlt | hge
        · obtain ⟨w1, hw1⟩ := (H.degree_pos_iff_exists_adj t).mp (by omega)
          obtain ⟨w2, hw2, h12⟩ := second t ht (by omega) w1 hw1
          have := subF _ w1 w2 rfl
          obtain ⟨k, hk⟩ := Feven
          exact ⟨w1, w2, hw1, hw2, h12, by omega⟩
        obtain ⟨x, y, htx, hyT, hxy⟩ : ∃ x y, H.Adj t x ∧ y ∉ T ∧ H.Adj x y := by
          by_contra hc
          set Q := insert t (H.neighborFinset t) with hQ
          have hclosed : ∀ x ∈ Q, ∀ y, H.Adj x y → y ∈ Q := by
            intro x hx y hxy
            rcases mem_insert.mp hx with e | hx
            · exact mem_insert_of_mem (nbr _ _ (e ▸ hxy))
            rw [mem_neighborFinset] at hx
            by_cases hyT : y ∈ T
            · have : y = t := huns t ht htab.1 htab.2 x hx y hyT hxy.symm
              exact this ▸ mem_insert_self _ _
            · exact absurd ⟨x, y, hx, hyT, hxy⟩ hc
          have hQc : Qᶜ.Nonempty := by
            refine ⟨a, mem_compl.mpr fun h => ?_⟩
            rcases mem_insert.mp h with h | h
            · exact htab.1 h.symm
            · exact hTind t ht a ha ((mem_neighborFinset _ _ _).mp h)
          have h3 := hf.forest_sum_le Q ⟨t, mem_insert_self _ _⟩
          have h4 := hf.forest_sum_le Qᶜ hQc
          have h5 : ∑ x, H.degree x = ∑ x ∈ Q, (Q.filter (H.Adj x)).card
              + ∑ x ∈ Qᶜ, (Qᶜ.filter (H.Adj x)).card := by
            rw [← sum_add_sum_compl Q]
            congr 1
            · refine sum_congr rfl fun x hx => ?_
              rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
              refine congrArg card (Finset.ext fun y => ?_)
              simp only [mem_filter, mem_univ, true_and]
              exact ⟨fun h => ⟨hclosed x hx y h, h⟩, And.right⟩
            · refine sum_congr rfl fun x hx => ?_
              rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
              refine congrArg card (Finset.ext fun y => ?_)
              simp only [mem_filter, mem_univ, true_and]
              exact ⟨fun h => ⟨mem_compl.mpr fun hy => mem_compl.mp hx (hclosed y hy x h.symm), h⟩,
                And.right⟩
          have h6 := card_add_card_compl Q
          omega
        obtain ⟨w2, hw2, h12⟩ := second t ht (by omega) x htx
        refine ⟨x, w2, htx, hw2, h12, ?_⟩
        have xT : x ∈ Tᶜ := mem_compl.mpr fun h => hTind t ht x h htx
        have h3 := drop Tᶜ x y xT (mem_compl.mpr hyT) hxy
        have h4 := monoE _ _ (erase_subset w2 (Tᶜ.erase x))
        rw [pairsdiff]
        omega
      refine big t ht (huns t ht htab.1 htab.2) w1 w2 h1 h2 h12 ?_
      have h3 : ∑ s ∈ {a, a'}, 2 + ∑ s ∈ (T.erase t) \ {a, a'}, 3
          ≤ ∑ t' ∈ T.erase t, H.degree t' := by
        have hs : {a, a'} ⊆ T.erase t := by
          intro z hz
          rw [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl
          exacts [mem_erase.mpr ⟨(Ne.symm htab.1), ha⟩, mem_erase.mpr ⟨(Ne.symm htab.2), ha'⟩]
        rw [← sum_sdiff hs, add_comm]
        refine Nat.add_le_add (sum_le_sum fun s hs => ?_) (sum_le_sum fun s hs => ?_)
        · obtain ⟨h1, h2⟩ := mem_sdiff.mp hs
          exact other s (mem_of_mem_erase h1) h2
        · rw [mem_insert, mem_singleton] at hs
          rcases hs with e | e <;> rw [e]
          exacts [deg2 a ha, deg2 a' ha']
      have h4 : ((T.erase t) \ {a, a'}).card + 3 = b := by
        have hs : {a, a'} ⊆ T.erase t := by
          intro z hz
          rw [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl
          exacts [mem_erase.mpr ⟨(Ne.symm htab.1), ha⟩, mem_erase.mpr ⟨(Ne.symm htab.2), ha'⟩]
        have := card_sdiff_add_card_eq_card hs
        rw [card_pair haa, card_erase_of_mem ht, hTc] at this
        omega
      simp only [sum_const, smul_eq_mul, card_pair haa] at h3
      omega

end

end KaulReinigerGraphPacking
