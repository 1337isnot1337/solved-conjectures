import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.Data.Sym.Sym2
import Mathlib.Data.Set.Card
import Mathlib.Data.Finset.Card

/-!
# Erdős–Galvin–Hajnal link-path partition problem: the ZFC pair-coloring lemma

This file formalizes the new ZFC core of
`results/erdos-galvin-hajnal-link-path-partition/PROOF.md`.

* `EGHLinkPathPartition.pair_coloring_lemma`: every `T₄`-free 3-graph on an arbitrary
  vertex type has a coloring of its vertex pairs in which every color is used on at most three
  pairs and every triple of the hypergraph has two equally colored pairs.
* `EGHLinkPathPartition.countablyColorable_of_rainbowR3` and
  `EGHLinkPathPartition.aleph1_arrow_T4_of_rainbowR3`: under the explicitly stated rainbow
  partition hypothesis `RainbowR3` (the three-bounded case of the statement `R`), every
  `T₄`-free 3-graph is countably colorable, hence `ℵ₁ → (ℵ₁, T₄)³`.

The metatheoretic consistency statements (Todorčević's model of `R`, CH and
Erdős–Galvin–Hajnal Corollary 10.6) are not formalized.
-/

namespace EGHLinkPathPartition

set_option linter.unusedSectionVars false

open Cardinal

universe u v

section Defs

variable {V : Type u}

/-- A 3-graph (3-uniform hypergraph) on `V`: a set of 3-element subsets of `V`. -/
def IsThreeGraph (H : Set (Finset V)) : Prop := ∀ e ∈ H, e.card = 3

/-- `H` contains a (not necessarily induced) copy of `T₄ = {xab, xbc, xcd}` on five distinct
vertices (Erdős–Galvin–Hajnal, Definition 10.3 and Diagram 4). -/
def ContainsT4 [DecidableEq V] (H : Set (Finset V)) : Prop :=
  ∃ x a b c d : V, x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ d ∧ a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧
    c ≠ d ∧ ({x, a, b} : Finset V) ∈ H ∧ ({x, b, c} : Finset V) ∈ H ∧
    ({x, c, d} : Finset V) ∈ H

/-- A coloring of the pairs `[V]²` (elements of `Sym2 V` off the diagonal) is three-bounded if
every color class contains at most three pairs. -/
def ThreeBounded {κ : Type v} (c : Sym2 V → κ) : Prop :=
  ∀ k : κ, ∀ s : Finset (Sym2 V), (∀ p ∈ s, ¬ p.IsDiag ∧ c p = k) → s.card ≤ 3

/-- A coloring of pairs is finite-to-one if every color class of pairs is finite. -/
def FiniteToOne {κ : Type v} (c : Sym2 V → κ) : Prop :=
  ∀ k : κ, {p : Sym2 V | ¬ p.IsDiag ∧ c p = k}.Finite

/-- A set `S` is rainbow for a pair coloring if distinct pairs from `S` get distinct colors. -/
def Rainbow {κ : Type v} (c : Sym2 V → κ) (S : Set V) : Prop :=
  ∀ p q : Sym2 V, ¬ p.IsDiag → ¬ q.IsDiag → (∀ x ∈ p, x ∈ S) → (∀ x ∈ q, x ∈ S) →
    c p = c q → p = q

/-- A set of vertices is independent in `H` if it contains no edge of `H`. -/
def Independent (H : Set (Finset V)) (S : Set V) : Prop := ∀ e ∈ H, ¬ ((e : Set V) ⊆ S)

/-- `H` is countably colorable: the vertices split into countably many independent sets. -/
def CountablyColorable (H : Set (Finset V)) : Prop :=
  ∃ f : V → ℕ, ∀ n : ℕ, Independent H (f ⁻¹' {n})

/-- The rainbow partition statement `R` on the vertex type `W`: every finite-to-one coloring of
`[W]²` admits a partition of `W` into countably many rainbow sets. -/
def RainbowR (W : Type u) : Prop :=
  ∀ (κ : Type u) (c : Sym2 W → κ), FiniteToOne c → ∃ f : W → ℕ, ∀ n : ℕ, Rainbow c (f ⁻¹' {n})

/-- The three-bounded case of `R`, which is all the argument uses. -/
def RainbowR3 (W : Type u) : Prop :=
  ∀ (κ : Type u) (c : Sym2 W → κ), ThreeBounded c → ∃ f : W → ℕ, ∀ n : ℕ, Rainbow c (f ⁻¹' {n})

end Defs

/-- The first uncountable ordinal, as a type. -/
abbrev Omega1 : Type := (Cardinal.aleph.{0} 1).ord.ToType

/-- The positive partition relation `ℵ₁ → (ℵ₁, T₄)³`: every 3-graph on `ω₁` either contains a
copy of `T₄` or has an independent set of cardinality `ℵ₁`. -/
def Aleph1ArrowT4 : Prop :=
  ∀ H : Set (Finset Omega1), IsThreeGraph H →
    ContainsT4 H ∨ ∃ S : Set Omega1, #S = ℵ_ 1 ∧ Independent H S

section Core

variable {V : Type u} [DecidableEq V]

/-- A pair lies inside a set of vertices. -/
def PairIn (p : Sym2 V) (S : Finset V) : Prop := ∀ x ∈ p, x ∈ S

@[simp] lemma pairIn_mk {x y : V} {S : Finset V} : PairIn s(x, y) S ↔ x ∈ S ∧ y ∈ S := by
  simp [PairIn, Sym2.mem_iff, or_imp, forall_and]

variable (H : Set (Finset V))

/-- Some edge contains the three listed vertices. -/
def Has3 (x y z : V) : Prop := ∃ f ∈ H, x ∈ f ∧ y ∈ f ∧ z ∈ f

variable {H}

lemma Has3.swap12 {x y z : V} (h : Has3 H x y z) : Has3 H y x z := by
  obtain ⟨f, hf, h1, h2, h3⟩ := h; exact ⟨f, hf, h2, h1, h3⟩

lemma Has3.swap23 {x y z : V} (h : Has3 H x y z) : Has3 H x z y := by
  obtain ⟨f, hf, h1, h2, h3⟩ := h; exact ⟨f, hf, h1, h3, h2⟩

lemma eq_triple {f : Finset V} (hf : f.card = 3) {a b c : V} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (ha : a ∈ f) (hb : b ∈ f) (hc : c ∈ f) : f = {a, b, c} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> assumption
  · rw [hf, Finset.card_eq_three.mpr ⟨a, b, c, hab, hac, hbc, rfl⟩]

lemma card_quad {a b c d : V} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c)
    (hbd : b ≠ d) (hcd : c ≠ d) : ({a, b, c, d} : Finset V).card = 4 := by
  rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
    Finset.card_eq_three.mpr ⟨b, c, d, hbc, hbd, hcd, rfl⟩]

/-- `T₄`-freeness phrased with `Has3`. -/
def T4Free (H : Set (Finset V)) : Prop :=
  ∀ x a b c d : V, x ≠ a → x ≠ b → x ≠ c → x ≠ d → a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d →
    c ≠ d → Has3 H x a b → Has3 H x b c → Has3 H x c d → False

lemma t4Free_of (h3 : IsThreeGraph H) (hT : ¬ ContainsT4 H) : T4Free H := by
  intro x a b c d hxa hxb hxc hxd hab hac had hbc hbd hcd h1 h2 h4
  obtain ⟨f1, hf1, x1, a1, b1⟩ := h1
  obtain ⟨f2, hf2, x2, b2, c2⟩ := h2
  obtain ⟨f3, hf3, x3, c3, d3⟩ := h4
  refine hT ⟨x, a, b, c, d, hxa, hxb, hxc, hxd, hab, hac, had, hbc, hbd, hcd, ?_, ?_, ?_⟩
  · rw [← eq_triple (h3 f1 hf1) hxa hxb hab x1 a1 b1]; exact hf1
  · rw [← eq_triple (h3 f2 hf2) hxb hxc hbc x2 b2 c2]; exact hf2
  · rw [← eq_triple (h3 f3 hf3) hxc hxd hcd x3 c3 d3]; exact hf3

/-- A rich quadruple: four distinct vertices with apex `a` such that the three triples through
`a` are edges (the configuration `abc, abx, acx` of the proof). -/
def Rich (H : Set (Finset V)) (a b c d : V) : Prop :=
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ Has3 H a b c ∧ Has3 H a b d ∧ Has3 H a c d

lemma shared_pair {e f Q : Finset V} (he : e.card = 3) (hf : f.card = 3) (hQ : Q.card = 4)
    (heQ : e ⊆ Q) (hfQ : f ⊆ Q) : ∃ u w, u ≠ w ∧ u ∈ e ∧ w ∈ e ∧ u ∈ f ∧ w ∈ f := by
  have h1 := Finset.card_union_add_card_inter e f
  have h2 : (e ∪ f).card ≤ 4 := hQ ▸ Finset.card_le_card (Finset.union_subset heQ hfQ)
  have h3 : 1 < (e ∩ f).card := by omega
  obtain ⟨u, hu, w, hw, huw⟩ := Finset.one_lt_card.mp h3
  rw [Finset.mem_inter] at hu hw
  exact ⟨u, w, huw, hu.1, hw.1, hu.2, hw.2⟩

lemma triple_mem (h3 : IsThreeGraph H) {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h : Has3 H a b c) : ({a, b, c} : Finset V) ∈ H := by
  obtain ⟨f, hf, ha, hb, hc⟩ := h
  rw [← eq_triple (h3 f hf) hab hac hbc ha hb hc]; exact hf

section Rich

variable (hT : T4Free H)
include hT

/-- An edge through the apex and an outside vertex creates `T₄` in the apex link. -/
lemma core1 {a v1 v2 v3 z : V} (h1 : a ≠ v1) (h2 : a ≠ v2) (h3 : a ≠ v3) (h12 : v1 ≠ v2)
    (h13 : v1 ≠ v3) (h23 : v2 ≠ v3) (hza : z ≠ a) (hz1 : z ≠ v1) (hz2 : z ≠ v2)
    (hz3 : z ≠ v3) (_e12 : Has3 H a v1 v2) (e13 : Has3 H a v1 v3) (e23 : Has3 H a v2 v3)
    (ez : Has3 H a v1 z) : False :=
  hT a v2 v3 v1 z h2 h3 h1 hza.symm h23 h12.symm hz2.symm h13.symm hz3.symm hz1.symm e23
    e13.swap23 ez

/-- An edge through a non-apex pair and an outside vertex creates `T₄` in a vertex link. -/
lemma core2 {a v1 v2 v3 z : V} (h1 : a ≠ v1) (h2 : a ≠ v2) (h3 : a ≠ v3) (h12 : v1 ≠ v2)
    (h13 : v1 ≠ v3) (h23 : v2 ≠ v3) (hza : z ≠ a) (hz1 : z ≠ v1) (hz2 : z ≠ v2)
    (hz3 : z ≠ v3) (e12 : Has3 H a v1 v2) (e13 : Has3 H a v1 v3) (_e23 : Has3 H a v2 v3)
    (ez : Has3 H v1 v2 z) : False :=
  hT v1 v3 a v2 z h13 h1.symm h12 hz1.symm h3.symm h23.symm hz3.symm h2 hza.symm hz2.symm
    e13.swap12.swap23 e12.swap12 ez

/-- No pair of a rich quadruple lies in an edge with a vertex outside the quadruple. -/
lemma rich_no_ext {a b c d u w z : V} (hR : Rich H a b c d) (huw : u ≠ w)
    (hu : u = a ∨ u = b ∨ u = c ∨ u = d) (hw : w = a ∨ w = b ∨ w = c ∨ w = d)
    (hza : z ≠ a) (hzb : z ≠ b) (hzc : z ≠ c) (hzd : z ≠ d) (hz : Has3 H u w z) : False := by
  obtain ⟨hab, hac, had, hbc, hbd, hcd, eabc, eabd, eacd⟩ := hR
  rcases hu with rfl | rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl | rfl
  all_goals try exact (huw rfl).elim
  · exact core1 hT hab hac had hbc hbd hcd hza hzb hzc hzd eabc eabd eacd hz
  · exact core1 hT hac hab had hbc.symm hcd hbd hza hzc hzb hzd eabc.swap23 eacd eabd hz
  · exact core1 hT had hab hac hbd.symm hcd.symm hbc hza hzd hzb hzc eabd.swap23 eacd.swap23
      eabc hz
  · exact core1 hT hab hac had hbc hbd hcd hza hzb hzc hzd eabc eabd eacd hz.swap12
  · exact core2 hT hab hac had hbc hbd hcd hza hzb hzc hzd eabc eabd eacd hz
  · exact core2 hT hab had hac hbd hbc hcd.symm hza hzb hzd hzc eabd eabc eacd.swap23 hz
  · exact core1 hT hac hab had hbc.symm hcd hbd hza hzc hzb hzd eabc.swap23 eacd eabd
      hz.swap12
  · exact core2 hT hab hac had hbc hbd hcd hza hzb hzc hzd eabc eabd eacd hz.swap12
  · exact core2 hT hac had hab hcd hbc.symm hbd.symm hza hzc hzd hzb eacd eabc.swap23
      eabd.swap23 hz
  · exact core1 hT had hab hac hbd.symm hcd.symm hbc hza hzd hzb hzc eabd.swap23 eacd.swap23
      eabc hz.swap12
  · exact core2 hT hab had hac hbd hbc hcd.symm hza hzb hzd hzc eabd eabc eacd.swap23
      hz.swap12
  · exact core2 hT hac had hab hcd hbc.symm hbd.symm hza hzc hzd hzb eacd eabc.swap23
      eabd.swap23 hz.swap12

/-- An edge sharing a pair with a rich quadruple lies inside it. -/
lemma rich_subset {a b c d u w : V} (hR : Rich H a b c d) {f : Finset V} (hf : f ∈ H)
    (huw : u ≠ w) (hu : u ∈ f) (hw : w ∈ f) (huQ : u ∈ ({a, b, c, d} : Finset V))
    (hwQ : w ∈ ({a, b, c, d} : Finset V)) : f ⊆ {a, b, c, d} := by
  intro z hz
  by_contra hzQ
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hzQ huQ hwQ
  obtain ⟨hza, hzb, hzc, hzd⟩ := hzQ
  exact rich_no_ext hT hR huw huQ hwQ hza hzb hzc hzd ⟨f, hf, hu, hw, hz⟩

/-- Two rich quadruples containing a common edge are equal as vertex sets. -/
lemma rich_unique (h3 : IsThreeGraph H) {a b c d a' b' c' d' : V} (hR : Rich H a b c d)
    (hR' : Rich H a' b' c' d') {e : Finset V} (he : e ∈ H) (heQ : e ⊆ {a, b, c, d})
    (heQ' : e ⊆ {a', b', c', d'}) : ({a, b, c, d} : Finset V) = {a', b', c', d'} := by
  obtain ⟨hab, hac, had, hbc, hbd, hcd, eabc, eabd, eacd⟩ := id hR
  obtain ⟨hab', hac', had', hbc', hbd', hcd', -, -, -⟩ := id hR'
  have hQ := card_quad hab hac had hbc hbd hcd
  have hQ' := card_quad hab' hac' had' hbc' hbd' hcd'
  have key : ∀ f : Finset V, f ∈ H → f ⊆ {a, b, c, d} → f ⊆ {a', b', c', d'} := by
    intro f hf hfQ
    obtain ⟨u, w, huw, hue, hwe, huf, hwf⟩ :=
      shared_pair (h3 e he) (h3 f hf) hQ heQ hfQ
    exact rich_subset hT hR' hf huw huf hwf (heQ' hue) (heQ' hwe)
  have k1 := key _ (triple_mem h3 hab hac hbc eabc) (by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto)
  have k2 := key _ (triple_mem h3 hab had hbd eabd) (by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto)
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact k1 (by simp)
    · exact k1 (by simp)
    · exact k1 (by simp)
    · exact k2 (by simp)
  · rw [hQ, hQ']

/-- If two pairs `ab, ac` of an edge `abc` are heavy, then `abc` lies in a rich quadruple
with apex `a`. -/
lemma two_heavy (h3 : IsThreeGraph H) {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {e f1 f2 : Finset V} (he : e ∈ H) (hae : a ∈ e) (hbe : b ∈ e) (hce : c ∈ e)
    (hf1 : f1 ∈ H) (ha1 : a ∈ f1) (hb1 : b ∈ f1) (hne1 : f1 ≠ e)
    (hf2 : f2 ∈ H) (ha2 : a ∈ f2) (hc2 : c ∈ f2) (hne2 : f2 ≠ e) : ∃ x, Rich H a b c x := by
  have hE := eq_triple (h3 e he) hab hac hbc hae hbe hce
  have c2 : ({a, b} : Finset V).card = 2 := Finset.card_pair hab
  have c2' : ({a, c} : Finset V).card = 2 := Finset.card_pair hac
  obtain ⟨x, hx1, hxn⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := ({a, b} : Finset V)) (t := f1) (by rw [c2, h3 f1 hf1]; omega)
  obtain ⟨y, hy2, hyn⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := ({a, c} : Finset V)) (t := f2) (by rw [c2', h3 f2 hf2]; omega)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hxn hyn
  obtain ⟨hxa, hxb⟩ := hxn
  obtain ⟨hya, hyc⟩ := hyn
  have hxc : x ≠ c := by
    rintro rfl
    exact hne1 (by rw [hE, eq_triple (h3 f1 hf1) hab hac hbc ha1 hb1 hx1])
  have hyb : y ≠ b := by
    rintro rfl
    exact hne2 (by rw [hE, eq_triple (h3 f2 hf2) hab hac hbc ha2 hy2 hc2])
  by_cases hxy : x = y
  · subst hxy
    exact ⟨x, hab, hac, Ne.symm hxa, hbc, Ne.symm hxb, Ne.symm hxc, ⟨e, he, hae, hbe, hce⟩,
      ⟨f1, hf1, ha1, hb1, hx1⟩, ⟨f2, hf2, ha2, hc2, hy2⟩⟩
  · exact (hT a x b c y (Ne.symm hxa) hab hac (Ne.symm hya) hxb hxc hxy hbc (Ne.symm hyb)
      (Ne.symm hyc) ⟨f1, hf1, ha1, hx1, hb1⟩ ⟨e, he, hae, hbe, hce⟩
      ⟨f2, hf2, ha2, hc2, hy2⟩).elim

end Rich

section Coloring

variable [Nonempty V]

/-- A fixed choice of an element of each finite set (used to split a rich quadruple's six
pairs into two classes of three). -/
noncomputable def pickElt (Q : Finset V) : V := Classical.epsilon (fun x => x ∈ Q)

variable (H)

/-- The pair lies in a rich quadruple. -/
def RichPair (p : Sym2 V) : Prop :=
  ∃ Q : Finset V, (∃ a b c d, Rich H a b c d ∧ Q = {a, b, c, d}) ∧ PairIn p Q

/-- The pair lies in exactly one edge. -/
def UniqEdge (p : Sym2 V) : Prop := ∃ e ∈ H, PairIn p e ∧ ∀ f ∈ H, PairIn p f → f = e

open Classical in
/-- The pair coloring of the proof.  A pair in a rich quadruple `Q` gets the color `(Q, t)`,
where `t` records whether the pair contains the chosen vertex of `Q`; a pair lying in exactly
one edge `e` (and in no rich quadruple) gets the color `(e, false)`; every other pair gets its
own fresh color. -/
noncomputable def color (p : Sym2 V) : Sym2 V ⊕ (Finset V × Bool) :=
  if h : RichPair H p then Sum.inr (h.choose, decide (pickElt h.choose ∈ p))
  else if h' : UniqEdge H p then Sum.inr (h'.choose, false) else Sum.inl p

variable {H}

lemma color_inl {p q : Sym2 V} (h : color H p = Sum.inl q) : p = q := by
  unfold color at h
  split_ifs at h with h1 h2
  exact Sum.inl.inj h

lemma color_inr (h3 : IsThreeGraph H) {p : Sym2 V} {S : Finset V} {t : Bool}
    (h : color H p = Sum.inr (S, t)) :
    PairIn p S ∧ (S.card = 3 ∨
      ((∃ a b c d, Rich H a b c d ∧ S = {a, b, c, d}) ∧ (pickElt S ∈ p ↔ t = true))) := by
  unfold color at h
  split_ifs at h with h1 h2
  · obtain ⟨hS, ht⟩ := Prod.mk.inj (Sum.inr.inj h)
    obtain ⟨hR, hP⟩ := h1.choose_spec
    subst hS ht
    refine ⟨hP, Or.inr ⟨hR, ?_⟩⟩
    simp
  · obtain ⟨hS, ht⟩ := Prod.mk.inj (Sum.inr.inj h)
    obtain ⟨he, hP, -⟩ := h2.choose_spec
    subst hS ht
    exact ⟨hP, Or.inl (h3 _ he)⟩

lemma mem_three_pairs {x y z : V} {p : Sym2 V} (hp : ¬ p.IsDiag) (hP : PairIn p {x, y, z}) :
    p ∈ ({s(x, y), s(x, z), s(y, z)} : Finset (Sym2 V)) := by
  induction p using Sym2.ind with
  | _ u w =>
    simp only [Sym2.mk_isDiag_iff] at hp
    simp only [pairIn_mk, Finset.mem_insert, Finset.mem_singleton] at hP
    obtain ⟨hu, hw⟩ := hP
    simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]
    rcases hu with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl <;> simp_all

lemma quad_count_a {a b c d : V} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (t : Bool)
    (s : Finset (Sym2 V))
    (hs : ∀ p ∈ s, ¬ p.IsDiag ∧ PairIn p {a, b, c, d} ∧ (a ∈ p ↔ t = true)) : s.card ≤ 3 := by
  cases t
  · calc s.card ≤ ({s(b, c), s(b, d), s(c, d)} : Finset (Sym2 V)).card := by
          apply Finset.card_le_card
          intro p hp
          obtain ⟨hd, hP, ht⟩ := hs p hp
          simp only [Bool.false_eq_true, iff_false] at ht
          apply mem_three_pairs hd
          intro x hx
          have := hP x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
          rcases this with rfl | h | h | h
          · exact (ht hx).elim
          all_goals tauto
      _ ≤ 3 := Finset.card_le_three
  · calc s.card ≤ ({s(a, b), s(a, c), s(a, d)} : Finset (Sym2 V)).card := by
          apply Finset.card_le_card
          intro p hp
          obtain ⟨hd, hP, ht⟩ := hs p hp
          simp only [iff_true] at ht
          induction p using Sym2.ind with
          | _ u w =>
            simp only [Sym2.mk_isDiag_iff] at hd
            simp only [pairIn_mk, Finset.mem_insert, Finset.mem_singleton] at hP
            simp only [Sym2.mem_iff] at ht
            obtain ⟨hu, hw⟩ := hP
            simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]
            rcases hu with rfl | rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl | rfl <;>
              simp_all
      _ ≤ 3 := Finset.card_le_three

lemma quad_count {a b c d m : V} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c)
    (hbd : b ≠ d) (hcd : c ≠ d) (hm : m ∈ ({a, b, c, d} : Finset V)) (t : Bool)
    (s : Finset (Sym2 V))
    (hs : ∀ p ∈ s, ¬ p.IsDiag ∧ PairIn p {a, b, c, d} ∧ (m ∈ p ↔ t = true)) : s.card ≤ 3 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact quad_count_a hab hac had t s hs
  · have e : ({a, m, c, d} : Finset V) = {m, a, c, d} := by
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    exact quad_count_a (Ne.symm hab) hbc hbd t s (by rw [← e]; exact hs)
  · have e : ({a, b, m, d} : Finset V) = {m, a, b, d} := by
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    exact quad_count_a (Ne.symm hac) (Ne.symm hbc) hcd t s (by rw [← e]; exact hs)
  · have e : ({a, b, c, m} : Finset V) = {m, a, b, c} := by
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    exact quad_count_a (Ne.symm had) (Ne.symm hbd) (Ne.symm hcd) t s (by rw [← e]; exact hs)

theorem color_threeBounded (h3 : IsThreeGraph H) : ThreeBounded (color H) := by
  intro k s hs
  rcases k with q | ⟨S, t⟩
  · calc s.card ≤ ({q} : Finset (Sym2 V)).card := by
          apply Finset.card_le_card
          intro p hp
          rw [Finset.mem_singleton]
          exact color_inl (hs p hp).2
      _ ≤ 3 := by simp
  · have hp : ∀ p ∈ s, ¬ p.IsDiag ∧ PairIn p S ∧ (S.card = 3 ∨
        ((∃ a b c d, Rich H a b c d ∧ S = {a, b, c, d}) ∧ (pickElt S ∈ p ↔ t = true))) := by
      intro p hps
      exact ⟨(hs p hps).1, color_inr h3 (hs p hps).2⟩
    by_cases hS3 : S.card = 3
    · obtain ⟨x, y, z, -, -, -, rfl⟩ := Finset.card_eq_three.mp hS3
      calc s.card ≤ ({s(x, y), s(x, z), s(y, z)} : Finset (Sym2 V)).card := by
            apply Finset.card_le_card
            intro p hps
            exact mem_three_pairs (hp p hps).1 (hp p hps).2.1
        _ ≤ 3 := Finset.card_le_three
    · rcases s.eq_empty_or_nonempty with rfl | ⟨p0, hp0⟩
      · simp
      obtain ⟨-, -, h0⟩ := hp p0 hp0
      obtain ⟨⟨a, b, c, d, hR, rfl⟩, -⟩ := h0.resolve_left hS3
      obtain ⟨hab, hac, had, hbc, hbd, hcd, -⟩ := hR
      have hm : pickElt ({a, b, c, d} : Finset V) ∈ ({a, b, c, d} : Finset V) :=
        Classical.epsilon_spec (p := fun x => x ∈ ({a, b, c, d} : Finset V)) ⟨a, by simp⟩
      apply quad_count hab hac had hbc hbd hcd hm t s
      intro p hps
      obtain ⟨hd, hP, h⟩ := hp p hps
      exact ⟨hd, hP, (h.resolve_left hS3).2⟩

section Good

variable (hT : T4Free H)
include hT

lemma color_rich (h3 : IsThreeGraph H) {a b c d : V} (hR : Rich H a b c d) {e : Finset V}
    (he : e ∈ H) (heQ : e ⊆ {a, b, c, d}) {u w : V} (huw : u ≠ w) (hu : u ∈ e) (hw : w ∈ e) :
    color H s(u, w) =
      Sum.inr (({a, b, c, d} : Finset V),
        decide (pickElt ({a, b, c, d} : Finset V) ∈ s(u, w))) := by
  have hRP : RichPair H s(u, w) := ⟨_, ⟨a, b, c, d, hR, rfl⟩, by simp [heQ hu, heQ hw]⟩
  obtain ⟨⟨a', b', c', d', hR', hQ'⟩, hPQ'⟩ := hRP.choose_spec
  have hsub : e ⊆ hRP.choose := by
    rw [pairIn_mk] at hPQ'
    rw [hQ'] at hPQ' ⊢
    exact rich_subset hT hR' he huw hu hw hPQ'.1 hPQ'.2
  have hEq : hRP.choose = ({a, b, c, d} : Finset V) := by
    rw [hQ'] at hsub ⊢
    exact (rich_unique hT h3 hR hR' he heQ hsub).symm
  unfold color
  split_ifs
  rw [hEq]

lemma color_uniq {p : Sym2 V} (hRP : ¬ RichPair H p) {e : Finset V} (he : e ∈ H)
    (hpe : PairIn p e) (hu : ∀ f ∈ H, PairIn p f → f = e) : color H p = Sum.inr (e, false) := by
  have hU : UniqEdge H p := ⟨e, he, hpe, hu⟩
  obtain ⟨-, -, hu'⟩ := hU.choose_spec
  unfold color
  split_ifs
  rw [← hu' e he hpe]

theorem color_good (h3 : IsThreeGraph H) :
    ∀ e ∈ H, ∃ x y z : V, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ e = {x, y, z} ∧
      color H s(x, y) = color H s(x, z) := by
  intro e he
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp (h3 e he)
  have e1 : ({x, y, z} : Finset V) = {y, x, z} := by
    ext v; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have e2 : ({x, y, z} : Finset V) = {z, x, y} := by
    ext v; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have sw1 : s(y, x) = s(x, y) := Sym2.eq_swap
  have sw2 : s(z, x) = s(x, z) := Sym2.eq_swap
  have sw3 : s(z, y) = s(y, z) := Sym2.eq_swap
  by_cases hr : ∃ a b c d, Rich H a b c d ∧ ({x, y, z} : Finset V) ⊆ {a, b, c, d}
  · obtain ⟨a, b, c, d, hR, hsub⟩ := hr
    have cxy := color_rich hT h3 hR he hsub hxy (by simp) (by simp)
    have cxz := color_rich hT h3 hR he hsub hxz (by simp) (by simp)
    have cyz := color_rich hT h3 hR he hsub hyz (by simp) (by simp)
    by_cases hmx : pickElt ({a, b, c, d} : Finset V) = x
    · refine ⟨x, y, z, hxy, hxz, hyz, rfl, ?_⟩
      rw [cxy, cxz]; simp [hmx]
    by_cases hmy : pickElt ({a, b, c, d} : Finset V) = y
    · refine ⟨y, x, z, Ne.symm hxy, hyz, hxz, e1, ?_⟩
      rw [sw1, cxy, cyz]; simp [hmy]
    by_cases hmz : pickElt ({a, b, c, d} : Finset V) = z
    · refine ⟨z, x, y, Ne.symm hxz, Ne.symm hyz, hxy, e2, ?_⟩
      rw [sw2, sw3, cxz, cyz]; simp [hmz]
    · refine ⟨x, y, z, hxy, hxz, hyz, rfl, ?_⟩
      rw [cxy, cxz]; simp [Sym2.mem_iff, hmx, hmy, hmz]
  · have hnr : ∀ u w : V, u ≠ w → u ∈ ({x, y, z} : Finset V) → w ∈ ({x, y, z} : Finset V) →
        ¬ RichPair H s(u, w) := by
      rintro u w huw hu hw ⟨Q, ⟨a, b, c, d, hR, rfl⟩, hPQ⟩
      rw [pairIn_mk] at hPQ
      exact hr ⟨a, b, c, d, hR, rich_subset hT hR he huw hu hw hPQ.1 hPQ.2⟩
    have heavy : ∀ u w : V, ¬ (∀ f ∈ H, PairIn s(u, w) f → f = {x, y, z}) →
        ∃ f ∈ H, u ∈ f ∧ w ∈ f ∧ f ≠ {x, y, z} := by
      intro u w h
      push Not at h
      obtain ⟨f, hf, hP, hne⟩ := h
      rw [pairIn_mk] at hP
      exact ⟨f, hf, hP.1, hP.2, hne⟩
    have cU : ∀ u w : V, u ≠ w → u ∈ ({x, y, z} : Finset V) → w ∈ ({x, y, z} : Finset V) →
        (∀ f ∈ H, PairIn s(u, w) f → f = {x, y, z}) →
        color H s(u, w) = Sum.inr (({x, y, z} : Finset V), false) := by
      intro u w huw hu hw hU
      exact color_uniq hT (hnr u w huw hu hw) he (by simp [hu, hw]) hU
    have contra : ∀ a b c : V, a ≠ b → a ≠ c → b ≠ c → a ∈ ({x, y, z} : Finset V) →
        b ∈ ({x, y, z} : Finset V) → c ∈ ({x, y, z} : Finset V) →
        ¬ (∀ f ∈ H, PairIn s(a, b) f → f = {x, y, z}) →
        ¬ (∀ f ∈ H, PairIn s(a, c) f → f = {x, y, z}) → False := by
      intro a b c hab hac hbc ha hb hc h1 h2
      obtain ⟨f1, hf1, ha1, hb1, hne1⟩ := heavy a b h1
      obtain ⟨f2, hf2, ha2, hc2, hne2⟩ := heavy a c h2
      obtain ⟨w, hR⟩ := two_heavy hT h3 hab hac hbc he ha hb hc hf1 ha1 hb1 hne1 hf2 ha2 hc2
        hne2
      apply hr ⟨a, b, c, w, hR, ?_⟩
      have hE := eq_triple (h3 _ he) hab hac hbc ha hb hc
      rw [hE]
      intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢; tauto
    have mx : x ∈ ({x, y, z} : Finset V) := by simp
    have my : y ∈ ({x, y, z} : Finset V) := by simp
    have mz : z ∈ ({x, y, z} : Finset V) := by simp
    by_cases h1 : ∀ f ∈ H, PairIn s(x, y) f → f = {x, y, z}
    · by_cases h2 : ∀ f ∈ H, PairIn s(x, z) f → f = {x, y, z}
      · exact ⟨x, y, z, hxy, hxz, hyz, rfl, by rw [cU x y hxy mx my h1, cU x z hxz mx mz h2]⟩
      · by_cases h3' : ∀ f ∈ H, PairIn s(y, z) f → f = {x, y, z}
        · refine ⟨y, x, z, Ne.symm hxy, hyz, hxz, e1, ?_⟩
          rw [sw1, cU x y hxy mx my h1, cU y z hyz my mz h3']
        · exact (contra z x y (Ne.symm hxz) (Ne.symm hyz) hxy mz mx my
            (by rwa [sw2]) (by rwa [sw3])).elim
    · by_cases h2 : ∀ f ∈ H, PairIn s(x, z) f → f = {x, y, z}
      · by_cases h3' : ∀ f ∈ H, PairIn s(y, z) f → f = {x, y, z}
        · refine ⟨z, x, y, Ne.symm hxz, Ne.symm hyz, hxy, e2, ?_⟩
          rw [sw2, sw3, cU x z hxz mx mz h2, cU y z hyz my mz h3']
        · exact (contra y x z (Ne.symm hxy) hyz hxz my mx mz (by rwa [sw1]) h3').elim
      · exact (contra x y z hxy hxz hyz mx my mz h1 h2).elim

end Good

end Coloring

end Core

section Main

variable {V : Type u} [DecidableEq V]

/-- **Pair-coloring lemma (ZFC).** Every `T₄`-free 3-graph `H` on an arbitrary vertex type
admits a coloring of `[V]²` in which every color is used on at most three pairs and every edge
`{x, y, z}` of `H` has two equally colored pairs `xy, xz`. -/
theorem pair_coloring_lemma (H : Set (Finset V)) (h3 : IsThreeGraph H)
    (hT : ¬ ContainsT4 H) :
    ∃ c : Sym2 V → Sym2 V ⊕ (Finset V × Bool), ThreeBounded c ∧
      ∀ e ∈ H, ∃ x y z : V, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ e = {x, y, z} ∧ c s(x, y) = c s(x, z) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · refine ⟨Sum.inl, ?_, ?_⟩
    · intro k s _
      have : s = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro p
        induction p using Sym2.ind with
        | _ x _ => exact (hV.false x).elim
      simp [this]
    · intro e he
      have := h3 e he
      rw [Finset.eq_empty_of_isEmpty e] at this
      simp at this
  · exact ⟨color H, color_threeBounded h3, color_good (t4Free_of h3 hT) h3⟩

/-- A rainbow set for a coloring from the lemma is independent. -/
theorem independent_of_rainbow {κ : Type v} {H : Set (Finset V)} {c : Sym2 V → κ}
    (hc : ∀ e ∈ H, ∃ x y z : V, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ e = {x, y, z} ∧ c s(x, y) = c s(x, z))
    {S : Set V} (hS : Rainbow c S) : Independent H S := by
  intro e he hsub
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl, hcol⟩ := hc e he
  have hx : x ∈ S := hsub (by simp)
  have hy : y ∈ S := hsub (by simp)
  have hz : z ∈ S := hsub (by simp)
  have := hS s(x, y) s(x, z) (by simpa using hxy) (by simpa using hxz)
    (by intro v hv; rw [Sym2.mem_iff] at hv; rcases hv with rfl | rfl <;> assumption)
    (by intro v hv; rw [Sym2.mem_iff] at hv; rcases hv with rfl | rfl <;> assumption) hcol
  exact hyz (Sym2.congr_right.mp this)

/-- A three-bounded coloring is finite-to-one; hence `R` implies its three-bounded case. -/
theorem finiteToOne_of_threeBounded {κ : Type v} {c : Sym2 V → κ} (hc : ThreeBounded c) :
    FiniteToOne c := by
  intro k
  by_contra hinf
  obtain ⟨t, ht, htc⟩ := Set.Infinite.exists_subset_card_eq hinf 4
  have := hc k t (fun p hp => ht hp)
  omega

/-- `ThreeBounded` agrees with the formulation "every color class of pairs has at most three
elements" via `Set.encard`. -/
theorem threeBounded_iff_encard {κ : Type v} (c : Sym2 V → κ) :
    ThreeBounded c ↔ ∀ k : κ, {p : Sym2 V | ¬ p.IsDiag ∧ c p = k}.encard ≤ 3 := by
  constructor
  · intro hc k
    have hfin := finiteToOne_of_threeBounded hc k
    rw [hfin.encard_eq_coe_toFinset_card]
    have := hc k hfin.toFinset (fun p hp => by simpa using hp)
    exact_mod_cast this
  · intro hc k s hs
    have hsub : (s : Set (Sym2 V)) ⊆ {p : Sym2 V | ¬ p.IsDiag ∧ c p = k} := fun p hp => hs p hp
    have h1 := (Set.encard_le_encard hsub).trans (hc k)
    rw [Set.encard_coe_eq_coe_finsetCard] at h1
    exact_mod_cast h1

theorem rainbowR3_of_rainbowR {W : Type u} (hR : RainbowR W) : RainbowR3 W := by
  classical
  exact fun κ c hc => hR κ c (finiteToOne_of_threeBounded hc)

/-- Under the three-bounded rainbow partition hypothesis on `W`, every `T₄`-free 3-graph on `W`
is countably colorable. -/
theorem countablyColorable_of_rainbowR3 {W : Type u} [DecidableEq W] (hR : RainbowR3 W)
    (H : Set (Finset W)) (h3 : IsThreeGraph H) (hT : ¬ ContainsT4 H) : CountablyColorable H := by
  obtain ⟨c, hb, hc⟩ := pair_coloring_lemma H h3 hT
  obtain ⟨f, hf⟩ := hR _ c hb
  exact ⟨f, fun n => independent_of_rainbow hc (hf n)⟩

/-- On a vertex type of cardinality `ℵ₁`, the three-bounded rainbow hypothesis gives the
positive arrow: every 3-graph contains `T₄` or has an independent set of size `ℵ₁`. -/
theorem arrow_T4_of_rainbowR3 {W : Type u} [DecidableEq W] (hW : #W = ℵ_ 1)
    (hR : RainbowR3 W) (H : Set (Finset W)) (h3 : IsThreeGraph H) :
    ContainsT4 H ∨ ∃ S : Set W, #S = ℵ_ 1 ∧ Independent H S := by
  by_cases hT : ContainsT4 H
  · exact Or.inl hT
  right
  obtain ⟨f, hf⟩ := countablyColorable_of_rainbowR3 hR H h3 hT
  have hex : ∃ n : ℕ, ¬ (f ⁻¹' {n}).Countable := by
    by_contra hall
    push Not at hall
    have hU : (Set.univ : Set W).Countable := by
      have : (Set.univ : Set W) = ⋃ n : ℕ, f ⁻¹' {n} := by
        ext x; simp
      rw [this]
      exact Set.countable_iUnion hall
    have : #W ≤ ℵ₀ := Cardinal.mk_le_aleph0_iff.mpr (Set.countable_univ_iff.mp hU)
    rw [hW] at this
    exact absurd Cardinal.aleph0_lt_aleph_one (not_lt.mpr this)
  obtain ⟨n, hn⟩ := hex
  refine ⟨f ⁻¹' {n}, le_antisymm ?_ ?_, hf n⟩
  · exact hW ▸ Cardinal.mk_set_le _
  · have hlt : ℵ₀ < #(f ⁻¹' {n} : Set W) := by
      rw [← not_le, Cardinal.le_aleph0_iff_set_countable]; exact hn
    rw [← Cardinal.succ_aleph0]
    exact Order.succ_le_of_lt hlt

theorem mk_omega1 : #Omega1 = ℵ_ 1 := by
  rw [Cardinal.mk_toType, Cardinal.card_ord]

/-- **Consistency direction (conditional form).** If every three-bounded coloring of
`[ω₁]²` admits a partition of `ω₁` into countably many rainbow sets, then
`ℵ₁ → (ℵ₁, T₄)³`. -/
theorem aleph1_arrow_T4_of_rainbowR3 (hR : RainbowR3 Omega1) : Aleph1ArrowT4 :=
  fun H h3 => arrow_T4_of_rainbowR3 mk_omega1 hR H h3

/-- The same conclusion from the full finite-to-one rainbow statement `R`. -/
theorem aleph1_arrow_T4_of_rainbowR (hR : RainbowR Omega1) : Aleph1ArrowT4 :=
  aleph1_arrow_T4_of_rainbowR3 (rainbowR3_of_rainbowR hR)

/-- Under `R` on `ω₁`, every `T₄`-free 3-graph on `ω₁` is countably colorable. -/
theorem omega1_countablyColorable_of_rainbowR (hR : RainbowR Omega1) (H : Set (Finset Omega1))
    (h3 : IsThreeGraph H) (hT : ¬ ContainsT4 H) : CountablyColorable H :=
  countablyColorable_of_rainbowR3 (rainbowR3_of_rainbowR hR) H h3 hT

end Main

end EGHLinkPathPartition
