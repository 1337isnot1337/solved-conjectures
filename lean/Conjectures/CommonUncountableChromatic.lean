import Conjectures.EGHShelahGraphAvoidance
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Rat.Encodable
import Mathlib.Logic.Equiv.Finset
import Mathlib.Order.PiLex
import Mathlib.Order.Preorder.Chain

/-!
# Uncountably chromatic graphs on `ω₁` without a common uncountably chromatic subgraph

This file formalizes `results/common-uncountable-chromatic-subgraphs/PROOF.md`: there is a graph
`G` on `ω₁` such that `G`, its complement `Gᶜ` and the product `G × Gᶜ` have chromatic number `ℵ₁`,
while every common subgraph of `G` and `Gᶜ` has countable chromatic number. This answers
Problems 4.2 and 4.3 of D. T. Soukup's 2015 list in ZFC.

* `Omega1`, from the module `EGHShelahGraphAvoidance`, is the canonical well-order of type `ω₁`.
* `chromaticCardinal G` is the least cardinality of a set of colours of a proper colouring.
* `product G H` is the product in which both coordinates have to be adjacent.
* `F ⊑ G` is Mathlib's `SimpleGraph.IsContained`: there is an injective homomorphism `F → G`, so
  `F` is isomorphic to a subgraph of `G`, not necessarily an induced one.
* `IsCountryman C`: the linear order `C` is uncountable and `C × C` is a union of countably many
  chains in the coordinatewise order.
* `orderGraph φ`, for a map `φ` from `ω₁` to a linear order, joins two countable ordinals if `φ`
  orders them in the same way as the usual order.

The existence of a Countryman line, a theorem of Shelah that the written proof cites, is proved
here (`exists_countryman_order`). The construction takes a coherent sequence of finite-to-one
functions `e α : α → ω` for `α < ω₁` and orders these functions lexicographically, as in
Todorcevic's book *Walks on ordinals and their characteristics*.
-/

namespace CommonUncountableChromatic

open Cardinal Set SimpleGraph EGHShelahGraphAvoidance

universe u v

/-! ## Definitions -/

/-- The chromatic number as a cardinal: the least cardinality of a set of colours that admits a
proper colouring. -/
noncomputable def chromaticCardinal {V : Type u} (G : SimpleGraph V) : Cardinal.{u} :=
  sInf {κ | ∃ C : Type u, #C = κ ∧ Nonempty (G.Coloring C)}

/-- The product of two graphs: `(x, y)` and `(x', y')` are adjacent if `x x'` is an edge of `G` and
`y y'` is an edge of `H`. -/
def product {V : Type u} {W : Type v} (G : SimpleGraph V) (H : SimpleGraph W) :
    SimpleGraph (V × W) where
  Adj p q := G.Adj p.1 q.1 ∧ H.Adj p.2 q.2
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

/-- A Countryman line: an uncountable linear order whose square is a union of countably many chains
in the coordinatewise order. -/
def IsCountryman (C : Type u) [LinearOrder C] : Prop :=
  Uncountable C ∧ ∃ K : ℕ → Set (C × C), (∀ k, IsChain (· ≤ ·) (K k)) ∧ ⋃ k, K k = Set.univ

/-- No sequence of length `ω₁` in `C` is strictly increasing, and none is strictly decreasing. -/
def NoMonotoneSeq (C : Type u) [LinearOrder C] : Prop :=
  (∀ z : Omega1 → C, ¬ StrictMono z) ∧ ∀ z : Omega1 → C, ¬ StrictAnti z

/-- The graph on `ω₁` that joins two ordinals if `φ` orders them in the same way as the usual
order. -/
def orderGraph {C : Type u} [LinearOrder C] (φ : Omega1 → C) : SimpleGraph Omega1 where
  Adj x y := (x < y ∧ φ x < φ y) ∨ (y < x ∧ φ y < φ x)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h.elim (fun h => h.1.ne rfl) (fun h => h.1.ne rfl)⟩

/-! ## Chromatic numbers -/

section Chromatic

variable {V : Type u} {W : Type v}

theorem chromaticCardinal_le {G : SimpleGraph V} {C : Type u} (c : G.Coloring C) :
    chromaticCardinal G ≤ #C :=
  csInf_le' ⟨C, rfl, ⟨c⟩⟩

theorem exists_coloring (G : SimpleGraph V) :
    ∃ C : Type u, #C = chromaticCardinal G ∧ Nonempty (G.Coloring C) :=
  csInf_mem (s := {κ | ∃ C : Type u, #C = κ ∧ Nonempty (G.Coloring C)})
    ⟨#V, V, rfl, ⟨G.selfColoring⟩⟩

/-- A graph has countable chromatic number if and only if it has a proper colouring by natural
numbers. -/
theorem chromaticCardinal_le_aleph0_iff {G : SimpleGraph V} :
    chromaticCardinal G ≤ ℵ₀ ↔ Nonempty (G.Coloring ℕ) := by
  constructor
  · intro h
    obtain ⟨C, hC, ⟨c⟩⟩ := exists_coloring G
    have : Countable C := mk_le_aleph0_iff.1 (hC ▸ h)
    obtain ⟨f, hf⟩ := exists_injective_nat C
    exact ⟨Coloring.mk (fun x => f (c x)) fun h => hf.ne (c.valid h)⟩
  · rintro ⟨c⟩
    have c' : G.Coloring (ULift.{u} ℕ) :=
      Coloring.mk (fun x => ULift.up (c x)) fun h h' => c.valid h (ULift.up_injective h')
    exact (chromaticCardinal_le c').trans (by simp)

theorem chromaticCardinal_eq_aleph_one {V : Type} {G : SimpleGraph V} (c : G.Coloring Omega1)
    (h : ¬ Nonempty (G.Coloring ℕ)) : chromaticCardinal G = ℵ₁ := by
  refine le_antisymm ((chromaticCardinal_le c).trans mk_omega1.le) ?_
  rw [aleph_one_le_iff, ← not_le, chromaticCardinal_le_aleph0_iff]
  exact h

/-- If a product is countably chromatic, then so is every common subgraph of the two factors. -/
theorem common_subgraph_countable_of_product {X : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (h : chromaticCardinal (product G H) ≤ ℵ₀) {F : SimpleGraph X} (hG : F ⊑ G) (hH : F ⊑ H) :
    chromaticCardinal F ≤ ℵ₀ := by
  rw [chromaticCardinal_le_aleph0_iff] at h ⊢
  obtain ⟨c⟩ := h
  obtain ⟨a⟩ := hG
  obtain ⟨b⟩ := hH
  exact ⟨Coloring.mk (fun x => c (a x, b x)) fun h =>
    c.valid (show (product G H).Adj _ _ from ⟨a.toHom.map_adj h, b.toHom.map_adj h⟩)⟩

end Chromatic

/-! ## Sequences of length `ω₁` -/

instance : Uncountable Omega1 := by
  rw [← not_countable_iff, ← mk_le_aleph0_iff, mk_omega1, not_le]
  exact aleph0_lt_aleph_one

theorem exists_gt_of_uncountable {S : Set Omega1} (hS : ¬ S.Countable) (x : Omega1) :
    ∃ y ∈ S, x < y := by
  by_contra! h
  exact hS ((countable_Iic x).mono h)

/-- The recursion behind all sequences of length `ω₁` in this file: choose members of a family of
pairs `lo t, hi t` such that each one starts above all earlier ones. -/
theorem exists_separated {T : Type*} (lo hi : T → Omega1) (h : ∀ x, ∃ t, x < lo t) :
    ∃ t : Omega1 → T, ∀ ξ η, ξ < η → hi (t ξ) < lo (t η) := by
  have h' (η : Omega1) (r : ∀ ξ, ξ < η → T) : ∃ t, ∀ ξ (hξ : ξ < η), hi (r ξ hξ) < lo t := by
    have : Countable (Iio η) := countable_Iio η
    obtain ⟨b, hb⟩ := exists_upper (range fun ξ : Iio η => hi (r ξ.1 ξ.2)) (countable_range _)
    obtain ⟨t, ht⟩ := h b
    exact ⟨t, fun ξ hξ => (hb _ ⟨⟨ξ, hξ⟩, rfl⟩).trans ht⟩
  choose f hf using h'
  let t : Omega1 → T := (wellFounded_lt (α := Omega1)).fix f
  have ht η : t η = f η fun ξ _ => t ξ := WellFounded.fix_eq _ _ _
  refine ⟨t, fun ξ η hξ => ?_⟩
  rw [ht η]
  exact hf η (fun ξ _ => t ξ) ξ hξ

/-- An uncountable set of countable ordinals has an increasing sequence of length `ω₁`. -/
theorem exists_strictMono_mem {S : Set Omega1} (hS : ¬ S.Countable) :
    ∃ z : Omega1 → Omega1, StrictMono z ∧ ∀ ξ, z ξ ∈ S := by
  obtain ⟨t, ht⟩ := exists_separated (T := S) (fun t => t.1) (fun t => t.1) fun x => by
    obtain ⟨y, hy, hxy⟩ := exists_gt_of_uncountable hS x
    exact ⟨⟨y, hy⟩, hxy⟩
  exact ⟨fun ξ => t ξ, fun ξ η h => ht ξ η h, fun ξ => (t ξ).2⟩

/-- A colouring of `ω₁` by countably many colours has an uncountable colour class. -/
theorem exists_uncountable_fiber {J : Type*} [Countable J] (f : Omega1 → J) :
    ∃ j, ¬ {x | f x = j}.Countable := by
  by_contra! h
  refine not_countable_univ (α := Omega1) ((countable_iUnion h).mono fun x _ => ?_)
  exact mem_iUnion.2 ⟨f x, rfl⟩

/-! ## The Lemma: a Countryman line has no monotone sequence of length `ω₁` -/

section Countryman

variable {C : Type u} [LinearOrder C]

theorem IsCountryman.dual (h : IsCountryman C) : IsCountryman Cᵒᵈ := by
  obtain ⟨hu, K, hK, hc⟩ := h
  exact ⟨hu, K, fun k => (hK k).symm, hc⟩

theorem IsCountryman.not_strictMono (h : IsCountryman C) (z : Omega1 → C) : ¬ StrictMono z := by
  intro hz
  obtain ⟨-, K, hK, hc⟩ := h
  have hcov (p : C × C) : ∃ k, p ∈ K k := mem_iUnion.1 (hc ▸ mem_univ p)
  choose κ hκ using hcov
  choose k hk using fun ξ => exists_uncountable_fiber fun η => κ (z ξ, z η)
  obtain ⟨j, hj⟩ := exists_uncountable_fiber k
  obtain ⟨ξ, hξ, -⟩ := exists_gt_of_uncountable hj (Classical.arbitrary _)
  obtain ⟨ξ', hξ', hlt⟩ := exists_gt_of_uncountable hj ξ
  obtain ⟨η', hη', -⟩ := exists_gt_of_uncountable (hk ξ') ξ'
  obtain ⟨η, hη, hη'η⟩ := exists_gt_of_uncountable (hk ξ) η'
  have h1 : (z ξ, z η) ∈ K j := by
    have := hκ (z ξ, z η)
    rwa [show κ (z ξ, z η) = j from Eq.trans hη hξ] at this
  have h2 : (z ξ', z η') ∈ K j := by
    have := hκ (z ξ', z η')
    rwa [show κ (z ξ', z η') = j from Eq.trans hη' hξ'] at this
  rcases (hK j).total h1 h2 with h | h
  · exact (hz hη'η).not_ge h.2
  · exact (hz hlt).not_ge h.1

/-- **Lemma.** A Countryman line has no strictly increasing and no strictly decreasing sequence of
length `ω₁`. -/
theorem IsCountryman.noMonotoneSeq (h : IsCountryman C) : NoMonotoneSeq C :=
  ⟨h.not_strictMono, fun z hz => h.dual.not_strictMono (fun ξ => OrderDual.toDual (z ξ))
    fun _ _ hlt => hz hlt⟩

/-- An uncountable suborder of a Countryman line is a Countryman line. -/
theorem IsCountryman.of_orderEmbedding {D : Type v} [LinearOrder D] [Uncountable D]
    (h : IsCountryman C) (f : D ↪o C) : IsCountryman D := by
  obtain ⟨-, K, hK, hc⟩ := h
  refine ⟨inferInstance, fun k => {p | (f p.1, f p.2) ∈ K k}, fun k p hp q hq _ => ?_, ?_⟩
  · rcases (hK k).total hp hq with h | h
    · exact .inl ⟨f.le_iff_le.1 h.1, f.le_iff_le.1 h.2⟩
    · exact .inr ⟨f.le_iff_le.1 h.1, f.le_iff_le.1 h.2⟩
  · refine eq_univ_of_forall fun p => ?_
    obtain ⟨k, hk⟩ := mem_iUnion.1 (hc ▸ mem_univ (f p.1, f p.2))
    exact mem_iUnion.2 ⟨k, hk⟩

end Countryman

/-! ## Part (1): cliques and independent sets are countable -/

section Graph

variable {C : Type u} [LinearOrder C] {φ : Omega1 → C}

theorem compl_orderGraph_adj (hφ : φ.Injective) {x y : Omega1} :
    (orderGraph φ)ᶜ.Adj x y ↔ (x < y ∧ φ y < φ x) ∨ (y < x ∧ φ x < φ y) := by
  rw [compl_adj]
  change x ≠ y ∧ ¬ ((x < y ∧ φ x < φ y) ∨ (y < x ∧ φ y < φ x)) ↔ _
  rcases lt_trichotomy x y with h | h | h
  · rcases lt_or_gt_of_ne (hφ.ne h.ne) with h' | h' <;> simp [h, h', h.ne, h.not_gt, h'.not_gt]
  · simp [h]
  · rcases lt_or_gt_of_ne (hφ.ne h.ne) with h' | h' <;> simp [h, h', h.ne', h.not_gt, h'.not_gt]

/-- Every clique of the graph is countable. -/
theorem countable_of_clique (hC : NoMonotoneSeq C) {S : Set Omega1}
    (hS : ∀ x ∈ S, ∀ y ∈ S, x < y → φ x < φ y) : S.Countable := by
  by_contra h
  obtain ⟨z, hz, hzS⟩ := exists_strictMono_mem h
  exact hC.1 (fun ξ => φ (z ξ)) fun ξ η hlt => hS _ (hzS ξ) _ (hzS η) (hz hlt)

/-- Every independent set of the graph is countable. -/
theorem countable_of_indep (hC : NoMonotoneSeq C) {S : Set Omega1}
    (hS : ∀ x ∈ S, ∀ y ∈ S, x < y → φ y < φ x) : S.Countable := by
  by_contra h
  obtain ⟨z, hz, hzS⟩ := exists_strictMono_mem h
  exact hC.2 (fun ξ => φ (z ξ)) fun ξ η hlt => hS _ (hzS ξ) _ (hzS η) (hz hlt)

/-- Part (1) for `G`. It uses only that there is no monotone sequence of length `ω₁`. -/
theorem chromaticCardinal_orderGraph (hC : NoMonotoneSeq C) (hφ : φ.Injective) :
    chromaticCardinal (orderGraph φ) = ℵ₁ := by
  refine chromaticCardinal_eq_aleph_one (selfColoring _) fun ⟨c⟩ => ?_
  obtain ⟨n, hn⟩ := exists_uncountable_fiber c
  refine hn (countable_of_indep (φ := φ) hC fun x hx y hy hlt => ?_)
  refine (lt_or_gt_of_ne (hφ.ne hlt.ne)).resolve_left fun h => ?_
  exact c.valid (show (orderGraph φ).Adj x y from .inl ⟨hlt, h⟩) (Eq.trans hx (Eq.symm hy))

/-- Part (1) for the complement of `G`. -/
theorem chromaticCardinal_compl_orderGraph (hC : NoMonotoneSeq C) (hφ : φ.Injective) :
    chromaticCardinal (orderGraph φ)ᶜ = ℵ₁ := by
  refine chromaticCardinal_eq_aleph_one (selfColoring _) fun ⟨c⟩ => ?_
  obtain ⟨n, hn⟩ := exists_uncountable_fiber c
  refine hn (countable_of_clique (φ := φ) hC fun x hx y hy hlt => ?_)
  refine (lt_or_gt_of_ne (hφ.ne hlt.ne)).resolve_right fun h => ?_
  exact c.valid ((compl_orderGraph_adj hφ).2 (.inl ⟨hlt, h⟩)) (Eq.trans hx (Eq.symm hy))

/-! ## Part (3): the product with the complement -/

/-- Part (3). It uses only that there is no monotone sequence of length `ω₁`. -/
theorem chromaticCardinal_product (hC : NoMonotoneSeq C) (hφ : φ.Injective) :
    chromaticCardinal (product (orderGraph φ) (orderGraph φ)ᶜ) = ℵ₁ := by
  refine chromaticCardinal_eq_aleph_one
    (Coloring.mk Prod.fst fun h => h.1.ne) fun ⟨c⟩ => ?_
  choose n hn using fun y => exists_uncountable_fiber fun x => c (x, y)
  obtain ⟨m, hm⟩ := exists_uncountable_fiber n
  refine hm (countable_of_clique (φ := φ) hC fun y hy y' hy' hlt => ?_)
  refine (lt_or_gt_of_ne (hφ.ne hlt.ne)).resolve_right fun hφlt => ?_
  have hyy' : (orderGraph φ)ᶜ.Adj y y' := (compl_orderGraph_adj hφ).2 (.inl ⟨hlt, hφlt⟩)
  -- The orders disagree on every pair with one point in each of the two colour classes.
  have key (x x' : Omega1) (hx : c (x, y) = n y) (hx' : c (x', y') = n y') :
      ¬ (orderGraph φ).Adj x x' := fun hadj =>
    c.valid (show (product (orderGraph φ) (orderGraph φ)ᶜ).Adj (x, y) (x', y') from ⟨hadj, hyy'⟩)
      (hx.trans ((Eq.trans hy (Eq.symm hy')).trans hx'.symm))
  have dis {a b : Omega1} (hab : a < b) (h : ¬ (orderGraph φ).Adj a b) : φ b < φ a :=
    (lt_or_gt_of_ne (hφ.ne hab.ne)).resolve_left fun h' => h (.inl ⟨hab, h'⟩)
  -- An alternating sequence, taken two terms at a time.
  let T := {p : Omega1 × Omega1 // c (p.1, y) = n y ∧ c (p.2, y') = n y' ∧ p.1 < p.2}
  obtain ⟨t, ht⟩ := exists_separated (T := T) (fun t => t.1.1) (fun t => t.1.2) fun x => by
    obtain ⟨a, ha, hxa⟩ := exists_gt_of_uncountable (hn y) x
    obtain ⟨b, hb, hab⟩ := exists_gt_of_uncountable (hn y') a
    exact ⟨⟨(a, b), ha, hb, hab⟩, hxa⟩
  refine hC.2 (fun ξ => φ (t ξ).1.1) fun ξ η hξη => ?_
  obtain ⟨h1, h2, h3⟩ := (t ξ).2
  refine (dis (ht ξ η hξη) fun h => ?_).trans (dis h3 (key _ _ h1 h2))
  exact key _ _ (t η).2.1 h2 h.symm

/-! ## Part (2): common subgraphs -/

/-- Closing off: there are arbitrarily large `δ` such that `a v < δ` if and only if `b v < δ`. -/
theorem exists_closed_point {V : Type v} {a b : V → Omega1} (ha : a.Injective) (hb : b.Injective)
    (x : Omega1) : ∃ δ, x < δ ∧ ∀ v, a v < δ ↔ b v < δ := by
  have step (y : Omega1) : ∃ y', y < y' ∧ ∀ v, a v ≤ y ∨ b v ≤ y → a v < y' ∧ b v < y' := by
    have hc : {v | a v ≤ y ∨ b v ≤ y}.Countable :=
      ((countable_Iic y).preimage ha).union ((countable_Iic y).preimage hb)
    obtain ⟨y', hy'⟩ := exists_upper (insert y ((a '' _) ∪ (b '' _)))
      (((hc.image a).union (hc.image b)).insert y)
    exact ⟨y', hy' _ (mem_insert _ _), fun v hv =>
      ⟨hy' _ (.inr (.inl ⟨v, hv, rfl⟩)), hy' _ (.inr (.inr ⟨v, hv, rfl⟩))⟩⟩
  choose f hf hf' using step
  let s : ℕ → Omega1 := fun n => f^[n] x
  have hs n : s (n + 1) = f (s n) := Function.iterate_succ_apply' f n x
  obtain ⟨δ, hδ, hmin⟩ := (wellFounded_lt (α := Omega1)).has_min {δ | ∀ n, s n < δ} (by
    obtain ⟨δ, hδ⟩ := exists_upper (range s) (countable_range s)
    exact ⟨δ, fun n => hδ _ ⟨n, rfl⟩⟩)
  have hle {y : Omega1} (hy : y < δ) : ∃ n, y ≤ s n := by
    by_contra! h
    exact hmin y h hy
  refine ⟨δ, hδ 0, fun v => ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨n, hn⟩ := hle h
    exact (hf' _ v (.inl hn)).2.trans (hs n ▸ hδ (n + 1))
  · obtain ⟨n, hn⟩ := hle h
    exact (hf' _ v (.inr hn)).1.trans (hs n ▸ hδ (n + 1))

/-- Part (2): every common subgraph of `G` and its complement has countable chromatic number. This
is the only part that uses the Countryman property. -/
theorem common_subgraph_countable (hC : IsCountryman C) (hφ : φ.Injective) {V : Type v}
    {F : SimpleGraph V} (hG : F ⊑ orderGraph φ) (hG' : F ⊑ (orderGraph φ)ᶜ) :
    chromaticCardinal F ≤ ℵ₀ := by
  obtain ⟨a⟩ := hG
  obtain ⟨b⟩ := hG'
  obtain ⟨-, K, hK, hc⟩ := hC
  rw [chromaticCardinal_le_aleph0_iff]
  have hcov (p : C × C) : ∃ k, p ∈ K k := mem_iUnion.1 (hc ▸ mem_univ p)
  choose κ hκ using hcov
  -- `s x` is the right end of the interval that contains `x`.
  have hs (x : Omega1) : ∃ δ, (x < δ ∧ ∀ v, a v < δ ↔ b v < δ) ∧
      ∀ δ', x < δ' → (∀ v, a v < δ' ↔ b v < δ') → δ ≤ δ' := by
    obtain ⟨δ, hδ, hmin⟩ := (wellFounded_lt (α := Omega1)).has_min
      {δ | x < δ ∧ ∀ v, a v < δ ↔ b v < δ} (exists_closed_point a.injective b.injective x)
    exact ⟨δ, hδ, fun δ' h h' => not_lt.1 (hmin δ' ⟨h, h'⟩)⟩
  choose s hs hsmin using hs
  have hsab v : s (a v) = s (b v) :=
    le_antisymm (hsmin _ _ (((hs (b v)).2 v).2 (hs (b v)).1) (hs (b v)).2)
      (hsmin _ _ (((hs (a v)).2 v).1 (hs (a v)).1) (hs (a v)).2)
  have hsmono {x y : Omega1} (h : s x < s y) : x < y := by
    by_contra! h'
    exact h.not_ge (hsmin y _ (h'.trans_lt (hs x).1) (hs x).2)
  choose enc henc using fun δ : Omega1 => countable_iff_exists_injOn.1 (countable_Iio δ)
  let col : V → ℕ × ℕ := fun v => (enc (s (a v)) (a v), κ (φ (a v), φ (b v)))
  -- Two vertices of the same colour, the first one in the lower interval, are not adjacent.
  have key (v w : V) (hvw : col v = col w) (hlt : s (a v) < s (a w)) : ¬ F.Adj v w := by
    intro hadj
    have hav : a v < a w := hsmono hlt
    have hbv : b v < b w := hsmono (hsab v ▸ hsab w ▸ hlt)
    have h1 : φ (a v) < φ (a w) := by
      rcases a.toHom.map_adj hadj with h | h
      · exact h.2
      · exact absurd h.1 hav.not_gt
    have h2 : φ (b w) < φ (b v) := by
      rcases (compl_orderGraph_adj hφ).1 (b.toHom.map_adj hadj) with h | h
      · exact h.2
      · exact absurd h.1 hbv.not_gt
    have hv := hκ (φ (a v), φ (b v))
    rw [show κ (φ (a v), φ (b v)) = κ (φ (a w), φ (b w)) from congrArg Prod.snd hvw] at hv
    rcases (hK _).total hv (hκ (φ (a w), φ (b w))) with h | h
    · exact h2.not_ge h.2
    · exact h1.not_ge h.1
  refine ⟨Coloring.mk (fun v => Encodable.encode (col v)) fun {v w} hadj heq => ?_⟩
  have hvw : col v = col w := Encodable.encode_injective heq
  rcases lt_trichotomy (s (a v)) (s (a w)) with h | h | h
  · exact key v w hvw h hadj
  · refine hadj.ne (a.injective (henc (s (a v)) (hs (a v)).1 (h ▸ (hs (a w)).1) ?_))
    have := congrArg Prod.fst hvw
    rwa [show col w = (enc (s (a w)) (a w), κ (φ (a w), φ (b w))) from rfl, ← h] at this
  · exact key w v hvw.symm h hadj.symm

end Graph

/-! ## A Countryman line in ZFC -/

/-- A family of functions `e α`, finite-to-one below `α`, such that any two of them differ only at
finitely many places below both indices. The value is positive below `α` and zero from `α` on. -/
theorem exists_coherent : ∃ e : Omega1 → Omega1 → ℕ,
    (∀ α ξ, ξ < α → 0 < e α ξ) ∧ (∀ α ξ, α ≤ ξ → e α ξ = 0) ∧
    (∀ α n, {ξ | ξ < α ∧ e α ξ ≤ n}.Finite) ∧
    ∀ α β, β < α → {ξ | ξ < β ∧ e α ξ ≠ e β ξ}.Finite := by
  classical
  -- `c α` enumerates the ordinals below `α`, and `c α (k α ξ)` is the first one that is `≥ ξ`.
  have hc (α : Omega1) : ∃ c : ℕ → Omega1, (Iio α).Nonempty → Iio α = range c := by
    by_cases h : (Iio α).Nonempty
    · obtain ⟨c, hc⟩ := (countable_Iio α).exists_eq_range h
      exact ⟨c, fun _ => hc⟩
    · exact ⟨fun _ => α, fun h' => absurd h' h⟩
  choose c hc using hc
  have hcα {α ξ : Omega1} (h : ξ < α) (i : ℕ) : c α i < α := by
    have : c α i ∈ Iio α := by
      rw [hc α ⟨ξ, h⟩]
      exact mem_range_self i
    exact this
  let k : Omega1 → Omega1 → ℕ := fun α ξ => sInf {n | ξ ≤ c α n}
  have hk {α ξ : Omega1} (h : ξ < α) : ξ ≤ c α (k α ξ) := by
    refine Nat.sInf_mem (s := {n | ξ ≤ c α n}) ?_
    have hm : ξ ∈ Iio α := h
    rw [hc α ⟨ξ, h⟩] at hm
    obtain ⟨n, hn⟩ := hm
    exact ⟨n, hn.ge⟩
  let R (α : Omega1) (r : ∀ β, β < α → Omega1 → ℕ) (ξ : Omega1) : ℕ :=
    if h : ξ < α then max (k α ξ + 1) (r (c α (k α ξ)) (hcα h _) ξ) else 0
  let e : Omega1 → Omega1 → ℕ := (wellFounded_lt (α := Omega1)).fix R
  have he α : e α = R α fun β _ => e β := WellFounded.fix_eq _ _ _
  have he1 {α ξ : Omega1} (h : ξ < α) : e α ξ = max (k α ξ + 1) (e (c α (k α ξ)) ξ) := by
    rw [he]
    exact dite_eq_left h
  have hfin α : ∀ n, {ξ | ξ < α ∧ e α ξ ≤ n}.Finite := by
    induction α using (wellFounded_lt (α := Omega1)).induction with
    | _ α ih =>
      intro n
      by_cases hα : ∃ ξ, ξ < α
      · obtain ⟨ξ₀, hξ₀⟩ := hα
        refine ((finite_Iic n).biUnion fun i _ =>
          (ih (c α i) (hcα hξ₀ i) n).insert (c α i)).subset ?_
        rintro ξ ⟨hξ, hn⟩
        rw [he1 hξ] at hn
        refine mem_biUnion (show k α ξ ∈ Iic n by simp only [mem_Iic]; omega) ?_
        rcases (hk hξ).eq_or_lt with h | h
        · exact .inl h
        · exact .inr ⟨h, (le_max_right _ _).trans hn⟩
      · exact finite_empty.subset fun ξ hξ => hα ⟨ξ, hξ.1⟩
  refine ⟨e, fun α ξ h => ?_, fun α ξ h => ?_, hfin, fun α => ?_⟩
  · rw [he1 h]
    omega
  · rw [he]
    exact dite_eq_right h.not_gt
  · induction α using (wellFounded_lt (α := Omega1)).induction with
    | _ α ih =>
      intro β hβ
      have ih' (γ : Omega1) (hγ : γ < α) : {ξ | ξ < β ∧ ξ < γ ∧ e γ ξ ≠ e β ξ}.Finite := by
        rcases lt_trichotomy β γ with h | h | h
        · exact (ih γ hγ β h).subset fun ξ hξ => ⟨hξ.1, hξ.2.2⟩
        · exact finite_empty.subset fun ξ hξ => hξ.2.2 (h ▸ rfl)
        · exact (ih β hβ γ h).subset fun ξ hξ => ⟨hξ.2.1, hξ.2.2.symm⟩
      refine ((finite_Iic (k α β)).biUnion fun i _ => ((ih' (c α i) (hcα hβ i)).union
        (hfin (c α i) (k α β))).insert (c α i)).subset ?_
      rintro ξ ⟨hξ, hne⟩
      have hle : k α ξ ≤ k α β := Nat.sInf_le (hξ.le.trans (hk hβ))
      refine mem_biUnion (show k α ξ ∈ Iic (k α β) from hle) ?_
      rcases (hk (hξ.trans hβ)).eq_or_lt with h | h
      · exact .inl h
      · refine .inr ?_
        by_cases hs : e (c α (k α ξ)) ξ ≤ k α β
        · exact .inr ⟨h, hs⟩
        · refine .inl ⟨hξ, h, ?_⟩
          rwa [he1 (hξ.trans hβ), max_eq_right (by omega)] at hne

section Code

variable (e : Omega1 → Omega1 → ℕ)

open Classical in
/-- The finite set `F` of places together with the pairs of values there, each place recorded only
by its position in `F`. -/
noncomputable def code (F : Finset Omega1) (α β : Omega1) : Finset (ℕ × ℕ × ℕ) :=
  F.image fun ξ => ((F.filter (· < ξ)).card, e α ξ, e β ξ)

/-- Two pairs of indices with the same code are compared in the same way. Here `F` is the set of
places `≤ α` where one of the two values is at most `n`, and the two functions `e α` and `e β` agree
at every other place `≤ α`. -/
theorem first_difference {e : Omega1 → Omega1 → ℕ} (hpos : ∀ α ξ, ξ < α → 0 < e α ξ)
    (hzero : ∀ α ξ, α ≤ ξ → e α ξ = 0) {α β γ δ : Omega1} {n : ℕ} {F F' : Finset Omega1}
    (hF : ∀ ξ, ξ ∈ F ↔ ξ ≤ α ∧ (e α ξ ≤ n ∨ e β ξ ≤ n))
    (hF' : ∀ ξ, ξ ∈ F' ↔ ξ ≤ γ ∧ (e γ ξ ≤ n ∨ e δ ξ ≤ n))
    (hD : ∀ ξ ≤ α, e α ξ ≠ e β ξ → e α ξ ≤ n ∧ e β ξ ≤ n)
    (hD' : ∀ ξ ≤ γ, e γ ξ ≠ e δ ξ → e γ ξ ≤ n ∧ e δ ξ ≤ n)
    (hcode : code e F α β = code e F' γ δ) (hne : α ≠ γ) :
    ∃ ξ, (∀ ζ < ξ, e α ζ = e γ ζ ∧ e β ζ = e δ ζ) ∧
      ((e α ξ < e γ ξ ∧ e β ξ < e δ ξ) ∨ (e γ ξ < e α ξ ∧ e δ ξ < e β ξ)) := by
  classical
  have hdiff : ∃ ξ, ξ ≤ α ∧ ξ ≤ γ ∧ e α ξ ≠ e γ ξ := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨α, le_rfl, h.le, by rw [hzero α α le_rfl]; exact (hpos γ α h).ne⟩
    · exact ⟨γ, h.le, le_rfl, by rw [hzero γ γ le_rfl]; exact (hpos α γ h).ne'⟩
  obtain ⟨ξ₁, h1α, h1γ, h1⟩ := hdiff
  obtain ⟨ξ, hξ, hmin⟩ := (wellFounded_lt (α := Omega1)).has_min
    {ξ | e α ξ ≠ e γ ξ ∨ e β ξ ≠ e δ ξ} ⟨ξ₁, .inl h1⟩
  have hξ1 : ξ ≤ ξ₁ := not_lt.1 (hmin ξ₁ (.inl h1))
  have hξα := hξ1.trans h1α
  have hξγ := hξ1.trans h1γ
  have hbelow : ∀ ζ < ξ, e α ζ = e γ ζ ∧ e β ζ = e δ ζ := fun ζ hζ => by
    by_contra h
    exact hmin ζ (not_and_or.1 h) hζ
  refine ⟨ξ, hbelow, ?_⟩
  have hfilter : F.filter (· < ξ) = F'.filter (· < ξ) := by
    ext ζ
    simp only [Finset.mem_filter, hF, hF']
    refine and_congr_left fun hζ => ?_
    rw [(hbelow ζ hζ).1, (hbelow ζ hζ).2]
    simp only [(hζ.le.trans hξα), (hζ.le.trans hξγ)]
  have hnot : ¬ (ξ ∈ F ∧ ξ ∈ F') := by
    rintro ⟨h, h'⟩
    have hmem : ((F.filter (· < ξ)).card, e α ξ, e β ξ) ∈ code e F' γ δ :=
      hcode ▸ Finset.mem_image_of_mem _ h
    obtain ⟨ξ', hξ', heq⟩ := Finset.mem_image.1 hmem
    simp only [Prod.mk.injEq, hfilter] at heq
    have hlt {x y : Omega1} (hx : x ∈ F') (hxy : x < y) :
        (F'.filter (· < x)).card < (F'.filter (· < y)).card := by
      refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.2 ⟨x, ?_, ?_⟩)
      · exact fun z hz => by
          simp only [Finset.mem_filter] at hz ⊢
          exact ⟨hz.1, hz.2.trans hxy⟩
      · simp [hx, hxy]
      · simp
    have : ξ' = ξ := by
      rcases lt_trichotomy ξ' ξ with h'' | h'' | h''
      · exact absurd heq.1 (hlt hξ' h'').ne
      · exact h''
      · exact absurd heq.1 (hlt h' h'').ne'
    subst this
    exact hξ.elim (fun h => h heq.2.1.symm) (fun h => h heq.2.2.symm)
  rw [hF, hF'] at hnot
  have hd := hD ξ hξα
  have hd' := hD' ξ hξγ
  simp only [hξα, hξγ, true_and] at hnot
  simp only [mem_ofPred_eq] at hξ
  omega

end Code

/-- **Shelah's theorem.** There is a Countryman line in ZFC. Here it is given as a linear order on
the set `ω₁`. -/
theorem exists_countryman_order : ∃ L : LinearOrder Omega1, @IsCountryman Omega1 L := by
  classical
  obtain ⟨e, hpos, hzero, hfin, hcoh⟩ := exists_coherent
  let φ : Omega1 → Lex (Omega1 → ℕ) := fun α => toLex (e α)
  have hφ : φ.Injective := by
    intro α β h
    have h' : e α = e β := toLex.injective h
    rcases lt_trichotomy α β with hlt | heq | hlt
    · exact absurd (congrFun h' α) (by rw [hzero α α le_rfl]; exact (hpos β α hlt).ne)
    · exact heq
    · exact absurd (congrFun h' β) (by rw [hzero β β le_rfl]; exact (hpos α β hlt).ne')
  -- For `α < β` bound the values at the places `≤ α` where `e α` and `e β` differ.
  have hN (p : Omega1 × Omega1) : ∃ n, p.1 < p.2 →
      ∀ ξ ≤ p.1, e p.1 ξ ≠ e p.2 ξ → e p.1 ξ ≤ n ∧ e p.2 ξ ≤ n := by
    by_cases hp : p.1 < p.2
    · have hfinD : {ξ | ξ ≤ p.1 ∧ e p.1 ξ ≠ e p.2 ξ}.Finite := by
        refine ((hcoh p.2 p.1 hp).insert p.1).subset fun ξ hξ => ?_
        rcases hξ.1.eq_or_lt with h | h
        · exact .inl h
        · exact .inr ⟨h, hξ.2.symm⟩
      obtain ⟨n, hn⟩ := (hfinD.image fun ξ => max (e p.1 ξ) (e p.2 ξ)).bddAbove
      exact ⟨n, fun _ ξ h h' => max_le_iff.1 (hn ⟨ξ, ⟨h, h'⟩, rfl⟩)⟩
    · exact ⟨0, fun h => absurd h hp⟩
  choose N hN using hN
  have hFex (p : Omega1 × Omega1) : ∃ F : Finset Omega1, p.1 < p.2 →
      ∀ ξ, ξ ∈ F ↔ ξ ≤ p.1 ∧ (e p.1 ξ ≤ N p ∨ e p.2 ξ ≤ N p) := by
    by_cases hp : p.1 < p.2
    · have hfinF : {ξ | ξ ≤ p.1 ∧ (e p.1 ξ ≤ N p ∨ e p.2 ξ ≤ N p)}.Finite := by
        refine (((hfin p.1 (N p)).union (hfin p.2 (N p))).insert p.1).subset fun ξ hξ => ?_
        rcases hξ.1.eq_or_lt with h | h
        · exact .inl h
        · exact .inr (hξ.2.imp (fun h' => ⟨h, h'⟩) fun h' => ⟨h.trans hp, h'⟩)
      exact ⟨hfinF.toFinset, fun _ ξ => by simp⟩
    · exact ⟨∅, fun h => absurd h hp⟩
  choose F hF using hFex
  let cd : Omega1 × Omega1 → ℕ × Finset (ℕ × ℕ × ℕ) := fun p => (N p, code e (F p) p.1 p.2)
  have key (p q : Omega1 × Omega1) (hp : p.1 < p.2) (hq : q.1 < q.2) (h : cd p = cd q) :
      (φ p.1 ≤ φ q.1 ∧ φ p.2 ≤ φ q.2) ∨ (φ q.1 ≤ φ p.1 ∧ φ q.2 ≤ φ p.2) := by
    by_cases hne : p.1 = q.1
    · rcases le_total (φ p.2) (φ q.2) with h' | h'
      · exact .inl ⟨hne ▸ le_rfl, h'⟩
      · exact .inr ⟨hne ▸ le_rfl, h'⟩
    · have hNpq : N p = N q := congrArg Prod.fst h
      obtain ⟨ξ, hb, hd⟩ := first_difference hpos hzero (hF p hp) (hNpq ▸ hF q hq) (hN p hp)
        (hNpq ▸ hN q hq) (congrArg Prod.snd h) hne
      rcases hd with hd | hd
      · exact .inl ⟨le_of_lt ⟨ξ, fun ζ hζ => (hb ζ hζ).1, hd.1⟩,
          le_of_lt ⟨ξ, fun ζ hζ => (hb ζ hζ).2, hd.2⟩⟩
      · exact .inr ⟨le_of_lt ⟨ξ, fun ζ hζ => (hb ζ hζ).1.symm, hd.1⟩,
          le_of_lt ⟨ξ, fun ζ hζ => (hb ζ hζ).2.symm, hd.2⟩⟩
  let full : Omega1 × Omega1 → (Bool × Bool) × (ℕ × Finset (ℕ × ℕ × ℕ)) ×
      (ℕ × Finset (ℕ × ℕ × ℕ)) := fun p =>
    ((decide (p.1 < p.2), decide (p.2 < p.1)), cd p, cd p.swap)
  have hfull (p q : Omega1 × Omega1) (h : full p = full q) :
      (φ p.1 ≤ φ q.1 ∧ φ p.2 ≤ φ q.2) ∨ (φ q.1 ≤ φ p.1 ∧ φ q.2 ≤ φ p.2) := by
    simp only [full, Prod.mk.injEq, decide_eq_decide] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    rcases lt_trichotomy p.1 p.2 with hp | hp | hp
    · exact key p q hp (h1.1 hp) h3
    · have hq : q.1 = q.2 := le_antisymm (not_lt.1 fun h => hp.not_gt (h2.2 h))
        (not_lt.1 fun h => hp.not_lt (h1.2 h))
      rw [← hp, ← hq]
      exact (le_total (φ p.1) (φ q.1)).imp (fun h => ⟨h, h⟩) fun h => ⟨h, h⟩
    · exact (key p.swap q.swap hp (h2.1 hp) h4).imp And.symm And.symm
  refine ⟨LinearOrder.lift' φ hφ, inferInstance,
    fun k => {p | Encodable.encode (full p) = k}, fun k p hp q hq _ => ?_, ?_⟩
  · exact hfull p q (Encodable.encode_injective (Eq.trans hp (Eq.symm hq)))
  · exact eq_univ_of_forall fun p => mem_iUnion.2 ⟨_, rfl⟩

/-! ## The Theorem and the two problems -/

/-- The Theorem for every injection of `ω₁` into a Countryman line, in particular for every
Countryman order on the set `ω₁`. -/
theorem theorem_of_countryman {C : Type u} [LinearOrder C] (hC : IsCountryman C)
    {φ : Omega1 → C} (hφ : φ.Injective) :
    (chromaticCardinal (orderGraph φ) = ℵ₁ ∧ chromaticCardinal (orderGraph φ)ᶜ = ℵ₁) ∧
    (∀ (V : Type v) (F : SimpleGraph V), F ⊑ orderGraph φ → F ⊑ (orderGraph φ)ᶜ →
      chromaticCardinal F ≤ ℵ₀) ∧
    chromaticCardinal (product (orderGraph φ) (orderGraph φ)ᶜ) = ℵ₁ :=
  ⟨⟨chromaticCardinal_orderGraph hC.noMonotoneSeq hφ,
    chromaticCardinal_compl_orderGraph hC.noMonotoneSeq hφ⟩,
    fun _ _ h h' => common_subgraph_countable hC hφ h h',
    chromaticCardinal_product hC.noMonotoneSeq hφ⟩

/-- **Theorem.** There is a graph `G` on `ω₁` such that `G` and its complement have chromatic number
`ℵ₁`, every common subgraph of the two has countable chromatic number, and the product of the two
has chromatic number `ℵ₁`. -/
theorem exists_graph : ∃ G : SimpleGraph Omega1,
    (chromaticCardinal G = ℵ₁ ∧ chromaticCardinal Gᶜ = ℵ₁) ∧
    (∀ (V : Type v) (F : SimpleGraph V), F ⊑ G → F ⊑ Gᶜ → chromaticCardinal F ≤ ℵ₀) ∧
    chromaticCardinal (product G Gᶜ) = ℵ₁ := by
  obtain ⟨L, hL⟩ := exists_countryman_order
  exact ⟨_, @theorem_of_countryman Omega1 L hL id Function.injective_id⟩

/-- **Problem 4.2.** There are graphs whose product has chromatic number `ℵ₁` and which have no
common subgraph of uncountable chromatic number. -/
theorem problem_4_2 : ∃ G₀ G₁ : SimpleGraph Omega1,
    chromaticCardinal (product G₀ G₁) = ℵ₁ ∧
    ¬ ∃ (V : Type v) (F : SimpleGraph V), F ⊑ G₀ ∧ F ⊑ G₁ ∧ ℵ₀ < chromaticCardinal F := by
  obtain ⟨G, -, h, h'⟩ := exists_graph.{v}
  exact ⟨G, Gᶜ, h', fun ⟨V, F, h0, h1, hF⟩ => hF.not_ge (h V F h0 h1)⟩

/-- **Problem 4.3** has a negative answer: it is not true that every graph on `ω₁` which is
uncountably chromatic together with its complement has a common subgraph with its complement of
uncountable chromatic number. -/
theorem problem_4_3 : ¬ ∀ G : SimpleGraph Omega1,
    ℵ₀ < chromaticCardinal G → ℵ₀ < chromaticCardinal Gᶜ →
    ∃ (V : Type v) (F : SimpleGraph V), F ⊑ G ∧ F ⊑ Gᶜ ∧ ℵ₀ < chromaticCardinal F := by
  obtain ⟨G, ⟨h0, h1⟩, h, -⟩ := exists_graph.{v}
  intro H
  obtain ⟨V, F, hF, hF', hlt⟩ :=
    H G (h0 ▸ aleph0_lt_aleph_one) (h1 ▸ aleph0_lt_aleph_one)
  exact hlt.not_ge (h V F hF hF')

/-! ## The remark on Sierpiński's graph -/

/-- The real line has no monotone sequence of length `ω₁`. -/
theorem noMonotoneSeq_real : NoMonotoneSeq ℝ := by
  have main (z : Omega1 → ℝ) : ¬ StrictMono z := by
    intro hz
    obtain ⟨t, ht⟩ := exists_separated (T := {p : Omega1 × Omega1 // p.1 < p.2})
      (fun t => t.1.1) (fun t => t.1.2) fun x => by
        obtain ⟨y, -, hy⟩ := exists_gt_of_uncountable (not_countable_univ (α := Omega1)) x
        obtain ⟨w, -, hw⟩ := exists_gt_of_uncountable (not_countable_univ (α := Omega1)) y
        exact ⟨⟨(y, w), hw⟩, hy⟩
    choose q hq hq' using fun ξ => exists_rat_btwn (hz (t ξ).2)
    have hmono : StrictMono q := fun ξ η h => by
      have := (hq' ξ).trans ((hz (ht ξ η h)).trans (hq η))
      exact_mod_cast this
    exact not_countable (α := Omega1) hmono.injective.countable
  exact ⟨main, fun z hz => main (fun ξ => -z ξ) fun ξ η h => neg_lt_neg (hz h)⟩

/-- For Sierpiński's graph of a set of `ℵ₁` reals, the graph, its complement and the product of the
two have chromatic number `ℵ₁`. -/
theorem sierpinski_graph {r : Omega1 → ℝ} (hr : r.Injective) :
    chromaticCardinal (orderGraph r) = ℵ₁ ∧ chromaticCardinal (orderGraph r)ᶜ = ℵ₁ ∧
    chromaticCardinal (product (orderGraph r) (orderGraph r)ᶜ) = ℵ₁ :=
  ⟨chromaticCardinal_orderGraph noMonotoneSeq_real hr,
    chromaticCardinal_compl_orderGraph noMonotoneSeq_real hr,
    chromaticCardinal_product noMonotoneSeq_real hr⟩

/-- An Aronszajn line: an uncountable linear order without a monotone sequence of length `ω₁` and
such that no uncountable subset of it embeds into the real line as an order. -/
def IsAronszajnLine (C : Type u) [LinearOrder C] : Prop :=
  Uncountable C ∧ NoMonotoneSeq C ∧
    ∀ S : Set C, ¬ S.Countable → IsEmpty (S ↪o ℝ)

/-- Parts (1) and (3) for every Aronszajn line, as in the first remark of the written proof. -/
theorem aronszajn_graph {C : Type u} [LinearOrder C] (hC : IsAronszajnLine C) {φ : Omega1 → C}
    (hφ : φ.Injective) :
    chromaticCardinal (orderGraph φ) = ℵ₁ ∧ chromaticCardinal (orderGraph φ)ᶜ = ℵ₁ ∧
    chromaticCardinal (product (orderGraph φ) (orderGraph φ)ᶜ) = ℵ₁ :=
  ⟨chromaticCardinal_orderGraph hC.2.1 hφ, chromaticCardinal_compl_orderGraph hC.2.1 hφ,
    chromaticCardinal_product hC.2.1 hφ⟩

/-- Every uncountable type admits an injection of `ω₁`, so the maps `φ` in this file
exist. -/
theorem exists_injective_omega1 (C : Type u) [Uncountable C] : ∃ φ : Omega1 → C, φ.Injective := by
  have h : lift.{u} #Omega1 ≤ lift.{0} #C := by
    rw [mk_omega1, lift_aleph, lift_uzero, Ordinal.lift_one, aleph_one_le_iff]
    exact aleph0_lt_mk
  obtain ⟨f⟩ := lift_mk_le'.1 h
  exact ⟨f, f.injective⟩

/-- The complete graph on `V` has chromatic number `#V`. -/
theorem chromaticCardinal_top (V : Type u) : chromaticCardinal (⊤ : SimpleGraph V) = #V := by
  refine le_antisymm (chromaticCardinal_le (selfColoring _)) ?_
  obtain ⟨C, hC, ⟨c⟩⟩ := exists_coloring (⊤ : SimpleGraph V)
  rw [← hC]
  exact mk_le_of_injective (f := c) fun x y h => by
    by_contra hne
    exact c.valid (show (⊤ : SimpleGraph V).Adj x y from hne) h

end CommonUncountableChromatic
