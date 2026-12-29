import Conjectures.ApexForestBlowups.GridTheorem

/-!
# Hosts of treewidth at most one

* `exists_star_host`: a graph of bounded treewidth with `n` vertices has a map to a star with fibres of
  order `n / r + r`, for every `r ≥ 1`.
* `wall_lower`: every map from the graph `wall k` with `2 * k ^ 3 + 1` vertices to a forest or to a graph of
  treewidth at most one, such that the ends of every edge have equal or adjacent images, has a fibre with at
  least `k ^ 2 / 2` vertices.
* `isMinor_wall`: this graph is a minor of a grid. It is a variant of a construction of Linial, Matoušek,
  Sheffet and Tardos.
-/

namespace ApexForestBlowups

open Finset Relation
open scoped Classical

universe u

open PathwidthFourBlowups KrillMinorClass
open NearestNeighbourProducts (HasWidthAtMost TreeDecomposition)

variable {V : Type u} {G : SimpleGraph V}

/-! ## Bounded treewidth -/

/-- The vertices of `U` outside `S` that can be reached from `v` inside `U` without meeting `S`. -/
noncomputable def piece (G : SimpleGraph V) (U S : Finset V) (v : V) : Finset V :=
  U.filter fun u => u ∉ S ∧ Reach G {x | x ∈ U ∧ x ∉ S} v u

lemma mem_piece {U S : Finset V} {v u : V} :
    u ∈ piece G U S v ↔ u ∈ U ∧ u ∉ S ∧ Reach G {x | x ∈ U ∧ x ∉ S} v u := mem_filter

lemma piece_trans {U S : Finset V} {v u x : V} (h : u ∈ piece G U S v) (hx : x ∈ U) (hxS : x ∉ S)
    (h' : G.Adj u x) : x ∈ piece G U S v :=
  mem_piece.2 ⟨hx, hxS, (mem_piece.1 h).2.2.tail ⟨h', hx, hxS⟩⟩

/-- Some bag of a tree-decomposition is a balanced separator. -/
lemma exists_balanced_bag [Finite V] {w : ℕ} (hG : HasWidthAtMost G w) (U : Finset V) :
    ∃ S : Finset V, S.card ≤ w + 1 ∧ ∀ v ∈ U, v ∉ S → 2 * (piece G U S v).card ≤ U.card := by
  obtain ⟨ι, _, D, hD⟩ := hG
  by_contra! hc
  choose v hvU hvS hv using fun i => hc (D.bag i) (hD i)
  obtain ⟨i, hi⟩ := D.exists_bag_touching (fun i => (piece G U (D.bag i) (v i) : Set V)) (fun i => by
    have hvi : v i ∈ piece G U (D.bag i) (v i) := mem_piece.2 ⟨hvU i, hvS i, .refl⟩
    refine ⟨v i, hvi, fun x hx => ?_⟩
    have h := (mem_piece.1 (mem_coe.1 hx)).2.2
    clear hx
    induction h with
    | refl => exact .refl
    | tail h1 h2 ih => exact ih.tail ⟨h2.1, mem_coe.2 (mem_piece.2 ⟨h2.2.1, h2.2.2, h1.tail h2⟩)⟩)
    fun i j => by
      obtain ⟨x, hx⟩ : (piece G U (D.bag i) (v i) ∩ piece G U (D.bag j) (v j)).Nonempty := by
        rw [← card_pos]
        have h1 := card_union_add_card_inter (piece G U (D.bag i) (v i)) (piece G U (D.bag j) (v j))
        have h2 := card_le_card (union_subset (filter_subset _ _) (filter_subset _ _) :
          piece G U (D.bag i) (v i) ∪ piece G U (D.bag j) (v j) ⊆ U)
        have := hv i
        have := hv j
        omega
      exact ⟨x, (mem_inter.1 hx).1, x, (mem_inter.1 hx).2, .inl rfl⟩
  obtain ⟨x, hx, hxi⟩ := hi i
  exact (mem_piece.1 (mem_coe.1 hx)).2.1 hxi

/-- The deletion of few vertices leaves only small components. -/
lemma exists_fragments_width [Finite V] {w : ℕ} (hG : HasWidthAtMost G w) {r : ℕ} (hr : 1 ≤ r)
    (n : ℕ) : ∀ U : Finset V, U.card = n → r < 3 * U.card →
      ∃ Y : Finset V, r * Y.card + (w + 1) * r ≤ (w + 1) * (6 * U.card) ∧
        ∀ v ∈ U, v ∉ Y → (piece G U Y v).card ≤ r := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro U hUn hrU
  by_cases hU : U.card ≤ r
  · refine ⟨∅, ?_, fun v _ _ => (card_le_card (filter_subset _ _)).trans hU⟩
    rw [card_empty, mul_zero, zero_add]
    exact Nat.mul_le_mul_left _ (by omega)
  obtain ⟨S, hS, hbal⟩ := exists_balanced_bag hG U
  -- the components are divided into two parts
  obtain ⟨A, hAU, hAcl, hA1, hA2⟩ : ∃ A ⊆ U \ S, (∀ a ∈ A, ∀ b ∈ U \ S, G.Adj a b → b ∈ A) ∧
      3 * A.card ≤ 2 * U.card ∧ 3 * ((U \ S) \ A).card ≤ 2 * U.card := by
    obtain ⟨p, hp⟩ : ∃ p : Finset V → Prop, ∀ A, p A ↔
        (∀ a ∈ A, ∀ b ∈ U \ S, G.Adj a b → b ∈ A) ∧ 3 * A.card ≤ 2 * U.card :=
      ⟨_, fun _ => Iff.rfl⟩
    obtain ⟨A, hA, hmax⟩ := exists_max_image ((U \ S).powerset.filter p) card
      ⟨∅, mem_filter.2 ⟨mem_powerset.2 (empty_subset _), (hp _).2 ⟨by simp, by simp⟩⟩⟩
    obtain ⟨hAU, hA⟩ := mem_filter.1 hA
    obtain ⟨hAcl, hA1⟩ := (hp A).1 hA
    rw [mem_powerset] at hAU
    by_cases h : 3 * ((U \ S) \ A).card ≤ 2 * U.card
    · exact ⟨A, hAU, hAcl, hA1, h⟩
    have hcU := card_le_card (sdiff_subset : U \ S ⊆ U)
    have h1 := card_sdiff_add_card_eq_card hAU
    obtain ⟨v, hv⟩ := card_pos.1 (by omega : 0 < ((U \ S) \ A).card)
    obtain ⟨hvU, hvA⟩ := mem_sdiff.1 hv
    obtain ⟨hvU, hvS⟩ := mem_sdiff.1 hvU
    have hvC : v ∈ piece G U S v := mem_piece.2 ⟨hvU, hvS, .refl⟩
    have hCU : piece G U S v ⊆ U \ S := fun u hu =>
      mem_sdiff.2 ⟨(mem_piece.1 hu).1, (mem_piece.1 hu).2.1⟩
    have hCcl : ∀ a ∈ piece G U S v, ∀ b ∈ U \ S, G.Adj a b → b ∈ piece G U S v :=
      fun a ha b hb hab => piece_trans ha (mem_sdiff.1 hb).1 (mem_sdiff.1 hb).2 hab
    have h2 := hbal v hvU hvS
    by_cases h3 : U.card ≤ 3 * (piece G U S v).card
    · refine ⟨_, hCU, hCcl, by omega, ?_⟩
      have := card_sdiff_add_card_eq_card hCU
      omega
    · have h4 := hmax (A ∪ piece G U S v) (mem_filter.2 ⟨mem_powerset.2 (union_subset hAU hCU),
        (hp _).2 ⟨fun a ha b hb hab => ?_, ?_⟩⟩)
      · have h5 : A = A ∪ piece G U S v := eq_of_subset_of_card_le subset_union_left h4
        exact absurd (h5 ▸ mem_union_right A hvC) hvA
      · rcases mem_union.1 ha with ha | ha
        exacts [mem_union_left _ (hAcl a ha b hb hab), mem_union_right _ (hCcl a ha b hb hab)]
      · have := card_union_le A (piece G U S v)
        omega
  -- every part is treated separately
  have hpart : ∀ A ⊆ U, 3 * A.card ≤ 2 * U.card → ∃ Y : Finset V,
      (r * Y.card + (w + 1) * r ≤ (w + 1) * (6 * A.card) ∨ Y = ∅ ∧ 3 * A.card ≤ r) ∧
        ∀ v ∈ A, v ∉ Y → (piece G A Y v).card ≤ r := by
    intro A _ hA
    by_cases h : r < 3 * A.card
    · obtain ⟨Y, h1, h2⟩ := ih A.card (by omega) A rfl h
      exact ⟨Y, .inl h1, h2⟩
    · exact ⟨∅, .inr ⟨rfl, by omega⟩, fun v _ _ => (card_le_card (filter_subset _ _)).trans (by omega)⟩
  obtain ⟨Y₁, h1, h1'⟩ := hpart A (hAU.trans sdiff_subset) hA1
  obtain ⟨Y₂, h2, h2'⟩ := hpart ((U \ S) \ A) (sdiff_subset.trans sdiff_subset) hA2
  refine ⟨S ∪ (Y₁ ∪ Y₂), ?_, fun v hvU hv => ?_⟩
  · have hc : (S ∪ (Y₁ ∪ Y₂)).card ≤ w + 1 + (Y₁.card + Y₂.card) :=
      (card_union_le _ _).trans (Nat.add_le_add hS (card_union_le _ _))
    have h3 := Nat.mul_le_mul_left r hc
    have h4 := card_sdiff_add_card_eq_card hAU
    have h5 := card_le_card (sdiff_subset : U \ S ⊆ U)
    have h6 : r * (w + 1 + (Y₁.card + Y₂.card)) = (w + 1) * r + (r * Y₁.card + r * Y₂.card) := by ring
    have h7 : (w + 1) * (6 * A.card) ≤ (w + 1) * (4 * U.card) := Nat.mul_le_mul_left _ (by omega)
    have h8 : (w + 1) * (6 * ((U \ S) \ A).card) ≤ (w + 1) * (4 * U.card) :=
      Nat.mul_le_mul_left _ (by omega)
    have h9 : (w + 1) * (6 * A.card) + (w + 1) * (6 * ((U \ S) \ A).card) ≤
        (w + 1) * (6 * U.card) := by
      rw [← mul_add]; exact Nat.mul_le_mul_left _ (by omega)
    have h10 : (w + 1) * r ≤ (w + 1) * U.card := Nat.mul_le_mul_left _ (by omega)
    have h11 : (w + 1) * (4 * U.card) = 4 * ((w + 1) * U.card) := by ring
    have h12 : (w + 1) * (6 * U.card) = 6 * ((w + 1) * U.card) := by ring
    rcases h1 with h1 | ⟨rfl, h1⟩ <;> rcases h2 with h2 | ⟨rfl, h2⟩ <;>
      try simp only [card_empty, mul_zero, add_zero, zero_add] at h3 h6
    all_goals omega
  · simp only [mem_union, not_or] at hv
    obtain ⟨hvS, hv1, hv2⟩ := hv
    have key : ∀ (B Y : Finset V), B ⊆ U \ S → (∀ a ∈ B, ∀ b ∈ U \ S, G.Adj a b → b ∈ B) →
        Y ⊆ Y₁ ∪ Y₂ → v ∈ B → v ∉ Y → piece G U (S ∪ (Y₁ ∪ Y₂)) v ⊆ piece G B Y v := by
      intro B Y hB hBcl hY hvB hvY u hu
      have h := (mem_piece.1 hu).2.2
      clear hu
      induction h with
      | refl => exact mem_piece.2 ⟨hvB, hvY, .refl⟩
      | tail _ h ih =>
        obtain ⟨h3, h4, h5⟩ := h
        rw [mem_union, not_or] at h5
        exact piece_trans ih (hBcl _ (mem_piece.1 ih).1 _ (mem_sdiff.2 ⟨h4, h5.1⟩) h3)
          (fun h => h5.2 (hY h)) h3
    by_cases hvA : v ∈ A
    · exact (card_le_card (key A Y₁ hAU hAcl subset_union_left hvA hv1)).trans (h1' v hvA hv1)
    · have hvB : v ∈ (U \ S) \ A := mem_sdiff.2 ⟨mem_sdiff.2 ⟨hvU, hvS⟩, hvA⟩
      refine (card_le_card (key _ Y₂ sdiff_subset (fun a ha b hb hab => mem_sdiff.2 ⟨hb, fun hbA => ?_⟩)
        subset_union_right hvB hv2)).trans (h2' v hvB hv2)
      exact (mem_sdiff.1 ha).2 (hAcl b hbA a (mem_sdiff.1 ha).1 hab.symm)

/-- The star with centre `none`. -/
def star (W : Type*) : SimpleGraph (Option W) where
  Adj x y := x ≠ y ∧ (x = none ∨ y = none)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma star_width (W : Type*) [Finite W] : HasWidthAtMost (star W) 1 := by
  have := Fintype.ofFinite W
  have key : ∀ F : Finset W, HasWidthAtMost
      ((star W).induce ((insert none (F.image some) : Finset (Option W)) : Set (Option W))) 1 := by
    intro F
    induction F using Finset.induction_on with
    | empty => exact NearestNeighbourProducts.hasWidthAtMost_of_card _ (by simp)
    | insert a F ha ih =>
      have h := HasWidthAtMost.eliminate (G' := star W) (K := {none}) (v := some a) (k := 1)
        (by simpa using ha) (by simp) (by simp) (fun x hx y hy hxy => absurd
          ((mem_singleton.1 hx).trans (mem_singleton.1 hy).symm) hxy) (fun x _ hx => by
            rcases hx.2 with h | h
            exacts [absurd h (by simp), mem_singleton.2 h]) (fun _ _ _ _ h => h) ih
      rw [image_insert, Finset.insert_comm, coe_insert]
      exact h
  refine (key univ).of_embedding (fun v => ⟨v, ?_⟩) (fun a b h => congrArg Subtype.val h)
    fun _ _ h => h
  rcases v with _ | v <;> simp

/-- **Bounded treewidth.** A graph with `n` vertices and treewidth at most `w` has a map to a graph of
treewidth at most one such that the ends of every edge have equal or adjacent images and every fibre has at
most `6 * (w + 1) * n / r + r` vertices. -/
lemma exists_star_host [Fintype V] {w : ℕ} (hG : HasWidthAtMost G w) {r b : ℕ} (hr : 1 ≤ r)
    (hrb : r ≤ b) (hb : 6 * (w + 1) * Fintype.card V ≤ r * b) :
    ∃ f : V → Option (Finset V), (∀ x, (univ.filter fun v => f v = x).card ≤ b) ∧
      ∀ u v, G.Adj u v → f u = f v ∨ (star (Finset V)).Adj (f u) (f v) := by
  obtain ⟨Y, hY, hYp⟩ : ∃ Y : Finset V, Y.card ≤ b ∧
      ∀ v ∈ (univ : Finset V), v ∉ Y → (piece G univ Y v).card ≤ r := by
    by_cases h : r < 3 * (univ : Finset V).card
    · obtain ⟨Y, h1, h2⟩ := exists_fragments_width hG hr _ univ rfl h
      refine ⟨Y, ?_, h2⟩
      rw [card_univ] at h1
      have h3 : (w + 1) * (6 * Fintype.card V) = 6 * (w + 1) * Fintype.card V := by ring
      exact Nat.le_of_mul_le_mul_left (by omega : r * Y.card ≤ r * b) hr
    · exact ⟨∅, by simp, fun v _ _ => (card_le_card (filter_subset _ _)).trans (by omega)⟩
  have hself : ∀ v, v ∉ Y → v ∈ piece G univ Y v := fun v hv => mem_piece.2 ⟨mem_univ _, hv, .refl⟩
  have hadj : ∀ u v, G.Adj u v → u ∉ Y → v ∉ Y → piece G univ Y v ⊆ piece G univ Y u := by
    intro u v huv hu hv x hx
    exact mem_piece.2 ⟨mem_univ _, (mem_piece.1 hx).2.1,
      .head ⟨huv, mem_univ _, hv⟩ (mem_piece.1 hx).2.2⟩
  refine ⟨fun v => if v ∈ Y then none else some (piece G univ Y v), fun x => ?_, fun u v huv => ?_⟩
  · rcases x with _ | C
    · refine (card_le_card fun v hv => ?_).trans hY
      by_contra h
      simp [h] at hv
    · rcases (univ.filter fun v => (if v ∈ Y then none else some (piece G univ Y v)) =
        some C).eq_empty_or_nonempty with h0 | ⟨v, hv⟩
      · rw [h0]; simp
      have h1 : ∀ v ∈ univ.filter fun v => (if v ∈ Y then none else some (piece G univ Y v)) = some C,
          v ∉ Y ∧ piece G univ Y v = C := fun v hv => by
        have := (mem_filter.1 hv).2
        split_ifs at this with h
        exact ⟨h, Option.some.inj this⟩
      obtain ⟨hvY, hvC⟩ := h1 v hv
      refine (card_le_card fun u hu => ?_).trans ((hYp v (mem_univ _) hvY).trans hrb)
      obtain ⟨huY, huC⟩ := h1 u hu
      rw [hvC, ← huC]
      exact hself u huY
  · dsimp only
    split_ifs with hu hv hv
    · exact .inl rfl
    · exact .inr ⟨by simp, .inl rfl⟩
    · exact .inr ⟨by simp, .inr rfl⟩
    · exact .inl (congrArg some ((hadj v u huv.symm hv hu).antisymm (hadj u v huv hu hv)))

/-! ## The lower bound -/

/-- In a graph of treewidth at most one, two neighbours of a vertex `x` are equal if they are in the same
component after the deletion of `x`. -/
lemma eq_of_reach {W : Type*} {H : SimpleGraph W} (hH : HasWidthAtMost H 1) {x a b : W}
    (ha : H.Adj x a) (hb : H.Adj x b) (h : Reach H {v | v ≠ x} a b) : a = b := by
  by_contra hab
  obtain ⟨ι, _, D, hD⟩ := hH
  obtain ⟨y, hay, hy, hya, hyb⟩ := (reach_diff (Ne.symm hab) h).resolve_left fun h => h.1 rfl
  let U : Set W := {v | Reach H ({v | v ≠ x} \ {a}) b v}
  have hbm : b ∈ ({v | v ≠ x} \ {a} : Set W) := ⟨hb.ne', Ne.symm hab⟩
  have hyU : y ∈ U := Reach.symm hyb ⟨hy, hya⟩
  have hU : ∀ v ∈ U, v ∈ ({v | v ≠ x} \ {a} : Set W) := fun v hv => Reach.mem (G := H) hv hbm
  obtain ⟨i, hi⟩ := D.exists_bag_touching ![{x}, {a}, U] (fun j => by
    fin_cases j
    · exact ⟨x, rfl, fun v hv => by rw [Set.mem_singleton_iff.1 hv]; exact .refl⟩
    · exact ⟨a, rfl, fun v hv => by rw [Set.mem_singleton_iff.1 hv]; exact .refl⟩
    · refine ⟨b, ReflTransGen.refl, fun v hv => ?_⟩
      change Reach H ({v | v ≠ x} \ {a}) b v at hv
      induction hv with
      | refl => exact .refl
      | tail h1 h2 ih => exact ih.tail ⟨h2.1, h1.tail h2⟩) (fun j l => by
    have h1 : ∃ v ∈ U, ∃ w ∈ U, v = w ∨ H.Adj v w := ⟨b, .refl, b, .refl, .inl rfl⟩
    fin_cases j <;> fin_cases l
    · exact ⟨x, rfl, x, rfl, .inl rfl⟩
    · exact ⟨x, rfl, a, rfl, .inr ha⟩
    · exact ⟨x, rfl, b, ReflTransGen.refl, .inr hb⟩
    · exact ⟨a, rfl, x, rfl, .inr ha.symm⟩
    · exact ⟨a, rfl, a, rfl, .inl rfl⟩
    · exact ⟨a, rfl, y, hyU, .inr hay⟩
    · exact ⟨b, ReflTransGen.refl, x, rfl, .inr hb.symm⟩
    · exact ⟨y, hyU, a, rfl, .inr hay.symm⟩
    · exact h1)
  obtain ⟨x', hx', hxi⟩ := hi 0
  obtain ⟨a', ha', hai⟩ := hi 1
  obtain ⟨u, hu, hui⟩ := hi 2
  obtain rfl : x' = x := hx'
  obtain rfl : a' = a := ha'
  have hu := hU u hu
  have h3 : ({x', a', u} : Finset W).card = 3 := card_eq_three.2
    ⟨x', a', u, ha.ne, Ne.symm hu.1, fun h => hu.2 h.symm, rfl⟩
  have h4 := (card_le_card (show ({x', a', u} : Finset W) ⊆ D.bag i by
    intro v hv
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> assumption)).trans (hD i)
  omega

/-- The same for a forest. -/
lemma eq_of_reach_of_isAcyclic {W : Type*} {H : SimpleGraph W} (hH : H.IsAcyclic) {x a b : W}
    (ha : H.Adj x a) (hb : H.Adj x b) (h : Reach H {v | v ≠ x} a b) : a = b := by
  by_contra hab
  have hw : ∀ c, Reach H {v | v ≠ x} a c → ∃ p : H.Walk a c, x ∉ p.support := by
    intro c hc
    induction hc with
    | refl => exact ⟨.nil, by simpa using ha.ne⟩
    | tail _ h ih =>
      obtain ⟨p, hp⟩ := ih
      refine ⟨p.concat h.1, ?_⟩
      rw [SimpleGraph.Walk.support_concat]
      simpa [hp] using Ne.symm h.2
  obtain ⟨p, hp⟩ := hw b h
  have h1 : (SimpleGraph.Walk.cons ha.symm (.cons hb .nil)).IsPath := by
    simp [ha.ne', hb.ne, hab]
  have h2 := congrArg Subtype.val ((hH.subsingleton_path a b).elim ⟨_, h1⟩ p.toPath)
  refine hp (p.support_toPath_subset_support ?_)
  rw [← h2]
  simp

/-- The vertices of the graph for the lower bound: a vertex `none`, and for each block `b`, row `a` and
column `c` a vertex `inl (b, a, c)` of a grid and a vertex `inr (b, a, c)`. -/
abbrev Wall (k : ℕ) : Type := Option ((Fin k × Fin k × Fin k) ⊕ (Fin k × Fin k × Fin k))

/-- Adjacency of `wall` in one direction. -/
def WallAdj {k : ℕ} : Wall k → Wall k → Prop
  | none, some (.inr _) => True
  | some (.inr (b, _, c)), some (.inl (b', a', c')) => b = b' ∧ (a' : ℕ) = 0 ∧ c = c'
  | some (.inl (b, a, c)), some (.inl (b', a', c')) =>
      b = b' ∧ ((a : ℕ) + 1 = a' ∧ c = c' ∨ a = a' ∧ (c : ℕ) + 1 = c')
  | _, _ => False

/-- The graph for the lower bound: `k` disjoint `k × k` grids, `k` further vertices at the top of each of
the `k ^ 2` columns, and one vertex that is adjacent to these `k ^ 3` further vertices. -/
def wall (k : ℕ) : SimpleGraph (Wall k) where
  Adj x y := WallAdj x y ∨ WallAdj y x
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by
    rintro (_ | ⟨b, a, c⟩ | ⟨b, a, c⟩) h
    · exact h.elim id id
    · simp [WallAdj] at h
    · exact h.elim id id⟩

lemma card_wall (k : ℕ) : Fintype.card (Wall k) = 2 * k ^ 3 + 1 := by
  simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

/-- **The lower bound.** If the vertices of `wall k` are mapped to a graph `H` such that the ends of every
edge have equal or adjacent images, then some fibre has at least `k ^ 2 / 2` vertices. Here any
two neighbours of a vertex `x` of `H` are in different components after the deletion of `x`. -/
lemma wall_lower {k : ℕ} {W : Type*} {H : SimpleGraph W}
    (hH : ∀ x a b, H.Adj x a → H.Adj x b → Reach H {v | v ≠ x} a b → a = b) {m : ℕ} (f : Wall k → W)
    (hf : ∀ x, (univ.filter fun v => f v = x).card ≤ m)
    (hadj : ∀ u v, (wall k).Adj u v → f u = f v ∨ H.Adj (f u) (f v)) : k ^ 2 ≤ 2 * m := by
  by_contra! hm
  obtain ⟨S, hS⟩ : ∃ S, S = univ.filter fun v => f v = f none := ⟨_, rfl⟩
  have hSm : S.card ≤ m := hS ▸ hf _
  have hmS : ∀ {v}, v ∉ S → f v ≠ f none := fun hv h => hv (hS ▸ mem_filter.2 ⟨mem_univ _, h⟩)
  -- a block with few vertices in `S`
  let P : Fin k → Finset (Wall k) := fun b => S.filter fun v => ∃ a c, v = some (.inl (b, a, c)) ∨
    v = some (.inr (b, a, c))
  obtain ⟨b, hb⟩ : ∃ b, 2 * (P b).card < k := by
    by_contra! hc
    have h1 : (univ.biUnion P).card = ∑ b, (P b).card := by
      refine card_biUnion fun b _ b' _ hbb => disjoint_left.2 fun v hv hv' => hbb ?_
      obtain ⟨a, c, h1⟩ := (mem_filter.1 hv).2
      obtain ⟨a', c', h2⟩ := (mem_filter.1 hv').2
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1] at h2 <;> simp at h2 <;>
        exact h2.1
    have h2 : (univ.biUnion P).card ≤ S.card := card_le_card (biUnion_subset.2 fun b _ =>
      filter_subset _ _)
    have h3 : ∑ _b : Fin k, k ≤ ∑ b, 2 * (P b).card := sum_le_sum fun b _ => hc b
    rw [← mul_sum, ← h1] at h3
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h3
    nlinarith
  -- a row without vertices in `S`
  have hinj : ∀ {F : Finset (Fin k)} (g : Wall k → Fin k), (∀ x ∈ F, ∃ v ∈ P b, g v = x) →
      F.card ≤ (P b).card := fun {F} g h => by
    refine (card_le_card fun x hx => ?_).trans (card_image_le (s := P b) (f := g))
    obtain ⟨v, hv, h⟩ := h x hx
    exact mem_image.2 ⟨v, hv, h⟩
  have hk : 0 < k := by omega
  obtain ⟨a₀, ha₀⟩ : ∃ a₀, ∀ c, some (.inl (b, a₀, c)) ∉ S := by
    by_contra! hc
    have h1 := hinj (F := univ) (fun v => match v with
      | some (.inl (_, a, _)) => a
      | _ => ⟨0, hk⟩) fun a _ => by
        obtain ⟨c, hc⟩ := hc a
        exact ⟨_, mem_filter.2 ⟨hc, a, c, .inl rfl⟩, rfl⟩
    rw [card_univ, Fintype.card_fin] at h1
    omega
  -- the columns without vertices in `S`
  obtain ⟨F, hF⟩ : ∃ F : Finset (Fin k), F = univ.filter fun c =>
    ∀ a, some (.inl (b, a, c)) ∉ S ∧ some (.inr (b, a, c)) ∉ S := ⟨_, rfl⟩
  have hFc : k ≤ 2 * F.card := by
    have h1 := hinj (F := Fᶜ) (fun v => match v with
      | some (.inl (_, _, c)) => c
      | some (.inr (_, _, c)) => c
      | none => ⟨0, hk⟩) fun c hc => by
        rw [mem_compl, hF, mem_filter, not_and] at hc
        have hc := hc (mem_univ _)
        push Not at hc
        obtain ⟨a, hc⟩ := hc
        by_cases h : some (.inl (b, a, c)) ∈ S
        · exact ⟨_, mem_filter.2 ⟨h, a, c, .inl rfl⟩, rfl⟩
        · exact ⟨_, mem_filter.2 ⟨hc h, a, c, .inr rfl⟩, rfl⟩
    rw [card_compl, Fintype.card_fin] at h1
    omega
  have hF' : ∀ c ∈ F, ∀ a, some (.inl (b, a, c)) ∉ S ∧ some (.inr (b, a, c)) ∉ S := fun c hc => by
    rw [hF] at hc; exact (mem_filter.1 hc).2
  -- all neighbours of `none` in these columns are connected outside `S`
  have hcol : ∀ c ∈ F, ∀ a, Reach (wall k) {v | v ∉ S} (some (.inl (b, ⟨0, hk⟩, c)))
      (some (.inl (b, a, c))) := by
    rintro c hc ⟨a, ha⟩
    induction a with
    | zero => exact .refl
    | succ a ih => exact (ih (by omega)).tail ⟨.inl ⟨rfl, .inl ⟨rfl, rfl⟩⟩, (hF' c hc _).1⟩
  have hrow : ∀ c, Reach (wall k) {v | v ∉ S} (some (.inl (b, a₀, ⟨0, hk⟩)))
      (some (.inl (b, a₀, c))) := by
    rintro ⟨c, hc⟩
    induction c with
    | zero => exact .refl
    | succ c ih => exact (ih (by omega)).tail ⟨.inl ⟨rfl, .inr ⟨rfl, rfl⟩⟩, ha₀ _⟩
  have hreach : ∀ c ∈ F, ∀ a, Reach (wall k) {v | v ∉ S} (some (.inl (b, a₀, ⟨0, hk⟩)))
      (some (.inr (b, a, c))) := fun c hc a =>
    ((hrow c).trans ((hcol c hc a₀).symm (hF' c hc _).1)).tail
      ⟨.inr ⟨rfl, rfl, rfl⟩, (hF' c hc a).2⟩
  have hmap : ∀ u v, Reach (wall k) {v | v ∉ S} u v → Reach H {x | x ≠ f none} (f u) (f v) := by
    intro u v h
    induction h with
    | refl => exact .refl
    | tail _ h ih =>
      rcases hadj _ _ h.1 with h1 | h1
      · rwa [← h1]
      · exact ih.tail ⟨h1, hmS h.2⟩
  -- so they have the same image
  have hnb : ∀ c ∈ F, ∀ a, H.Adj (f none) (f (some (.inr (b, a, c)))) := fun c hc a =>
    (hadj none (some (.inr (b, a, c))) (.inl trivial)).resolve_left fun h =>
      hmS (hF' c hc a).2 h.symm
  obtain ⟨c₀, hc₀⟩ := card_pos.1 (by omega : 0 < F.card)
  have hsame : ∀ c ∈ F, ∀ a, f (some (.inr (b, a, c))) = f (some (.inr (b, a₀, c₀))) :=
    fun c hc a => hH _ _ _ (hnb c hc a) (hnb c₀ hc₀ a₀) (hmap _ _
      (((hreach c hc a).symm (ha₀ _)).trans (hreach c₀ hc₀ a₀)))
  have h1 := card_le_card_of_injOn (s := (univ : Finset (Fin k)) ×ˢ F)
    (t := univ.filter fun v => f v = f (some (.inr (b, a₀, c₀))))
    (fun x => (some (.inr (b, x.1, x.2)) : Wall k))
    (fun x hx => mem_filter.2 ⟨mem_univ _, hsame _ (mem_product.1 hx).2 _⟩) fun x _ y _ h => by
      simp only [Option.some.injEq, Sum.inr.injEq, Prod.mk.injEq, true_and] at h
      exact Prod.ext h.1 h.2
  have h2 := h1.trans (hf _)
  rw [card_product, card_univ, Fintype.card_fin] at h2
  nlinarith

/-- The graph `wall k` is a minor of a grid. -/
lemma isMinor_wall (k : ℕ) : IsMinor (wall k) (grid (k ^ 3 + k + 2)) := by
  -- the number of a column and the number of a further vertex
  let C : Fin k → Fin k → ℕ := fun b c => b * k + c
  have hC : ∀ {b c b' c'}, C b c = C b' c' → b = b' ∧ c = c' := by
    intro b c b' c' h
    have h1 : ∀ b c : Fin k, (b * k + c : ℕ) / k = b := fun b c => by
      rw [mul_comm, Nat.mul_add_div (by have := c.2; omega), Nat.div_eq_of_lt c.2, add_zero]
    have h2 : (b : ℕ) = b' := by rw [← h1 b c, ← h1 b' c']; exact congrArg (· / k) h
    refine ⟨Fin.ext h2, Fin.ext ?_⟩
    simp only [C, h2] at h
    omega
  have hCk : ∀ b c, C b c + 1 ≤ k * k := fun b c => by
    have h1 : (b + 1) * k ≤ k * k := Nat.mul_le_mul_right k b.2
    have := c.2
    simp only [C]
    rw [add_mul, one_mul] at h1
    omega
  have hE : ∀ b c (i : ℕ), i < k → C b c * k + i < k ^ 3 := fun b c i hi => by
    have h1 := Nat.mul_le_mul_right k (hCk b c)
    rw [add_mul, one_mul] at h1
    have h2 : k * k * k = k ^ 3 := by ring
    omega
  have hsep : ∀ {n n' i j : ℕ}, i < k → j < k → n * k + i = n' * k + j → n = n' := by
    intro n n' i j hi hj h
    rcases lt_trichotomy n n' with h1 | h1 | h1
    · have := Nat.mul_le_mul_right k h1
      rw [Nat.succ_mul] at this
      omega
    · exact h1
    · have := Nat.mul_le_mul_right k h1
      rw [Nat.succ_mul] at this
      omega
  let B : Wall k → Set (Fin (k ^ 3 + k + 2) × Fin (k ^ 3 + k + 2)) := fun x => match x with
    | none => {p | (p.1 : ℕ) = 0}
    | some (.inr (b, a, c)) => {p | (p.1 : ℕ) = 1 ∧ (p.2 : ℕ) = C b c * k + a}
    | some (.inl (b, a, c)) => {p | (p.1 : ℕ) = a + 2 ∧ ∃ i < k, (p.2 : ℕ) = C b c * k + i}
  -- a segment of a row is connected
  have hline : ∀ (r u l : ℕ), r < k ^ 3 + k + 2 → u + l < k ^ 3 + k + 2 →
      Conn (grid (k ^ 3 + k + 2)) {p | (p.1 : ℕ) = r ∧ ∃ i < l + 1, (p.2 : ℕ) = u + i} := by
    intro r u l hr hul
    refine conn_of_root (x := (⟨r, hr⟩, ⟨u, by omega⟩)) ⟨rfl, 0, by omega, rfl⟩ ?_
    rintro ⟨⟨p, hp⟩, ⟨j, hj⟩⟩ ⟨h1, i, hi, h2⟩
    obtain rfl : p = r := h1
    obtain rfl : j = u + i := h2
    induction i with
    | zero => exact .refl
    | succ i ih =>
      exact (ih (by omega) (by omega)).tail ⟨SimpleGraph.boxProd_adj.2
        (.inr ⟨SimpleGraph.pathGraph_adj.2 (.inl rfl), rfl⟩), rfl, i + 1, hi, rfl⟩
  refine ⟨B, ?_, ?_, ?_⟩
  · rintro (_ | ⟨b, a, c⟩ | ⟨b, a, c⟩)
    · convert hline 0 0 (k ^ 3 + k + 1) (by omega) (by omega) using 2
      ext p
      have := p.2.2
      exact ⟨fun h => ⟨h, p.2, by omega, by omega⟩, fun h => h.1⟩
    · have := hE b c 0 (by have := c.2; omega)
      have := hE b c (k - 1) (by have := c.2; omega)
      have := a.2
      convert hline (a + 2) (C b c * k) (k - 1) (by omega) (by omega) using 2
      rw [Nat.sub_add_cancel (by omega)]
    · have := hE b c a a.2
      convert conn_singleton (G := grid (k ^ 3 + k + 2))
        ((⟨1, by omega⟩, ⟨C b c * k + a, by omega⟩) : Fin (k ^ 3 + k + 2) × Fin (k ^ 3 + k + 2)) using 2
      ext p
      exact ⟨fun h => Prod.ext (Fin.ext h.1) (Fin.ext h.2), fun h => by
        rw [Set.mem_singleton_iff.1 h]; exact ⟨rfl, rfl⟩⟩
  · intro x y hxy
    refine Set.disjoint_left.2 fun p hx hy => hxy ?_
    rcases x with _ | ⟨b, a, c⟩ | ⟨b, a, c⟩ <;> rcases y with _ | ⟨b', a', c'⟩ | ⟨b', a', c'⟩ <;>
      simp only [B, Set.mem_ofPred_eq] at hx hy
    · rfl
    · omega
    · omega
    · omega
    · obtain ⟨h1, i, hi, h2⟩ := hx
      obtain ⟨h3, j, hj, h4⟩ := hy
      obtain ⟨rfl, rfl⟩ := hC (hsep hi hj (h2.symm.trans h4))
      obtain rfl : a = a' := Fin.ext (by omega)
      rfl
    · omega
    · omega
    · omega
    · obtain ⟨rfl, rfl⟩ := hC (hsep a.2 a'.2 (hx.2.symm.trans hy.2))
      obtain rfl : a = a' := Fin.ext (by omega)
      rfl
  · have key : ∀ x y, WallAdj x y → ∃ p ∈ B x, ∃ p' ∈ B y, (grid (k ^ 3 + k + 2)).Adj p p' := by
      rintro (_ | ⟨b, a, c⟩ | ⟨b, a, c⟩) (_ | ⟨b', a', c'⟩ | ⟨b', a', c'⟩) h
      · exact h.elim
      · exact h.elim
      · have := hE b' c' a' a'.2
        exact ⟨(⟨0, by omega⟩, ⟨C b' c' * k + a', by omega⟩), rfl,
          (⟨1, by omega⟩, ⟨C b' c' * k + a', by omega⟩), ⟨rfl, rfl⟩,
          SimpleGraph.boxProd_adj.2 (.inl ⟨SimpleGraph.pathGraph_adj.2 (.inl rfl), rfl⟩)⟩
      · exact h.elim
      · have hk := a.2
        have := a'.2
        obtain ⟨rfl, ⟨h, rfl⟩ | ⟨rfl, h⟩⟩ := h
        · have := hE b c 0 (by omega)
          exact ⟨(⟨a + 2, by omega⟩, ⟨C b c * k + 0, by omega⟩), ⟨rfl, 0, by omega, rfl⟩,
            (⟨a' + 2, by omega⟩, ⟨C b c * k + 0, by omega⟩), ⟨rfl, 0, by omega, rfl⟩,
            SimpleGraph.boxProd_adj.2 (.inl ⟨SimpleGraph.pathGraph_adj.2 (.inl (by
              dsimp only; omega)), rfl⟩)⟩
        · have := hE b c (k - 1) (by omega)
          have := hE b c' 0 (by omega)
          have h1 : C b c' * k = C b c * k + k := by
            simp only [C, ← h]
            ring
          exact ⟨(⟨a + 2, by omega⟩, ⟨C b c * k + (k - 1), by omega⟩), ⟨rfl, k - 1, by omega, rfl⟩,
            (⟨a + 2, by omega⟩, ⟨C b c' * k + 0, by omega⟩), ⟨rfl, 0, by omega, rfl⟩,
            SimpleGraph.boxProd_adj.2 (.inr ⟨SimpleGraph.pathGraph_adj.2 (.inl (by
              dsimp only; omega)), rfl⟩)⟩
      · exact h.elim
      · exact h.elim
      · obtain ⟨rfl, h, rfl⟩ := h
        have := hE b c a a.2
        have := a'.2
        exact ⟨(⟨1, by omega⟩, ⟨C b c * k + a, by omega⟩), ⟨rfl, rfl⟩,
          (⟨a' + 2, by omega⟩, ⟨C b c * k + a, by omega⟩), ⟨rfl, a, a.2, rfl⟩,
          SimpleGraph.boxProd_adj.2 (.inl ⟨SimpleGraph.pathGraph_adj.2 (.inl (by
            dsimp only; omega)), rfl⟩)⟩
      · exact h.elim
    rintro x y (h | h)
    · exact key x y h
    · obtain ⟨p, hp, p', hp', hpp⟩ := key y x h
      exact ⟨p', hp', p, hp, hpp.symm⟩

end ApexForestBlowups
