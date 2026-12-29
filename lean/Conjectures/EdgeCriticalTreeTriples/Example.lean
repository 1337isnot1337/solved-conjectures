import Conjectures.EdgeCriticalTreeTriples.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation

/-!
# The tree with two centres of degree six

The path `0, 1, 2, 3` has five further leaves `4, …, 8` at `0` and `9, …, 13` at `3`.  Its
triple expansion exceeds the bound suggested by the crosscut number.
-/

namespace EdgeCriticalTreeTriples

open Finset

/-- The parent of a vertex, with root `0`. -/
def broomParent : Fin 14 → Fin 14 := ![0, 0, 1, 2, 0, 0, 0, 0, 0, 3, 3, 3, 3, 3]

/-- The path `u, a, b, v = 0, 1, 2, 3` with five additional leaves at each of `u` and `v`. -/
def doubleBroom : SimpleGraph (Fin 14) where
  Adj x y := x ≠ y ∧ (broomParent y = x ∨ broomParent x = y)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance : DecidableRel doubleBroom.Adj := fun x y =>
  inferInstanceAs (Decidable (x ≠ y ∧ (broomParent y = x ∨ broomParent x = y)))

theorem doubleBroom_isTree : doubleBroom.IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  constructor
  · have h0 : ∀ x, doubleBroom.Reachable 0 x := by
      have h1 : doubleBroom.Reachable 0 1 := SimpleGraph.Adj.reachable (by decide)
      have h2 := h1.trans (SimpleGraph.Adj.reachable (show doubleBroom.Adj 1 2 by decide))
      have h3 := h2.trans (SimpleGraph.Adj.reachable (show doubleBroom.Adj 2 3 by decide))
      have : ∀ x, x = 0 ∨ x = 2 ∨ x = 3 ∨ doubleBroom.Adj 0 x ∨ doubleBroom.Adj 3 x := by decide
      intro x
      rcases this x with rfl | rfl | rfl | h | h
      · exact .refl _
      · exact h2
      · exact h3
      · exact h.reachable
      · exact h3.trans h.reachable
    exact ⟨fun x y => (h0 x).symm.trans (h0 y)⟩
  · rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
    decide +kernel

private lemma three_le_encard {s : Set (Fin 14)} {a b c : Fin 14} (ha : a ∈ s) (hb : b ∈ s)
    (hc : c ∈ s) (h : #{a, b, c} = 3) : 3 ≤ s.encard := by
  calc (3 : ℕ∞) = (({a, b, c} : Finset (Fin 14)) : Set (Fin 14)).encard := by
        rw [Set.encard_coe_eq_coe_finsetCard, h]; rfl
    _ ≤ _ := Set.encard_le_encard (by simp [Set.insert_subset_iff, ha, hb, hc])

theorem three_le_vertexCoverNum_doubleBroom : 3 ≤ doubleBroom.vertexCoverNum := by
  obtain ⟨s, hs, hc⟩ := doubleBroom.vertexCoverNum_exists
  rw [← hs]
  rcases hc (show doubleBroom.Adj 1 2 by decide) with h1 | h1 <;>
  rcases hc (show doubleBroom.Adj 0 4 by decide) with h2 | h2 <;>
  rcases hc (show doubleBroom.Adj 3 9 by decide) with h3 | h3 <;>
  exact three_le_encard h1 h2 h3 (by decide)

theorem crosscutNum_doubleBroom : crosscutNum doubleBroom = 3 := by
  apply le_antisymm
  · refine (crosscutNum_le (I := {0, 3}) ?_).trans ?_
    · intro a ha b hb _
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide
    · have h1 : ({0, 3} : Set (Fin 14)).encard = 2 := Set.encard_pair (by decide)
      have h2 : (doubleBroom.induce ({0, 3} : Set (Fin 14))ᶜ).edgeSet.encard ≤ 1 := by
        rw [Set.encard_le_one_iff]
        have key : ∀ a b : Fin 14, a ≠ 0 → a ≠ 3 → b ≠ 0 → b ≠ 3 → doubleBroom.Adj a b →
            s(a, b) = s(1, 2) := by decide +kernel
        have : ∀ e ∈ (doubleBroom.induce ({0, 3} : Set (Fin 14))ᶜ).edgeSet,
            e.map Subtype.val = s(1, 2) := by
          intro e he
          induction e with
          | _ a b =>
            have ha := a.2
            have hb := b.2
            simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
              not_or] at ha hb
            exact key _ _ ha.1 ha.2 hb.1 hb.2 he
        intro e e' he he'
        exact Sym2.map.injective Subtype.val_injective ((this e he).trans (this e' he').symm)
      rw [h1]
      calc (2 : ℕ∞) + _ ≤ 2 + 1 := by gcongr
        _ = 3 := by norm_num
  · exact three_le_vertexCoverNum_doubleBroom.trans (vertexCoverNum_le_crosscutNum _)

theorem vertexCoverNum_doubleBroom : doubleBroom.vertexCoverNum = 3 :=
  le_antisymm ((vertexCoverNum_le_crosscutNum _).trans crosscutNum_doubleBroom.le)
    three_le_vertexCoverNum_doubleBroom

theorem crosscutNum_doubleBroom_deleteEdges :
    crosscutNum (doubleBroom.deleteEdges {s(1, 2)}) = 2 := by
  apply le_antisymm
  · refine (crosscutNum_le (I := {0, 3}) ?_).trans ?_
    · intro a ha b hb _
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        simp only [SimpleGraph.deleteEdges_adj, not_and'] <;> intro _ <;> decide
    · have h1 : ({0, 3} : Set (Fin 14)).encard = 2 := Set.encard_pair (by decide)
      have h2 : ((doubleBroom.deleteEdges {s(1, 2)}).induce
          ({0, 3} : Set (Fin 14))ᶜ).edgeSet = ∅ := by
        have key : ∀ a b : Fin 14, a ≠ 0 → a ≠ 3 → b ≠ 0 → b ≠ 3 → doubleBroom.Adj a b →
            s(a, b) = s(1, 2) := by decide +kernel
        rw [Set.eq_empty_iff_forall_notMem]
        intro e he
        induction e with
        | _ a b =>
          have ha := a.2
          have hb := b.2
          simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
            not_or] at ha hb
          have he' : (doubleBroom.deleteEdges {s(1, 2)}).Adj a b := he
          rw [SimpleGraph.deleteEdges_adj] at he'
          exact he'.2 (key _ _ ha.1 ha.2 hb.1 hb.2 he'.1)
      rw [h1, h2]; simp
  · refine le_trans ?_ (vertexCoverNum_le_crosscutNum _)
    obtain ⟨s, hs, hc⟩ := (doubleBroom.deleteEdges {s(1, 2)}).vertexCoverNum_exists
    rw [← hs]
    have e1 : (doubleBroom.deleteEdges {s(1, 2)}).Adj 0 4 := by
      rw [SimpleGraph.deleteEdges_adj]; exact ⟨by decide, by simp⟩
    have e2 : (doubleBroom.deleteEdges {s(1, 2)}).Adj 3 9 := by
      rw [SimpleGraph.deleteEdges_adj]; exact ⟨by decide, by simp⟩
    have two : ∀ {a b : Fin 14}, a ∈ s → b ∈ s → a ≠ b → 2 ≤ s.encard := fun ha hb hab => by
      rw [← Set.encard_pair hab]
      exact Set.encard_le_encard (by simp [Set.insert_subset_iff, ha, hb])
    rcases hc e1 with h2 | h2 <;> rcases hc e2 with h3 | h3 <;> exact two h2 h3 (by decide)

/-- The middle edge of the path is critical. -/
theorem isCriticalEdge_doubleBroom : IsCriticalEdge doubleBroom s(1, 2) := by
  refine ⟨by decide, ?_⟩
  rw [crosscutNum_doubleBroom_deleteEdges, crosscutNum_doubleBroom]
  exact ENat.natCast_lt_natCast.2 (by norm_num : 2 < 3)

/-- Every independent cover is one of the two colour classes, and both have seven vertices. -/
theorem indepCoverNum_doubleBroom : indepCoverNum doubleBroom = 7 := by
  have key : ∀ s : Finset (Fin 14), (∀ a b, doubleBroom.Adj a b → (a ∈ s ↔ b ∉ s)) →
      #s = 7 := by
    intro s h
    have h' : ∀ b, b ≠ 0 → (broomParent b ∈ s ↔ b ∉ s) := fun b hb =>
      h _ _ ((by decide : ∀ b, b ≠ 0 → doubleBroom.Adj (broomParent b) b) b hb)
    have h1 := h' 1 (by decide)
    have h2 := h' 2 (by decide)
    have h3 := h' 3 (by decide)
    simp only [broomParent, Matrix.cons_val] at h1 h2 h3
    have h4 : ∀ b, b ≠ 0 → broomParent b = 0 → (0 ∈ s ↔ b ∉ s) := fun b hb hp => hp ▸ h' b hb
    have h5 : ∀ b, b ≠ 0 → broomParent b = 3 → (3 ∈ s ↔ b ∉ s) := fun b hb hp => hp ▸ h' b hb
    have cl : ∀ b : Fin 14, b = 0 ∨ b = 2 ∨ b = 3 ∨ (b ≠ 0 ∧ broomParent b = 0) ∨
        (b ≠ 0 ∧ broomParent b = 3) := by decide
    have hs : s = {0, 2, 9, 10, 11, 12, 13} ∨ s = {1, 3, 4, 5, 6, 7, 8} := by
      by_cases h0 : (0 : Fin 14) ∈ s
      · left
        have hm : ∀ b : Fin 14, b ∈ ({0, 2, 9, 10, 11, 12, 13} : Finset (Fin 14)) ↔
            b = 0 ∨ b = 2 ∨ (b ≠ 0 ∧ broomParent b = 3) := by decide
        have d : ∀ b, broomParent b = 0 → b ≠ 2 ∧ broomParent b ≠ 3 := by decide
        have d3 : (3 : Fin 14) ≠ 0 ∧ (3 : Fin 14) ≠ 2 ∧ broomParent 3 ≠ 3 := by decide
        ext b
        rw [hm]
        rcases cl b with rfl | rfl | rfl | ⟨hb, hp⟩ | ⟨hb, hp⟩
        · tauto
        · tauto
        · tauto
        · have := h4 b hb hp; have := d b hp; tauto
        · have := h5 b hb hp; tauto
      · right
        have hm : ∀ b : Fin 14, b ∈ ({1, 3, 4, 5, 6, 7, 8} : Finset (Fin 14)) ↔
            b = 3 ∨ (b ≠ 0 ∧ broomParent b = 0) := by decide
        have d : ∀ b, broomParent b = 3 → b ≠ 3 ∧ broomParent b ≠ 0 := by decide
        have d3 : (2 : Fin 14) ≠ 3 ∧ (0 : Fin 14) ≠ 3 ∧ broomParent 2 ≠ 0 := by decide
        ext b
        rw [hm]
        rcases cl b with rfl | rfl | rfl | ⟨hb, hp⟩ | ⟨hb, hp⟩
        · tauto
        · tauto
        · tauto
        · have := h4 b hb hp; tauto
        · have := h5 b hb hp; have := d b hp; tauto
    rcases hs with rfl | rfl <;> rfl
  apply le_antisymm
  · refine (iInf₂_le (↑({1, 3, 4, 5, 6, 7, 8} : Finset (Fin 14)) : Set (Fin 14)) ⟨?_, ?_⟩).trans ?_
    · rw [Set.encard_coe_eq_coe_finsetCard]; rfl
    · have : ∀ a ∈ ({1, 3, 4, 5, 6, 7, 8} : Finset (Fin 14)),
        ∀ b ∈ ({1, 3, 4, 5, 6, 7, 8} : Finset (Fin 14)), ¬ doubleBroom.Adj a b := by decide
      exact fun a ha b hb _ => this a ha b hb
    · have : ∀ a b, doubleBroom.Adj a b → a ∈ ({1, 3, 4, 5, 6, 7, 8} : Finset (Fin 14)) ∨
        b ∈ ({1, 3, 4, 5, 6, 7, 8} : Finset (Fin 14)) := by decide
      exact this
  · refine le_iInf₂ fun I hI => ?_
    classical
    have := key I.toFinset fun a b hab => by
      have h1 := hI.2 hab
      have h2 : a ∈ I → b ∈ I → False := fun ha hb => hI.1 ha hb hab.ne hab
      simp only [Set.mem_toFinset]
      exact ⟨fun ha hb => h2 ha hb, h1.resolve_right⟩
    calc (7 : ℕ∞) = ((7 : ℕ) : ℕ∞) := rfl
      _ = (#I.toFinset : ℕ∞) := by rw [this]
      _ ≤ _ := (Set.encard_eq_coe_toFinset_card I).ge

section config
variable {V : Type*} [DecidableEq V] {H : Finset (Finset V)}

/-- The neighbours of the first centre. -/
def leftNbr : Fin 6 → Fin 14 := ![1, 4, 5, 6, 7, 8]

/-- The neighbours of the second centre. -/
def rightNbr : Fin 6 → Fin 14 := ![2, 9, 10, 11, 12, 13]

lemma adj_leftNbr : ∀ i, doubleBroom.Adj 0 (leftNbr i) := by decide

lemma adj_rightNbr : ∀ i, doubleBroom.Adj 3 (rightNbr i) := by decide

lemma adj_one_two : doubleBroom.Adj 1 2 := by decide

/-- The vertices of the expansion, grouped by the two stars and the remaining three vertices. -/
def configIdx : (Fin 6 ⊕ Fin 6) ⊕ ((Fin 6 ⊕ Fin 6) ⊕ Fin 3) → Fin 14 ⊕ doubleBroom.edgeSet :=
  Sum.elim (Sum.elim (fun i => .inl (leftNbr i)) fun i => .inr ⟨s(0, leftNbr i), adj_leftNbr i⟩)
    (Sum.elim (Sum.elim (fun i => .inl (rightNbr i))
      fun i => .inr ⟨s(3, rightNbr i), adj_rightNbr i⟩)
      ![.inl 0, .inl 3, .inr ⟨s(1, 2), adj_one_two⟩])

lemma configIdx_injective : Function.Injective configIdx := by decide +kernel

/-- The two stars and the middle triple of a copy of the expanded tree. -/
theorem exists_config_of_containsExpansion (h : ContainsExpansion doubleBroom H) :
    ∃ (x x' m : V) (p q p' q' : Fin 6 → V),
      Function.Injective (Sum.elim (Sum.elim p q) (Sum.elim (Sum.elim p' q') ![x, x', m])) ∧
      (∀ i, {x, p i, q i} ∈ H) ∧ (∀ i, {x', p' i, q' i} ∈ H) ∧ {p 0, p' 0, m} ∈ H := by
  obtain ⟨f, g, hf, hg, hfg, hH⟩ := h.exists_maps
  have hΦ : Function.Injective (Sum.elim f g) := by
    rintro (a | a) (b | b) hab
    · exact congrArg _ (hf hab)
    · exact absurd hab.symm (hfg _ _)
    · exact absurd hab (hfg _ _)
    · exact congrArg _ (hg hab)
  refine ⟨f 0, f 3, g ⟨s(1, 2), adj_one_two⟩, fun i => f (leftNbr i),
    fun i => g ⟨s(0, leftNbr i), adj_leftNbr i⟩, fun i => f (rightNbr i),
    fun i => g ⟨s(3, rightNbr i), adj_rightNbr i⟩, ?_, fun i => hH _ _ (adj_leftNbr i),
    fun i => hH _ _ (adj_rightNbr i), hH _ _ adj_one_two⟩
  convert hΦ.comp configIdx_injective using 1
  ext i
  rcases i with (i | i) | (i | i) | i
  · rfl
  · rfl
  · rfl
  · rfl
  · fin_cases i <;> rfl

lemma sum_weight_le {ι V : Type*} [Fintype ι] [Fintype V] {r : ι → V}
    (hr : Function.Injective r) (w : V → ℕ) : ∑ i, w (r i) ≤ ∑ v, w v := by
  classical
  rw [← Finset.sum_image (f := w) (g := r) (s := univ) fun a _ b _ h => hr h]
  exact Finset.sum_le_sum_of_subset (subset_univ _)

end config

section construction
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
lemma exists_partition (V : Type*) [Fintype V] (a b c : ℕ) (h : Fintype.card V = a + b + c) :
    ∃ W Z Y : Finset V, Disjoint W Z ∧ Disjoint W Y ∧ Disjoint Z Y ∧ #W = a ∧ #Z = b ∧ #Y = c := by
  classical
  obtain ⟨W, -, hW⟩ := exists_subset_card_eq (s := (univ : Finset V)) (n := a)
    (by rw [card_univ, h]; omega)
  obtain ⟨Z, hZW, hZ⟩ := exists_subset_card_eq (s := Wᶜ) (n := b) (by rw [card_compl, h, hW]; omega)
  have hWZ : Disjoint W Z := (disjoint_compl_right).mono_right hZW
  refine ⟨W, Z, (W ∪ Z)ᶜ, hWZ, ?_, ?_, hW, hZ, ?_⟩
  · exact disjoint_compl_right.mono_left subset_union_left
  · exact disjoint_compl_right.mono_left subset_union_right
  · rw [card_compl, h, card_union_of_disjoint hWZ, hW, hZ]; omega

/-- The system in the written proof: all triples in `W ∪ Y` meeting `W`, and all triples with
two vertices in `Z` and one in `Y`. -/
def linearExample (W Z Y : Finset V) : Finset (Finset V) :=
  (powersetCard 3 (W ∪ Y) \ powersetCard 3 Y) ∪
    (powersetCard 2 Z ×ˢ Y).image fun p => insert p.2 p.1

variable {W Z Y : Finset V}

omit [Fintype V] in
lemma linearExample_cases (hZY : Disjoint Z Y)
    {x a b : V} (h : {x, a, b} ∈ linearExample W Z Y) :
    (x ∈ W ∪ Y ∧ a ∈ W ∪ Y ∧ b ∈ W ∪ Y ∧ (x ∈ W ∨ a ∈ W ∨ b ∈ W)) ∨
      (x ∈ Y ∧ a ∈ Z ∧ b ∈ Z) ∨ (x ∈ Z ∧ a ∈ Y ∧ b ∈ Z) ∨ (x ∈ Z ∧ a ∈ Z ∧ b ∈ Y) := by
  rcases mem_union.1 h with h | h
  · left
    rw [mem_sdiff, mem_powersetCard, mem_powersetCard] at h
    obtain ⟨⟨h1, h3⟩, h2⟩ := h
    simp only [insert_subset_iff, singleton_subset_iff] at h1 h2
    refine ⟨h1.1, h1.2.1, h1.2.2, ?_⟩
    simp only [mem_union] at h1
    tauto
  · right
    obtain ⟨⟨e, y⟩, he, hxe⟩ := mem_image.1 h
    rw [mem_product, mem_powersetCard] at he
    obtain ⟨⟨heZ, he2⟩, hy⟩ := he
    obtain ⟨c, d, hcd, rfl⟩ := card_eq_two.1 he2
    simp only [insert_subset_iff, singleton_subset_iff] at heZ
    have hyc : y ≠ c := fun h => disjoint_left.1 hZY heZ.1 (h ▸ hy)
    have hyd : y ≠ d := fun h => disjoint_left.1 hZY heZ.2 (h ▸ hy)
    simp only [Finset.ext_iff, mem_insert, mem_singleton] at hxe
    have h1 := hxe y
    have h2 := hxe c
    have h3 := hxe d
    simp only [true_or, or_true, true_iff] at h1 h2 h3
    grind

theorem linearExample_free (hWZ : Disjoint W Z) (hWY : Disjoint W Y) (hZY : Disjoint Z Y)
    (hW : #W = 2) (hZ : #Z = 6) : ExpansionFree doubleBroom (linearExample W Z Y) := by
  constructor
  · intro e he
    rcases mem_union.1 he with h | h
    · exact (mem_powersetCard.1 (mem_sdiff.1 h).1).2
    · obtain ⟨⟨e, y⟩, he', rfl⟩ := mem_image.1 h
      obtain ⟨he, hy⟩ := mem_product.1 he'
      rw [mem_powersetCard] at he
      rw [card_insert_of_notMem fun h => disjoint_left.1 hZY (he.1 h) hy, he.2]
  · intro hc
    obtain ⟨x, x', m, p, q, p', q', hinj, h1, h2, h3⟩ := exists_config_of_containsExpansion hc
    have key : ∀ (x : V) (p q : Fin 6 → V),
        Function.Injective (Sum.elim p q) → (∀ i, x ≠ p i ∧ x ≠ q i) →
        (∀ i, {x, p i, q i} ∈ linearExample W Z Y) → x ∈ W := by
      intro x p q hi hx hH
      by_contra hxW
      have hs1 := sum_weight_le hi fun v => (if v ∈ W then 2 else 0) + if v ∈ Z then 1 else 0
      have hs2 := sum_weight_le hi fun v => if v ∈ Z.erase x then 1 else 0
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] at hs1 hs2
      by_cases hxZ : x ∈ Z
      · have : ∀ i : Fin 6, 1 ≤ (if p i ∈ Z.erase x then 1 else 0) +
            if q i ∈ Z.erase x then 1 else 0 := by
          intro i
          have := linearExample_cases hZY (hH i)
          have a1 := (hx i).1.symm
          have a2 := (hx i).2.symm
          have a3 : x ∉ Y := disjoint_left.1 hZY hxZ
          simp only [mem_erase, mem_union] at this ⊢
          have : p i ∈ Z ∨ q i ∈ Z := by tauto
          rcases this with h | h <;> simp [h, a1, a2]
        have h6 := Finset.sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin 6))) => this i
        have h5 : ∑ v, (if v ∈ Z.erase x then 1 else 0) = 5 := by
          rw [Finset.sum_ite_mem, univ_inter, sum_const, card_erase_of_mem hxZ, hZ]; rfl
        rw [h5] at hs2
        have := h6.trans (Finset.sum_add_distrib.le.trans hs2)
        norm_num at this
      · have : ∀ i : Fin 6, 2 ≤ (if p i ∈ W then 2 else 0) + (if p i ∈ Z then 1 else 0) +
            ((if q i ∈ W then 2 else 0) + if q i ∈ Z then 1 else 0) := by
          intro i
          have := linearExample_cases hZY (hH i)
          have : p i ∈ W ∨ q i ∈ W ∨ (p i ∈ Z ∧ q i ∈ Z) := by tauto
          rcases this with h | h | h
          · rw [ite_eq_left h]; omega
          · rw [ite_eq_left h]; omega
          · rw [ite_eq_left h.1, ite_eq_left h.2]; omega
        have h6 := Finset.sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin 6))) => this i
        have h5 : ∑ v, ((if v ∈ W then 2 else 0) + if v ∈ Z then 1 else 0) = 10 := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.sum_ite_mem, univ_inter,
            univ_inter, sum_const, sum_const, hW, hZ]; rfl
        rw [h5] at hs1
        have := h6.trans (Finset.sum_add_distrib.le.trans hs1)
        norm_num at this
    have ne : ∀ i j, i ≠ j → Sum.elim (Sum.elim p q) (Sum.elim (Sum.elim p' q') ![x, x', m]) i ≠
      Sum.elim (Sum.elim p q) (Sum.elim (Sum.elim p' q') ![x, x', m]) j := fun i j => hinj.ne
    have hx : x ∈ W := key x p q (hinj.comp Sum.inl_injective)
      (fun i => ⟨ne (.inr (.inr 0)) (.inl (.inl i)) (by simp),
        ne (.inr (.inr 0)) (.inl (.inr i)) (by simp)⟩) h1
    have hx' : x' ∈ W := key x' p' q'
      ((hinj.comp Sum.inr_injective).comp Sum.inl_injective)
      (fun i => ⟨ne (.inr (.inr 1)) (.inr (.inl (.inl i))) (by simp),
        ne (.inr (.inr 1)) (.inr (.inl (.inr i))) (by simp)⟩) h2
    have hxx : x ≠ x' := ne (.inr (.inr 0)) (.inr (.inr 1)) (by simp)
    have hWe : W = {x, x'} := (eq_of_subset_of_card_le (by simp [insert_subset_iff, hx, hx'])
      (by rw [hW, card_pair hxx])).symm
    have nW : ∀ v, v ≠ x → v ≠ x' → v ∉ W := fun v h h' => by simp [hWe, h, h']
    have a1 : p 0 ∉ W := nW _ (ne (.inl (.inl 0)) (.inr (.inr 0)) (by simp))
      (ne (.inl (.inl 0)) (.inr (.inr 1)) (by simp))
    have a2 : p' 0 ∉ W := nW _ (ne (.inr (.inl (.inl 0))) (.inr (.inr 0)) (by simp))
      (ne (.inr (.inl (.inl 0))) (.inr (.inr 1)) (by simp))
    have a3 : m ∉ W := nW _ (ne (.inr (.inr 2)) (.inr (.inr 0)) (by simp))
      (ne (.inr (.inr 2)) (.inr (.inr 1)) (by simp))
    have b1 := linearExample_cases hZY (h1 0)
    have b2 := linearExample_cases hZY (h2 0)
    have b3 := linearExample_cases hZY h3
    have c1 := disjoint_left.1 hWZ hx
    have c2 := disjoint_left.1 hWY hx
    have c3 := disjoint_left.1 hWZ hx'
    have c4 := disjoint_left.1 hWY hx'
    have c5 : p 0 ∈ Y → p 0 ∉ Z := fun h h' => disjoint_left.1 hZY h' h
    have c6 : p' 0 ∈ Y → p' 0 ∉ Z := fun h h' => disjoint_left.1 hZY h' h
    simp only [mem_union] at b1 b2 b3
    have d1 : p 0 ∈ Y := by
      rcases b1 with h | h | h | h
      exacts [h.2.1.resolve_left a1, absurd h.1 c2, absurd h.1 c1, absurd h.1 c1]
    have d2 : p' 0 ∈ Y := by
      rcases b2 with h | h | h | h
      exacts [h.2.1.resolve_left a2, absurd h.1 c4, absurd h.1 c3, absurd h.1 c3]
    rcases b3 with h | h | h | h
    · rcases h.2.2.2 with h | h | h
      exacts [a1 h, a2 h, a3 h]
    exacts [c6 d2 h.2.1, c5 d1 h.1, c5 d1 h.1]

omit [Fintype V] in
theorem card_linearExample (hWZ : Disjoint W Z) (hWY : Disjoint W Y) (hZY : Disjoint Z Y)
    (hW : #W = 2) (hZ : #Z = 6) : #(linearExample W Z Y) = #Y ^ 2 + 15 * #Y := by
  rw [linearExample, card_union_of_disjoint, card_sdiff_of_subset
    (powersetCard_mono subset_union_right), card_powersetCard, card_powersetCard,
    card_union_of_disjoint hWY, hW, card_image_of_injOn, card_product, card_powersetCard, hZ]
  · have h1 : (2 + #Y).choose 3 = (#Y).choose 3 + #Y ^ 2 := by
      generalize #Y = m
      induction m with
      | zero => rfl
      | succ m ih =>
        have e1 : (2 + (m + 1)).choose 3 = (2 + m).choose 2 + (2 + m).choose 3 := by
          rw [show 2 + (m + 1) = (2 + m) + 1 by ring]; rfl
        have e2 : (m + 1).choose 3 = m.choose 2 + m.choose 3 := rfl
        have e3 : (2 + m).choose 2 = m.choose 2 + (2 * m + 1) := by
          rw [show 2 + m = (m + 1) + 1 by ring]
          change (m + 1).choose 1 + (m + 1).choose 2 = _
          have : (m + 1).choose 2 = m.choose 1 + m.choose 2 := rfl
          rw [this, Nat.choose_one_right, Nat.choose_one_right]; ring
        rw [e1, e2, e3, ih]; ring
    rw [h1, show Nat.choose 6 2 = 15 by rfl]
    omega
  · rintro ⟨e, y⟩ h ⟨e', y'⟩ h' heq
    simp only [coe_product, Set.mem_prod, mem_coe, mem_powersetCard] at h h'
    have n1 : ∀ v ∈ e, v ∉ Y := fun v hv => disjoint_left.1 hZY (h.1.1 hv)
    have n2 : ∀ v ∈ e', v ∉ Y := fun v hv => disjoint_left.1 hZY (h'.1.1 hv)
    simp only [Finset.ext_iff, mem_insert] at heq
    have hy : y = y' := by
      rcases (heq y).1 (.inl rfl) with h0 | h0
      · exact h0
      · exact absurd h.2 (n2 _ h0)
    subst hy
    refine Prod.ext ?_ rfl
    ext v
    have := heq v
    by_cases hv : v = y
    · subst hv; exact ⟨fun h0 => absurd h.2 (n1 _ h0), fun h0 => absurd h.2 (n2 _ h0)⟩
    · tauto
  · rw [disjoint_left]
    intro e he he'
    obtain ⟨⟨f, y⟩, hf, rfl⟩ := mem_image.1 he'
    rw [mem_product, mem_powersetCard] at hf
    obtain ⟨c, hc⟩ : f.Nonempty := card_pos.1 (by rw [hf.1.2]; norm_num)
    have := (mem_powersetCard.1 (mem_sdiff.1 he).1).1 (mem_insert_of_mem hc)
    rcases mem_union.1 this with h | h
    · exact disjoint_left.1 hWZ h (hf.1.1 hc)
    · exact disjoint_left.1 hZY (hf.1.1 hc) h

end construction

/-- The number of triples meeting a fixed pair of vertices is `(n - 2)²`. -/
theorem choose_three_sub (n : ℕ) (hn : 2 ≤ n) :
    n.choose 3 - (n - 2).choose 3 = (n - 2) ^ 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [Nat.add_sub_cancel]
  induction m with
  | zero => rfl
  | succ m ih =>
    have e1 : (m + 1 + 2).choose 3 = (m + 1).choose 1 + (m + 1).choose 2 + (m + 2).choose 3 := rfl
    have e2 : (m + 1).choose 3 = m.choose 2 + m.choose 3 := rfl
    have e3 : (m + 1).choose 2 = m.choose 1 + m.choose 2 := rfl
    have e4 : m.choose 3 ≤ (m + 2).choose 3 := Nat.choose_le_choose _ (by omega)
    have := ih (by omega)
    rw [Nat.choose_one_right] at e1 e3
    have : (m + 1) ^ 2 = m ^ 2 + 2 * m + 1 := by ring
    omega

/-- **Theorem of the short note.** For every `n ≥ 21` the expansion of the double broom has
extremal number at least `C(n,3) - C(n-2,3) + 3(n-20)`. -/
theorem exTriples_doubleBroom_lower (n : ℕ) (hn : 21 ≤ n) :
    n.choose 3 - (n - 2).choose 3 + 3 * (n - 20) ≤ exTriples n doubleBroom := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 8 ≤ n by omega)
  obtain ⟨W, Z, Y, hWZ, hWY, hZY, hW, hZ, hY⟩ := exists_partition (Fin (m + 8)) 2 6 m
    (by rw [Fintype.card_fin]; ring)
  have h := card_le_exTriples (linearExample_free hWZ hWY hZY hW hZ)
  rw [card_linearExample hWZ hWY hZY hW hZ, hY] at h
  rw [Fintype.card_fin] at h
  rw [choose_three_sub _ (by omega)]
  refine le_trans ?_ h
  have : (m + 8 - 2) ^ 2 = m ^ 2 + 12 * m + 36 := by
    rw [show m + 8 - 2 = m + 6 by omega]; ring
  omega

/-- The proposed value for this tree, `C(n,3) - C(n-σ+1,3)` with `σ = 3`, is exceeded for every
`n ≥ 21`, although the tree satisfies `τ = σ` and has a critical edge. -/
theorem edgeCritical_question_false :
    doubleBroom.IsTree ∧ doubleBroom.vertexCoverNum = crosscutNum doubleBroom ∧
      (∃ e, IsCriticalEdge doubleBroom e) ∧ crosscutNum doubleBroom = 3 ∧
      ∀ n, 21 ≤ n → n.choose 3 - (n - 2).choose 3 < exTriples n doubleBroom :=
  ⟨doubleBroom_isTree, by rw [vertexCoverNum_doubleBroom, crosscutNum_doubleBroom],
    ⟨_, isCriticalEdge_doubleBroom⟩, crosscutNum_doubleBroom, fun n hn =>
      lt_of_lt_of_le (by omega) (exTriples_doubleBroom_lower n hn)⟩

end EdgeCriticalTreeTriples
