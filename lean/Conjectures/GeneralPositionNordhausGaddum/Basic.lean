import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# General-position Nordhaus–Gaddum: basic definitions

Definitions of general-position sets (via geodesics of `SimpleGraph.dist`), the independent
general-position chromatic number, colourings of vertex subsets, components inside a vertex
subset, and matchings inside a vertex subset.
-/

open Finset

namespace GeneralPositionNordhausGaddum

open SimpleGraph

noncomputable section

open Classical

set_option linter.unusedSectionVars false

variable {V : Type*} [DecidableEq V]

/-! ## General position -/

/-- `S` is in general position in `G`: no geodesic (shortest walk) of `G` contains three distinct
vertices of `S`. -/
def IsGPSet (G : SimpleGraph V) (S : Set V) : Prop :=
  ∀ ⦃u w : V⦄ (p : G.Walk u w), p.length = G.dist u w →
    ∀ ⦃a b c : V⦄, a ∈ S → b ∈ S → c ∈ S → a ≠ b → a ≠ c → b ≠ c →
      a ∈ p.support → b ∈ p.support → c ∈ p.support → False

/-- A colouring all of whose colour classes are independent sets in general position. -/
def IsIGPColoring (G : SimpleGraph V) {α : Type*} (f : V → α) : Prop :=
  ∀ a : α, G.IsIndepSet {v | f v = a} ∧ IsGPSet G {v | f v = a}

/-- The independent general-position chromatic number `χ_{gp,i}(G)`: the least number of
independent general-position sets partitioning `V(G)`. -/
def igpChromaticNumber [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ f : V → Fin k, IsIGPColoring G f}

variable {G : SimpleGraph V}

lemma geodesic_getVert_dist {u w : V} (p : G.Walk u w) (hp : p.length = G.dist u w)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ p.length) :
    G.dist (p.getVert i) (p.getVert j) = j - i := by
  apply le_antisymm
  · have h1 : (p.drop i).getVert (j - i) = p.getVert j := by
      rw [Walk.drop_getVert]; congr 1; omega
    have := G.dist_le (((p.drop i).take (j - i)).copy rfl h1)
    simp only [Walk.length_copy, Walk.take_length, Walk.drop_length] at this
    omega
  · have hA := G.dist_le (p.take i)
    have hB := G.dist_le (p.drop j)
    simp only [Walk.take_length, Walk.drop_length] at hA hB
    have r1 : G.Reachable u (p.getVert i) := ⟨p.take i⟩
    have r2 : G.Reachable (p.getVert i) (p.getVert j) := (r1.symm.trans ⟨p.take j⟩)
    have t1 := r1.dist_triangle_left (p.getVert j)
    have t2 := (r1.trans r2).dist_triangle_left w
    have : min i p.length = i := by omega
    omega

/-- Three distinct vertices on a geodesic satisfy a triangle equality. -/
lemma exists_triangle_eq_of_geodesic {u w : V} (p : G.Walk u w) (hp : p.length = G.dist u w)
    {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : a ∈ p.support) (hb : b ∈ p.support) (hc : c ∈ p.support) :
    ∃ x y z : V, x ∈ ({a, b, c} : Set V) ∧ y ∈ ({a, b, c} : Set V) ∧ z ∈ ({a, b, c} : Set V) ∧
      x ≠ y ∧ y ≠ z ∧ x ≠ z ∧ G.Reachable x z ∧ G.dist x z = G.dist x y + G.dist y z := by
  obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp ha
  obtain ⟨j, rfl, hj⟩ := Walk.mem_support_iff_exists_getVert.mp hb
  obtain ⟨l, rfl, hl⟩ := Walk.mem_support_iff_exists_getVert.mp hc
  have key : ∀ x y z : ℕ, x < y → y < z → z ≤ p.length →
      G.Reachable (p.getVert x) (p.getVert z) ∧
      G.dist (p.getVert x) (p.getVert z) =
        G.dist (p.getVert x) (p.getVert y) + G.dist (p.getVert y) (p.getVert z) := by
    intro x y z hxy hyz hz
    refine ⟨(Reachable.symm ⟨p.take x⟩).trans ⟨p.take z⟩, ?_⟩
    rw [geodesic_getVert_dist p hp (by omega) hz, geodesic_getVert_dist p hp (by omega) (by omega),
      geodesic_getVert_dist p hp (by omega) hz]
    omega
  have hij : i ≠ j := fun h => hab (by rw [h])
  have hil : i ≠ l := fun h => hac (by rw [h])
  have hjl : j ≠ l := fun h => hbc (by rw [h])
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases Nat.lt_or_gt_of_ne hij with h1 | h1 <;> rcases Nat.lt_or_gt_of_ne hil with h2 | h2 <;>
    rcases Nat.lt_or_gt_of_ne hjl with h3 | h3
  · obtain ⟨r, e⟩ := key i j l h1 h3 hl
    exact ⟨_, _, _, by simp, by simp, by simp, hab, hbc, hac, r, e⟩
  · obtain ⟨r, e⟩ := key i l j h2 h3 hj
    exact ⟨_, _, _, by simp, by simp, by simp, hac, hbc.symm, hab, r, e⟩
  · omega
  · obtain ⟨r, e⟩ := key l i j h2 h1 hj
    exact ⟨_, _, _, by simp, by simp, by simp, hac.symm, hab, hbc.symm, r, e⟩
  · obtain ⟨r, e⟩ := key j i l h1 h2 hl
    exact ⟨_, _, _, by simp, by simp, by simp, hab.symm, hac, hbc, r, e⟩
  · omega
  · obtain ⟨r, e⟩ := key j l i h3 h2 hi
    exact ⟨_, _, _, by simp, by simp, by simp, hbc, hac.symm, hab.symm, r, e⟩
  · obtain ⟨r, e⟩ := key l j i h3 h1 hi
    exact ⟨_, _, _, by simp, by simp, by simp, hbc.symm, hab.symm, hac.symm, r, e⟩

/-- A set is in general position if no three distinct members satisfy a triangle equality
between reachable endpoints. -/
lemma isGPSet_of_metric {S : Set V}
    (h : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x ≠ y → y ≠ z → x ≠ z → G.Reachable x z →
      G.dist x z ≠ G.dist x y + G.dist y z) : IsGPSet G S := by
  intro u w p hp a b c ha hb hc hab hac hbc ha' hb' hc'
  obtain ⟨x, y, z, hx, hy, hz, hxy, hyz, hxz, hr, he⟩ :=
    exists_triangle_eq_of_geodesic p hp hab hac hbc ha' hb' hc'
  have mem : ∀ t ∈ ({a, b, c} : Set V), t ∈ S := by
    intro t ht
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    rcases ht with rfl | rfl | rfl <;> assumption
  exact h x (mem x hx) y (mem y hy) z (mem z hz) hxy hyz hxz hr he

lemma isGPSet_of_card_le_two {S : Set V} (h : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S,
    x = y ∨ y = z ∨ x = z) : IsGPSet G S := by
  intro u w p hp a b c ha hb hc hab hac hbc _ _ _
  rcases h a ha b hb c hc with h | h | h <;> contradiction

lemma isGPSet_empty : IsGPSet G (∅ : Set V) := by
  intro u w p hp a b c ha; simp at ha

/-- Upper bound for `igpChromaticNumber` from any colouring. -/
lemma igpChromaticNumber_le_card_image [Fintype V] {α : Type*} [DecidableEq α] (f : V → α)
    (hf : IsIGPColoring G f) : igpChromaticNumber G ≤ (univ.image f).card := by
  classical
  set s := univ.image f
  let e := s.equivFin
  let g : V → Fin s.card := fun v => e ⟨f v, mem_image_of_mem f (mem_univ v)⟩
  apply Nat.sInf_le
  refine ⟨g, fun i => ?_⟩
  by_cases hi : ∃ v, g v = i
  · obtain ⟨v, rfl⟩ := hi
    have hset : {w | g w = g v} = {w | f w = f v} := by
      ext w
      simp only [Set.mem_ofPred_eq, g, EmbeddingLike.apply_eq_iff_eq, Subtype.mk.injEq]
    rw [hset]; exact hf (f v)
  · simp only [not_exists] at hi
    have hset : {w | g w = i} = (∅ : Set V) := by
      ext w; simp [hi w]
    rw [hset]; exact ⟨Set.pairwise_empty _, isGPSet_empty⟩

/-! ## Colourings of vertex subsets -/

/-- `f` is a proper colouring of `J` on the vertex set `S`. -/
def Proper (J : SimpleGraph V) (S : Finset V) {α : Type*} (f : V → α) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, J.Adj u v → f u ≠ f v

/-- Chromatic number of the induced subgraph `J[S]`. -/
def chiOn (J : SimpleGraph V) (S : Finset V) : ℕ :=
  sInf {n | ∃ f : V → V, Proper J S f ∧ (S.image f).card = n}

variable {J : SimpleGraph V}

lemma chiOn_le_card_image {S : Finset V} {α : Type*} [DecidableEq α] (f : V → α) (hf : Proper J S f) :
    chiOn J S ≤ (S.image f).card := by
  let g : V → V := fun v => if h : ∃ u ∈ S, f u = f v then h.choose else v
  have hg : ∀ v ∈ S, f (g v) = f v ∧ g v ∈ S := by
    intro v hv
    have h : ∃ u ∈ S, f u = f v := ⟨v, hv, rfl⟩
    simp only [g, h, ↓reduceDIte]
    exact ⟨h.choose_spec.2, h.choose_spec.1⟩
  have hgf : ∀ u ∈ S, ∀ v ∈ S, (g u = g v ↔ f u = f v) := by
    intro u hu v hv
    constructor
    · intro h; rw [← (hg u hu).1, ← (hg v hv).1, h]
    · intro h
      have hu' : ∃ x ∈ S, f x = f u := ⟨u, hu, rfl⟩
      have hv' : ∃ x ∈ S, f x = f v := ⟨v, hv, rfl⟩
      simp only [g, hu', hv', ↓reduceDIte]
      have : (fun x => x ∈ S ∧ f x = f u) = (fun x => x ∈ S ∧ f x = f v) := by
        funext x; rw [h]
      simp only [this]
  apply Nat.sInf_le
  refine ⟨g, fun u hu v hv huv h => hf u hu v hv huv ((hgf u hu v hv).mp h), ?_⟩
  apply le_antisymm
  · -- the map `g`-image → `f`-image is injective
    have : (S.image g).card ≤ ((S.image g).image f).card := by
      apply le_of_eq; symm
      apply card_image_of_injOn
      intro x hx y hy hxy
      simp only [coe_image, Set.mem_image, mem_coe] at hx hy
      obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨b, hb, rfl⟩ := hy
      exact (hgf a ha b hb).mpr (by rw [← (hg a ha).1, ← (hg b hb).1]; exact hxy)
    refine this.trans (card_le_card ?_)
    intro c hc
    simp only [mem_image] at hc ⊢
    obtain ⟨x, ⟨a, ha, rfl⟩, rfl⟩ := hc
    exact ⟨a, ha, (hg a ha).1.symm⟩
  · apply card_le_card_of_surjOn f
    intro c hc
    simp only [coe_image, Set.mem_image, mem_coe] at hc
    obtain ⟨a, ha, rfl⟩ := hc
    exact ⟨g a, by simp only [mem_coe, mem_image]; exact ⟨a, ha, rfl⟩, (hg a ha).1⟩

lemma exists_optimal (J : SimpleGraph V) (S : Finset V) :
    ∃ f : V → V, Proper J S f ∧ (S.image f).card = chiOn J S := by
  have hne : {n | ∃ f : V → V, Proper J S f ∧ (S.image f).card = n}.Nonempty :=
    ⟨_, id, fun _ _ _ _ h => J.ne_of_adj h, rfl⟩
  exact Nat.sInf_mem hne

lemma chiOn_mono {S T : Finset V} (h : S ⊆ T) : chiOn J S ≤ chiOn J T := by
  obtain ⟨f, hf, hc⟩ := exists_optimal J T
  rw [← hc]
  exact (chiOn_le_card_image f (fun u hu v hv => hf u (h hu) v (h hv))).trans
    (card_le_card (image_subset_image h))

lemma chiOn_le_card (S : Finset V) : chiOn J S ≤ S.card :=
  (chiOn_le_card_image id (fun _ _ _ _ h => J.ne_of_adj h)).trans card_image_le

/-- Colour two sets with disjoint palettes. -/
lemma chiOn_union_le (S T : Finset V) : chiOn J (S ∪ T) ≤ chiOn J S + chiOn J T := by
  obtain ⟨f, hf, hfc⟩ := exists_optimal J S
  obtain ⟨g, hg, hgc⟩ := exists_optimal J T
  let h : V → V ⊕ V := fun v => if v ∈ S then Sum.inl (f v) else Sum.inr (g v)
  have hp : Proper J (S ∪ T) h := by
    intro u hu v hv huv
    simp only [h]
    by_cases hus : u ∈ S <;> by_cases hvs : v ∈ S <;> simp only [hus, hvs, ↓reduceIte,
      ne_eq, reduceCtorEq, not_false_eq_true, Sum.inl.injEq, Sum.inr.injEq]
    · exact hf u hus v hvs huv
    · have hu' : u ∈ T := by simp_all
      have hv' : v ∈ T := by simp_all
      exact hg u hu' v hv' huv
  refine (chiOn_le_card_image h hp).trans ?_
  rw [← hfc, ← hgc]
  calc ((S ∪ T).image h).card ≤ ((S.image f).map Function.Embedding.inl ∪
        (T.image g).map Function.Embedding.inr).card := by
          apply card_le_card
          intro c hc
          simp only [mem_image, mem_union] at hc
          obtain ⟨v, hv, rfl⟩ := hc
          simp only [h, mem_union, mem_map, mem_image, Function.Embedding.inl_apply,
            Function.Embedding.inr_apply]
          by_cases hvs : v ∈ S
          · left; exact ⟨f v, ⟨v, hvs, rfl⟩, by simp [hvs]⟩
          · right; exact ⟨g v, ⟨v, by tauto, rfl⟩, by simp [hvs]⟩
    _ ≤ _ := by
          refine (card_union_le _ _).trans ?_
          simp

lemma chiOn_insert_le (v : V) (S : Finset V) : chiOn J (insert v S) ≤ chiOn J S + 1 := by
  rw [insert_eq, union_comm]
  refine (chiOn_union_le S {v}).trans ?_
  have := chiOn_le_card (J := J) {v}
  simp at this
  omega

/-- Chromatic number is superadditive over completely joined disjoint sets. -/
lemma chiOn_join {S T : Finset V} (_hd : Disjoint S T) (hj : ∀ u ∈ S, ∀ v ∈ T, J.Adj u v) :
    chiOn J S + chiOn J T ≤ chiOn J (S ∪ T) := by
  obtain ⟨f, hf, hfc⟩ := exists_optimal J (S ∪ T)
  rw [← hfc, image_union, card_union_of_disjoint]
  · exact add_le_add (chiOn_le_card_image f (fun u hu v hv => hf u (mem_union_left _ hu) v
        (mem_union_left _ hv))) (chiOn_le_card_image f (fun u hu v hv => hf u
        (mem_union_right _ hu) v (mem_union_right _ hv)))
  · rw [Finset.disjoint_left]
    intro c hcS hcT
    simp only [mem_image] at hcS hcT
    obtain ⟨u, hu, rfl⟩ := hcS
    obtain ⟨v, hv, hvu⟩ := hcT
    exact hf u (mem_union_left _ hu) v (mem_union_right _ hv) (hj u hu v hv) hvu.symm

/-! ## Counting colour classes -/

lemma card_le_two_mul_card_image {α : Type*} [DecidableEq α] (X : Finset V) (h : V → α)
    (hfib : ∀ c, (X.filter (fun v => h v = c)).card ≤ 2) :
    X.card ≤ 2 * (X.image h).card := by
  rw [card_eq_sum_card_image h X, mul_comm, ← smul_eq_mul, ← sum_const]
  exact sum_le_sum fun c _ => hfib c

lemma two_mul_card_image_le {α : Type*} [DecidableEq α] (X : Finset V) (h : V → α) :
    2 * (X.image h).card ≤
      X.card + (X.filter (fun v => ∀ w ∈ X, h w = h v → w = v)).card := by
  set E := X.filter (fun v => ∀ w ∈ X, h w = h v → w = v)
  have hE : E.card = ((X.image h).filter (fun c => (X.filter (fun v => h v = c)).card = 1)).card
      := by
    rw [card_eq_sum_card_image h E]
    rw [card_eq_sum_ones, sum_filter]
    have hsub : E.image h ⊆ X.image h := image_subset_image (filter_subset _ _)
    rw [← sum_subset hsub]
    · apply sum_congr rfl
      intro c hc
      simp only [mem_image] at hc
      obtain ⟨v, hv, rfl⟩ := hc
      have hvX : v ∈ X := (mem_filter.mp hv).1
      have hfib : X.filter (fun w => h w = h v) = {v} := by
        ext w; simp only [mem_filter, mem_singleton]
        constructor
        · rintro ⟨hw, hwv⟩; exact (mem_filter.mp hv).2 w hw hwv
        · rintro rfl; exact ⟨hvX, rfl⟩
      have hfibE : E.filter (fun w => h w = h v) = {v} := by
        ext w; simp only [mem_filter, mem_singleton, E]
        constructor
        · rintro ⟨⟨hw, _⟩, hwv⟩; exact (mem_filter.mp hv).2 w hw hwv
        · rintro rfl; exact ⟨(mem_filter.mp hv), rfl⟩
      rw [hfib, hfibE]; simp
    · intro c hc hc'
      simp only [mem_image, not_exists, not_and] at hc'
      refine ite_eq_right_iff.mpr fun h1 => ?_
      exfalso
      obtain ⟨v, hv⟩ := card_eq_one.mp h1
      have hvX : v ∈ X.filter (fun w => h w = c) := by rw [hv]; exact mem_singleton_self v
      simp only [mem_filter] at hvX
      apply hc' v _ hvX.2
      simp only [E, mem_filter]
      refine ⟨hvX.1, fun w hw hwv => ?_⟩
      have : w ∈ X.filter (fun w => h w = c) := mem_filter.mpr ⟨hw, hwv.trans hvX.2⟩
      rw [hv] at this; exact mem_singleton.mp this
  rw [hE, card_eq_sum_card_image h X, card_eq_sum_ones (filter _ _), sum_filter, ← sum_add_distrib,
    mul_comm, ← smul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro c hc
  simp only [mem_image] at hc
  obtain ⟨v, hv, rfl⟩ := hc
  have hpos : 1 ≤ (X.filter (fun w => h w = h v)).card :=
    card_pos.mpr ⟨v, mem_filter.mpr ⟨hv, rfl⟩⟩
  split_ifs with h1 <;> omega

/-! ## Reachability and components inside a vertex set -/

/-- Reachability using only vertices of `T`. -/
def ReachIn (J : SimpleGraph V) (T : Finset V) : V → V → Prop :=
  Relation.ReflTransGen (fun a b => a ∈ T ∧ b ∈ T ∧ J.Adj a b)

/-- The component of `v` in `J[T]`. -/
def compOf (J : SimpleGraph V) (T : Finset V) (v : V) : Finset V := T.filter (ReachIn J T v)

/-- The components of `J[T]`. -/
def comps (J : SimpleGraph V) (T : Finset V) : Finset (Finset V) := T.image (compOf J T)

/-- The odd components of `J[T]`. -/
def oddComps (J : SimpleGraph V) (T : Finset V) : Finset (Finset V) :=
  (comps J T).filter (fun K => Odd K.card)

lemma ReachIn.symm {T : Finset V} {u v : V} (h : ReachIn J T u v) : ReachIn J T v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih =>
    exact Relation.ReflTransGen.head ⟨hbc.2.1, hbc.1, hbc.2.2.symm⟩ ih

lemma ReachIn.trans {T : Finset V} {u v w : V} (h : ReachIn J T u v) (h' : ReachIn J T v w) :
    ReachIn J T u w := Relation.ReflTransGen.trans h h'

lemma ReachIn.mem {T : Finset V} {u v : V} (h : ReachIn J T u v) (hu : u ∈ T) : v ∈ T := by
  induction h with
  | refl => exact hu
  | tail _ hbc _ => exact hbc.2.1

lemma ReachIn.mono {T T' : Finset V} (hT : T ⊆ T') {u v : V} (h : ReachIn J T u v) :
    ReachIn J T' u v := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact ih.tail ⟨hT hbc.1, hT hbc.2.1, hbc.2.2⟩

lemma ReachIn.reachable {T : Finset V} {u v : V} (h : ReachIn J T u v) : J.Reachable u v := by
  induction h with
  | refl => rfl
  | tail _ hbc ih => exact ih.trans hbc.2.2.reachable

lemma mem_compOf {T : Finset V} {v w : V} : w ∈ compOf J T v ↔ w ∈ T ∧ ReachIn J T v w :=
  mem_filter

lemma self_mem_compOf {T : Finset V} {v : V} (hv : v ∈ T) : v ∈ compOf J T v :=
  mem_compOf.mpr ⟨hv, Relation.ReflTransGen.refl⟩

lemma compOf_eq {T : Finset V} {v w : V} (h : w ∈ compOf J T v) : compOf J T w = compOf J T v := by
  have hr := (mem_compOf.mp h).2
  ext x; simp only [mem_compOf]
  constructor
  · rintro ⟨hx, h'⟩; exact ⟨hx, hr.trans h'⟩
  · rintro ⟨hx, h'⟩; exact ⟨hx, hr.symm.trans h'⟩

lemma compOf_subset (T : Finset V) (v : V) : compOf J T v ⊆ T := filter_subset _ _

lemma mem_comps {T K : Finset V} : K ∈ comps J T ↔ ∃ v ∈ T, compOf J T v = K := mem_image

lemma comps_subset {T K : Finset V} (hK : K ∈ comps J T) : K ⊆ T := by
  obtain ⟨v, _, rfl⟩ := mem_comps.mp hK; exact compOf_subset T v

lemma comps_nonempty {T K : Finset V} (hK : K ∈ comps J T) : K.Nonempty := by
  obtain ⟨v, hv, rfl⟩ := mem_comps.mp hK; exact ⟨v, self_mem_compOf hv⟩

lemma comps_eq_compOf {T K : Finset V} (hK : K ∈ comps J T) {v : V} (hv : v ∈ K) :
    K = compOf J T v := by
  obtain ⟨w, _, rfl⟩ := mem_comps.mp hK; exact (compOf_eq hv).symm

lemma comps_disjoint {T K K' : Finset V} (hK : K ∈ comps J T) (hK' : K' ∈ comps J T)
    (hne : K ≠ K') : Disjoint K K' := by
  rw [Finset.disjoint_left]
  intro v hv hv'
  exact hne ((comps_eq_compOf hK hv).trans (comps_eq_compOf hK' hv').symm)

lemma comps_closed {T K : Finset V} (hK : K ∈ comps J T) {v w : V} (hv : v ∈ K) (hw : w ∈ T)
    (hvw : J.Adj v w) : w ∈ K := by
  rw [comps_eq_compOf hK hv]
  exact mem_compOf.mpr ⟨hw, Relation.ReflTransGen.single ⟨comps_subset hK hv, hw, hvw⟩⟩

lemma compOf_mem_comps {T : Finset V} {v : V} (hv : v ∈ T) : compOf J T v ∈ comps J T :=
  mem_comps.mpr ⟨v, hv, rfl⟩

lemma sum_card_comps (T : Finset V) : ∑ K ∈ comps J T, K.card = T.card := by
  rw [← card_biUnion]
  · congr 1
    ext v; simp only [mem_biUnion]
    constructor
    · rintro ⟨K, hK, hv⟩; exact comps_subset hK hv
    · intro hv; exact ⟨_, compOf_mem_comps hv, self_mem_compOf hv⟩
  · intro K hK K' hK' hne; exact comps_disjoint hK hK' hne

/-! ## Matchings inside a vertex set -/

/-- `M` is a matching of `J` with all matched vertices in `S`. -/
structure IsMatchingOn (J : SimpleGraph V) (S : Finset V) (M : SimpleGraph V) : Prop where
  le : M ≤ J
  mem : ∀ ⦃u v⦄, M.Adj u v → u ∈ S
  uniq : ∀ ⦃u v w⦄, M.Adj u v → M.Adj u w → v = w

/-- The vertices of `S` covered by `M`. -/
def covered (M : SimpleGraph V) (S : Finset V) : Finset V := S.filter (fun v => ∃ w, M.Adj v w)

lemma mem_covered {M : SimpleGraph V} {S : Finset V} {v : V} :
    v ∈ covered M S ↔ v ∈ S ∧ ∃ w, M.Adj v w := mem_filter

/-- The partner of `v` in `M` (or `v` itself if unmatched). -/
def partner (M : SimpleGraph V) (v : V) : V := if h : ∃ w, M.Adj v w then h.choose else v

/-- The colour of `v` determined by a matching: its matched pair, or `{v}`. -/
def pairColor (M : SimpleGraph V) (v : V) : Sym2 V := s(v, partner M v)

lemma partner_adj {M : SimpleGraph V} {v : V} (h : ∃ w, M.Adj v w) : M.Adj v (partner M v) := by
  simp only [partner, h, ↓reduceDIte]; exact h.choose_spec

lemma partner_of_not {M : SimpleGraph V} {v : V} (h : ¬∃ w, M.Adj v w) : partner M v = v := by
  simp only [partner, h, ↓reduceDIte]

lemma IsMatchingOn.partner_eq {S : Finset V} {M : SimpleGraph V} (hM : IsMatchingOn J S M)
    {v w : V} (h : M.Adj v w) : partner M v = w :=
  hM.uniq (partner_adj ⟨w, h⟩) h

lemma IsMatchingOn.adj_of_pairColor_eq {S : Finset V} {M : SimpleGraph V}
    (_hM : IsMatchingOn J S M) {v w : V} (hvw : v ≠ w) (h : pairColor M v = pairColor M w) :
    M.Adj v w := by
  simp only [pairColor, Sym2.eq_iff] at h
  rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
  · exact absurd h1 hvw
  · by_cases hv : ∃ x, M.Adj v x
    · have := partner_adj hv; rwa [h2] at this
    · rw [partner_of_not hv] at h2; exact absurd h2 hvw

lemma IsMatchingOn.mem' {S : Finset V} {M : SimpleGraph V} (hM : IsMatchingOn J S M) {u v : V}
    (h : M.Adj u v) : v ∈ S := hM.mem h.symm

/-- Counting the colours of a matching colouring. -/
lemma IsMatchingOn.two_mul_card_image_pairColor_le {S : Finset V} {M : SimpleGraph V}
    (hM : IsMatchingOn J S M) (X : Finset V) (hX : ∀ v ∈ X, ∀ w, M.Adj v w → w ∈ X) :
    2 * (X.image (pairColor M)).card + (X.filter (fun v => ∃ w, M.Adj v w)).card ≤ 2 * X.card
    := by
  have h1 := two_mul_card_image_le X (pairColor M)
  have hsub : X.filter (fun v => ∀ w ∈ X, pairColor M w = pairColor M v → w = v) ⊆
      X.filter (fun v => ¬∃ w, M.Adj v w) := by
    intro v hv
    simp only [mem_filter] at hv ⊢
    refine ⟨hv.1, fun ⟨w, hw⟩ => ?_⟩
    have hwX := hX v hv.1 w hw
    have hne : w ≠ v := (M.ne_of_adj hw).symm
    apply hne (hv.2 w hwX _)
    simp only [pairColor, hM.partner_eq hw, hM.partner_eq hw.symm, Sym2.eq_swap]
  have h2 := card_le_card hsub
  have h3 := card_filter_add_card_filter_not (s := X) (fun v => ∃ w, M.Adj v w)
  omega

lemma chiOn_pos {S : Finset V} (hS : S.Nonempty) : 1 ≤ chiOn J S := by
  obtain ⟨f, _, hc⟩ := exists_optimal J S
  rw [← hc]; exact card_pos.mpr (hS.image f)

lemma chiOn_biUnion_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (t : ι → Finset V) :
    chiOn J (s.biUnion t) ≤ ∑ i ∈ s, chiOn J (t i) := by
  induction s using Finset.induction_on with
  | empty =>
    have := chiOn_le_card (J := J) (∅ : Finset V); simpa using this
  | insert a s ha ih =>
    rw [biUnion_insert, sum_insert ha]
    exact (chiOn_union_le _ _).trans (by omega)

lemma chiOn_empty : chiOn J (∅ : Finset V) = 0 := by
  have := chiOn_le_card (J := J) (∅ : Finset V); simpa using this

/-- Reachability inside `T` from a vertex of a component stays inside the component. -/
lemma ReachIn.of_comps {T K : Finset V} (hK : K ∈ comps J T) {v w : V} (hv : v ∈ K)
    (h : ReachIn J T v w) : ReachIn J K v w := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail hab hbc ih =>
    have hb : _ ∈ K := ih.mem hv
    exact ih.tail ⟨hb, comps_closed hK hb hbc.2.1 hbc.2.2, hbc.2.2⟩

lemma comps_reachIn {T K : Finset V} (hK : K ∈ comps J T) {v w : V} (hv : v ∈ K) (hw : w ∈ K) :
    ReachIn J K v w := by
  have h1 := comps_eq_compOf hK hv
  have : w ∈ compOf J T v := h1 ▸ hw
  exact ReachIn.of_comps hK hv (mem_compOf.mp this).2

end

end GeneralPositionNordhausGaddum
