import Definitions.Def_Prove2MeIndependentGeneralPosition
import Mathlib

/-!
Ported from the solved-conjectures repository,
https://github.com/1337isnot1337/solved-conjectures, commit 63769c62
(directory `lean/Conjectures/`, the 8 modules in the import closure of
`GeneralPositionNordhausGaddum`: GeneralPositionNordhausGaddum/Basic, Coloring, Orientation,
TutteBerge, Matching, GallaiPrelim, Gallai, and GeneralPositionNordhausGaddum).
Lean formalization committed to the repository by Cinna Davis; written proof in
`results/general-position-nordhaus-gaddum/PROOF.md`.
This file uses only the imports `Definitions.Def_Prove2MeIndependentGeneralPosition` and `Mathlib`.

Modified for Prove2Me: the modules are concatenated in dependency order (imports removed).
One line of `TutteBerge.lean` is changed for Lean 4.33.1
(`rwa [hpremb] at this` becomes `simpa only [hpremb] using this`).
The bridge in section `GPNGPort` is new: it shows that the platform's `gamma` is at most the
source's `igpChromaticNumber` and that the platform's `ordinary` is at most the source's
`chiOn _ univ`, and `solution` applies the source theorem `igp_add_chiOn_compl_le`.

The source code is distributed under the MIT License:

MIT License

Copyright (c) 2026 Repository contributors

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

set_option autoImplicit false

-- ===== from sc/lean/Conjectures/GeneralPositionNordhausGaddum/Basic.lean =====
section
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
end

-- ===== from sc/lean/Conjectures/GeneralPositionNordhausGaddum/Coloring.lean =====
section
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
end

-- ===== from sc/lean/Conjectures/GeneralPositionNordhausGaddum/Orientation.lean =====
section
/-!
# From the mixed inequality to the two asserted inequalities

If every component of a graph has diameter at most three, every independent set is in general
position, so `χ_{gp,i} ≤ χ`. One graph of every complementary pair has this property.
-/

open Finset

namespace GeneralPositionNordhausGaddum

open SimpleGraph

noncomputable section

open Classical

set_option linter.unusedSectionVars false

variable {V : Type*} [DecidableEq V]

/-- `chiOn` on all vertices bounds Mathlib's chromatic number. -/
lemma chromaticNumber_le_chiOn [Fintype V] (H : SimpleGraph V) :
    H.chromaticNumber ≤ chiOn H univ := by
  obtain ⟨f, hf, hc⟩ := exists_optimal H univ
  apply Colorable.chromaticNumber_le
  rw [← hc]
  let e := (univ.image f).equivFin
  exact ⟨Coloring.mk (fun v => e ⟨f v, mem_image_of_mem f (mem_univ v)⟩) (by
    intro v w hvw h
    have := e.injective h
    simp only [Subtype.mk.injEq] at this
    exact hf v (mem_univ v) w (mem_univ w) hvw this)⟩

/-- In a graph whose components have diameter at most three, `χ_{gp,i} ≤ χ`. -/
lemma igp_le_chiOn_of_diam_le_three [Fintype V] (H : SimpleGraph V)
    (h : ∀ x z, H.Reachable x z → H.dist x z ≤ 3) : igpChromaticNumber H ≤ chiOn H univ := by
  obtain ⟨f, hf, hc⟩ := exists_optimal H univ
  rw [← hc]
  apply igpChromaticNumber_le_card_image f
  intro a
  have hind : ∀ v w, f v = a → f w = a → ¬ H.Adj v w := by
    intro v w hv hw hadj
    exact hf v (mem_univ v) w (mem_univ w) hadj (hv.trans hw.symm)
  refine ⟨fun v hv w hw _ => hind v w hv hw, ?_⟩
  apply isGPSet_of_metric
  intro x hx y hy z hz hxy hyz hxz hr he
  simp only [Set.mem_ofPred_eq] at hx hy hz
  have h3 := h x z hr
  have hpos := hr.pos_dist_of_ne hxz
  by_cases hry : H.Reachable x y
  · have h1 := hry.one_lt_dist_of_ne_of_not_adj hxy (hind x y hx hy)
    have h2 := (hry.symm.trans hr).one_lt_dist_of_ne_of_not_adj hyz (hind y z hy hz)
    omega
  · have h1 : H.dist x y = 0 := dist_eq_zero_of_not_reachable hry
    have h2 : H.dist y z = 0 :=
      dist_eq_zero_of_not_reachable (fun h' => hry (hr.trans h'.symm))
    omega

lemma dist_le_one_of {H : SimpleGraph V} {u v : V} (h : u = v ∨ H.Adj u v) : H.dist u v ≤ 1 := by
  rcases h with rfl | h
  · simp
  · rw [dist_eq_one_iff_adj.mpr h]

/-- Of a complementary pair, one graph has all components of diameter at most three. -/
lemma diam_le_three_or_compl (G : SimpleGraph V) :
    (∀ x z, G.Reachable x z → G.dist x z ≤ 3) ∨ (∀ x z, Gᶜ.Reachable x z → Gᶜ.dist x z ≤ 3) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨x, z, hr, hxz⟩, ⟨x', z', _, hxz'⟩⟩ := hcon
  suffices hsuff : ∀ u v, Gᶜ.dist u v ≤ 2 by have := hsuff x' z'; omega
  intro u v
  by_cases huv : u = v
  · subst huv; simp
  by_cases hadj : G.Adj u v
  · by_cases hw : ∃ w, w ≠ u ∧ w ≠ v ∧ ¬ G.Adj u w ∧ ¬ G.Adj v w
    · obtain ⟨w, hwu, hwv, hu, hv⟩ := hw
      have h1 : Gᶜ.Adj u w := (compl_adj _ _ _).mpr ⟨hwu.symm, hu⟩
      have h2 : Gᶜ.Adj w v := (compl_adj _ _ _).mpr ⟨hwv, fun h => hv h.symm⟩
      have := Gᶜ.dist_le (Walk.cons h1 (Walk.cons h2 Walk.nil))
      simp at this; omega
    · -- `uv` is a dominating edge, so `G` has all distances at most three
      push Not at hw
      have hdom : ∀ t, ∃ s, (s = u ∨ s = v) ∧ (t = s ∨ G.Adj t s) := by
        intro t
        by_cases htu : t = u
        · exact ⟨u, Or.inl rfl, Or.inl htu⟩
        by_cases htv : t = v
        · exact ⟨v, Or.inr rfl, Or.inl htv⟩
        by_cases hut : G.Adj u t
        · exact ⟨u, Or.inl rfl, Or.inr hut.symm⟩
        · exact ⟨v, Or.inr rfl, Or.inr (hw t htu htv hut).symm⟩
      obtain ⟨a, ha, hxa⟩ := hdom x
      obtain ⟨b, hb, hzb⟩ := hdom z
      have hab : a = b ∨ G.Adj a b := by
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr hadj
        · exact Or.inr hadj.symm
        · exact Or.inl rfl
      have hra : G.Reachable x a := by
        rcases hxa with rfl | h
        · rfl
        · exact h.reachable
      have hrb : G.Reachable a b := by
        rcases hab with rfl | h
        · rfl
        · exact h.reachable
      have t1 := hra.dist_triangle_left z
      have t2 := hrb.dist_triangle_left z
      have d1 := dist_le_one_of hxa
      have d2 := dist_le_one_of hab
      have d3 : G.dist b z ≤ 1 := by
        rw [SimpleGraph.dist_comm]; exact dist_le_one_of hzb
      omega
  · have : Gᶜ.Adj u v := (compl_adj _ _ _).mpr ⟨huv, hadj⟩
    rw [dist_eq_one_iff_adj.mpr this]; omega

/-- The matching lemma for every vertex-critical induced subgraph with connected complement. -/
def MatchingLemma (V : Type*) [DecidableEq V] : Prop :=
  ∀ (J : SimpleGraph V) (C : Finset V), Critical J C → CoConnected J C → MatchingProperty J C

theorem igp_add_igp_compl_le_of_matching [Fintype V] (hML : MatchingLemma V)
    (G : SimpleGraph V) :
    igpChromaticNumber G + igpChromaticNumber Gᶜ ≤ Fintype.card V + 1 := by
  rcases diam_le_three_or_compl G with h | h
  · have h1 := igp_le_chiOn_of_diam_le_three G h
    have h2 := igp_add_chiOn_compl_le_of_matching Gᶜ (fun C => hML Gᶜᶜ C)
    rw [compl_compl] at h2
    omega
  · have h1 := igp_le_chiOn_of_diam_le_three Gᶜ h
    have h2 := igp_add_chiOn_compl_le_of_matching G (fun C => hML Gᶜ C)
    omega

theorem igp_mul_igp_compl_le_of_matching [Fintype V] (hML : MatchingLemma V)
    (G : SimpleGraph V) :
    (igpChromaticNumber G * igpChromaticNumber Gᶜ : ℝ) ≤ ((Fintype.card V + 1) / 2) ^ 2 := by
  have h := igp_add_igp_compl_le_of_matching hML G
  have h' : (igpChromaticNumber G : ℝ) + igpChromaticNumber Gᶜ ≤ Fintype.card V + 1 := by
    exact_mod_cast h
  have ha : (0 : ℝ) ≤ igpChromaticNumber G := Nat.cast_nonneg _
  have hb : (0 : ℝ) ≤ igpChromaticNumber Gᶜ := Nat.cast_nonneg _
  nlinarith [sq_nonneg ((igpChromaticNumber G : ℝ) - igpChromaticNumber Gᶜ)]

end

end GeneralPositionNordhausGaddum
end

-- ===== from sc/lean/Conjectures/GeneralPositionNordhausGaddum/TutteBerge.lean =====
section
/-!
# The Tutte–Berge barrier from Tutte's theorem

If `J[S]` has no matching covering `2m ≤ |S|` vertices, then some `A ⊆ S` leaves at least
`|A| + |S| - 2m + 2` odd components in `J[S \ A]`. This is derived from Mathlib's Tutte theorem
applied to `J[S]` joined with `|S| - 2m` universal vertices.
-/

open Finset

namespace GeneralPositionNordhausGaddum

open SimpleGraph

noncomputable section

open Classical

set_option linter.unusedSectionVars false

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- `J[S]` joined with `d` universal vertices. -/
def tbGraph (J : SimpleGraph V) (S : Finset V) (d : ℕ) : SimpleGraph (S ⊕ Fin d) where
  Adj x y := match x, y with
    | Sum.inl a, Sum.inl b => J.Adj a b
    | Sum.inl _, Sum.inr _ => True
    | Sum.inr _, Sum.inl _ => True
    | Sum.inr i, Sum.inr j => i ≠ j
  symm := ⟨fun x y h => by
    rcases x with a | i <;> rcases y with b | j <;> simp_all [J.adj_comm]
    exact fun h' => h h'.symm⟩
  loopless := ⟨fun x h => by rcases x with a | i <;> simp_all⟩

variable {J : SimpleGraph V}

@[simp] lemma tbGraph_inl_inl {S : Finset V} {d : ℕ} {a b : S} :
    (tbGraph J S d).Adj (Sum.inl a) (Sum.inl b) ↔ J.Adj a b := Iff.rfl
@[simp] lemma tbGraph_inl_inr {S : Finset V} {d : ℕ} {a : S} {i : Fin d} :
    (tbGraph J S d).Adj (Sum.inl a) (Sum.inr i) := trivial
@[simp] lemma tbGraph_inr_inl {S : Finset V} {d : ℕ} {a : S} {i : Fin d} :
    (tbGraph J S d).Adj (Sum.inr i) (Sum.inl a) := trivial
@[simp] lemma tbGraph_inr_inr {S : Finset V} {d : ℕ} {i j : Fin d} :
    (tbGraph J S d).Adj (Sum.inr i) (Sum.inr j) ↔ i ≠ j := Iff.rfl

/-- A perfect matching of the auxiliary graph yields a matching of `J[S]` missing at most `d`
vertices. -/
lemma matching_of_tbGraph {S : Finset V} {d : ℕ} (M : (tbGraph J S d).Subgraph)
    (hM : M.IsPerfectMatching) :
    ∃ N, IsMatchingOn J S N ∧ S.card ≤ (covered N S).card + d := by
  rw [Subgraph.isPerfectMatching_iff] at hM
  let N : SimpleGraph V :=
    { Adj := fun a b => ∃ (ha : a ∈ S) (hb : b ∈ S), M.Adj (Sum.inl ⟨a, ha⟩) (Sum.inl ⟨b, hb⟩)
      symm := ⟨fun a b ⟨ha, hb, h⟩ => ⟨hb, ha, h.symm⟩⟩
      loopless := ⟨fun a ⟨ha, _, h⟩ => (tbGraph J S d).loopless.1 _ h.adj_sub⟩ }
  have hN : IsMatchingOn J S N := by
    refine ⟨fun a b ⟨ha, hb, h⟩ => h.adj_sub, fun a b ⟨ha, _, _⟩ => ha,
      fun a b c ⟨ha, hb, h1⟩ ⟨_, hc, h2⟩ => ?_⟩
    obtain ⟨w, _, hw⟩ := hM (Sum.inl ⟨a, ha⟩)
    have := (hw _ h1).trans (hw _ h2).symm
    simpa using this
  refine ⟨N, hN, ?_⟩
  -- the uncovered vertices of `S` are matched to distinct universal vertices
  let p : V → Option (S ⊕ Fin d) := fun a =>
    if ha : a ∈ S then some (hM (Sum.inl ⟨a, ha⟩)).choose else none
  have hp : ∀ a (ha : a ∈ S), M.Adj (Sum.inl ⟨a, ha⟩) ((hM (Sum.inl ⟨a, ha⟩)).choose) :=
    fun a ha => (hM (Sum.inl ⟨a, ha⟩)).choose_spec.1
  have hunc : S.filter (fun a => a ∉ covered N S) ⊆ S := filter_subset _ _
  have hcard : (S.filter (fun a => a ∉ covered N S)).card ≤ d := by
    have := card_le_card_of_injOn p (s := S.filter (fun a => a ∉ covered N S)) (t := ((univ : Finset (Fin d)).map
      Function.Embedding.inr).map ⟨some, Option.some_injective _⟩) ?_ ?_
    · simpa using this
    · intro a ha
      simp only [coe_filter, Set.mem_ofPred_eq] at ha
      obtain ⟨haS, hacov⟩ := ha
      simp only [p, haS, ↓reduceDIte, coe_map, Set.mem_image, mem_coe, mem_univ,
        true_and, Function.Embedding.inr_apply, Function.Embedding.coeFn_mk, Option.some.injEq]
      rcases h : (hM (Sum.inl ⟨a, haS⟩)).choose with b | i
      · exfalso; apply hacov
        refine mem_covered.mpr ⟨haS, b, haS, b.2, ?_⟩
        have := hp a haS; rw [h] at this; exact this
      · exact ⟨Sum.inr i, ⟨i, rfl⟩, rfl⟩
    · intro a ha b hb hab
      simp only [coe_filter, Set.mem_ofPred_eq] at ha hb
      simp only [p, ha.1, hb.1, ↓reduceDIte, Option.some.injEq] at hab
      have h1 := hp a ha.1
      have h2 := hp b hb.1
      rw [hab] at h1
      obtain ⟨w, _, hw⟩ := hM ((hM (Sum.inl ⟨b, hb.1⟩)).choose)
      have := (hw _ h1.symm).trans (hw _ h2.symm).symm
      simpa using this
  have h1 := card_filter_add_card_filter_not (s := S) (fun a => a ∈ covered N S)
  have h2 : S.filter (fun a => a ∈ covered N S) = covered N S := by
    ext a; rw [mem_filter, mem_covered]; tauto
  rw [h2] at h1
  omega

/-- **Tutte–Berge barrier.** If no matching of `J[S]` covers `2m ≤ |S|` vertices, then some
`A ⊆ S` leaves at least `|A| + |S| - 2m + 2` odd components of `J[S \ A]`. -/
theorem exists_barrier (S : Finset V) (m : ℕ) (hm : 2 * m ≤ S.card)
    (hno : ∀ M, IsMatchingOn J S M → (covered M S).card < 2 * m) :
    ∃ A ⊆ S, A.card + S.card + 2 ≤ (oddComps J (S \ A)).card + 2 * m := by
  set d := S.card - 2 * m with hd
  set H := tbGraph J S d with hH
  have hnoPM : ¬ ∃ M : H.Subgraph, M.IsPerfectMatching := by
    rintro ⟨M, hM⟩
    obtain ⟨N, hN, hc⟩ := matching_of_tbGraph M hM
    have := hno N hN; omega
  rw [tutte] at hnoPM
  push Not at hnoPM
  obtain ⟨u, hu⟩ := hnoPM
  unfold IsTutteViolator at hu
  set H' := ((⊤ : H.Subgraph).deleteVerts u).coe with hH'
  have hverts : ∀ x, x ∈ ((⊤ : H.Subgraph).deleteVerts u).verts ↔ x ∉ u := by
    intro x; simp
  have hadj' : ∀ x y : ((⊤ : H.Subgraph).deleteVerts u).verts, H'.Adj x y ↔ H.Adj x.1 y.1 := by
    intro x y
    simp only [hH', Subgraph.coe, Subgraph.deleteVerts_adj, Subgraph.top_adj, Subgraph.verts_top,
      Set.mem_univ, true_and]
    exact ⟨fun h => h.2.2, fun h => ⟨(hverts x.1).mp x.2, (hverts y.1).mp y.2, h⟩⟩
  -- parity of the number of odd components
  have hpar := (odd_ncard_oddComponents (G := H')).not
  have hcardH' : Nat.card (((⊤ : H.Subgraph).deleteVerts u).verts) + u.ncard = S.card + d := by
    have h1 : ((⊤ : H.Subgraph).deleteVerts u).verts = uᶜ := by
      ext x; simp
    rw [h1, Nat.card_coe_set_eq, add_comm, Set.ncard_add_ncard_compl, Nat.card_sum]
    simp
  have hdS : S.card + d = 2 * S.card - 2 * m := by omega
  by_cases hall : ∀ i : Fin d, Sum.inr i ∈ u
  · -- the barrier `A`
    set A₀ := (univ : Finset S).filter (fun a => (Sum.inl a : S ⊕ Fin d) ∈ u) with hA₀
    set A := A₀.map (Function.Embedding.subtype _) with hA
    have hAS : A ⊆ S := by
      intro v hv; simp only [hA, mem_map] at hv; obtain ⟨a, _, rfl⟩ := hv; exact a.2
    have hAmem : ∀ v (hv : v ∈ S), v ∈ A ↔ (Sum.inl ⟨v, hv⟩ : S ⊕ Fin d) ∈ u := by
      intro v hv; simp only [hA, hA₀, mem_map, mem_filter, mem_univ, true_and,
        Function.Embedding.coe_subtype]
      constructor
      · rintro ⟨a, ha, rfl⟩; exact ha
      · intro h; exact ⟨⟨v, hv⟩, h, rfl⟩
    have hun : u.ncard = A.card + d := by
      have hset : u = ↑(A₀.map Function.Embedding.inl ∪ (univ : Finset (Fin d)).map
          Function.Embedding.inr) := by
        ext x
        simp only [coe_union, coe_map, Set.mem_union, Set.mem_image, mem_coe, hA₀, mem_filter,
          mem_univ, true_and, Function.Embedding.inl_apply, Function.Embedding.inr_apply]
        rcases x with a | i
        · simp
        · simp [hall i]
      rw [hset, Set.ncard_coe_finset, card_union_of_disjoint, card_map, card_map, hA, card_map,
        card_univ, Fintype.card_fin]
      rw [Finset.disjoint_left]
      intro x hx hx'
      simp only [mem_map, Function.Embedding.inl_apply, Function.Embedding.inr_apply] at hx hx'
      obtain ⟨a, _, rfl⟩ := hx
      obtain ⟨i, _, h⟩ := hx'
      cases h
    refine ⟨A, hAS, ?_⟩
    set T := S \ A with hT
    -- every vertex of `H'` comes from `T`
    have hY : ∀ y : ((⊤ : H.Subgraph).deleteVerts u).verts, ∃ w, ∃ hw : w ∈ S,
        y.1 = Sum.inl ⟨w, hw⟩ := by
      intro y
      rcases h : y.1 with a | i
      · exact ⟨a.1, a.2, rfl⟩
      · exfalso; have := (hverts _).mp y.2; rw [h] at this; exact this (hall i)
    let pr : ((⊤ : H.Subgraph).deleteVerts u).verts → V := fun y => (hY y).choose
    have hpr : ∀ y, ∃ hw : pr y ∈ S, y.1 = Sum.inl ⟨pr y, hw⟩ := fun y => (hY y).choose_spec
    have hprT : ∀ y, pr y ∈ T := by
      intro y
      obtain ⟨hw, he⟩ := hpr y
      refine mem_sdiff.mpr ⟨hw, fun hA' => ?_⟩
      have := (hverts _).mp y.2
      rw [he] at this
      exact this ((hAmem _ hw).mp hA')
    let emb : ∀ w, w ∈ T → ((⊤ : H.Subgraph).deleteVerts u).verts := fun w hw =>
      ⟨Sum.inl ⟨w, (mem_sdiff.mp hw).1⟩, (hverts _).mpr (fun h =>
        (mem_sdiff.mp hw).2 ((hAmem w _).mpr h))⟩
    have hpremb : ∀ w hw, pr (emb w hw) = w := by
      intro w hw
      obtain ⟨_, he⟩ := hpr (emb w hw)
      simp only [emb, Sum.inl.injEq] at he
      exact (congrArg Subtype.val he).symm
    have hembpr : ∀ y, emb (pr y) (hprT y) = y := by
      intro y
      obtain ⟨hw, he⟩ := hpr y
      apply Subtype.ext
      simp only [emb]; rw [he]
    have hadjpr : ∀ y y', H'.Adj y y' → J.Adj (pr y) (pr y') := by
      intro y y' h
      rw [hadj'] at h
      obtain ⟨_, he⟩ := hpr y
      obtain ⟨_, he'⟩ := hpr y'
      rw [he, he'] at h
      exact h
    have hadjemb : ∀ w hw w' hw', J.Adj w w' → H'.Adj (emb w hw) (emb w' hw') := by
      intro w hw w' hw' h
      rw [hadj']; exact h
    have hreach1 : ∀ y y', H'.Reachable y y' → ReachIn J T (pr y) (pr y') := by
      intro y y' h
      rw [reachable_iff_reflTransGen] at h
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hbc ih => exact ih.tail ⟨hprT _, hprT _, hadjpr _ _ hbc⟩
    have hreach2 : ∀ w (hw : w ∈ T) w', ReachIn J T w w' → ∀ hw' : w' ∈ T,
        H'.Reachable (emb w hw) (emb w' hw') := by
      intro w hw w' h
      induction h with
      | refl => intro _; rfl
      | tail hab hbc ih =>
        intro hc
        exact (ih hbc.1).trans (hadjemb _ hbc.1 _ hc hbc.2.2).reachable
    -- the map from components of `H'` to components of `J[T]`
    let Φ : H'.ConnectedComponent → Finset V := fun c =>
      T.filter (fun w => ∃ hw : w ∈ T, H'.connectedComponentMk (emb w hw) = c)
    have hΦ : ∀ y, Φ (H'.connectedComponentMk y) = compOf J T (pr y) := by
      intro y
      ext w
      simp only [Φ, mem_filter, mem_compOf]
      constructor
      · rintro ⟨hw, _, he⟩
        refine ⟨hw, ?_⟩
        have := hreach1 _ _ (ConnectedComponent.exact he.symm)
        simpa only [hpremb] using this
      · rintro ⟨hw, hr⟩
        refine ⟨hw, hw, ConnectedComponent.sound ?_⟩
        have := hreach2 _ (hprT y) w hr hw
        rw [hembpr] at this
        exact this.symm
    have hΦcard : ∀ c : H'.ConnectedComponent, (Φ c).card = c.supp.ncard := by
      intro c
      rw [← Set.ncard_coe_finset]
      apply Set.ncard_congr (fun w hw => emb w (mem_filter.mp hw).1)
      · intro w hw
        obtain ⟨_, he⟩ := (mem_filter.mp hw).2
        exact he
      · intro a b ha hb h
        have := congrArg pr h
        simpa only [hpremb] using this
      · intro y hy
        refine ⟨pr y, ?_, hembpr y⟩
        exact mem_filter.mpr ⟨hprT y, hprT y, by rw [hembpr]; exact hy⟩
    have hΦinj : Function.Injective Φ := by
      intro c c' h
      induction c using ConnectedComponent.ind with
      | h y =>
        have hmem : pr y ∈ Φ (H'.connectedComponentMk y) := by
          rw [hΦ]; exact self_mem_compOf (hprT y)
        rw [h] at hmem
        obtain ⟨_, he⟩ := (mem_filter.mp hmem).2
        rw [hembpr] at he
        exact he
    have hle : H'.oddComponents.ncard ≤ (oddComps J T).card := by
      rw [← Set.ncard_coe_finset]
      apply Set.ncard_le_ncard_of_injOn Φ
      · intro c hc
        simp only [Set.mem_ofPred_eq] at hc
        simp only [oddComps, coe_filter, Set.mem_ofPred_eq]
        induction c using ConnectedComponent.ind with
        | h y =>
          refine ⟨?_, ?_⟩
          · rw [hΦ]; exact compOf_mem_comps (hprT y)
          · rw [hΦcard]; exact hc
      · exact hΦinj.injOn
    have hp1 := hpar
    simp only [Nat.odd_iff] at hp1
    omega
  · -- some universal vertex survives: `H'` is connected
    push Not at hall
    obtain ⟨i, hi⟩ := hall
    exfalso
    let z0 : ((⊤ : H.Subgraph).deleteVerts u).verts := ⟨Sum.inr i, (hverts _).mpr hi⟩
    have hconn : ∀ y, H'.connectedComponentMk y = H'.connectedComponentMk z0 := by
      intro y
      by_cases hy : y = z0
      · rw [hy]
      · apply ConnectedComponent.connectedComponentMk_eq_of_adj
        rw [hadj']
        rcases h : y.1 with a | j
        · rw [hH]; exact tbGraph_inl_inr
        · simp only [z0]; rw [hH, tbGraph_inr_inr]
          intro hji; apply hy; apply Subtype.ext; rw [h, hji]
    have hle : H'.oddComponents.ncard ≤ 1 := by
      have : H'.oddComponents ⊆ {H'.connectedComponentMk z0} := by
        intro c _
        induction c using ConnectedComponent.ind with
        | h y => rw [Set.mem_singleton_iff]; exact hconn y
      exact (Set.ncard_le_ncard this).trans (by simp)
    have hu0 : u.ncard = 0 := by omega
    have hp1 := hpar
    simp only [Nat.odd_iff] at hp1
    omega
end

end GeneralPositionNordhausGaddum
end

-- ===== from sc/lean/Conjectures/GeneralPositionNordhausGaddum/Matching.lean =====
section
/-!
# The matching lemma, given Gallai's order bound

**Lemma.** If `L = J[C]` is vertex-critical with chromatic number `k`, its complement is
connected and `|C| ≥ 2k - 1`, then for every `x ∈ C`, `L - x` has a matching with `k - 1` edges.

The order bound `|C| ≥ 2k - 1` is Gallai's theorem, proved in a later file.
-/

open Finset

namespace GeneralPositionNordhausGaddum

open SimpleGraph

noncomputable section

open Classical

set_option linter.unusedSectionVars false

variable {V : Type*} [DecidableEq V]

variable {J : SimpleGraph V}

lemma Critical.chiOn_erase {C : Finset V} (hcrit : Critical J C) {v : V} (hv : v ∈ C) :
    chiOn J (C.erase v) + 1 = chiOn J C := by
  have h1 := hcrit v hv
  have h2 := chiOn_insert_le (J := J) v (C.erase v)
  rw [insert_erase hv] at h2
  omega

/-- Minimum degree in a vertex-critical graph. -/
lemma Critical.degree {C : Finset V} (hcrit : Critical J C) {v : V} (hv : v ∈ C) :
    chiOn J C - 1 ≤ ((C.erase v).filter (J.Adj v)).card := by
  by_contra hlt
  push Not at hlt
  have he := hcrit.chiOn_erase hv
  obtain ⟨f, hf, hfc⟩ := exists_optimal J (C.erase v)
  set N := (C.erase v).filter (J.Adj v)
  have hNsub : N ⊆ C.erase v := filter_subset _ _
  have hlt' : (N.image f).card < ((C.erase v).image f).card := by
    have := card_image_le (s := N) (f := f); omega
  obtain ⟨c, hc, hcN⟩ := exists_of_ssubset (ssubset_of_subset_of_ne
    (image_subset_image hNsub) (fun h => by rw [h] at hlt'; exact lt_irrefl _ hlt'))
  let g := Function.update f v c
  have hg : Proper J C g := by
    intro a ha b hb hab
    by_cases hav : a = v
    · subst hav
      have hbv : b ≠ a := (J.ne_of_adj hab).symm
      simp only [g, Function.update_self, Function.update_of_ne hbv]
      intro h
      apply hcN
      exact mem_image.mpr ⟨b, mem_filter.mpr ⟨mem_erase.mpr ⟨hbv, hb⟩, hab⟩, h.symm⟩
    · by_cases hbv : b = v
      · subst hbv
        simp only [g, Function.update_self, Function.update_of_ne hav]
        intro h
        apply hcN
        exact mem_image.mpr ⟨a, mem_filter.mpr ⟨mem_erase.mpr ⟨hav, ha⟩, hab.symm⟩, h⟩
      · simp only [g, Function.update_of_ne hav, Function.update_of_ne hbv]
        exact hf a (mem_erase.mpr ⟨hav, ha⟩) b (mem_erase.mpr ⟨hbv, hb⟩) hab
  have himg : C.image g ⊆ (C.erase v).image f := by
    intro y hy
    simp only [mem_image] at hy
    obtain ⟨a, ha, rfl⟩ := hy
    by_cases hav : a = v
    · subst hav; simp only [g, Function.update_self]; exact hc
    · simp only [g, Function.update_of_ne hav]
      exact mem_image_of_mem f (mem_erase.mpr ⟨hav, ha⟩)
  have := (chiOn_le_card_image g hg).trans (card_le_card himg)
  omega

/-- A vertex-critical graph has no nonadjacent pair `u ≠ v` with `N(u) ⊆ N(v)`. -/
lemma Critical.no_twins {C : Finset V} (hcrit : Critical J C) {u v : V} (hu : u ∈ C)
    (hv : v ∈ C) (huv : u ≠ v) (hnadj : ¬ J.Adj u v)
    (hN : ∀ w ∈ C, J.Adj u w → J.Adj v w) : False := by
  have he := hcrit.chiOn_erase hu
  obtain ⟨f, hf, hfc⟩ := exists_optimal J (C.erase u)
  let g := Function.update f u (f v)
  have hvu : v ∈ C.erase u := mem_erase.mpr ⟨huv.symm, hv⟩
  have hg : Proper J C g := by
    intro a ha b hb hab
    by_cases hau : a = u
    · subst hau
      have hbu : b ≠ a := (J.ne_of_adj hab).symm
      have hbv : b ≠ v := fun h => hnadj (h ▸ hab)
      simp only [g, Function.update_self, Function.update_of_ne hbu]
      exact hf v hvu b (mem_erase.mpr ⟨hbu, hb⟩) (hN b hb hab)
    · by_cases hbu : b = u
      · subst hbu
        have hav : a ≠ v := fun h => hnadj (h ▸ hab.symm)
        simp only [g, Function.update_self, Function.update_of_ne hau]
        exact hf a (mem_erase.mpr ⟨hau, ha⟩) v hvu (hN a ha hab.symm).symm
      · simp only [g, Function.update_of_ne hau, Function.update_of_ne hbu]
        exact hf a (mem_erase.mpr ⟨hau, ha⟩) b (mem_erase.mpr ⟨hbu, hb⟩) hab
  have himg : C.image g ⊆ (C.erase u).image f := by
    intro y hy
    simp only [mem_image] at hy
    obtain ⟨a, ha, rfl⟩ := hy
    by_cases hau : a = u
    · subst hau; simp only [g, Function.update_self]; exact mem_image_of_mem f hvu
    · simp only [g, Function.update_of_ne hau]
      exact mem_image_of_mem f (mem_erase.mpr ⟨hau, ha⟩)
  have := (chiOn_le_card_image g hg).trans (card_le_card himg)
  omega

lemma ReachIn.exists_first {K : SimpleGraph V} {C : Finset V} {x y : V} (h : ReachIn K C x y)
    (hxy : x ≠ y) : ∃ z ∈ C, K.Adj x z := by
  rcases Relation.ReflTransGen.cases_head h with h | ⟨z, hz, _⟩
  · exact absurd h hxy
  · exact ⟨z, hz.2.1, hz.2.2⟩

/-- **Matching lemma** (given Gallai's bound). -/
theorem matchingProperty_of_order [Fintype V] {C : Finset V} (hcrit : Critical J C) (hcoc : CoConnected J C)
    (hgal : 2 * chiOn J C ≤ C.card + 1) : MatchingProperty J C := by
  intro x hx
  set k := chiOn J C with hk
  by_cases hk1 : k ≤ 1
  · refine ⟨⊥, ⟨bot_le, fun u v h => h.elim, fun u v w h => h.elim⟩, ?_⟩
    omega
  set r := k - 1 with hr
  set S := C.erase x with hS
  have hScard : S.card + 1 = C.card := card_erase_add_one hx
  by_contra hno
  push Not at hno
  obtain ⟨A, hAS, hbar⟩ := exists_barrier (J := J) S r (by omega) hno
  set T := S \ A with hT
  set s := A.card with hs
  have hTcard : T.card + s = S.card := card_sdiff_add_card_eq_card hAS
  have hxA : x ∉ A := fun h => by have := hAS h; simp [hS] at this
  have hTC : ∀ v ∈ T, v ∈ C := fun v hv => (mem_erase.mp (mem_sdiff.mp hv).1).2
  have hTx : ∀ v ∈ T, v ≠ x := fun v hv => (mem_erase.mp (mem_sdiff.mp hv).1).1
  -- neighbourhoods of vertices of `T`
  have hnbr : ∀ v ∈ T, ∀ w ∈ (C.erase v).filter (J.Adj v), w = x ∨ w ∈ A ∨
      (w ∈ compOf J T v ∧ w ≠ v) := by
    intro v hv w hw
    simp only [mem_filter, mem_erase] at hw
    obtain ⟨⟨hwv, hwC⟩, hadj⟩ := hw
    by_cases hwx : w = x
    · exact Or.inl hwx
    by_cases hwA : w ∈ A
    · exact Or.inr (Or.inl hwA)
    · have hwT : w ∈ T := mem_sdiff.mpr ⟨mem_erase.mpr ⟨hwx, hwC⟩, hwA⟩
      exact Or.inr (Or.inr ⟨comps_closed (compOf_mem_comps hv) (self_mem_compOf hv) hwT hadj, hwv⟩)
  have hnbr' : ∀ v ∈ T, (C.erase v).filter (J.Adj v) ⊆ insert x (A ∪ (compOf J T v).erase v) := by
    intro v hv w hw
    rcases hnbr v hv w hw with h | h | ⟨h1, h2⟩
    · simp [h]
    · simp [h]
    · simp [h1, h2]
  have hdeg : ∀ v ∈ T, r ≤ (compOf J T v).card + s := by
    intro v hv
    have h1 := hcrit.degree (hTC v hv)
    have h2 := card_le_card (hnbr' v hv)
    have h3 := card_insert_le x (A ∪ (compOf J T v).erase v)
    have h4 := card_union_le A ((compOf J T v).erase v)
    have h5 := card_erase_of_mem (self_mem_compOf (J := J) hv)
    have h6 := card_pos.mpr ⟨v, self_mem_compOf (J := J) hv⟩
    omega
  have hcompsize : ∀ K ∈ comps J T, r ≤ K.card + s := by
    intro K hK; obtain ⟨v, hv, rfl⟩ := mem_comps.mp hK; exact hdeg v hv
  set O := oddComps J T with hO
  have hsumO : ∑ K ∈ O, K.card ≤ T.card :=
    (sum_le_sum_of_subset (filter_subset _ _)).trans (sum_card_comps (J := J) T).le
  have hOcomps : O.card ≤ (comps J T).card := card_le_card (filter_subset _ _)
  have hcompsT : (comps J T).card ≤ T.card := by
    calc (comps J T).card = ∑ K ∈ comps J T, 1 := by simp
    _ ≤ ∑ K ∈ comps J T, K.card := sum_le_sum fun K hK => card_pos.mpr (comps_nonempty hK)
    _ = T.card := sum_card_comps T
  have hs1 : s + 1 ≤ r := by omega
  by_cases hsr : s + 1 = r
  · -- every component of `J[T]` is a single vertex
    have hone : ∀ K ∈ comps J T, K.card = 1 := by
      have heq : ∑ K ∈ comps J T, 1 = ∑ K ∈ comps J T, K.card := by
        rw [sum_card_comps]; simp; omega
      intro K hK
      exact ((sum_eq_sum_iff_of_le (fun K hK => card_pos.mpr (comps_nonempty hK))).mp heq K
        hK).symm
    have hiso : ∀ v ∈ T, ∀ w ∈ T, ¬ J.Adj v w := by
      intro v hv w hw hadj
      have hwK : w ∈ compOf J T v := comps_closed (compOf_mem_comps hv) (self_mem_compOf hv) hw hadj
      have h1 := hone _ (compOf_mem_comps (J := J) hv)
      have := card_le_one.mp h1.le v (self_mem_compOf hv) w hwK
      exact J.ne_of_adj hadj this
    have hN : ∀ u ∈ T, (C.erase u).filter (J.Adj u) = insert x A := by
      intro u hu
      apply eq_of_subset_of_card_le
      · intro w hw
        rcases hnbr u hu w hw with h | h | ⟨h1, _⟩
        · simp [h]
        · simp [h]
        · exact absurd (mem_filter.mp hw).2 (hiso u hu w (compOf_subset T u h1))
      · rw [card_insert_of_notMem hxA]
        have := hcrit.degree (hTC u hu); omega
    have hT2 : 1 < T.card := by omega
    obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.mp hT2
    apply hcrit.no_twins (hTC u hu) (hTC v hv) huv (hiso u hu v hv)
    intro w hw hadj
    have hwu : w ∈ (C.erase u).filter (J.Adj u) :=
      mem_filter.mpr ⟨mem_erase.mpr ⟨(J.ne_of_adj hadj).symm, hw⟩, hadj⟩
    rw [hN u hu, ← hN v hv] at hwu
    exact (mem_filter.mp hwu).2
  · -- `A = ∅`, `|S| = 2r`, and `x` is adjacent to every other vertex
    have key : O.card * (r - s) ≤ T.card := by
      calc O.card * (r - s) = ∑ K ∈ O, (r - s) := by simp
      _ ≤ ∑ K ∈ O, K.card := sum_le_sum fun K hK => by
          have := hcompsize K (mem_filter.mp hK).1; omega
      _ ≤ T.card := hsumO
    obtain ⟨q, hq⟩ : ∃ q, r = s + q := ⟨r - s, by omega⟩
    obtain ⟨t, ht⟩ : ∃ t, S.card = 2 * r + t := ⟨S.card - 2 * r, by omega⟩
    have hq2 : 2 ≤ q := by omega
    have hrs : r - s = q := by omega
    rw [hrs] at key
    have hOge : s + t + 2 ≤ O.card := by omega
    have h1 : (s + t + 2) * q ≤ O.card * q := Nat.mul_le_mul_right q hOge
    have e : (s + t + 2) * q = s * q + t * q + 2 * q := by ring
    have e1 : s * 2 ≤ s * q := Nat.mul_le_mul_left s hq2
    have e2 : t * 2 ≤ t * q := Nat.mul_le_mul_left t hq2
    have hst : s + t = 0 := by omega
    have hs0 : s = 0 := by omega
    have ht0 : t = 0 := by omega
    have hA0 : A = ∅ := card_eq_zero.mp hs0
    have hO2 : 2 ≤ O.card := by omega
    have hxadj : ∀ v ∈ T, J.Adj v x := by
      intro v hv
      by_contra hvx
      obtain ⟨K', hK'O, hK'ne⟩ : ∃ K' ∈ O, K' ≠ compOf J T v := by
        by_contra h
        push Not at h
        have : O ⊆ {compOf J T v} := fun K hK => mem_singleton.mpr (h K hK)
        have := card_le_card this
        simp at this; omega
      have hK' := (mem_filter.mp hK'O).1
      have hdisj := comps_disjoint (compOf_mem_comps hv) hK' hK'ne.symm
      have hcu := card_union_of_disjoint hdisj
      have hsub := card_le_card (union_subset (compOf_subset (J := J) T v) (comps_subset hK'))
      have h1 := hcompsize K' hK'
      have hNsub : (C.erase v).filter (J.Adj v) ⊆ (compOf J T v).erase v := by
        intro w hw
        rcases hnbr v hv w hw with h | h | ⟨h1, h2⟩
        · exact absurd (h ▸ (mem_filter.mp hw).2) hvx
        · rw [hA0] at h; simp at h
        · exact mem_erase.mpr ⟨h2, h1⟩
      have h2 := card_le_card hNsub
      have h3 := card_erase_of_mem (self_mem_compOf (J := J) hv)
      have h4 := hcrit.degree (hTC v hv)
      omega
    have hC3 : 1 < C.card := by omega
    obtain ⟨y, hy, hyx⟩ : ∃ y ∈ C, y ≠ x := by
      obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp hC3
      by_cases hax : a = x
      · exact ⟨b, hb, fun h => hab (hax.trans h.symm)⟩
      · exact ⟨a, ha, hax⟩
    obtain ⟨z, hz, hxz⟩ := (hcoc x hx y hy).exists_first hyx.symm
    rw [compl_adj] at hxz
    have hzT : z ∈ T := by
      rw [hT, hA0, sdiff_empty]; exact mem_erase.mpr ⟨hxz.1.symm, hz⟩
    exact hxz.2 (hxadj z hzT).symm

end

end GeneralPositionNordhausGaddum
end

-- ===== from sc/lean/Conjectures/GeneralPositionNordhausGaddum/GallaiPrelim.lean =====
section
/-!
# Preliminaries for Gallai's theorem

Generic lemmas: transferring colourings to vertex-valued ones, counting colour classes, the
closed-set lower bound for chromatic numbers, bookkeeping of components after deleting vertices
from one component, and factor-criticality of the components left by a maximum barrier.
-/

open Finset

namespace GeneralPositionNordhausGaddum

open SimpleGraph

noncomputable section

open Classical

set_option linter.unusedSectionVars false

variable {V : Type*} [DecidableEq V]

/-! ## Colourings -/

/-- Number of singleton colour classes of `g` on `C`. -/
def singSet {α : Type*} (C : Finset V) (g : V → α) : Finset V :=
  C.filter (fun v => ∀ w ∈ C, g w = g v → w = v)

def sing {α : Type*} (C : Finset V) (g : V → α) : ℕ := (singSet C g).card

lemma mem_singSet {α : Type*} {C : Finset V} {g : V → α} {v : V} :
    v ∈ singSet C g ↔ v ∈ C ∧ ∀ w ∈ C, g w = g v → w = v := mem_filter

lemma exists_rep {α : Type*} [DecidableEq α] (C : Finset V) (g : V → α) :
    ∃ g' : V → V, ∀ u ∈ C, ∀ v ∈ C, (g' u = g' v ↔ g u = g v) := by
  let g' : V → V := fun v => if h : ∃ u ∈ C, g u = g v then h.choose else v
  have hg : ∀ v ∈ C, g (g' v) = g v := by
    intro v hv
    have h : ∃ u ∈ C, g u = g v := ⟨v, hv, rfl⟩
    simp only [g', h, ↓reduceDIte]
    exact h.choose_spec.2
  refine ⟨g', fun u hu v hv => ⟨fun h => ?_, fun h => ?_⟩⟩
  · rw [← hg u hu, ← hg v hv, h]
  · have hu' : ∃ x ∈ C, g x = g u := ⟨u, hu, rfl⟩
    have hv' : ∃ x ∈ C, g x = g v := ⟨v, hv, rfl⟩
    simp only [g', hu', hv', ↓reduceDIte]
    have : (fun x => x ∈ C ∧ g x = g u) = (fun x => x ∈ C ∧ g x = g v) := by
      funext x; rw [h]
    simp only [this]

lemma card_image_pair {α β : Type*} [DecidableEq α] [DecidableEq β] (C : Finset V)
    (g : V → α) (g' : V → β) (h : ∀ u ∈ C, ∀ v ∈ C, g u = g v → g' u = g' v) :
    (C.image (fun v => (g v, g' v))).card = (C.image g).card := by
  have : C.image g = (C.image (fun v => (g v, g' v))).image Prod.fst := by
    rw [image_image]; rfl
  rw [this]; symm; apply card_image_of_injOn
  rintro ⟨a, b⟩ hab ⟨c, e⟩ hce heq
  simp only [coe_image, Set.mem_image, mem_coe, Prod.mk.injEq] at hab hce
  obtain ⟨u, hu, rfl, rfl⟩ := hab
  obtain ⟨v, hv, rfl, rfl⟩ := hce
  simp only at heq
  simp [heq, h u hu v hv heq]

lemma card_image_congr {α β : Type*} [DecidableEq α] [DecidableEq β] {C : Finset V}
    {g : V → α} {g' : V → β} (h : ∀ u ∈ C, ∀ v ∈ C, (g' u = g' v ↔ g u = g v)) :
    (C.image g').card = (C.image g).card := by
  rw [← card_image_pair C g g' (fun u hu v hv e => (h u hu v hv).mpr e),
    ← card_image_pair C g' g (fun u hu v hv e => (h u hu v hv).mp e)]
  have : C.image (fun v => (g' v, g v)) = (C.image (fun v => (g v, g' v))).image Prod.swap := by
    rw [image_image]; rfl
  rw [this, card_image_of_injective _ Prod.swap_injective]

lemma sing_congr {α β : Type*} [DecidableEq α] [DecidableEq β] {C : Finset V}
    {g : V → α} {g' : V → β} (h : ∀ u ∈ C, ∀ v ∈ C, (g' u = g' v ↔ g u = g v)) :
    sing C g' = sing C g := by
  unfold sing
  congr 1
  ext v
  simp only [mem_singSet]
  constructor
  · rintro ⟨hv, h1⟩; exact ⟨hv, fun w hw he => h1 w hw ((h w hw v hv).mpr he)⟩
  · rintro ⟨hv, h1⟩; exact ⟨hv, fun w hw he => h1 w hw ((h w hw v hv).mp he)⟩

lemma card_add_sing_le {α : Type*} [DecidableEq α] (X : Finset V) (h : V → α)
    (hfib : ∀ c, (X.filter (fun v => h v = c)).card ≤ 2) :
    X.card + (X.filter (fun v => ∀ w ∈ X, h w = h v → w = v)).card ≤ 2 * (X.image h).card := by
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
  have := hfib c
  split_ifs with h1 <;> omega

/-- Closed-set lower bound: if `g` is an optimal colouring of `J[C]` and `X ⊆ C` is a union of
colour classes, then `χ(J[X]) ≥` the number of classes in `X`. -/
lemma card_image_le_chiOn_of_closed {J : SimpleGraph V} {α : Type*} [DecidableEq α]
    {C X : Finset V} {g : V → α} (hg : Proper J C g) (hopt : (C.image g).card ≤ chiOn J C)
    (hXC : X ⊆ C) (hcl : ∀ v ∈ X, ∀ w ∈ C, g w = g v → w ∈ X) :
    (X.image g).card ≤ chiOn J X := by
  obtain ⟨h, hh, hhc⟩ := exists_optimal J X
  let c : V → V ⊕ α := fun v => if v ∈ X then Sum.inl (h v) else Sum.inr (g v)
  have hc : Proper J C c := by
    intro u hu v hv huv
    simp only [c]
    by_cases hux : u ∈ X <;> by_cases hvx : v ∈ X <;> simp only [hux, hvx, ↓reduceIte, ne_eq,
      reduceCtorEq, not_false_eq_true, Sum.inl.injEq, Sum.inr.injEq]
    · exact hh u hux v hvx huv
    · exact hg u hu v hv huv
  have h1 := chiOn_le_card_image c hc
  have h2 : (C.image c).card ≤ (X.image h).card + ((C \ X).image g).card := by
    calc (C.image c).card ≤ ((X.image h).map Function.Embedding.inl ∪
          ((C \ X).image g).map Function.Embedding.inr).card := by
            apply card_le_card
            intro y hy
            simp only [mem_image] at hy
            obtain ⟨v, hv, rfl⟩ := hy
            simp only [c, mem_union, mem_map, mem_image, Function.Embedding.inl_apply,
              Function.Embedding.inr_apply]
            by_cases hvx : v ∈ X
            · left; exact ⟨h v, ⟨v, hvx, rfl⟩, by simp [hvx]⟩
            · right; exact ⟨g v, ⟨v, mem_sdiff.mpr ⟨hv, hvx⟩, rfl⟩, by simp [hvx]⟩
      _ ≤ _ := (card_union_le _ _).trans (by simp)
  have h3 : (C.image g).card = (X.image g).card + ((C \ X).image g).card := by
    rw [← card_union_of_disjoint, ← image_union, union_sdiff_of_subset hXC]
    rw [Finset.disjoint_left]
    intro y hy hy'
    simp only [mem_image] at hy hy'
    obtain ⟨v, hv, rfl⟩ := hy
    obtain ⟨w, hw, hwv⟩ := hy'
    exact (mem_sdiff.mp hw).2 (hcl v hv w (mem_sdiff.mp hw).1 hwv)
  omega

lemma fib_pairColor_le_two {N : SimpleGraph V} (X : Finset V) (c : Sym2 V) :
    (X.filter (fun v => pairColor N v = c)).card ≤ 2 := by
  induction c using Sym2.ind with
  | h a b =>
    refine (card_le_card ?_).trans (card_le_two (a := a) (b := b))
    intro v hv
    simp only [mem_filter] at hv
    have : v ∈ s(a, b) := by rw [← hv.2]; exact Sym2.mem_mk_left _ _
    simp only [Sym2.mem_iff] at this
    simp only [mem_insert, mem_singleton]; exact this

/-- Exact count of the colours of a matching colouring on a closed set. -/
lemma card_image_pairColor {J N : SimpleGraph V} {S X : Finset V} (hN : IsMatchingOn J S N)
    (hX : ∀ v ∈ X, ∀ w, N.Adj v w → w ∈ X) :
    2 * (X.image (pairColor N)).card + (covered N X).card = 2 * X.card := by
  show 2 * (X.image (pairColor N)).card + (X.filter (fun v => ∃ w, N.Adj v w)).card = 2 * X.card
  have h1 := hN.two_mul_card_image_pairColor_le X hX
  have h2 := card_add_sing_le X (pairColor N) (fun c => fib_pairColor_le_two X c)
  have hsub : X.filter (fun v => ¬∃ w, N.Adj v w) ⊆
      X.filter (fun v => ∀ w ∈ X, pairColor N w = pairColor N v → w = v) := by
    intro v hv
    simp only [mem_filter] at hv ⊢
    refine ⟨hv.1, fun w _ hwv => ?_⟩
    by_contra hne
    exact hv.2 ⟨w, (hN.adj_of_pairColor_eq (Ne.symm hne) hwv.symm)⟩
  have h3 := card_le_card hsub
  have h4 := card_filter_add_card_filter_not (s := X) (fun v => ∃ w, N.Adj v w)
  omega

lemma three_mul_card_image_le {α : Type*} [DecidableEq α] (X : Finset V) (h : V → α)
    (hfib : ∀ v ∈ X, 3 ≤ (X.filter (fun w => h w = h v)).card) :
    3 * (X.image h).card ≤ X.card := by
  rw [card_eq_sum_card_image h X, mul_comm, ← smul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro c hc
  simp only [mem_image] at hc
  obtain ⟨v, hv, rfl⟩ := hc
  exact hfib v hv

/-- A set whose vertices are all matched inside it has even size. -/
lemma even_card_of_matched {J : SimpleGraph V} {S X : Finset V} {N : SimpleGraph V}
    (hN : IsMatchingOn J S N) (hX : ∀ v ∈ X, ∃ w ∈ X, N.Adj v w) : Even X.card := by
  have hcl : ∀ v ∈ X, ∀ w, N.Adj v w → w ∈ X := by
    intro v hv w hw
    obtain ⟨w', hw', h'⟩ := hX v hv
    rw [hN.uniq hw h']; exact hw'
  have h1 := hN.two_mul_card_image_pairColor_le X hcl
  have h2 : (X.filter (fun v => ∃ w, N.Adj v w)) = X := by
    apply filter_true_of_mem; intro v hv; obtain ⟨w, _, h⟩ := hX v hv; exact ⟨w, h⟩
  rw [h2] at h1
  have h3 := card_le_two_mul_card_image X (pairColor N) (by
    intro c; exact fib_pairColor_le_two X c)
  exact ⟨(X.image (pairColor N)).card, by omega⟩


/-! ## Components after deleting vertices from one component -/

section BK

variable {J : SimpleGraph V}

lemma not_mem_of_reachIn {T K : Finset V} (hK : K ∈ comps J T) {v b : V} (hv : v ∉ K)
    (h : ReachIn J T v b) : b ∉ K := by
  intro hb
  exact hv ((ReachIn.of_comps hK hb h.symm).mem hb)

lemma compOf_sdiff_of_mem {T K Y : Finset V} (hK : K ∈ comps J T) {v : V} (hv : v ∈ K \ Y) :
    compOf J (T \ Y) v = compOf J (K \ Y) v := by
  have hKT := comps_subset hK
  have key : ∀ w, ReachIn J (T \ Y) v w → ReachIn J (K \ Y) v w := by
    intro w h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih =>
      have hb := ih.mem hv
      have hcK : _ ∈ K := comps_closed hK (mem_sdiff.mp hb).1 (mem_sdiff.mp hbc.2.1).1 hbc.2.2
      exact ih.tail ⟨hb, mem_sdiff.mpr ⟨hcK, (mem_sdiff.mp hbc.2.1).2⟩, hbc.2.2⟩
  ext w
  simp only [mem_compOf]
  constructor
  · rintro ⟨_, h⟩; exact ⟨(key w h).mem hv, key w h⟩
  · rintro ⟨hw, h⟩
    exact ⟨sdiff_subset_sdiff hKT le_rfl hw, h.mono (sdiff_subset_sdiff hKT le_rfl)⟩

lemma compOf_sdiff_of_not_mem {T K Y : Finset V} (hK : K ∈ comps J T) (hY : Y ⊆ K) {v : V}
    (hvT : v ∈ T) (hv : v ∉ K) : compOf J (T \ Y) v = compOf J T v := by
  have key : ∀ w, ReachIn J T v w → ReachIn J (T \ Y) v w := by
    intro w h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b c hab hbc ih =>
      have hcK : c ∉ K := not_mem_of_reachIn hK hv (hab.tail hbc)
      have hbK : b ∉ K := not_mem_of_reachIn hK hv hab
      exact ih.tail ⟨mem_sdiff.mpr ⟨hbc.1, fun h => hbK (hY h)⟩,
        mem_sdiff.mpr ⟨hbc.2.1, fun h => hcK (hY h)⟩, hbc.2.2⟩
  have hvTY : v ∈ T \ Y := mem_sdiff.mpr ⟨hvT, fun h => hv (hY h)⟩
  ext w
  simp only [mem_compOf]
  constructor
  · rintro ⟨hw, h⟩; exact ⟨(mem_sdiff.mp hw).1, h.mono sdiff_subset⟩
  · rintro ⟨_, h⟩; exact ⟨(key w h).mem hvTY, key w h⟩

lemma comps_sdiff {T K Y : Finset V} (hK : K ∈ comps J T) (hY : Y ⊆ K) :
    comps J (T \ Y) = (comps J T).erase K ∪ comps J (K \ Y) := by
  have hKT := comps_subset hK
  ext L
  simp only [mem_union, mem_erase, mem_comps]
  constructor
  · rintro ⟨v, hv, rfl⟩
    by_cases hvK : v ∈ K
    · right
      have hv' : v ∈ K \ Y := mem_sdiff.mpr ⟨hvK, (mem_sdiff.mp hv).2⟩
      exact ⟨v, hv', (compOf_sdiff_of_mem hK hv').symm⟩
    · left
      rw [compOf_sdiff_of_not_mem hK hY (mem_sdiff.mp hv).1 hvK]
      refine ⟨fun h => hvK (h ▸ self_mem_compOf (mem_sdiff.mp hv).1), v, (mem_sdiff.mp hv).1, rfl⟩
  · rintro (⟨hne, v, hvT, rfl⟩ | ⟨v, hv, rfl⟩)
    · have hvK : v ∉ K := by
        intro hvK
        exact hne (comps_eq_compOf hK hvK).symm
      exact ⟨v, mem_sdiff.mpr ⟨hvT, fun h => hvK (hY h)⟩, compOf_sdiff_of_not_mem hK hY hvT hvK⟩
    · exact ⟨v, sdiff_subset_sdiff hKT le_rfl hv, compOf_sdiff_of_mem hK hv⟩

lemma disjoint_comps_sdiff {T K Y : Finset V} (hK : K ∈ comps J T) :
    Disjoint ((comps J T).erase K) (comps J (K \ Y)) := by
  rw [Finset.disjoint_left]
  intro L hL hL'
  obtain ⟨hne, hLT⟩ := mem_erase.mp hL
  obtain ⟨x, hx⟩ := comps_nonempty hL'
  have hxK : x ∈ K := (mem_sdiff.mp (comps_subset hL' hx)).1
  exact Finset.disjoint_left.mp (comps_disjoint hLT hK hne) hx hxK

lemma card_oddComps_sdiff {T K Y : Finset V} (hK : K ∈ comps J T) (hY : Y ⊆ K) :
    (oddComps J (T \ Y)).card + (if Odd K.card then 1 else 0) =
      (oddComps J T).card + (oddComps J (K \ Y)).card := by
  unfold oddComps
  rw [comps_sdiff hK hY, filter_union, card_union_of_disjoint
    (disjoint_filter_filter (disjoint_comps_sdiff hK)), filter_erase]
  split_ifs with h
  · have : K ∈ (comps J T).filter (fun K => Odd K.card) := mem_filter.mpr ⟨hK, h⟩
    rw [card_erase_of_mem this]
    have := card_pos.mpr ⟨K, this⟩
    omega
  · rw [erase_eq_of_notMem (s := (comps J T).filter (fun K => Odd K.card))
      (fun h' => h (mem_filter.mp h').2)]
    omega

lemma oddComps_nonempty {S : Finset V} (hS : Odd S.card) : (oddComps J S).Nonempty := by
  by_contra h
  rw [not_nonempty_iff_eq_empty] at h
  have hev : Even (∑ K ∈ comps J S, K.card) := by
    apply Finset.even_sum
    intro K hK
    by_contra hK'
    have : K ∈ oddComps J S := mem_filter.mpr ⟨hK, Nat.not_even_iff_odd.mp hK'⟩
    rw [h] at this; simp at this
  rw [sum_card_comps] at hev
  exact (Nat.not_even_iff_odd.mpr hS) hev

end BK

end

end GeneralPositionNordhausGaddum
end

-- ===== from sc/lean/Conjectures/GeneralPositionNordhausGaddum/Gallai.lean =====
section
/-!
# Gallai's theorem on critical graphs with connected complement

If `J[C]` is vertex-critical and the complement of `J[C]` is connected, then
`2 χ(J[C]) ≤ |C| + 1`.

The proof follows the argument recorded in the repository: take an optimal colouring with the
fewest singleton classes, look at the classes of size at most two as a maximum matching of the
complement, take a maximum Tutte–Berge barrier, and use alternating reassignments of the barrier
vertices to free the components that are reachable from the unmatched ones.
-/

open Finset

namespace GeneralPositionNordhausGaddum

open SimpleGraph

noncomputable section

open Classical

set_option linter.unusedSectionVars false

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- An optimal colouring of `J[C]` with the fewest singleton classes. -/
def Extreme (J : SimpleGraph V) (C : Finset V) (f : V → V) : Prop :=
  Proper J C f ∧ (C.image f).card = chiOn J C ∧
    ∀ g : V → V, Proper J C g → (C.image g).card = chiOn J C → sing C f ≤ sing C g

lemma exists_extreme (J : SimpleGraph V) (C : Finset V) : ∃ f, Extreme J C f := by
  obtain ⟨f0, hf0, hc0⟩ := exists_optimal J C
  obtain ⟨f, hf, hmin⟩ := Finset.exists_min_image
    (univ.filter (fun g : V → V => Proper J C g ∧ (C.image g).card = chiOn J C)) (sing C)
    ⟨f0, mem_filter.mpr ⟨mem_univ _, hf0, hc0⟩⟩
  obtain ⟨_, hp, hc⟩ := mem_filter.mp hf
  exact ⟨f, hp, hc, fun g hg hgc => hmin g (mem_filter.mpr ⟨mem_univ _, hg, hgc⟩)⟩

variable {J : SimpleGraph V} {C : Finset V} {f : V → V}

lemma Extreme.le_sing (hf : Extreme J C f) {β : Type*} [DecidableEq β] (g : V → β)
    (hg : Proper J C g) (hgc : (C.image g).card ≤ chiOn J C) : sing C f ≤ sing C g := by
  obtain ⟨g', hg'⟩ := exists_rep C g
  have hp : Proper J C g' := fun u hu v hv huv h => hg u hu v hv huv ((hg' u hu v hv).mp h)
  have hc := card_image_congr hg'
  rw [← sing_congr hg']
  exact hf.2.2 g' hp (le_antisymm (hc ▸ hgc) (chiOn_le_card_image g' hp))

/-! ## Small and large colour classes -/

/-- Vertices whose colour class has at most two elements. -/
def UU (C : Finset V) (f : V → V) : Finset V :=
  C.filter (fun v => (C.filter (fun w => f w = f v)).card ≤ 2)

/-- Vertices whose colour class has at least three elements. -/
def WW (C : Finset V) (f : V → V) : Finset V := C \ UU C f

lemma UU_subset : UU C f ⊆ C := filter_subset _ _

lemma UU_closed {v w : V} (hv : v ∈ UU C f) (hw : w ∈ C) (h : f w = f v) : w ∈ UU C f := by
  simp only [UU, mem_filter] at hv ⊢
  refine ⟨hw, ?_⟩
  simp only [h]; exact hv.2

lemma WW_closed {v w : V} (hv : v ∈ WW C f) (hw : w ∈ C) (h : f w = f v) : w ∈ WW C f := by
  simp only [WW, mem_sdiff] at hv ⊢
  exact ⟨hw, fun hwU => hv.2 (UU_closed hwU hv.1 h.symm)⟩

lemma WW_fib {v : V} (hv : v ∈ WW C f) : 3 ≤ ((WW C f).filter (fun w => f w = f v)).card := by
  have : (WW C f).filter (fun w => f w = f v) = C.filter (fun w => f w = f v) := by
    ext w; simp only [mem_filter]; constructor
    · rintro ⟨hw, h⟩; exact ⟨(mem_sdiff.mp hw).1, h⟩
    · rintro ⟨hw, h⟩; exact ⟨WW_closed hv hw h, h⟩
  rw [this]
  have h1 := (mem_sdiff.mp hv).2
  simp only [UU, mem_filter, not_and, not_le] at h1
  have := h1 (mem_sdiff.mp hv).1; omega

lemma disjoint_WW_UU : Disjoint (WW C f) (UU C f) := sdiff_disjoint

/-- The matching formed by the colour classes of size two. -/
def Mf (C : Finset V) (f : V → V) : SimpleGraph V where
  Adj u w := u ≠ w ∧ u ∈ UU C f ∧ w ∈ UU C f ∧ f u = f w
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2.1, h.2.1, h.2.2.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma Mf_matching (hf : Proper J C f) : IsMatchingOn Jᶜ (UU C f) (Mf C f) where
  le := by
    intro u w h
    rw [compl_adj]
    exact ⟨h.1, fun hj => hf u (UU_subset h.2.1) w (UU_subset h.2.2.1) hj h.2.2.2⟩
  mem := fun _ _ h => h.2.1
  uniq := by
    intro u v w h1 h2
    by_contra hvw
    have hsub : ({u, v, w} : Finset V) ⊆ C.filter (fun x => f x = f u) := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact mem_filter.mpr ⟨UU_subset h1.2.1, rfl⟩
      · exact mem_filter.mpr ⟨UU_subset h1.2.2.1, h1.2.2.2.symm⟩
      · exact mem_filter.mpr ⟨UU_subset h2.2.2.1, h2.2.2.2.symm⟩
    have h3 := card_le_card hsub
    rw [Finset.card_eq_three.mpr ⟨u, v, w, h1.1, h2.1, hvw, rfl⟩] at h3
    have h4 := (mem_filter.mp h1.2.1).2
    omega

/-- The colouring given by the large classes of `f` and a matching `N` on the small part. -/
def col (C : Finset V) (f : V → V) (N : SimpleGraph V) (v : V) : V ⊕ Sym2 V :=
  if v ∈ UU C f then Sum.inr (pairColor N v) else Sum.inl (f v)

lemma col_proper (hf : Proper J C f) {N : SimpleGraph V} (hN : IsMatchingOn Jᶜ (UU C f) N) :
    Proper J C (col C f N) := by
  intro u hu v hv huv h
  unfold col at h
  by_cases huU : u ∈ UU C f <;> by_cases hvU : v ∈ UU C f <;>
    simp only [huU, hvU, ↓reduceIte, reduceCtorEq, Sum.inr.injEq, Sum.inl.injEq] at h
  · have hadj := hN.le (hN.adj_of_pairColor_eq (J.ne_of_adj huv) h)
    rw [compl_adj] at hadj
    exact hadj.2 huv
  · exact hf u hu v hv huv h

lemma card_image_col (N : SimpleGraph V) :
    (C.image (col C f N)).card ≤ ((WW C f).image f).card + ((UU C f).image (pairColor N)).card := by
  calc (C.image (col C f N)).card ≤ (((WW C f).image f).map Function.Embedding.inl ∪
        ((UU C f).image (pairColor N)).map Function.Embedding.inr).card := by
          apply card_le_card
          intro y hy
          simp only [mem_image] at hy
          obtain ⟨v, hv, rfl⟩ := hy
          simp only [col, mem_union, mem_map, mem_image, Function.Embedding.inl_apply,
            Function.Embedding.inr_apply]
          by_cases hvU : v ∈ UU C f
          · right; exact ⟨_, ⟨v, hvU, rfl⟩, by simp [hvU]⟩
          · left; exact ⟨f v, ⟨v, mem_sdiff.mpr ⟨hv, hvU⟩, rfl⟩, by simp [hvU]⟩
    _ ≤ _ := (card_union_le _ _).trans (by simp)

lemma card_image_f (hf : Proper J C f) :
    (C.image f).card = ((WW C f).image f).card + ((UU C f).image (pairColor (Mf C f))).card := by
  have hM := Mf_matching hf
  have hC : C = WW C f ∪ UU C f := (sdiff_union_of_subset UU_subset).symm
  have h1 : ((UU C f).image (pairColor (Mf C f))).card = ((UU C f).image f).card := by
    apply card_image_congr
    intro u hu v hv
    constructor
    · intro h
      by_cases huv : u = v
      · rw [huv]
      · exact (hM.adj_of_pairColor_eq huv h).2.2.2
    · intro h
      by_cases huv : u = v
      · rw [huv]
      · have hadj : (Mf C f).Adj u v := ⟨huv, hu, hv, h⟩
        simp only [pairColor, hM.partner_eq hadj, hM.partner_eq hadj.symm, Sym2.eq_swap]
  rw [h1]
  conv_lhs => rw [hC]
  rw [image_union, card_union_of_disjoint]
  rw [Finset.disjoint_left]
  intro c hc hc'
  simp only [mem_image] at hc hc'
  obtain ⟨w, hw, rfl⟩ := hc
  obtain ⟨u, hu, hu'⟩ := hc'
  exact (mem_sdiff.mp hw).2 (UU_closed hu (mem_sdiff.mp hw).1 hu'.symm)

lemma card_pairColor_UU {N : SimpleGraph V} (hN : IsMatchingOn Jᶜ (UU C f) N) :
    2 * ((UU C f).image (pairColor N)).card + (covered N (UU C f)).card = 2 * (UU C f).card :=
  card_image_pairColor hN (fun _ _ _ h => hN.mem' h)

lemma two_mul_chi (hf : Extreme J C f) :
    2 * chiOn J C + (covered (Mf C f) (UU C f)).card =
      2 * ((WW C f).image f).card + 2 * (UU C f).card := by
  have h1 := card_image_f hf.1
  have h2 := card_pairColor_UU (Mf_matching hf.1)
  rw [hf.2.1] at h1
  omega

lemma cov_le (hf : Extreme J C f) {N : SimpleGraph V} (hN : IsMatchingOn Jᶜ (UU C f) N) :
    (covered N (UU C f)).card ≤ (covered (Mf C f) (UU C f)).card := by
  have h1 := chiOn_le_card_image _ (col_proper hf.1 hN)
  have h2 := card_image_col (C := C) (f := f) N
  have h3 := card_image_f hf.1
  have h4 := card_pairColor_UU hN
  have h5 := card_pairColor_UU (Mf_matching hf.1)
  rw [hf.2.1] at h3
  omega

/-- The number of unmatched small vertices. -/
def dd (C : Finset V) (f : V → V) : ℕ := (UU C f \ covered (Mf C f) (UU C f)).card

lemma dd_add : dd C f + (covered (Mf C f) (UU C f)).card = (UU C f).card := by
  unfold dd
  have hs : covered (Mf C f) (UU C f) ⊆ UU C f := fun v hv => (mem_covered.mp hv).1
  rw [card_sdiff_of_subset hs]
  have := card_le_card hs
  omega

lemma dd_le_sing : dd C f ≤ sing C f := by
  apply card_le_card
  intro v hv
  obtain ⟨hvU, hvc⟩ := mem_sdiff.mp hv
  refine mem_singSet.mpr ⟨UU_subset hvU, fun w hw hwv => ?_⟩
  by_contra hne
  exact hvc (mem_covered.mpr ⟨hvU, w, Ne.symm hne, hvU, UU_closed hvU hw hwv, hwv.symm⟩)

lemma dd_large (hf : Extreme J C f) (hbig : C.card + 2 ≤ 2 * chiOn J C) :
    ((WW C f).image f).card + 2 ≤ dd C f := by
  have h1 := two_mul_chi hf
  have h2 := dd_add (C := C) (f := f)
  have h3 := three_mul_card_image_le (WW C f) f (fun v hv => WW_fib hv)
  have h4 : C.card = (WW C f).card + (UU C f).card := by
    rw [← card_union_of_disjoint disjoint_WW_UU, WW, sdiff_union_of_subset UU_subset]
  omega

lemma even_cov (hf : Proper J C f) : Even (covered (Mf C f) (UU C f)).card := by
  have := card_pairColor_UU (Mf_matching hf)
  exact ⟨(UU C f).card - ((UU C f).image (pairColor (Mf C f))).card, by omega⟩


/-! ## Maximum Tutte–Berge barriers -/

section Barrier

variable {H : SimpleGraph V} {S A : Finset V} {d : ℕ}

/-- Deleting a nonempty set from a component of `S \ A` cannot produce a larger barrier. -/
lemma bar_ext (hAS : A ⊆ S) (hbar : A.card + d ≤ (oddComps H (S \ A)).card)
    (hmax : ∀ A', A' ⊆ S → A'.card + d ≤ (oddComps H (S \ A')).card → A'.card ≤ A.card)
    {K : Finset V} (hK : K ∈ comps H (S \ A)) {Y : Finset V} (hY : Y ⊆ K) (hYne : Y.Nonempty) :
    (oddComps H (K \ Y)).card + 1 ≤ Y.card + (if Odd K.card then 1 else 0) := by
  by_contra h
  push Not at h
  have hKT := comps_subset hK
  have hdisj : Disjoint A Y := by
    rw [Finset.disjoint_left]
    intro x hxA hxY
    exact (mem_sdiff.mp (hKT (hY hxY))).2 hxA
  have hsub : A ∪ Y ⊆ S := union_subset hAS (fun x hx => (mem_sdiff.mp (hKT (hY hx))).1)
  have heq : S \ (A ∪ Y) = (S \ A) \ Y := sdiff_sdiff_left.symm
  have hc := card_oddComps_sdiff hK hY
  have := hmax (A ∪ Y) hsub (by
    rw [card_union_of_disjoint hdisj, heq]
    split_ifs at hc h <;> omega)
  rw [card_union_of_disjoint hdisj] at this
  have := card_pos.mpr hYne
  omega

lemma comps_odd (hAS : A ⊆ S) (hbar : A.card + d ≤ (oddComps H (S \ A)).card)
    (hmax : ∀ A', A' ⊆ S → A'.card + d ≤ (oddComps H (S \ A')).card → A'.card ≤ A.card)
    {K : Finset V} (hK : K ∈ comps H (S \ A)) : Odd K.card := by
  by_contra hev
  obtain ⟨v, hv⟩ := comps_nonempty hK
  have h1 := bar_ext hAS hbar hmax hK (singleton_subset_iff.mpr hv) (singleton_nonempty v)
  have hodd : Odd (K \ {v}).card := by
    rw [card_sdiff_of_subset (singleton_subset_iff.mpr hv), card_singleton]
    have := card_pos.mpr ⟨v, hv⟩
    rcases Nat.even_or_odd K.card with h | h
    · exact Nat.Even.sub_odd this h odd_one
    · exact absurd h hev
  have h2 := card_pos.mpr (oddComps_nonempty (J := H) hodd)
  simp only [hev, ↓reduceIte, card_singleton] at h1
  omega

/-- The components of `S \ A` for a maximum barrier are factor-critical. -/
lemma factor_critical (hAS : A ⊆ S) (hbar : A.card + d ≤ (oddComps H (S \ A)).card)
    (hmax : ∀ A', A' ⊆ S → A'.card + d ≤ (oddComps H (S \ A')).card → A'.card ≤ A.card)
    {K : Finset V} (hK : K ∈ comps H (S \ A)) {v : V} (hv : v ∈ K) :
    ∃ P, IsMatchingOn H (K.erase v) P ∧ ∀ u ∈ K.erase v, ∃ w, P.Adj u w := by
  by_contra hno
  push Not at hno
  have hKodd := comps_odd hAS hbar hmax hK
  obtain ⟨m, hm⟩ : ∃ m, (K.erase v).card = 2 * m := by
    rw [card_erase_of_mem hv]
    obtain ⟨r, hr⟩ := hKodd
    exact ⟨r, by omega⟩
  obtain ⟨X, hXS, hX⟩ := exists_barrier (J := H) (K.erase v) m hm.ge (by
    intro M hM
    obtain ⟨u, hu, hnu⟩ := hno M hM
    rw [← hm]
    apply card_lt_card
    rw [Finset.ssubset_iff_of_subset (fun x hx => (mem_covered.mp hx).1)]
    exact ⟨u, hu, fun h => by obtain ⟨w, hw⟩ := (mem_covered.mp h).2; exact hnu w hw⟩)
  have hvX : v ∉ X := fun h => (mem_erase.mp (hXS h)).1 rfl
  have hY : insert v X ⊆ K := insert_subset hv (fun x hx => (mem_erase.mp (hXS hx)).2)
  have h1 := bar_ext hAS hbar hmax hK hY (insert_nonempty v X)
  have heq : K \ insert v X = K.erase v \ X := by
    ext w; simp only [mem_sdiff, mem_insert, mem_erase, not_or]; tauto
  rw [heq, card_insert_of_notMem hvX] at h1
  simp only [hKodd, ↓reduceIte] at h1
  omega

/-- The exceptional vertices of a component: those not matched inside it. -/
def EE (N : SimpleGraph V) (K : Finset V) : Finset V := K.filter (fun v => ¬∃ w ∈ K, N.Adj v w)

lemma odd_EE {N : SimpleGraph V} (hN : IsMatchingOn H S N) {K : Finset V} (hK : Odd K.card) :
    Odd (EE N K).card := by
  have h1 := card_filter_add_card_filter_not (s := K) (fun v => ∃ w ∈ K, N.Adj v w)
  have h2 : Even (K.filter (fun v => ∃ w ∈ K, N.Adj v w)).card := by
    apply even_card_of_matched hN
    intro v hv
    obtain ⟨hvK, w, hwK, hvw⟩ := mem_filter.mp hv
    exact ⟨w, mem_filter.mpr ⟨hwK, v, hvK, hvw.symm⟩, hvw⟩
  unfold EE
  rcases Nat.even_or_odd (K.filter (fun v => ¬∃ w ∈ K, N.Adj v w)).card with h | h
  · exfalso
    have : Even K.card := by rw [← h1]; exact h2.add h
    exact (Nat.not_even_iff_odd.mpr hK) this
  · exact h

/-- **Counting the exceptional vertices.** For a barrier `A` with all components odd and a
matching `N` missing at most `d` vertices, each component has exactly one exceptional vertex,
there are exactly `|A| + d` components, and every vertex of `A` is matched into `S \ A`. -/
lemma count_exc (hbar : A.card + d ≤ (oddComps H (S \ A)).card)
    (hodd : ∀ K ∈ comps H (S \ A), Odd K.card) {N : SimpleGraph V} (hN : IsMatchingOn H S N)
    (hNd : (S \ covered N S).card ≤ d) :
    (comps H (S \ A)).card = A.card + d ∧ (∀ K ∈ comps H (S \ A), (EE N K).card = 1) ∧
      (∀ a ∈ A, ∃ v ∈ S \ A, N.Adj a v) := by
  set T := S \ A with hT
  set cs := comps H T with hcs
  set E := cs.biUnion (EE N) with hE
  let μ : V → V := fun v => if ∃ w, N.Adj v w then partner N v else v
  set Y := (S \ covered N S) ∪ A with hY
  have hET : E ⊆ T := by
    intro v hv
    obtain ⟨K, hK, hvK⟩ := mem_biUnion.mp hv
    exact comps_subset hK (mem_filter.mp hvK).1
  have hmap : ∀ v ∈ E, μ v ∈ Y := by
    intro v hv
    obtain ⟨K, hK, hvK⟩ := mem_biUnion.mp hv
    obtain ⟨hvK', hno⟩ := mem_filter.mp hvK
    have hvT := comps_subset hK hvK'
    by_cases hc : ∃ w, N.Adj v w
    · simp only [μ, hc, ↓reduceIte]
      have hadj := partner_adj hc
      have hpS := hN.mem' hadj
      apply mem_union_right
      by_contra hpA
      have hpT : partner N v ∈ T := mem_sdiff.mpr ⟨hpS, hpA⟩
      exact hno ⟨_, comps_closed hK hvK' hpT (hN.le hadj), hadj⟩
    · simp only [μ, hc, ↓reduceIte]
      exact mem_union_left _ (mem_sdiff.mpr ⟨(mem_sdiff.mp hvT).1,
        fun h => hc (mem_covered.mp h).2⟩)
  have hinj : Set.InjOn μ E := by
    intro u _ v _ huv
    simp only [μ] at huv
    by_cases hu : ∃ w, N.Adj u w <;> by_cases hv : ∃ w, N.Adj v w <;>
      simp only [hu, hv, ↓reduceIte] at huv
    · exact hN.uniq (partner_adj hu).symm (huv ▸ (partner_adj hv).symm)
    · exact absurd ⟨u, (huv ▸ partner_adj hu).symm⟩ hv
    · exact absurd ⟨v, (huv.symm ▸ partner_adj hv).symm⟩ hu
    · exact huv
  have hEcard : E.card = ∑ K ∈ cs, (EE N K).card := by
    apply card_biUnion
    intro K hK K' hK' hne
    exact Finset.disjoint_of_subset_left (filter_subset _ _)
      (Finset.disjoint_of_subset_right (filter_subset _ _) (comps_disjoint hK hK' hne))
  have hge : ∀ K ∈ cs, 1 ≤ (EE N K).card := fun K hK =>
    (odd_EE hN (hodd K hK)).pos
  have himg : (E.image μ).card = E.card := card_image_of_injOn hinj
  have hsubY : E.image μ ⊆ Y := by
    intro y hy
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hy
    exact hmap v hv
  have hYc : Y.card ≤ d + A.card := (card_union_le _ _).trans (by omega)
  have hodd_le : (oddComps H T).card ≤ cs.card := card_le_card (filter_subset _ _)
  have hsum1 : cs.card ≤ ∑ K ∈ cs, (EE N K).card := by
    rw [card_eq_sum_ones]; exact sum_le_sum hge
  have hEle := card_le_card hsubY
  have hsum_eq : ∑ K ∈ cs, (EE N K).card = ∑ K ∈ cs, 1 := by
    rw [← card_eq_sum_ones]; omega
  refine ⟨by omega, fun K hK => ?_, fun a ha => ?_⟩
  · exact (((sum_eq_sum_iff_of_le hge).mp hsum_eq.symm) K hK).symm
  · have hEY : E.image μ = Y := eq_of_subset_of_card_le hsubY (by omega)
    have haY : a ∈ E.image μ := hEY ▸ mem_union_right _ ha
    obtain ⟨v, hv, hva⟩ := mem_image.mp haY
    have hvT := hET hv
    by_cases hc : ∃ w, N.Adj v w
    · simp only [μ, hc, ↓reduceIte] at hva
      exact ⟨v, hvT, (hva ▸ partner_adj hc).symm⟩
    · simp only [μ, hc, ↓reduceIte] at hva
      exact absurd ha (hva ▸ (mem_sdiff.mp hvT).2)

end Barrier


/-! ## Assignments of barrier vertices and the matchings they determine -/

section Assign

variable (H : SimpleGraph V) (S A : Finset V)

/-- An assignment sends the barrier vertices injectively to adjacent components. -/
def Valid (ψ : V → Finset V) : Prop :=
  (∀ a ∈ A, ψ a ∈ comps H (S \ A) ∧ ∃ x ∈ ψ a, H.Adj a x) ∧ Set.InjOn ψ A

/-- A neighbour of `a` in its assigned component. -/
def xa (ψ : V → Finset V) (a : V) : V := if h : ∃ x ∈ ψ a, H.Adj a x then h.choose else a

/-- The designated vertex of a component. -/
def eV (ψ : V → Finset V) (v : V) (L : Finset V) : V :=
  if h : ∃ a ∈ A, ψ a = L then xa H ψ h.choose
  else if v ∈ L then v else if h' : L.Nonempty then h'.choose else v

/-- A perfect matching of a component minus its designated vertex. -/
def PL (ψ : V → Finset V) (v : V) (L : Finset V) : SimpleGraph V :=
  if h : ∃ P, IsMatchingOn H (L.erase (eV H A ψ v L)) P ∧
      ∀ u ∈ L.erase (eV H A ψ v L), ∃ w, P.Adj u w then h.choose else ⊥

/-- The partner function of the glued matching. -/
def pp (ψ : V → Finset V) (v : V) (u : V) : V :=
  if u ∈ A then xa H ψ u
  else if u ∈ S \ A then
    (if u = eV H A ψ v (compOf H (S \ A) u) then
      (if h : ∃ a ∈ A, ψ a = compOf H (S \ A) u then h.choose else u)
     else partner (PL H A ψ v (compOf H (S \ A) u)) u)
  else u

/-- The glued matching. -/
def NN (ψ : V → Finset V) (v : V) : SimpleGraph V where
  Adj u w := u ≠ w ∧ pp H S A ψ v u = w ∧ pp H S A ψ v w = u
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

variable {H S A}

lemma xa_spec {ψ : V → Finset V} (hψ : Valid H S A ψ) {a : V} (ha : a ∈ A) :
    xa H ψ a ∈ ψ a ∧ H.Adj a (xa H ψ a) := by
  have h := (hψ.1 a ha).2
  simp only [xa, h, ↓reduceDIte]
  exact h.choose_spec

lemma owner_eq {ψ : V → Finset V} (hψ : Valid H S A ψ) {a : V} (ha : a ∈ A)
    (h : ∃ a' ∈ A, ψ a' = ψ a) : h.choose = a :=
  hψ.2 h.choose_spec.1 ha h.choose_spec.2

lemma eV_owner {ψ : V → Finset V} (hψ : Valid H S A ψ) {v : V} {a : V} (ha : a ∈ A) :
    eV H A ψ v (ψ a) = xa H ψ a := by
  have h : ∃ a' ∈ A, ψ a' = ψ a := ⟨a, ha, rfl⟩
  simp only [eV, h, ↓reduceDIte, owner_eq hψ ha h]

lemma eV_mem {ψ : V → Finset V} (hψ : Valid H S A ψ) {v : V} {L : Finset V}
    (hL : L ∈ comps H (S \ A)) : eV H A ψ v L ∈ L := by
  by_cases h : ∃ a ∈ A, ψ a = L
  · obtain ⟨a, ha, rfl⟩ := h
    rw [eV_owner hψ ha]; exact (xa_spec hψ ha).1
  · simp only [eV, h, ↓reduceDIte]
    by_cases hv : v ∈ L
    · simp only [hv, ↓reduceIte]
    · have hne := comps_nonempty hL
      simp only [hv, ↓reduceIte, hne, ↓reduceDIte]
      exact hne.choose_spec

lemma PL_spec {ψ : V → Finset V} (hψ : Valid H S A ψ) {v : V} {L : Finset V}
    (hL : L ∈ comps H (S \ A))
    (hfc : ∀ K ∈ comps H (S \ A), ∀ x ∈ K, ∃ P, IsMatchingOn H (K.erase x) P ∧
      ∀ u ∈ K.erase x, ∃ w, P.Adj u w) :
    IsMatchingOn H (L.erase (eV H A ψ v L)) (PL H A ψ v L) ∧
      ∀ u ∈ L.erase (eV H A ψ v L), ∃ w, (PL H A ψ v L).Adj u w := by
  have h := hfc L hL _ (eV_mem hψ hL (v := v))
  simp only [PL, h, ↓reduceDIte]
  exact h.choose_spec

lemma pp_key (hAS : A ⊆ S) {ψ : V → Finset V} (hψ : Valid H S A ψ) {v : V}
    (hfc : ∀ K ∈ comps H (S \ A), ∀ x ∈ K, ∃ P, IsMatchingOn H (K.erase x) P ∧
      ∀ u ∈ K.erase x, ∃ w, P.Adj u w)
    {u : V} (hu : pp H S A ψ v u ≠ u) :
    u ∈ S ∧ H.Adj u (pp H S A ψ v u) ∧ pp H S A ψ v (pp H S A ψ v u) = u := by
  by_cases huA : u ∈ A
  · have hpu : pp H S A ψ v u = xa H ψ u := by simp only [pp, huA, ↓reduceIte]
    rw [hpu]
    obtain ⟨hx, hadj⟩ := xa_spec hψ huA
    have hL := (hψ.1 u huA).1
    have hxT : xa H ψ u ∈ (S \ A) := comps_subset hL hx
    have hxA : xa H ψ u ∉ A := (mem_sdiff.mp hxT).2
    have hc : compOf H (S \ A) (xa H ψ u) = ψ u := (comps_eq_compOf hL hx).symm
    have he : xa H ψ u = eV H A ψ v (compOf H (S \ A) (xa H ψ u)) := by rw [hc, eV_owner hψ huA]
    have h : ∃ a ∈ A, ψ a = compOf H (S \ A) (xa H ψ u) := ⟨u, huA, hc.symm⟩
    refine ⟨hAS huA, hadj, ?_⟩
    have hch : h.choose = u := hψ.2 h.choose_spec.1 huA (h.choose_spec.2.trans hc)
    simp only [pp, hxA, hxT, ↓reduceIte, ← he, h, ↓reduceDIte, hch]
  by_cases huT : u ∈ (S \ A)
  swap
  · exfalso; apply hu; simp only [pp, huA, huT, ↓reduceIte]
  set L := compOf H (S \ A) u with hLdef
  have hL : L ∈ comps H (S \ A) := compOf_mem_comps huT
  have huL : u ∈ L := self_mem_compOf huT
  refine ⟨(mem_sdiff.mp huT).1, ?_⟩
  by_cases hue : u = eV H A ψ v L
  · by_cases h : ∃ a ∈ A, ψ a = L
    · have hpu : pp H S A ψ v u = h.choose := by
        simp only [pp, huA, huT, ↓reduceIte, ← hLdef, ← hue, h, ↓reduceDIte]
      rw [hpu]
      have ha := h.choose_spec.1
      have hxa : xa H ψ h.choose = u := by
        have e1 := eV_owner hψ ha (v := v)
        rw [h.choose_spec.2] at e1
        rw [← e1]; exact hue.symm
      refine ⟨?_, ?_⟩
      · have := (xa_spec hψ ha).2; rw [hxa] at this; exact this.symm
      · simp only [pp, ha, ↓reduceIte, hxa]
    · exfalso; apply hu
      simp only [pp, huA, huT, ↓reduceIte, ← hLdef, ← hue, h, ↓reduceDIte]
  · have hpu : pp H S A ψ v u = partner (PL H A ψ v L) u := by
      simp only [pp, huA, huT, ↓reduceIte, ← hLdef, hue]
    rw [hpu]
    obtain ⟨hP, hPc⟩ := PL_spec hψ hL hfc (v := v)
    have huE : u ∈ L.erase (eV H A ψ v L) := mem_erase.mpr ⟨hue, huL⟩
    have hadj := partner_adj (hPc u huE)
    set w := partner (PL H A ψ v L) u with hw
    have hwE := hP.mem' hadj
    have hwL := (mem_erase.mp hwE).2
    have hwT : w ∈ (S \ A) := compOf_subset (J := H) (S \ A) u hwL
    have hwA : w ∉ A := (mem_sdiff.mp hwT).2
    have hcw : compOf H (S \ A) w = L := compOf_eq hwL
    have hwe : w ≠ eV H A ψ v L := (mem_erase.mp hwE).1
    refine ⟨hP.le hadj, ?_⟩
    simp only [pp, hwA, hwT, ↓reduceIte, hcw, hwe]
    exact hP.partner_eq hadj.symm

lemma realize (hAS : A ⊆ S) {d : ℕ} (hcount : (comps H (S \ A)).card = A.card + d)
    (hfc : ∀ K ∈ comps H (S \ A), ∀ x ∈ K, ∃ P, IsMatchingOn H (K.erase x) P ∧
      ∀ u ∈ K.erase x, ∃ w, P.Adj u w)
    {ψ : V → Finset V} (hψ : Valid H S A ψ) {K : Finset V} (hK : K ∈ comps H (S \ A))
    (hKψ : K ∉ A.image ψ) {v : V} (hv : v ∈ K) :
    ∃ N, IsMatchingOn H S N ∧ (S \ covered N S).card ≤ d ∧ ¬∃ w, N.Adj v w := by
  set p := pp H S A ψ v with hp
  refine ⟨NN H S A ψ v, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro u w h
    obtain ⟨hne, hpu, _⟩ := h
    have h1 : pp H S A ψ v u ≠ u := fun h => hne (h.symm.trans hpu)
    have := (pp_key hAS hψ hfc h1).2.1
    rw [hpu] at this; exact this
  · intro u w h
    obtain ⟨hne, hpu, _⟩ := h
    have h1 : pp H S A ψ v u ≠ u := fun h => hne (h.symm.trans hpu)
    exact (pp_key hAS hψ hfc h1).1
  · intro u w w' h h'
    exact h.2.1.symm.trans h'.2.1
  · -- uncovered vertices are designated vertices of unassigned components
    have hsub : S \ covered (NN H S A ψ v) S ⊆ (comps H (S \ A) \ A.image ψ).image (eV H A ψ v) := by
      intro u hu
      obtain ⟨huS, hnc⟩ := mem_sdiff.mp hu
      have hfix : p u = u := by
        by_contra hne
        obtain ⟨_, _, h2⟩ := pp_key hAS hψ hfc hne
        exact hnc (mem_covered.mpr ⟨huS, p u, Ne.symm hne, rfl, h2⟩)
      have huA : u ∉ A := by
        intro huA
        have hx := xa_spec hψ huA
        have hxT : xa H ψ u ∈ (S \ A) := comps_subset (hψ.1 u huA).1 hx.1
        have : p u = xa H ψ u := by simp only [hp, pp, huA, ↓reduceIte]
        rw [hfix] at this
        rw [← this] at hxT
        exact (mem_sdiff.mp hxT).2 huA
      have huT : u ∈ (S \ A) := mem_sdiff.mpr ⟨huS, huA⟩
      set L := compOf H (S \ A) u with hLdef
      have hL : L ∈ comps H (S \ A) := compOf_mem_comps huT
      have hue : u = eV H A ψ v L := by
        by_contra hue
        have hpu : p u = partner (PL H A ψ v L) u := by
          simp only [hp, pp, huA, huT, ↓reduceIte, ← hLdef, hue]
        obtain ⟨_, hPc⟩ := PL_spec hψ hL hfc (v := v)
        have hadj := partner_adj (hPc u (mem_erase.mpr ⟨hue, self_mem_compOf huT⟩))
        rw [← hpu, hfix] at hadj
        exact hadj.ne rfl
      have hno : ¬∃ a ∈ A, ψ a = L := by
        intro h
        have hpu : p u = h.choose := by
          simp only [hp, pp, huA, huT, ↓reduceIte, ← hLdef, ← hue, h, ↓reduceDIte]
        rw [hfix] at hpu
        exact huA (hpu ▸ h.choose_spec.1)
      refine mem_image.mpr ⟨L, mem_sdiff.mpr ⟨hL, fun h => hno ?_⟩, hue.symm⟩
      obtain ⟨a, ha, h⟩ := mem_image.mp h
      exact ⟨a, ha, h⟩
    refine (card_le_card hsub).trans (card_image_le.trans ?_)
    have himg : A.image ψ ⊆ comps H (S \ A) := by
      intro L hL; obtain ⟨a, ha, rfl⟩ := mem_image.mp hL; exact (hψ.1 a ha).1
    rw [card_sdiff_of_subset himg, card_image_of_injOn hψ.2]
    omega
  · rintro ⟨w, hne, hpv, _⟩
    have hvT : v ∈ (S \ A) := comps_subset hK hv
    have hvA : v ∉ A := (mem_sdiff.mp hvT).2
    have hc : compOf H (S \ A) v = K := (comps_eq_compOf hK hv).symm
    have hno : ¬∃ a ∈ A, ψ a = K := fun ⟨a, ha, h⟩ => hKψ (mem_image.mpr ⟨a, ha, h⟩)
    have he : eV H A ψ v K = v := by simp only [eV, hno, ↓reduceDIte, hv, ↓reduceIte]
    have : p v = v := by
      simp only [hp, pp, hvA, hvT, ↓reduceIte, hc, he, hno, ↓reduceDIte]
    exact hne (this ▸ hpv)

end Assign


/-! ## Components reachable by alternating reassignment -/

section Reach

variable (H : SimpleGraph V) (S A : Finset V)

/-- The components reached after `t` alternating steps from the unassigned ones. -/
def Zt (φ₀ : V → Finset V) : ℕ → Finset (Finset V)
  | 0 => comps H (S \ A) \ A.image φ₀
  | t + 1 => Zt φ₀ t ∪ (A.filter (fun a => ∃ K ∈ Zt φ₀ t, ∃ y ∈ K, H.Adj a y)).image φ₀

/-- All components reachable by alternating reassignment. -/
def ZZ (φ₀ : V → Finset V) : Finset (Finset V) :=
  (comps H (S \ A)).filter (fun K => ∃ t, K ∈ Zt H S A φ₀ t)

variable {H S A}

lemma Zt_subset {φ₀ : V → Finset V} (hφ : Valid H S A φ₀) :
    ∀ t, Zt H S A φ₀ t ⊆ comps H (S \ A)
  | 0 => sdiff_subset
  | t + 1 => by
    refine union_subset (Zt_subset hφ t) ?_
    intro K hK
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hK
    exact (hφ.1 a (mem_filter.mp ha).1).1

lemma Zt_mono {φ₀ : V → Finset V} (t : ℕ) : Zt H S A φ₀ t ⊆ Zt H S A φ₀ (t + 1) :=
  subset_union_left

lemma Zt_invariant {φ₀ : V → Finset V} (hφ : Valid H S A φ₀) : ∀ t, ∀ K ∈ Zt H S A φ₀ t,
    ∃ ψ, Valid H S A ψ ∧ K ∉ A.image ψ ∧ ∀ b ∈ A, φ₀ b ∉ Zt H S A φ₀ t → ψ b = φ₀ b
  | 0 => fun K hK => ⟨φ₀, hφ, (mem_sdiff.mp hK).2, fun _ _ _ => rfl⟩
  | t + 1 => by
    intro K hK
    by_cases hKt : K ∈ Zt H S A φ₀ t
    · obtain ⟨ψ, hψ, hKψ, hinv⟩ := Zt_invariant hφ t K hKt
      exact ⟨ψ, hψ, hKψ, fun b hb hnb => hinv b hb (fun h => hnb (Zt_mono t h))⟩
    have hK' : K ∈ (A.filter (fun a => ∃ K ∈ Zt H S A φ₀ t, ∃ y ∈ K, H.Adj a y)).image φ₀ := by
      rcases mem_union.mp hK with h | h
      · exact absurd h hKt
      · exact h
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hK'
    obtain ⟨haA, K', hK't, y, hyK', hay⟩ := mem_filter.mp ha
    obtain ⟨ψ', hψ', hK'ψ', hinv⟩ := Zt_invariant hφ t K' hK't
    have hψa : ψ' a = φ₀ a := hinv a haA hKt
    have hK'c : K' ∈ comps H (S \ A) := Zt_subset hφ t hK't
    have hne : K' ≠ φ₀ a := fun h => hKt (h ▸ hK't)
    refine ⟨Function.update ψ' a K', ⟨fun b hb => ?_, ?_⟩, ?_, ?_⟩
    · by_cases hba : b = a
      · subst hba; simp only [Function.update_self]; exact ⟨hK'c, y, hyK', hay⟩
      · simp only [Function.update_of_ne hba]; exact hψ'.1 b hb
    · intro b hb c hc hbc
      by_cases hba : b = a <;> by_cases hca : c = a
      · rw [hba, hca]
      · subst hba
        simp only [Function.update_self, Function.update_of_ne hca] at hbc
        exact absurd (mem_image.mpr ⟨c, hc, hbc.symm⟩) hK'ψ'
      · subst hca
        simp only [Function.update_self, Function.update_of_ne hba] at hbc
        exact absurd (mem_image.mpr ⟨b, hb, hbc⟩) hK'ψ'
      · simp only [Function.update_of_ne hba, Function.update_of_ne hca] at hbc
        exact hψ'.2 hb hc hbc
    · intro h
      obtain ⟨b, hb, hbK⟩ := mem_image.mp h
      by_cases hba : b = a
      · subst hba; simp only [Function.update_self] at hbK; exact hne hbK
      · simp only [Function.update_of_ne hba] at hbK
        exact hba (hψ'.2 hb haA (hbK.trans hψa.symm))
    · intro b hb hnb
      have hba : b ≠ a := by rintro rfl; exact hnb hK
      simp only [Function.update_of_ne hba]
      exact hinv b hb (fun h => hnb (Zt_mono t h))

lemma ZZ_free (hAS : A ⊆ S) {d : ℕ} (hcount : (comps H (S \ A)).card = A.card + d)
    (hfc : ∀ K ∈ comps H (S \ A), ∀ x ∈ K, ∃ P, IsMatchingOn H (K.erase x) P ∧
      ∀ u ∈ K.erase x, ∃ w, P.Adj u w)
    {φ₀ : V → Finset V} (hφ : Valid H S A φ₀) {K : Finset V} (hK : K ∈ ZZ H S A φ₀) {v : V}
    (hv : v ∈ K) : ∃ N, IsMatchingOn H S N ∧ (S \ covered N S).card ≤ d ∧ ¬∃ w, N.Adj v w := by
  obtain ⟨hKc, t, hKt⟩ := mem_filter.mp hK
  obtain ⟨ψ, hψ, hKψ, _⟩ := Zt_invariant hφ t K hKt
  exact realize hAS hcount hfc hψ hKc hKψ hv

lemma ZZ_closed {φ₀ : V → Finset V} {K : Finset V} (hK : K ∈ ZZ H S A φ₀) {a y : V}
    (ha : a ∈ A) (hy : y ∈ K) (hay : H.Adj a y) (hφ : Valid H S A φ₀) : φ₀ a ∈ ZZ H S A φ₀ := by
  obtain ⟨_, t, hKt⟩ := mem_filter.mp hK
  have : φ₀ a ∈ Zt H S A φ₀ (t + 1) :=
    mem_union_right _ (mem_image.mpr ⟨a, mem_filter.mpr ⟨ha, K, hKt, y, hy, hay⟩, rfl⟩)
  exact mem_filter.mpr ⟨Zt_subset hφ (t + 1) this, t + 1, this⟩

lemma ZZ_card {d : ℕ} (hcount : (comps H (S \ A)).card = A.card + d) {φ₀ : V → Finset V}
    (hφ : Valid H S A φ₀) :
    d + (A.filter (fun a => φ₀ a ∈ ZZ H S A φ₀)).card ≤ (ZZ H S A φ₀).card := by
  have himg : A.image φ₀ ⊆ comps H (S \ A) := by
    intro L hL; obtain ⟨a, ha, rfl⟩ := mem_image.mp hL; exact (hφ.1 a ha).1
  have h0 : (Zt H S A φ₀ 0).card = d := by
    show (comps H (S \ A) \ A.image φ₀).card = d
    rw [card_sdiff_of_subset himg, card_image_of_injOn hφ.2]; omega
  have hsub : Zt H S A φ₀ 0 ∪ (A.filter (fun a => φ₀ a ∈ ZZ H S A φ₀)).image φ₀ ⊆ ZZ H S A φ₀ := by
    refine union_subset (fun K hK => mem_filter.mpr ⟨Zt_subset hφ 0 hK, 0, hK⟩) ?_
    intro K hK
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hK
    exact (mem_filter.mp ha).2
  have hdisj : Disjoint (Zt H S A φ₀ 0) ((A.filter (fun a => φ₀ a ∈ ZZ H S A φ₀)).image φ₀) := by
    rw [Finset.disjoint_left]
    intro K hK hK'
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hK'
    exact (mem_sdiff.mp hK).2 (mem_image.mpr ⟨a, (mem_filter.mp ha).1, rfl⟩)
  have := card_le_card hsub
  rw [card_union_of_disjoint hdisj, h0,
    card_image_of_injOn (fun x hx y hy h => hφ.2 (mem_filter.mp hx).1 (mem_filter.mp hy).1 h)]
    at this
  exact this

end Reach


/-! ## The main argument -/

lemma sum_chiOn_le_of_join (s : Finset (Finset V))
    (hj : ∀ K ∈ s, ∀ K' ∈ s, K ≠ K' → ∀ u ∈ K, ∀ u' ∈ K', J.Adj u u') :
    ∑ K ∈ s, chiOn J K ≤ chiOn J (s.biUnion id) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert K s hK ih =>
    rw [sum_insert hK, biUnion_insert]
    have ih' := ih (fun K1 h1 K2 h2 hne => hj K1 (mem_insert_of_mem h1) K2 (mem_insert_of_mem h2) hne)
    have hjK : ∀ u ∈ id K, ∀ x ∈ s.biUnion id, J.Adj u x := by
      intro u hu x hx
      obtain ⟨K', hK', hxK'⟩ := mem_biUnion.mp hx
      exact hj K (mem_insert_self _ _) K' (mem_insert_of_mem hK') (fun h => hK (h ▸ hK')) u hu x
        hxK'
    have hd : Disjoint (id K) (s.biUnion id) := by
      rw [Finset.disjoint_left]; intro u hu hu'; exact (hjK u hu u hu').ne rfl
    have := chiOn_join hd hjK
    simp only [id] at this ⊢; omega

lemma col_card_le (hf : Extreme J C f) {N : SimpleGraph V} (hN : IsMatchingOn Jᶜ (UU C f) N)
    (hNd : (UU C f \ covered N (UU C f)).card ≤ dd C f) :
    (C.image (col C f N)).card ≤ chiOn J C := by
  have h1 := card_image_col (C := C) (f := f) N
  have h2 := card_pairColor_UU hN
  have h3 := two_mul_chi hf
  have h4 := dd_add (C := C) (f := f)
  have hs : covered N (UU C f) ⊆ UU C f := fun v hv => (mem_covered.mp hv).1
  have h5 := card_sdiff_of_subset hs
  have h6 := card_le_card hs
  omega

/-- The barrier vertex assignment given by the extreme colouring. -/
def phi0 (C : Finset V) (f : V → V) (A : Finset V) (a : V) : Finset V :=
  compOf Jᶜ (UU C f \ A) (partner (Mf C f) a)

/-- The hypotheses of the main argument. -/
structure Setup (J : SimpleGraph V) (C : Finset V) (f : V → V) (A : Finset V) : Prop where
  hf : Extreme J C f
  hAS : A ⊆ UU C f
  hbar : A.card + dd C f ≤ (oddComps Jᶜ (UU C f \ A)).card
  hmax : ∀ A', A' ⊆ UU C f → A'.card + dd C f ≤ (oddComps Jᶜ (UU C f \ A')).card →
    A'.card ≤ A.card

variable {A : Finset V}

lemma Setup.hodd (s : Setup J C f A) : ∀ K ∈ comps Jᶜ (UU C f \ A), Odd K.card :=
  fun _ hK => comps_odd s.hAS s.hbar s.hmax hK

lemma Setup.hfc (s : Setup J C f A) : ∀ K ∈ comps Jᶜ (UU C f \ A), ∀ x ∈ K,
    ∃ P, IsMatchingOn Jᶜ (K.erase x) P ∧ ∀ u ∈ K.erase x, ∃ w, P.Adj u w :=
  fun _ hK _ hx => factor_critical s.hAS s.hbar s.hmax hK hx

lemma Setup.count (s : Setup J C f A) :
    (comps Jᶜ (UU C f \ A)).card = A.card + dd C f ∧
      (∀ K ∈ comps Jᶜ (UU C f \ A), (EE (Mf C f) K).card = 1) ∧
      (∀ a ∈ A, ∃ v ∈ UU C f \ A, (Mf C f).Adj a v) :=
  count_exc s.hbar s.hodd (Mf_matching s.hf.1) le_rfl

lemma Setup.partner_mem (s : Setup J C f A) {a : V} (ha : a ∈ A) :
    partner (Mf C f) a ∈ UU C f \ A ∧ (Mf C f).Adj a (partner (Mf C f) a) := by
  obtain ⟨_, _, hAm⟩ := s.count
  obtain ⟨v, hv, hav⟩ := hAm a ha
  rw [(Mf_matching s.hf.1).partner_eq hav]; exact ⟨hv, hav⟩

lemma Setup.valid (s : Setup J C f A) : Valid Jᶜ (UU C f) A (phi0 (J := J) C f A) := by
  have hM := Mf_matching s.hf.1
  obtain ⟨_, hE1, _⟩ := s.count
  have hpE : ∀ a ∈ A, partner (Mf C f) a ∈ EE (Mf C f) (phi0 (J := J) C f A a) := by
    intro a ha
    obtain ⟨hv, hav⟩ := s.partner_mem ha
    refine mem_filter.mpr ⟨self_mem_compOf hv, ?_⟩
    rintro ⟨w, hw, hvw⟩
    have : w = a := hM.uniq hvw hav.symm
    rw [this] at hw
    exact (mem_sdiff.mp (compOf_subset (J := Jᶜ) _ _ hw)).2 ha
  refine ⟨fun a ha => ⟨compOf_mem_comps (s.partner_mem ha).1, _,
    self_mem_compOf (s.partner_mem ha).1, hM.le (s.partner_mem ha).2⟩, ?_⟩
  intro a ha a' ha' h
  have hK : phi0 (J := J) C f A a ∈ comps Jᶜ (UU C f \ A) := compOf_mem_comps (s.partner_mem ha).1
  obtain ⟨x, hx⟩ := card_eq_one.mp (hE1 _ hK)
  have h1 := hpE a ha
  have h2 := hpE a' ha'
  rw [hx] at h1
  rw [← h, hx] at h2
  have : partner (Mf C f) a = partner (Mf C f) a' :=
    (mem_singleton.mp h1).trans (mem_singleton.mp h2).symm
  exact hM.uniq (s.partner_mem ha).2.symm (this ▸ (s.partner_mem ha').2.symm)

/-- The freed components. -/
def Zf (J : SimpleGraph V) (C : Finset V) (f : V → V) (A : Finset V) : Finset (Finset V) :=
  ZZ Jᶜ (UU C f) A (phi0 (J := J) C f A)

/-- The barrier vertices assigned to freed components. -/
def Astar (J : SimpleGraph V) (C : Finset V) (f : V → V) (A : Finset V) : Finset V :=
  A.filter (fun a => phi0 (J := J) C f A a ∈ Zf J C f A)

lemma Setup.free (s : Setup J C f A) {K : Finset V} (hK : K ∈ Zf J C f A) {v : V} (hv : v ∈ K) :
    ∃ N, IsMatchingOn Jᶜ (UU C f) N ∧ (UU C f \ covered N (UU C f)).card ≤ dd C f ∧
      ¬∃ w, N.Adj v w :=
  ZZ_free s.hAS s.count.1 s.hfc s.valid hK hv

lemma Setup.sub (_s : Setup J C f A) {K : Finset V} (hK : K ∈ Zf J C f A) :
    K ⊆ UU C f \ A := comps_subset (mem_filter.mp hK).1

/-- Freed vertices have no complement edge to the large classes. -/
lemma Setup.wsep (s : Setup J C f A) {K : Finset V} (hK : K ∈ Zf J C f A) {v : V} (hv : v ∈ K)
    {w : V} (hw : w ∈ WW C f) : ¬ Jᶜ.Adj v w := by
  intro hvw
  obtain ⟨N, hN, hNd, hvN⟩ := s.free hK hv
  have hvU : v ∈ UU C f := (mem_sdiff.mp (s.sub hK hv)).1
  have hwU : w ∉ UU C f := (mem_sdiff.mp hw).2
  have hwC : w ∈ C := (mem_sdiff.mp hw).1
  have hvC : v ∈ C := UU_subset hvU
  have hvw' : v ≠ w := fun h => hwU (h ▸ hvU)
  have hgv : ∀ y ∈ C, col C f N y = col C f N v → y = v := by
    intro y _ h
    simp only [col, hvU, ↓reduceIte] at h
    by_cases hyU : y ∈ UU C f
    · simp only [hyU, ↓reduceIte, Sum.inr.injEq] at h
      by_contra hne
      exact hvN ⟨y, (hN.adj_of_pairColor_eq hne h).symm⟩
    · simp only [hyU, ↓reduceIte, reduceCtorEq] at h
  set g := col C f N with hg
  set g' := Function.update g w (g v) with hg'
  have hg'w : g' w = g v := Function.update_self _ _ _
  have hg'o : ∀ y, y ≠ w → g' y = g y := fun y hy => Function.update_of_ne hy _ _
  have hgp := col_proper s.hf.1 hN
  have hnadj : ¬ J.Adj v w := ((compl_adj _ _ _).mp hvw).2
  have hp' : Proper J C g' := by
    intro x hx y hy hxy heq
    by_cases hxw : x = w
    · have hyw : y ≠ w := fun h => (J.ne_of_adj hxy) (hxw.trans h.symm)
      rw [hxw, hg'w, hg'o y hyw] at heq
      have := hgv y hy heq.symm
      rw [hxw, this] at hxy
      exact hnadj hxy.symm
    · by_cases hyw : y = w
      · rw [hyw, hg'w, hg'o x hxw] at heq
        have := hgv x hx heq
        rw [hyw, this] at hxy
        exact hnadj hxy
      · rw [hg'o x hxw, hg'o y hyw] at heq
        exact hgp x hx y hy hxy heq
  have hcard : (C.image g').card ≤ chiOn J C := by
    refine (card_le_card ?_).trans (col_card_le s.hf hN hNd)
    intro c hc
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hc
    by_cases hxw : x = w
    · rw [hxw, hg'w]; exact mem_image_of_mem _ hvC
    · rw [hg'o x hxw]; exact mem_image_of_mem _ hx
  have hle := s.hf.le_sing g' hp' hcard
  have hdd := dd_le_sing (C := C) (f := f)
  have hvfree : v ∈ UU C f \ covered N (UU C f) :=
    mem_sdiff.mpr ⟨hvU, fun h => hvN (mem_covered.mp h).2⟩
  have hsub : singSet C g' ⊆ (UU C f \ covered N (UU C f)).erase v := by
    intro u hu
    obtain ⟨huC, hsu⟩ := mem_singSet.mp hu
    have huv : u ≠ v := by
      rintro rfl
      exact hvw' (hsu w hwC (by rw [hg'w, hg'o u hvw'])).symm
    have huw : u ≠ w := by
      rintro rfl
      exact hvw' (hsu v hvC (by rw [hg'w, hg'o v hvw']))
    have huU : u ∈ UU C f := by
      by_contra huU
      have huW : u ∈ WW C f := mem_sdiff.mpr ⟨huC, huU⟩
      have h3 := WW_fib huW
      have h4 : (((WW C f).filter (fun x => f x = f u)).erase u).erase w ≠ ∅ := by
        intro h
        have h5 := card_le_card (erase_subset u ((WW C f).filter (fun x => f x = f u)))
        have h6 := pred_card_le_card_erase (s := ((WW C f).filter (fun x => f x = f u)).erase u)
          (a := w)
        have h7 := pred_card_le_card_erase (s := (WW C f).filter (fun x => f x = f u)) (a := u)
        rw [h, card_empty] at h6
        omega
      obtain ⟨y, hy⟩ := nonempty_iff_ne_empty.mpr h4
      simp only [mem_erase, mem_filter] at hy
      obtain ⟨hyw, hyu, hyW, hfy⟩ := hy
      apply hyu
      apply hsu y (mem_sdiff.mp hyW).1
      rw [hg'o y hyw, hg'o u huw]
      simp only [hg, col, (mem_sdiff.mp hyW).2, huU, ↓reduceIte, hfy]
    refine mem_erase.mpr ⟨huv, mem_sdiff.mpr ⟨huU, fun hc => ?_⟩⟩
    obtain ⟨z, hz⟩ := (mem_covered.mp hc).2
    have hzU : z ∈ UU C f := hN.mem' hz
    have hzw : z ≠ w := fun h => hwU (h ▸ hzU)
    have hzu : z ≠ u := (hz.ne).symm
    apply hzu
    apply hsu z (UU_subset hzU)
    rw [hg'o z hzw, hg'o u huw]
    simp only [hg, col, hzU, huU, ↓reduceIte, pairColor, hN.partner_eq hz, hN.partner_eq hz.symm,
      Sym2.eq_swap]
  have h1 := (card_le_card hsub).trans_lt (card_erase_lt_of_mem hvfree)
  unfold sing at hle hdd
  omega


/-- A freed component needs at least half of its vertices (rounded up) as colours. -/
lemma Setup.clique (s : Setup J C f A) {K : Finset V} (hK : K ∈ Zf J C f A) :
    K.card + 1 ≤ 2 * chiOn J K := by
  have hKc := (mem_filter.mp hK).1
  obtain ⟨v, hv⟩ := comps_nonempty hKc
  obtain ⟨N, hN, hNd, hvN⟩ := s.free hK hv
  obtain ⟨_, hE1N, _⟩ := count_exc s.hbar s.hodd hN hNd
  have hmatched : ∀ u ∈ K, u ≠ v → ∃ z ∈ K, N.Adj u z := by
    intro u hu huv
    by_contra hno
    have hu' : u ∈ EE N K := mem_filter.mpr ⟨hu, hno⟩
    have hv' : v ∈ EE N K := mem_filter.mpr ⟨hv, fun ⟨z, _, hz⟩ => hvN ⟨z, hz⟩⟩
    obtain ⟨x, hx⟩ := card_eq_one.mp (hE1N K hKc)
    rw [hx] at hu' hv'
    exact huv ((mem_singleton.mp hu').trans (mem_singleton.mp hv').symm)
  have hKU : K ⊆ UU C f := fun u hu => (mem_sdiff.mp (s.sub hK hu)).1
  have hKC : K ⊆ C := hKU.trans UU_subset
  have hNcl : ∀ u ∈ K, ∀ z, N.Adj u z → z ∈ K := by
    intro u hu z hz
    by_cases huv : u = v
    · exact absurd ⟨z, huv ▸ hz⟩ hvN
    · obtain ⟨z', hz'K, hz'⟩ := hmatched u hu huv
      rw [hN.uniq hz hz']; exact hz'K
  have hcl : ∀ u ∈ K, ∀ y ∈ C, col C f N y = col C f N u → y ∈ K := by
    intro u hu y _ h
    have huU := hKU hu
    simp only [col, huU, ↓reduceIte] at h
    by_cases hyU : y ∈ UU C f
    · simp only [hyU, ↓reduceIte, Sum.inr.injEq] at h
      by_cases hyu : y = u
      · rw [hyu]; exact hu
      · exact hNcl u hu y (hN.adj_of_pairColor_eq hyu h).symm
    · simp only [hyU, ↓reduceIte, reduceCtorEq] at h
  have h1 := card_image_le_chiOn_of_closed (col_proper s.hf.1 hN) (col_card_le s.hf hN hNd) hKC
    hcl
  have h2 : (K.image (col C f N)).card = (K.image (pairColor N)).card := by
    apply card_image_congr
    intro u hu y hy
    simp only [col, hKU hu, hKU hy, ↓reduceIte, Sum.inr.injEq]
  have h3 := card_image_pairColor hN hNcl
  have h4 : (covered N K).card = K.card - 1 := by
    rw [← card_erase_of_mem hv]
    congr 1
    ext u; simp only [mem_covered, mem_erase]
    constructor
    · rintro ⟨hu, hw⟩; exact ⟨fun h => hvN (h ▸ hw), hu⟩
    · rintro ⟨huv, hu⟩; obtain ⟨z, _, hz⟩ := hmatched u hu huv; exact ⟨hu, z, hz⟩
  have := card_pos.mpr ⟨v, hv⟩
  omega

/-- A complement edge from a freed component stays in it or goes to `A*`. -/
lemma Setup.adj_cases (s : Setup J C f A) {K : Finset V} (hK : K ∈ Zf J C f A) {u : V}
    (hu : u ∈ K) {x : V} (hx : x ∈ C) (hux : Jᶜ.Adj u x) : x ∈ K ∨ x ∈ Astar J C f A := by
  by_cases hxU : x ∈ UU C f
  · by_cases hxA : x ∈ A
    · right
      exact mem_filter.mpr ⟨hxA, ZZ_closed hK hxA hu hux.symm s.valid⟩
    · left
      exact comps_closed (mem_filter.mp hK).1 hu (mem_sdiff.mpr ⟨hxU, hxA⟩) hux
  · exact absurd hux (s.wsep hK hu (mem_sdiff.mpr ⟨hx, hxU⟩))

lemma Setup.final (s : Setup J C f A) : chiOn J C ≤ chiOn J (C \ Astar J C f A) := by
  set Z := Zf J C f A with hZ
  set As := Astar J C f A with hAs
  set Zs := Z.biUnion id with hZs
  set R := (C \ As) \ Zs with hR
  have hAsA : As ⊆ A := filter_subset _ _
  have hAsU : As ⊆ UU C f := hAsA.trans s.hAS
  have hZsT : Zs ⊆ UU C f \ A := by
    intro u hu
    obtain ⟨K, hK, huK⟩ := mem_biUnion.mp hu
    exact s.sub hK huK
  have hZsU : Zs ⊆ UU C f := fun u hu => (mem_sdiff.mp (hZsT hu)).1
  have hZsC : Zs ⊆ C \ As := by
    intro u hu
    refine mem_sdiff.mpr ⟨UU_subset (hZsU hu), fun h => ?_⟩
    exact (mem_sdiff.mp (hZsT hu)).2 (hAsA h)
  have hsplit : C \ As = Zs ∪ R := (union_sdiff_of_subset hZsC).symm
  have hjoin : ∀ u ∈ Zs, ∀ x ∈ R, J.Adj u x := by
    intro u hu x hx
    obtain ⟨K, hK, huK⟩ := mem_biUnion.mp hu
    obtain ⟨hxCA, hxZ⟩ := mem_sdiff.mp hx
    obtain ⟨hxC, hxA⟩ := mem_sdiff.mp hxCA
    by_contra hnadj
    have hne : u ≠ x := by rintro rfl; exact hxZ hu
    rcases s.adj_cases hK huK hxC ((compl_adj _ _ _).mpr ⟨hne, hnadj⟩) with h | h
    · exact hxZ (mem_biUnion.mpr ⟨K, hK, h⟩)
    · exact hxA h
  have h1 := chiOn_join (J := J) (disjoint_sdiff : Disjoint Zs ((C \ As) \ Zs)) hjoin
  rw [← hsplit] at h1
  -- the freed part
  have hZj : ∀ K ∈ Z, ∀ K' ∈ Z, K ≠ K' → ∀ u ∈ K, ∀ u' ∈ K', J.Adj u u' := by
    intro K hK K' hK' hne u hu u' hu'
    have hKc := (mem_filter.mp hK).1
    have hK'c := (mem_filter.mp hK').1
    have hdisj := comps_disjoint hKc hK'c hne
    by_contra hnadj
    have huu : u ≠ u' := by
      rintro rfl; exact Finset.disjoint_left.mp hdisj hu hu'
    have := comps_closed hKc hu (comps_subset hK'c hu') ((compl_adj _ _ _).mpr ⟨huu, hnadj⟩)
    exact Finset.disjoint_left.mp hdisj this hu'
  have h2 := sum_chiOn_le_of_join Z hZj
  have h3 : ∑ K ∈ Z, (K.card + 1) ≤ 2 * ∑ K ∈ Z, chiOn J K := by
    rw [mul_sum]; exact sum_le_sum fun K hK => s.clique hK
  have h4 : ∑ K ∈ Z, K.card = Zs.card := by
    rw [hZs, card_biUnion]
    · rfl
    · intro K hK K' hK' hne
      exact comps_disjoint (mem_filter.mp hK).1 (mem_filter.mp hK').1 hne
  rw [sum_add_distrib, ← card_eq_sum_ones, h4] at h3
  -- the rest, coloured by the extreme colouring
  have hM := Mf_matching s.hf.1
  set g₀ := col C f (Mf C f) with hg₀
  have hopt := col_card_le s.hf hM le_rfl
  have hRC : R ⊆ C := fun u hu => (mem_sdiff.mp (mem_sdiff.mp hu).1).1
  have hcl : ∀ u ∈ R, ∀ y ∈ C, g₀ y = g₀ u → y ∈ R := by
    intro u hu y hy h
    obtain ⟨huCA, huZ⟩ := mem_sdiff.mp hu
    obtain ⟨huC, huA⟩ := mem_sdiff.mp huCA
    by_cases hyu : y = u
    · rw [hyu]; exact hu
    by_cases huU : u ∈ UU C f
    · simp only [hg₀, col, huU, ↓reduceIte] at h
      by_cases hyU : y ∈ UU C f
      swap
      · simp only [hyU, ↓reduceIte, reduceCtorEq] at h
      simp only [hyU, ↓reduceIte, Sum.inr.injEq] at h
      have hadj : (Mf C f).Adj u y := (hM.adj_of_pairColor_eq hyu h).symm
      refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hy, fun hyAs => ?_⟩, fun hyZ => ?_⟩
      · obtain ⟨hyA, hyZ⟩ := mem_filter.mp hyAs
        have huT : u ∈ UU C f \ A := by
          refine mem_sdiff.mpr ⟨huU, fun huA' => ?_⟩
          obtain ⟨hpT, hp⟩ := s.partner_mem huA'
          rw [hM.partner_eq hp, hM.uniq hp hadj] at hpT
          exact (mem_sdiff.mp hpT).2 hyA
        have hpu : partner (Mf C f) y = u := hM.partner_eq hadj.symm
        have : u ∈ phi0 (J := J) C f A y := by
          unfold phi0; rw [hpu]; exact self_mem_compOf huT
        exact huZ (mem_biUnion.mpr ⟨_, hyZ, this⟩)
      · obtain ⟨K, hK, hyK⟩ := mem_biUnion.mp hyZ
        rcases s.adj_cases hK hyK huC (hM.le hadj.symm) with h' | h'
        · exact huZ (mem_biUnion.mpr ⟨K, hK, h'⟩)
        · exact huA h'
    · simp only [hg₀, col, huU, ↓reduceIte] at h
      have hyU : y ∉ UU C f := by
        intro hyU; simp only [hyU, ↓reduceIte, reduceCtorEq] at h
      exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hy, fun h' => hyU (hAsU h')⟩,
        fun h' => hyU (hZsU h')⟩
  have h5 := card_image_le_chiOn_of_closed (col_proper s.hf.1 hM) hopt hRC hcl
  set RU := R.filter (fun u => u ∈ UU C f) with hRU
  have hWR : WW C f ⊆ R := by
    intro w hw
    have hwU := (mem_sdiff.mp hw).2
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp hw).1, fun h => hwU (hAsU h)⟩,
      fun h => hwU (hZsU h)⟩
  have h6 : ((WW C f).image f).card + (RU.image (pairColor (Mf C f))).card ≤
      (R.image g₀).card := by
    have hsub' : ((WW C f).image f).map (Function.Embedding.inl : V ↪ V ⊕ Sym2 V) ∪
        (RU.image (pairColor (Mf C f))).map (Function.Embedding.inr : Sym2 V ↪ V ⊕ Sym2 V) ⊆
        R.image g₀ := by
      intro c hc
      simp only [mem_union, mem_map, mem_image, Function.Embedding.inl_apply,
        Function.Embedding.inr_apply] at hc
      rcases hc with ⟨_, ⟨w, hw, rfl⟩, rfl⟩ | ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      · refine mem_image.mpr ⟨w, hWR hw, ?_⟩
        simp only [hg₀, col, (mem_sdiff.mp hw).2, ↓reduceIte]
      · obtain ⟨huR, huU⟩ := mem_filter.mp hu
        refine mem_image.mpr ⟨u, huR, ?_⟩
        simp only [hg₀, col, huU, ↓reduceIte]
    have hd' : Disjoint (((WW C f).image f).map (Function.Embedding.inl : V ↪ V ⊕ Sym2 V))
        ((RU.image (pairColor (Mf C f))).map (Function.Embedding.inr : Sym2 V ↪ V ⊕ Sym2 V)) := by
      rw [Finset.disjoint_left]
      intro c hc hc'
      simp only [mem_map, Function.Embedding.inl_apply, Function.Embedding.inr_apply] at hc hc'
      obtain ⟨_, _, rfl⟩ := hc
      obtain ⟨_, _, h⟩ := hc'
      exact Sum.inr_ne_inl h
    have := card_le_card hsub'
    rw [card_union_of_disjoint hd', card_map, card_map] at this
    exact this
  have hRUcl : ∀ u ∈ RU, ∀ z, (Mf C f).Adj u z → z ∈ RU := by
    intro u hu z hz
    obtain ⟨huR, huU⟩ := mem_filter.mp hu
    have hzU : z ∈ UU C f := hM.mem' hz
    refine mem_filter.mpr ⟨hcl u huR z (UU_subset hzU) ?_, hzU⟩
    simp only [hg₀, col, huU, hzU, ↓reduceIte, pairColor, hM.partner_eq hz,
      hM.partner_eq hz.symm, Sym2.eq_swap]
  have h7 := card_image_pairColor hM hRUcl
  have h8 : (covered (Mf C f) RU).card ≤ RU.card :=
    card_le_card (fun u hu => (mem_covered.mp hu).1)
  have hRUeq : RU = (UU C f \ As) \ Zs := by
    ext u
    simp only [hRU, hR, mem_filter, mem_sdiff]
    constructor
    · rintro ⟨⟨⟨_, h1⟩, h2⟩, h3⟩; exact ⟨⟨h3, h1⟩, h2⟩
    · rintro ⟨⟨h3, h1⟩, h2⟩; exact ⟨⟨⟨UU_subset h3, h1⟩, h2⟩, h3⟩
  have hZsUA : Zs ⊆ UU C f \ As := by
    intro u hu
    exact mem_sdiff.mpr ⟨hZsU hu, (mem_sdiff.mp (hZsC hu)).2⟩
  have h9 : RU.card + Zs.card + As.card = (UU C f).card := by
    rw [hRUeq, card_sdiff_of_subset hZsUA, card_sdiff_of_subset hAsU]
    have a1 := card_le_card hZsUA
    rw [card_sdiff_of_subset hAsU] at a1
    have a2 := card_le_card hAsU
    omega
  have h10 := ZZ_card s.count.1 s.valid
  have h11 := two_mul_chi s.hf
  have h12 := dd_add (C := C) (f := f)
  change dd C f + As.card ≤ Z.card at h10
  have e1 : chiOn J (Z.biUnion id) = chiOn J Zs := rfl
  have e2 : chiOn J ((C \ As) \ Zs) = chiOn J R := rfl
  have e3 : (R.image (col C f (Mf C f))).card = (R.image g₀).card := rfl
  omega

/-- **Gallai's theorem.** A vertex-critical `J[C]` whose complement is connected satisfies
`2 χ(J[C]) ≤ |C| + 1`. -/
theorem gallai (hcrit : Critical J C) (hcoc : CoConnected J C) : 2 * chiOn J C ≤ C.card + 1 := by
  by_contra hbig
  push Not at hbig
  obtain ⟨f, hf⟩ := exists_extreme J C
  have hd2 := dd_large hf (by omega)
  obtain ⟨r, hr⟩ := even_cov hf.1
  have hdadd := dd_add (C := C) (f := f)
  have hex : ∃ A, A ⊆ UU C f ∧ A.card + dd C f ≤ (oddComps Jᶜ (UU C f \ A)).card := by
    obtain ⟨A, hAS, hA⟩ := exists_barrier (J := Jᶜ) (UU C f) (r + 1) (by omega) (by
      intro N hN; have := cov_le hf hN; omega)
    exact ⟨A, hAS, by omega⟩
  obtain ⟨A, hAmem, hAmax⟩ := Finset.exists_max_image
    ((UU C f).powerset.filter (fun A => A.card + dd C f ≤ (oddComps Jᶜ (UU C f \ A)).card))
    Finset.card
    (by obtain ⟨A, h1, h2⟩ := hex; exact ⟨A, mem_filter.mpr ⟨mem_powerset.mpr h1, h2⟩⟩)
  obtain ⟨hAS', hbar⟩ := mem_filter.mp hAmem
  have s : Setup J C f A := ⟨hf, mem_powerset.mp hAS', hbar,
    fun A' h1 h2 => hAmax A' (mem_filter.mpr ⟨mem_powerset.mpr h1, h2⟩)⟩
  -- `A*` is empty by criticality
  have hAs : Astar J C f A = ∅ := by
    by_contra hne
    obtain ⟨a, ha⟩ := nonempty_iff_ne_empty.mpr hne
    have haC : a ∈ C := UU_subset (s.hAS (filter_subset _ _ ha))
    have h1 := s.final
    have h2 := chiOn_mono (J := J) (sdiff_subset_sdiff (le_refl C) (singleton_subset_iff.mpr ha))
    rw [← erase_eq] at h2
    have h3 := hcrit a haC
    omega
  -- two distinct freed components
  have hZ := ZZ_card s.count.1 s.valid
  change dd C f + (Astar J C f A).card ≤ (Zf J C f A).card at hZ
  obtain ⟨K1, hK1, K2, hK2, hne⟩ := one_lt_card.mp (by omega : 1 < (Zf J C f A).card)
  obtain ⟨u1, hu1⟩ := comps_nonempty (mem_filter.mp hK1).1
  obtain ⟨u2, hu2⟩ := comps_nonempty (mem_filter.mp hK2).1
  have hC : ∀ {K : Finset V}, K ∈ Zf J C f A → K ⊆ C := fun hK u hu =>
    UU_subset (mem_sdiff.mp (s.sub hK hu)).1
  have hreach := hcoc u1 (hC hK1 hu1) u2 (hC hK2 hu2)
  have hin : ∀ x, ReachIn Jᶜ C u1 x → x ∈ K1 := by
    intro x hx
    induction hx with
    | refl => exact hu1
    | tail _ hbc ih =>
      rcases s.adj_cases hK1 ih hbc.2.1 hbc.2.2 with h | h
      · exact h
      · rw [hAs] at h; simp at h
  exact Finset.disjoint_left.mp (comps_disjoint (mem_filter.mp hK1).1 (mem_filter.mp hK2).1 hne)
    (hin u2 hreach) hu2

end

end GeneralPositionNordhausGaddum
end

-- ===== from sc/lean/Conjectures/GeneralPositionNordhausGaddum.lean =====
section
/-!
# Nordhaus–Gaddum bounds for the independent general-position chromatic number

For every finite simple graph `G` on `n` vertices,

* `χ_{gp,i}(G) + χ(Ḡ) ≤ n + 1` (inequality (1) of `PROOF.md`),
* `χ_{gp,i}(G) + χ_{gp,i}(Ḡ) ≤ n + 1`,
* `χ_{gp,i}(G) · χ_{gp,i}(Ḡ) ≤ ((n + 1) / 2)²`.

Here `χ_{gp,i}` is `igpChromaticNumber`: the least number of colour classes that are independent
and in general position, where a set is in general position when no shortest walk (geodesic,
measured by `SimpleGraph.dist`) contains three of its vertices. Disconnected graphs are covered:
vertices in different components are joined by no walk, so they impose no condition.

The proof is the repository's argument. The matching lemma is derived from Gallai's theorem on
critical graphs with connected complement, which is itself proved in
`GeneralPositionNordhausGaddum/Gallai.lean`.
-/

open Finset

namespace GeneralPositionNordhausGaddum

open SimpleGraph

noncomputable section

open Classical

variable {V : Type*} [DecidableEq V]

/-- The matching lemma holds for every vertex-critical induced subgraph with connected
complement. -/
theorem matchingLemma [Fintype V] : MatchingLemma V :=
  fun _ _ hcrit hcoc => matchingProperty_of_order hcrit hcoc (gallai hcrit hcoc)

/-- Inequality (1): `χ_{gp,i}(G) + χ(Ḡ) ≤ n + 1`, with `χ(Ḡ)` as the chromatic number of the
complement computed on all vertices. -/
theorem igp_add_chiOn_compl_le [Fintype V] (G : SimpleGraph V) :
    igpChromaticNumber G + chiOn Gᶜ univ ≤ Fintype.card V + 1 :=
  igp_add_chiOn_compl_le_of_matching G (fun C => matchingLemma Gᶜ C)

/-- Inequality (1) with Mathlib's chromatic number: `χ_{gp,i}(G) + χ(Ḡ) ≤ n + 1`. -/
theorem igp_add_chromaticNumber_compl_le [Fintype V] (G : SimpleGraph V) :
    (igpChromaticNumber G : ℕ∞) + Gᶜ.chromaticNumber ≤ Fintype.card V + 1 := by
  have h1 := igp_add_chiOn_compl_le G
  have h2 := chromaticNumber_le_chiOn Gᶜ
  calc (igpChromaticNumber G : ℕ∞) + Gᶜ.chromaticNumber
      ≤ (igpChromaticNumber G : ℕ∞) + (chiOn Gᶜ univ : ℕ∞) := add_le_add_right h2 _
    _ = ((igpChromaticNumber G + chiOn Gᶜ univ : ℕ) : ℕ∞) := by push_cast; rfl
    _ ≤ ((Fintype.card V + 1 : ℕ) : ℕ∞) := by exact_mod_cast h1
    _ = Fintype.card V + 1 := by push_cast; rfl

/-- **Sum bound.** `χ_{gp,i}(G) + χ_{gp,i}(Ḡ) ≤ n + 1`. -/
theorem igp_add_igp_compl_le [Fintype V] (G : SimpleGraph V) :
    igpChromaticNumber G + igpChromaticNumber Gᶜ ≤ Fintype.card V + 1 :=
  igp_add_igp_compl_le_of_matching matchingLemma G

/-- **Product bound.** `χ_{gp,i}(G) · χ_{gp,i}(Ḡ) ≤ ((n + 1) / 2)²`. -/
theorem igp_mul_igp_compl_le [Fintype V] (G : SimpleGraph V) :
    (igpChromaticNumber G * igpChromaticNumber Gᶜ : ℝ) ≤ ((Fintype.card V + 1) / 2) ^ 2 :=
  igp_mul_igp_compl_le_of_matching matchingLemma G

end

end GeneralPositionNordhausGaddum
end

/-! ## New for this port: bridge to the platform definitions -/

namespace GPNGPort

open Finset SimpleGraph GeneralPositionNordhausGaddum

theorem igp_to_platform {n k : ℕ} (G : SimpleGraph (Fin n)) (f : Fin n → Fin k)
    (hf : IsIGPColoring G f) :
    Prove2MeIndependentGeneralPosition.Proper G f ∧
      Prove2MeIndependentGeneralPosition.GeneralPosition G f := by
  constructor
  · intro x y hxy hfe
    have hind := (hf (f x)).1
    exact hind (show x ∈ {v | f v = f x} from rfl) (show y ∈ {v | f v = f x} from hfe.symm)
      (G.ne_of_adj hxy) hxy
  · intro x y z hxy hyz hxz hfxy hfyz rxy ryz he
    obtain ⟨p, hp⟩ := rxy.exists_walk_length_eq_dist
    obtain ⟨q, hq⟩ := ryz.exists_walk_length_eq_dist
    refine (hf (f x)).2 (p.append q) ?_ (show x ∈ {v | f v = f x} from rfl)
      (show y ∈ {v | f v = f x} from hfxy.symm)
      (show z ∈ {v | f v = f x} from (hfxy.trans hfyz).symm) hxy hxz hyz ?_ ?_ ?_
    · rw [Walk.length_append, hp, hq]
      exact he.symm
    · exact Walk.start_mem_support _
    · rw [Walk.mem_support_append_iff]; exact Or.inl (Walk.end_mem_support p)
    · rw [Walk.mem_support_append_iff]; exact Or.inr (Walk.end_mem_support q)

theorem gamma_le_igp {n : ℕ} (G : SimpleGraph (Fin n)) :
    Prove2MeIndependentGeneralPosition.gamma G ≤ igpChromaticNumber G := by
  have hne : {k | ∃ f : Fin n → Fin k, IsIGPColoring G f}.Nonempty := by
    refine ⟨n, id, fun a => ⟨?_, ?_⟩⟩
    · intro v hv w hw hvw
      exact absurd (hv.trans hw.symm) hvw
    · exact isGPSet_of_card_le_two fun x hx y hy z hz => Or.inl (hx.trans hy.symm)
  obtain ⟨f, hf⟩ := Nat.sInf_mem hne
  exact Nat.sInf_le ⟨f, igp_to_platform G f hf⟩

theorem ordinary_le_chiOn {n : ℕ} (J : SimpleGraph (Fin n)) :
    Prove2MeIndependentGeneralPosition.ordinary J ≤ chiOn J univ := by
  classical
  obtain ⟨f, hf, hc⟩ := exists_optimal J univ
  let s := univ.image f
  let e := s.equivFin
  let g : Fin n → Fin s.card := fun v => e ⟨f v, mem_image_of_mem f (mem_univ v)⟩
  have hg : Prove2MeIndependentGeneralPosition.Proper J g := by
    intro x y hxy hgxy
    apply hf x (mem_univ x) y (mem_univ y) hxy
    have := congrArg Subtype.val (e.injective hgxy)
    exact this
  rw [← hc]
  exact Nat.sInf_le ⟨g, hg⟩

end GPNGPort

open Prove2MeIndependentGeneralPosition

open scoped BigOperators

theorem solution (n : ℕ) (G : SimpleGraph (Fin n)) :
    Prove2MeIndependentGeneralPosition.ordinary Gᶜ + Prove2MeIndependentGeneralPosition.gamma G ≤ n + 1 := by
  have h := GeneralPositionNordhausGaddum.igp_add_chiOn_compl_le G
  rw [Fintype.card_fin] at h
  have h1 := GPNGPort.gamma_le_igp G
  have h2 := GPNGPort.ordinary_le_chiOn Gᶜ
  omega
