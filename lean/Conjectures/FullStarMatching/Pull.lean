import Conjectures.FullStarMatching.Sys
import Mathlib.Algebra.BigOperators.Fin

/-!
# Pullbacks and edge counts

Replacing the noncenters by copies along a map preserves the prohibitions. The map may depend on
the center as long as it agrees at two centers that lie together in a triple with a noncenter.
-/

namespace FullStarMatching

open Finset
open scoped Classical

set_option linter.unusedSectionVars false

theorem two_mul_ne_of {V : Type*} [Fintype V] (G : SimpleGraph V) (P : V → V → Prop)
    [∀ x y, Decidable (P x y)] (h : ∀ x y, G.Adj x y ↔ P x y) :
    2 * ne G = ∑ x, ∑ y, if P x y then 1 else 0 := by
  rw [two_mul_ne]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  simp only [h]

/-- A map that preserves adjacency on every clique of `G` carries clique-freeness back. -/
theorem cliqueFree_of_map {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W} {n : ℕ}
    (hG : G'.CliqueFree n)
    (h : ∀ K : Finset V, G.IsNClique n K →
      ∃ f : V → W, ∀ x ∈ K, ∀ y ∈ K, G.Adj x y → G'.Adj (f x) (f y)) : G.CliqueFree n := by
  intro K hK
  obtain ⟨f, hf⟩ := h K hK
  refine hG (K.image f) ⟨?_, ?_⟩
  · intro x hx y hy hxy
    obtain ⟨x', hx', rfl⟩ := mem_image.1 hx
    obtain ⟨y', hy', rfl⟩ := mem_image.1 hy
    exact hf x' hx' y' hy' (hK.isClique hx' hy' (fun h => hxy (by rw [h])))
  · rw [card_image_of_injOn, hK.card_eq]
    intro x hx y hy hxy
    by_contra hne
    exact (hf x hx y hy (hK.isClique hx hy hne)).ne hxy

theorem cliqueFree_comap {V W : Type*} {G : SimpleGraph W} {n : ℕ} (hG : G.CliqueFree n)
    (f : V → W) : (G.comap f).CliqueFree n :=
  cliqueFree_of_map hG fun _ _ => ⟨f, fun _ _ _ _ h => h⟩

variable {A B B' : Type*}

namespace Sys

/-- Pull a covered system back along maps of noncenters, one for each center. -/
def pullF (S : Sys A B) (f : A → B' → B) (hf : ∀ x a c, (S.D x).Adj a c → f a = f c) :
    Sys A B' where
  G a := (S.G a).comap (f a)
  D x :=
    { Adj := fun a c => (S.D (f a x)).Adj a c
      symm := ⟨fun a c h => by rw [← hf _ _ _ h]; exact h.symm⟩
      loopless := ⟨fun a h => h.ne rfl⟩ }
  C := S.C
  hC := S.hC

theorem free_pullF {S : Sys A B} {q : ℕ} (hq : 1 ≤ q) (hS : S.Free q) (f : A → B' → B)
    (hf : ∀ x a c, (S.D x).Adj a c → f a = f c) : (S.pullF f hf).Free q := by
  constructor
  · intro a
    refine cliqueFree_of_map (hS.1 a) fun K _ => ⟨Sum.map id (f a), ?_⟩
    rintro (c | x) - (d | y) - h <;> exact h
  · intro x
    by_cases hc : ∃ K, ((S.pullF f hf).linkB x).IsNClique (q + 1) K
    swap
    · exact fun K hK => hc ⟨K, hK⟩
    obtain ⟨K, hK⟩ := hc
    have : ∃ c, Sum.inl c ∈ K := by
      by_contra hno
      push Not at hno
      obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.1 (show 1 < K.card by rw [hK.card_eq]; omega)
      rcases u with c | y
      · exact hno c hu
      rcases v with c | z
      · exact hno c hv
      exact hK.isClique hu hv huv
    obtain ⟨c₀, hc₀⟩ := this
    have hfc : ∀ c, Sum.inl c ∈ K → f c = f c₀ := by
      intro c hc
      by_cases h : c = c₀
      · rw [h]
      · exact hf _ _ _ (hK.isClique hc hc₀ (by simpa using h))
    exfalso
    have : ¬ (S.linkB (f c₀ x)).CliqueFree (q + 1) := by
      intro hfr
      refine hfr (K.image (Sum.map id (f c₀))) ?_
      have hadj : ∀ u ∈ K, ∀ v ∈ K, ((S.pullF f hf).linkB x).Adj u v →
          (S.linkB (f c₀ x)).Adj (Sum.map id (f c₀) u) (Sum.map id (f c₀) v) := by
        rintro (c | y) hu (d | z) hv h
        · have h' : (S.D (f c x)).Adj c d := h
          rw [hfc c hu] at h'; exact h'
        · have h' : (S.G c).Adj (f c x) (f c z) := h
          rw [hfc c hu] at h'; exact h'
        · have h' : (S.G d).Adj (f d x) (f d y) := h
          rw [hfc d hv] at h'; exact h'
        · exact h
      refine ⟨?_, ?_⟩
      · intro u hu v hv huv
        obtain ⟨u', hu', rfl⟩ := mem_image.1 hu
        obtain ⟨v', hv', rfl⟩ := mem_image.1 hv
        exact hadj u' hu' v' hv' (hK.isClique hu' hv' (fun h => huv (by rw [h])))
      · rw [card_image_of_injOn, hK.card_eq]
        intro u hu v hv huv
        by_contra hne
        exact (hadj u hu v hv (hK.isClique hu hv hne)).ne huv
    exact this (hS.2 _)

/-- Pull a covered system back along one map of noncenters. -/
def pull (S : Sys A B) (f : B' → B) : Sys A B' := S.pullF (fun _ => f) fun _ _ _ _ => rfl

theorem free_pull {S : Sys A B} {q : ℕ} (hq : 1 ≤ q) (hS : S.Free q) (f : B' → B) :
    (S.pull f).Free q := free_pullF hq hS _ _

@[simp] theorem pull_G (S : Sys A B) (f : B' → B) (a : A) : (S.pull f).G a = (S.G a).comap f := rfl
@[simp] theorem pull_D (S : Sys A B) (f : B' → B) (x : B') : (S.pull f).D x = S.D (f x) := rfl
@[simp] theorem pull_C (S : Sys A B) (f : B' → B) : (S.pull f).C = S.C := rfl

theorem val_pull [Fintype A] [Fintype B] [Fintype B'] (S : Sys A B) (f : B' → B) :
    (S.pull f).val = ∑ a, ne ((S.G a).comap f) + ∑ x, ne (S.D (f x)) + S.C.card := rfl

theorem free_G {S : Sys A B} {q : ℕ} (hS : S.Free q) (a : A) : (S.G a).CliqueFree (q + 1) :=
  cliqueFree_of_map (hS.1 a) fun _ _ => ⟨Sum.inr, fun _ _ _ _ h => h⟩

end Sys

/-- The number of neighbors. -/
noncomputable def dg {V : Type*} [Fintype V] (G : SimpleGraph V) (x : V) : ℕ :=
  ∑ y, if G.Adj x y then 1 else 0

theorem dg_eq {V : Type*} [Fintype V] (G : SimpleGraph V) (x : V) : dg G x = G.degree x := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter,
    card_filter, dg]

theorem sum_dg {V : Type*} [Fintype V] (G : SimpleGraph V) : ∑ x, dg G x = 2 * ne G :=
  (two_mul_ne G).symm

/-- Edges of a graph on a disjoint union. -/
theorem two_mul_ne_sum {V W : Type*} [Fintype V] [Fintype W] (G : SimpleGraph (V ⊕ W)) :
    ne G = ne (G.comap Sum.inl) + ne (G.comap Sum.inr) +
      ∑ x, ∑ y, if G.Adj (.inl x) (.inr y) then 1 else 0 := by
  have h := two_mul_ne G
  have h1 := two_mul_ne (G.comap (Sum.inl : V → V ⊕ W))
  have h2 := two_mul_ne (G.comap (Sum.inr : W → V ⊕ W))
  simp only [SimpleGraph.comap_adj] at h1 h2
  simp only [Fintype.sum_sum_type, sum_add_distrib] at h
  have h3 : (∑ x : W, ∑ y : V, if G.Adj (.inr x) (.inl y) then 1 else 0) =
      ∑ x : V, ∑ y : W, if G.Adj (.inl x) (.inr y) then 1 else 0 := by
    rw [sum_comm]
    refine sum_congr rfl fun a _ => sum_congr rfl fun x _ => ?_
    simp only [G.adj_comm]
  omega

theorem ne_comap_equiv {V W : Type*} [Fintype V] [Fintype W] (G : SimpleGraph W) (e : V ≃ W) :
    ne (G.comap e) = ne G := by
  have h1 := two_mul_ne_of (G.comap e) (fun x y => G.Adj (e x) (e y)) fun _ _ => Iff.rfl
  have h2 := two_mul_ne G
  rw [← e.sum_comp] at h2
  simp_rw [← e.sum_comp (fun y => if G.Adj _ y then 1 else 0)] at h2
  omega

theorem ne_le_ne {V : Type*} [Fintype V] {G G' : SimpleGraph V} (h : G ≤ G') : ne G ≤ ne G' := by
  have h1 := two_mul_ne G
  have h2 := two_mul_ne G'
  have : (∑ x, ∑ y, if G.Adj x y then 1 else 0) ≤ ∑ x, ∑ y, if G'.Adj x y then 1 else 0 := by
    refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
    split_ifs with h3 h4
    · exact le_rfl
    · exact absurd (h h3) h4
    · exact Nat.zero_le _
    · exact le_rfl
  omega

theorem ne_turanGraph (m q : ℕ) : ne (SimpleGraph.turanGraph m q) = SimpleGraph.turanNumber m q := by
  unfold ne SimpleGraph.turanNumber; congr!

theorem turanNumber_succ_le (m q : ℕ) :
    SimpleGraph.turanNumber (m + 1) q ≤ SimpleGraph.turanNumber m q + m := by
  rw [← ne_turanGraph, ← ne_turanGraph]
  have h1 := two_mul_ne_of (SimpleGraph.turanGraph (m + 1) q) _ fun _ _ => Iff.rfl
  have h2 := two_mul_ne_of (SimpleGraph.turanGraph m q)
    (fun x y => (SimpleGraph.turanGraph (m + 1) q).Adj x.castSucc y.castSucc) fun _ _ => Iff.rfl
  simp only [Fin.sum_univ_castSucc, sum_add_distrib, SimpleGraph.irrefl] at h1
  have h4 : ∀ (f : Fin m → Prop) [DecidablePred f], (∑ x : Fin m, if f x then 1 else 0) ≤ m := by
    intro f _
    refine (sum_le_sum (g := fun _ => 1) fun x _ => ?_).trans (by simp)
    split_ifs <;> simp
  have h5 := h4 fun x => (SimpleGraph.turanGraph (m + 1) q).Adj x.castSucc (Fin.last m)
  have h6 := h4 fun x => (SimpleGraph.turanGraph (m + 1) q).Adj (Fin.last m) x.castSucc
  simp only [ite_false, add_zero] at h1
  omega

theorem turanNumber_add_le (m q k : ℕ) :
    SimpleGraph.turanNumber (m + k) q ≤ SimpleGraph.turanNumber m q + k * (m + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have := turanNumber_succ_le (m + k) q
    rw [← add_assoc]
    nlinarith

theorem sq_div_four_le_turanNumber (m : ℕ) {q : ℕ} (hq : 2 ≤ q) :
    m ^ 2 / 4 ≤ SimpleGraph.turanNumber m q := by
  rw [← SimpleGraph.turanNumber_two, ← ne_turanGraph]
  have h : (SimpleGraph.turanGraph m 2).CliqueFree (q + 1) :=
    (SimpleGraph.turanGraph_cliqueFree (by norm_num)).mono (by omega)
  simpa using ne_le_turan h

end FullStarMatching
