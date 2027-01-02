import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Combinatorics.SimpleGraph.Triangle.Tripartite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp

/-!
# Green's arithmetic removal lemma for three sets

`arith_removal`: in a finite abelian group of order `Q`, three sets with at most `δ Q²` solutions
of `x + y = z` have no solutions after the deletion of at most `ε Q` points from each of them.
The proof uses the triangle removal lemma of Mathlib.
-/

namespace AckelsbergRichterStability

open Finset SimpleGraph TripartiteFromTriangles Sum3

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- The triples `(a, b, c)` with `b - a ∈ X`, `c - b ∈ Y` and `c - a ∈ Z`. -/
def triples (X Y Z : Finset G) : Finset (G × G × G) :=
  univ.filter fun p => p.2.1 - p.1 ∈ X ∧ p.2.2 - p.2.1 ∈ Y ∧ p.2.2 - p.1 ∈ Z

theorem card_triples (X Y Z : Finset G) :
    #(triples X Y Z) ≤ Fintype.card G * #((X ×ˢ Y).filter fun p => p.1 + p.2 ∈ Z) := by
  rw [← card_univ, ← card_product]
  refine card_le_card_of_injOn (fun p => (p.1, p.2.1 - p.1, p.2.2 - p.2.1)) ?_ ?_
  · rintro ⟨a, b, c⟩ h
    simp only [triples, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at h
    simp only [coe_product, coe_univ, coe_filter, mem_product, Set.mem_prod, Set.mem_univ,
      true_and, Set.mem_ofPred_eq]
    refine ⟨⟨h.1, h.2.1⟩, ?_⟩
    simpa using h.2.2
  · rintro ⟨a, b, c⟩ - ⟨a', b', c'⟩ - h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, h1, h2⟩ := h
    have h1 := sub_left_injective h1
    subst h1
    have h2 := sub_left_injective h2
    subst h2
    rfl

theorem cliques_subset (X Y Z : Finset G) :
    (graph (triples X Y Z)).cliqueFinset 3 ⊆ (triples X Y Z).map toTriangle := by
  intro s hs
  rw [mem_cliqueFinset_iff, is3Clique_iff] at hs
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := hs
  obtain ⟨a, b, c, habc, hab, hac, hbc⟩ := graph_triple hxy hxz hyz
  refine mem_map.2 ⟨(a, b, c), ?_, habc⟩
  obtain ⟨c', hc'⟩ := Graph.in₀₁_iff.1 hab
  obtain ⟨b', hb'⟩ := Graph.in₀₂_iff.1 hac
  obtain ⟨a', ha'⟩ := Graph.in₁₂_iff.1 hbc
  simp only [triples, mem_filter, mem_univ, true_and] at *
  exact ⟨hc'.1, ha'.2.1, hb'.2.2⟩

omit [AddCommGroup G] [DecidableEq G] in
/-- Few values of `x` carry many deleted edges. -/
theorem card_heavy {V : Type*} [Fintype V] [DecidableEq V] (E : Finset (Sym2 V)) (X : Finset G)
    (e : G → G → Sym2 V) (he : ∀ x a x' a', e x a = e x' a' → x = x' ∧ a = a') :
    #(X.filter fun x => Fintype.card G ≤ 3 * #(univ.filter fun a => e x a ∈ E)) * Fintype.card G
      ≤ 3 * #E := by
  set S := X.filter fun x => Fintype.card G ≤ 3 * #(univ.filter fun a => e x a ∈ E)
  calc #S * Fintype.card G ≤ ∑ x ∈ S, 3 * #(univ.filter fun a => e x a ∈ E) := by
        rw [← smul_eq_mul]
        exact card_nsmul_le_sum _ _ _ fun x hx => (mem_filter.1 hx).2
    _ = 3 * #(S.sigma fun x => univ.filter fun a => e x a ∈ E) := by
        rw [card_sigma, mul_sum]
    _ ≤ 3 * #E := by
        refine Nat.mul_le_mul_left _ (card_le_card_of_injOn (fun p => e p.1 p.2) ?_ ?_)
        · rintro ⟨x, a⟩ h
          exact (mem_filter.1 (mem_sigma.1 (mem_coe.1 h)).2).2
        · rintro ⟨x, a⟩ - ⟨x', a'⟩ - h
          obtain ⟨rfl, rfl⟩ := he _ _ _ _ h
          rfl

/-- **Green's arithmetic removal lemma** for the equation `x + y = z`. -/
theorem arith_removal (ε : ℝ) (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧
    ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] (X Y Z : Finset G),
      (#((X ×ˢ Y).filter fun p => p.1 + p.2 ∈ Z) : ℝ) ≤ δ * (Fintype.card G : ℝ) ^ 2 →
      ∃ X' ⊆ X, ∃ Y' ⊆ Y, ∃ Z' ⊆ Z, (#(X \ X') : ℝ) ≤ ε * Fintype.card G ∧
        (#(Y \ Y') : ℝ) ≤ ε * Fintype.card G ∧ (#(Z \ Z') : ℝ) ≤ ε * Fintype.card G ∧
        ∀ x ∈ X', ∀ y ∈ Y', x + y ∉ Z' := by
  have hb : 0 < triangleRemovalBound (ε / 27) := triangleRemovalBound_pos (by positivity)
  refine ⟨triangleRemovalBound (ε / 27), hb, ?_⟩
  intro G _ _ _ X Y Z h
  set t := triples X Y Z
  have hQ : 0 < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
  have hc : (#((graph t).cliqueFinset 3) : ℝ)
      < triangleRemovalBound (ε / 27) * Fintype.card (G ⊕ G ⊕ G) ^ 3 := by
    have h1 : (#((graph t).cliqueFinset 3) : ℝ) ≤ Fintype.card G *
        #((X ×ˢ Y).filter fun p => p.1 + p.2 ∈ Z) := by
      have := (card_le_card (cliques_subset X Y Z)).trans
        ((card_map _).le.trans (card_triples X Y Z))
      exact_mod_cast this
    simp only [Fintype.card_sum]
    push_cast
    have h2 := mul_le_mul_of_nonneg_left h hQ.le
    have h3 : 0 < triangleRemovalBound (ε / 27) * (Fintype.card G : ℝ) ^ 3 := by positivity
    nlinarith
  obtain ⟨G', hle, _, hE, hfree⟩ := triangle_removal hc
  set E := (graph t).edgeFinset \ G'.edgeFinset
  have hEc : (#E : ℝ) < ε / 3 * (Fintype.card G : ℝ) ^ 2 := by
    have h1 : G'.edgeFinset ⊆ (graph t).edgeFinset := edgeFinset_mono hle
    have h2 : (#E : ℝ) = #(graph t).edgeFinset - #G'.edgeFinset := by
      rw [cast_card_sdiff h1]
    rw [h2]
    refine hE.trans_le (le_of_eq ?_)
    simp only [Fintype.card_sum]
    push_cast
    ring
  have key : ∀ (S : Finset G) (e : G → G → Sym2 (G ⊕ G ⊕ G)),
      (∀ x a x' a', e x a = e x' a' → x = x' ∧ a = a') →
      (#(S \ S.filter fun x => 3 * #(univ.filter fun a => e x a ∈ E) < Fintype.card G) : ℝ)
        ≤ ε * Fintype.card G := by
    intro S e he
    have h1 := card_heavy E S e he
    have h2 : S \ S.filter (fun x => 3 * #(univ.filter fun a => e x a ∈ E) < Fintype.card G)
        = S.filter fun x => Fintype.card G ≤ 3 * #(univ.filter fun a => e x a ∈ E) := by
      ext x; simp only [mem_sdiff, mem_filter, not_and, not_lt]; tauto
    rw [h2]
    have h3 : (#(S.filter fun x => Fintype.card G ≤ 3 * #(univ.filter fun a => e x a ∈ E)) : ℝ)
        * Fintype.card G ≤ 3 * #E := by exact_mod_cast h1
    have h4 : (#(S.filter fun x => Fintype.card G ≤ 3 * #(univ.filter fun a => e x a ∈ E)) : ℝ)
        * Fintype.card G ≤ (ε * Fintype.card G) * Fintype.card G := by nlinarith
    exact le_of_mul_le_mul_right h4 hQ
  refine ⟨_, filter_subset _ _, _, filter_subset _ _, _, filter_subset _ _,
    key X (fun x a => s(in₀ a, in₁ (a + x))) ?_, key Y (fun y a => s(in₁ a, in₂ (a + y))) ?_,
    key Z (fun z a => s(in₀ a, in₂ (a + z))) ?_, ?_⟩
  · intro x a x' a' h
    simp only [in₀, in₁, Sym2.eq_iff, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, and_self,
      or_false] at h
    obtain ⟨rfl, h⟩ := h
    exact ⟨add_left_cancel h, rfl⟩
  · intro x a x' a' h
    simp only [in₁, in₂, Sym2.eq_iff, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, and_self,
      or_false] at h
    obtain ⟨rfl, h⟩ := h
    exact ⟨add_left_cancel h, rfl⟩
  · intro x a x' a' h
    simp only [in₀, in₂, Sym2.eq_iff, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, and_self,
      or_false] at h
    obtain ⟨rfl, h⟩ := h
    exact ⟨add_left_cancel h, rfl⟩
  intro x hx y hy hz
  rw [mem_filter] at hx hy hz
  set B1 := univ.filter fun a : G => s(in₀ a, in₁ (a + x)) ∈ E
  set B2 := univ.filter fun a : G => s(in₁ a, in₂ (a + y)) ∈ E
  set B3 := univ.filter fun a : G => s(in₀ a, in₂ (a + (x + y))) ∈ E
  have hu : #(B1 ∪ B2.image (fun a => a - x) ∪ B3) < #(univ : Finset G) := by
    have h1 := card_union_le (B1 ∪ B2.image (fun a => a - x)) B3
    have h2 := card_union_le B1 (B2.image (fun a => a - x))
    have h3 : #(B2.image (fun a => a - x)) ≤ #B2 := card_image_le
    have h4 := hx.2; have h5 := hy.2; have h6 := hz.2
    rw [card_univ]
    omega
  obtain ⟨a, -, ha⟩ := exists_mem_notMem_of_card_lt_card hu
  simp only [mem_union, not_or] at ha
  obtain ⟨⟨h1, h2⟩, h3⟩ := ha
  have ht : (a, a + x, a + x + y) ∈ t := by
    simp only [t, triples, mem_filter, mem_univ, true_and]
    refine ⟨by simpa using hx.1, by simpa using hy.1, ?_⟩
    have : a + x + y - a = x + y := by abel
    rw [this]; exact hz.1
  have hE' : ∀ v w, (graph t).Adj v w → s(v, w) ∉ E → G'.Adj v w := by
    intro v w hvw hn
    by_contra hcon
    exact hn (mem_sdiff.2 ⟨by simpa using hvw, by simpa using hcon⟩)
  have e1 : G'.Adj (in₀ a) (in₁ (a + x)) :=
    hE' _ _ (Graph.in₀₁_iff.2 ⟨_, ht⟩) fun h => h1 (mem_filter.2 ⟨mem_univ _, h⟩)
  have e2 : G'.Adj (in₁ (a + x)) (in₂ (a + x + y)) :=
    hE' _ _ (Graph.in₁₂_iff.2 ⟨_, ht⟩) fun h => h2
      (mem_image.2 ⟨a + x, mem_filter.2 ⟨mem_univ _, h⟩, by abel⟩)
  have e3 : G'.Adj (in₀ a) (in₂ (a + x + y)) :=
    hE' _ _ (Graph.in₀₂_iff.2 ⟨_, ht⟩) fun h => h3
      (mem_filter.2 ⟨mem_univ _, by rwa [← add_assoc]⟩)
  exact hfree {in₀ a, in₁ (a + x), in₂ (a + x + y)} (is3Clique_triple_iff.2 ⟨e1, e3, e2⟩)

end AckelsbergRichterStability
