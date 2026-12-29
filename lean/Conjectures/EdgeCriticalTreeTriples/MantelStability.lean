import Conjectures.EdgeCriticalTreeTriples.Stability
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Algebra.Order.Chebyshev

/-!
# Graphs with few triangles

A graph with `O(n²)` triangles has at most `n²/4 + o(n²)` edges, and near equality forces a
bipartition with `o(n²)` edges inside the parts.
-/

namespace EdgeCriticalTreeTriples

open Finset

section
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The ordered adjacent pairs. -/
def arcs : Finset (V × V) := {q | G.Adj q.1 q.2}

/-- The ordered pairs across a partition. -/
def cross (A : Finset V) : Finset (V × V) := {q | ¬ (q.1 ∈ A ↔ q.2 ∈ A)}

variable {G}

omit [DecidableEq V] in
lemma mem_arcs {x y : V} : (x, y) ∈ arcs G ↔ G.Adj x y := by simp [arcs]

lemma mem_cross {A : Finset V} {x y : V} : (x, y) ∈ cross A ↔ ¬ (x ∈ A ↔ y ∈ A) := by simp [cross]

lemma mem_triangles {x y z : V} :
    {x, y, z} ∈ G.cliqueFinset 3 ↔ G.Adj x y ∧ G.Adj x z ∧ G.Adj y z := by
  rw [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.is3Clique_triple_iff]

lemma isTripleSystem_triangles : IsTripleSystem (G.cliqueFinset 3) := fun _ h =>
  (SimpleGraph.mem_cliqueFinset_iff.1 h).2

lemma oShadow_triangles_subset : oShadow (G.cliqueFinset 3) ⊆ arcs G := by
  rintro ⟨x, y⟩ h
  obtain ⟨z, hz⟩ := mem_oShadow.1 h
  exact mem_arcs.2 (mem_triangles.1 hz).1

lemma card_cross (A : Finset V) : #(cross A) = 2 * (#A * #Aᶜ) := by
  have : cross A = A ×ˢ Aᶜ ∪ Aᶜ ×ˢ A := by
    ext ⟨x, y⟩; simp only [mem_cross, mem_union, mem_product, mem_compl]; tauto
  rw [this, card_union_of_disjoint, card_product, card_product]
  · ring
  · rw [disjoint_left]; rintro ⟨x, y⟩ h h'
    simp only [mem_product, mem_compl] at h h'; exact h'.1 h.1

/-- Few pairs have large codegree. -/
lemma card_large_codeg (H : Finset (Finset V)) (hH : IsTripleSystem H) (c : ℝ) :
    c * #{q : V × V | c ≤ codeg H q.1 q.2} ≤ 6 * #H := by
  have h1 : ∑ q : V × V, codeg H q.1 q.2 = 6 * #H := by
    rw [← card_ordered H hH]
    rw [← card_map (Equiv.prodAssoc V V V).symm.toEmbedding]
    unfold codeg
    rw [← card_sigma]
    refine card_bij (fun p _ => (p.1, p.2)) ?_ ?_ ?_
    · rintro ⟨⟨x, y⟩, z⟩ h
      simpa using h
    · rintro ⟨⟨x, y⟩, z⟩ _ ⟨⟨x', y'⟩, z'⟩ _ h
      simp only [Prod.mk.injEq, Sigma.mk.injEq, heq_eq_eq] at h ⊢; tauto
    · rintro ⟨⟨x, y⟩, z⟩ h
      exact ⟨⟨(x, y), z⟩, by simpa using h, rfl⟩
  have h2 : (∑ q : V × V, codeg H q.1 q.2 : ℝ) = 6 * #H := by exact_mod_cast h1
  rw [← h2, mul_comm, ← nsmul_eq_mul]
  refine (card_nsmul_le_sum _ _ _ fun q hq => (mem_filter.1 hq).2).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity)

/-- The out-neighbours of `x`. -/
def nbrs (Γ : Finset (V × V)) (x : V) : Finset V := {z | (x, z) ∈ Γ}

lemma mem_nbrs {Γ : Finset (V × V)} {x y : V} : y ∈ nbrs Γ x ↔ (x, y) ∈ Γ := by simp [nbrs]

/-- Convexity: the mean degree sum along the arcs is at least twice the mean degree. -/
lemma sq_card_le_degree_sum (Γ : Finset (V × V)) (hΓ : ∀ x y, (x, y) ∈ Γ → (y, x) ∈ Γ) :
    2 * (#Γ : ℝ) ^ 2 ≤
      Fintype.card V * ∑ q ∈ Γ, (#(nbrs Γ q.1) + #(nbrs Γ q.2) : ℝ) := by
  set n := Fintype.card V
  let N := nbrs Γ
  have hN : ∀ x y, y ∈ N x ↔ (x, y) ∈ Γ := fun x y => mem_nbrs
  have e1 : ∀ f : V → ℝ, ∑ q ∈ Γ, f q.1 = ∑ x, #(N x) * f x := by
    intro f
    rw [← sum_fiberwise_of_maps_to (t := univ) (g := Prod.fst) (fun _ _ => mem_univ _)]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_congr rfl (g := fun _ => f x) fun q hq => by rw [(mem_filter.1 hq).2], sum_const,
      nsmul_eq_mul]
    congr 2
    refine card_bij (fun q _ => q.2) ?_ ?_ ?_
    · rintro ⟨a, b⟩ h; obtain ⟨h1, rfl⟩ := mem_filter.1 h; exact (hN _ _).2 h1
    · rintro ⟨a, b⟩ h ⟨a', b'⟩ h' e
      obtain ⟨-, rfl⟩ := mem_filter.1 h; obtain ⟨-, h'⟩ := mem_filter.1 h'
      simp only at h' e; rw [h', e]
    · intro b hb; exact ⟨(x, b), mem_filter.2 ⟨(hN _ _).1 hb, rfl⟩, rfl⟩
  have e2 : ∀ f : V → ℝ, ∑ q ∈ Γ, f q.2 = ∑ q ∈ Γ, f q.1 := by
    intro f
    refine sum_bij' (fun q _ => q.swap) (fun q _ => q.swap) (fun q h => hΓ _ _ h)
      (fun q h => hΓ _ _ h) ?_ ?_ ?_ <;> intro q _ <;> rfl
  have e3 : (∑ x, (#(N x) : ℝ)) = #Γ := by
    have := e1 fun _ => 1
    simpa using this.symm
  have e4 : (#Γ : ℝ) ^ 2 ≤ n * ∑ x, (#(N x) : ℝ) ^ 2 := by
    rw [← e3]; simpa [n] using sq_sum_le_card_mul_sum_sq (s := (univ : Finset V)) (f := fun x => (#(N x) : ℝ))
  have e5 : ∑ q ∈ Γ, (#(N q.1) + #(N q.2) : ℝ) = 2 * ∑ x, (#(N x) : ℝ) ^ 2 := by
    rw [sum_add_distrib, e2 fun x => (#(N x) : ℝ), e1 fun x => (#(N x) : ℝ), ← two_mul]
    congr 1; exact sum_congr rfl fun x _ => (sq _).symm
  change _ ≤ (n : ℝ) * ∑ q ∈ Γ, (#(N q.1) + #(N q.2) : ℝ)
  rw [e5]; linarith

/-- Some arc has at least the mean degree sum. -/
lemma exists_degree_sum (Γ : Finset (V × V)) (hΓ : ∀ x y, (x, y) ∈ Γ → (y, x) ∈ Γ)
    (hne : Γ.Nonempty) (s : ℝ) (hs : s * Fintype.card V ≤ 2 * #Γ) :
    ∃ q ∈ Γ, s ≤ #(nbrs Γ q.1) + #(nbrs Γ q.2) := by
  by_contra! hcon
  have h1 := sum_lt_sum_of_nonempty hne hcon
  rw [sum_const, nsmul_eq_mul] at h1
  have h2 := sq_card_le_degree_sum Γ hΓ
  have h3 : (0 : ℝ) < #Γ := by exact_mod_cast hne.card_pos
  have h7 : (0 : ℝ) < Fintype.card V := by
    obtain ⟨q, _⟩ := hne
    exact_mod_cast Fintype.card_pos_iff.2 ⟨q.1⟩
  have h4 := mul_lt_mul_of_pos_left h1 h7
  nlinarith

/-- The degree-sum argument.  If all codegrees along the arcs of a symmetric relation are at most
`c`, then it has at most `n (n + c)/2` arcs, and near equality gives a partition with few arcs
inside the parts. -/
theorem degree_sum (Γ : Finset (V × V)) (hΓ : ∀ x y, (x, y) ∈ Γ → (y, x) ∈ Γ) (c : ℝ)
    (hc : ∀ x y, (x, y) ∈ Γ → (#{z | (x, z) ∈ Γ ∧ (y, z) ∈ Γ} : ℝ) ≤ c) (hc0 : 0 ≤ c) :
    (2 * #Γ : ℝ) ≤ Fintype.card V * (Fintype.card V + c) ∧
    ∀ s : ℝ, 0 < s → s * Fintype.card V ≤ 2 * #Γ → ∃ A : Finset V,
      (#(Γ \ cross A) : ℝ) ≤ 2 * c * Fintype.card V +
        2 * (Fintype.card V + c - s) * Fintype.card V := by
  set n := Fintype.card V
  let N := nbrs Γ
  have hN : ∀ x y, y ∈ N x ↔ (x, y) ∈ Γ := fun x y => mem_nbrs
  have hinter : ∀ x y, (x, y) ∈ Γ → (#(N x ∩ N y) : ℝ) ≤ c := by
    intro x y h
    convert hc x y h using 3
    ext z; simp [N, mem_nbrs]
  have hsum : ∀ x y, (x, y) ∈ Γ → (#(N x) + #(N y) : ℝ) ≤ n + c := by
    intro x y h
    have h1 : #(N x ∪ N y) + #(N x ∩ N y) = #(N x) + #(N y) := card_union_add_card_inter _ _
    have h2 : #(N x ∪ N y) ≤ n := card_le_univ _
    have h1' : (#(N x ∪ N y) + #(N x ∩ N y) : ℝ) = #(N x) + #(N y) := by exact_mod_cast h1
    have h2' : (#(N x ∪ N y) : ℝ) ≤ n := by exact_mod_cast h2
    linarith [hinter x y h]
  constructor
  · have h1 : ∑ q ∈ Γ, (#(N q.1) + #(N q.2) : ℝ) ≤ #Γ * (n + c) := by
      rw [← nsmul_eq_mul]; exact sum_le_card_nsmul _ _ _ fun q hq => hsum q.1 q.2 hq
    rcases eq_or_lt_of_le (Nat.cast_nonneg (α := ℝ) #Γ) with h | h
    · rw [← h, mul_zero]; positivity
    · have h2 : (#Γ : ℝ) * (2 * #Γ) ≤ #Γ * (n * (n + c)) := by
        have h0 : (0 : ℝ) ≤ n := by positivity
        have h3 := sq_card_le_degree_sum Γ hΓ
        have h4 := mul_le_mul_of_nonneg_left h1 h0
        have h5 := h3.trans h4
        linarith
      exact le_of_mul_le_mul_left h2 h
  · intro s hs hΓs
    rcases Γ.eq_empty_or_nonempty with h0 | hne
    · have hn0 : (n : ℝ) = 0 := by
        rw [h0] at hΓs; simp only [card_empty, Nat.cast_zero, mul_zero] at hΓs
        have : (0 : ℝ) ≤ n := by positivity
        nlinarith
      exact ⟨∅, by rw [h0, hn0]; simp⟩
    obtain ⟨⟨x, y⟩, hxy, hbig⟩ := exists_degree_sum Γ hΓ hne s hΓs
    change s ≤ #(N x) + #(N y) at hbig
    refine ⟨N x, ?_⟩
    have hin : ∀ z u, (z, u) ∈ Γ → (#({q ∈ Γ | q.1 ∈ N z ∧ q.2 ∈ N z}) : ℝ) ≤ c * n := by
      intro z u _
      have h1 : #({q ∈ Γ | q.1 ∈ N z ∧ q.2 ∈ N z}) ≤ ∑ a ∈ N z, #(N z ∩ N a) := by
        rw [← card_sigma]
        refine card_le_card_of_injOn (fun q => ⟨q.1, q.2⟩) ?_ ?_
        · rintro ⟨a, b⟩ h
          obtain ⟨h, h1, h2⟩ := mem_filter.1 h
          exact mem_sigma.2 ⟨h1, mem_inter.2 ⟨h2, (hN _ _).2 h⟩⟩
        · rintro ⟨a, b⟩ _ ⟨a', b'⟩ _ h
          simp only [Sigma.mk.injEq, heq_eq_eq] at h; rw [h.1, h.2]
      have h2 : (∑ a ∈ N z, (#(N z ∩ N a) : ℝ)) ≤ #(N z) * c := by
        rw [← nsmul_eq_mul]
        exact sum_le_card_nsmul _ _ _ fun a ha => hinter z a ((hN _ _).1 ha)
      have h3 : (#(N z) : ℝ) ≤ n := by exact_mod_cast card_le_univ _
      have h1' : (#({q ∈ Γ | q.1 ∈ N z ∧ q.2 ∈ N z}) : ℝ) ≤ ∑ a ∈ N z, (#(N z ∩ N a) : ℝ) := by
        exact_mod_cast h1
      nlinarith
    set E := (N x ∪ N y)ᶜ
    have hE : (#E : ℝ) ≤ n + c - s := by
      have h1 : #(N x ∪ N y) + #(N x ∩ N y) = #(N x) + #(N y) := card_union_add_card_inter _ _
      have h2 : #E + #(N x ∪ N y) = n := card_compl_add_card _
      have h1' : (#(N x ∪ N y) + #(N x ∩ N y) : ℝ) = #(N x) + #(N y) := by exact_mod_cast h1
      have h2' : (#E + #(N x ∪ N y) : ℝ) = n := by exact_mod_cast h2
      linarith [hinter x y hxy]
    have hsub : Γ \ cross (N x) ⊆ ({q ∈ Γ | q.1 ∈ N x ∧ q.2 ∈ N x} ∪
        {q ∈ Γ | q.1 ∈ N y ∧ q.2 ∈ N y}) ∪ (E ×ˢ univ ∪ univ ×ˢ E) := by
      rintro ⟨a, b⟩ h
      obtain ⟨h1, h2⟩ := mem_sdiff.1 h
      simp only [mem_cross, mem_union, mem_filter, mem_product, mem_univ, E, mem_compl] at h2 ⊢
      tauto
    have h1 := (card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add (card_union_le _ _) (card_union_le _ _)))
    rw [card_product, card_product, card_univ] at h1
    have h1' : (#(Γ \ cross (N x)) : ℝ) ≤ #({q ∈ Γ | q.1 ∈ N x ∧ q.2 ∈ N x}) +
        #({q ∈ Γ | q.1 ∈ N y ∧ q.2 ∈ N y}) + (#E * n + n * #E) := by exact_mod_cast h1
    have h2 := hin x y hxy
    have h3 := hin y x (hΓ _ _ hxy)
    have h4 : (#E : ℝ) * n ≤ (n + c - s) * n := by gcongr
    linarith

end

/-- **Stability for graphs with `O(n²)` triangles.** -/
theorem few_triangles (C ε : ℝ) (hε : 0 < ε) : ∃ n₀ : ℕ,
    ∀ (V : Type*) [Fintype V] [DecidableEq V], n₀ ≤ Fintype.card V →
    ∀ (G : SimpleGraph V) [DecidableRel G.Adj],
      (#(G.cliqueFinset 3) : ℝ) ≤ C * (Fintype.card V : ℝ) ^ 2 →
      (#(arcs G) : ℝ) ≤ (1 / 2 + ε) * (Fintype.card V : ℝ) ^ 2 ∧
      ((1 / 2 - ε) * (Fintype.card V : ℝ) ^ 2 ≤ #(arcs G) → ∃ A : Finset V,
        (#(arcs G \ cross A) : ℝ) ≤ 13 * ε * (Fintype.card V : ℝ) ^ 2) := by
  obtain ⟨n₀, hn₀⟩ := exists_nat_ge (12 * C / ε ^ 2)
  refine ⟨n₀ + 1, fun V _ _ hn G _ hG => ?_⟩
  set n := Fintype.card V
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn' : (n₀ : ℝ) ≤ n := by exact_mod_cast (by omega : n₀ ≤ n)
  set H := G.cliqueFinset 3
  let L : Finset (V × V) := {q | ε * n ≤ codeg H q.1 q.2}
  have hL : (#L : ℝ) ≤ ε / 2 * (n : ℝ) ^ 2 := by
    have h1 := card_large_codeg H isTripleSystem_triangles (ε * n)
    have h2 : 12 * C ≤ n * ε ^ 2 := (div_le_iff₀ (by positivity)).1 (hn₀.trans hn')
    have h3 : (ε * n) * #L ≤ (ε * n) * (ε / 2 * (n : ℝ) ^ 2) := by
      calc (ε * n) * #L ≤ 6 * #H := h1
        _ ≤ 6 * (C * (n : ℝ) ^ 2) := by gcongr
        _ = (12 * C) * ((n : ℝ) ^ 2 / 2) := by ring
        _ ≤ (n * ε ^ 2) * ((n : ℝ) ^ 2 / 2) := by gcongr
        _ = _ := by ring
    exact le_of_mul_le_mul_left h3 (by positivity)
  let Γ := arcs G \ L
  have hΓ : ∀ x y, (x, y) ∈ Γ → (y, x) ∈ Γ := by
    intro x y h
    simp only [Γ, L, mem_sdiff, mem_arcs, mem_filter, mem_univ, true_and] at h ⊢
    rw [codeg_comm]; exact ⟨h.1.symm, h.2⟩
  have hc : ∀ x y, (x, y) ∈ Γ → (#{z | (x, z) ∈ Γ ∧ (y, z) ∈ Γ} : ℝ) ≤ ε * n := by
    intro x y h
    simp only [Γ, L, mem_sdiff, mem_arcs, mem_filter, mem_univ, true_and, not_le] at h
    refine le_trans ?_ h.2.le
    unfold codeg
    norm_cast
    refine card_le_card fun z hz => ?_
    simp only [Γ, mem_sdiff, mem_arcs, mem_filter, mem_univ, true_and] at hz ⊢
    exact mem_triangles.2 ⟨h.1, hz.1.1, hz.2.1⟩
  obtain ⟨h1, h2⟩ := degree_sum Γ hΓ (ε * n) hc (by positivity)
  have h3 : (#(arcs G) : ℝ) ≤ #Γ + #L := by
    have : #(arcs G) ≤ #Γ + #L := by
      rw [← card_sdiff_add_card_inter (arcs G) L]
      exact Nat.add_le_add_left (card_le_card inter_subset_right) _
    exact_mod_cast this
  change (2 * #Γ : ℝ) ≤ n * (n + ε * n) at h1
  refine ⟨by nlinarith, fun hlow => ?_⟩
  by_cases hε1 : 1 / 3 ≤ ε
  · refine ⟨∅, ?_⟩
    have : #(arcs G \ cross ∅) ≤ n ^ 2 := (card_le_univ _).trans (by rw [Fintype.card_prod, sq])
    have : (#(arcs G \ cross ∅) : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast this
    have h0 : (0 : ℝ) ≤ (n : ℝ) ^ 2 := by positivity
    nlinarith
  push Not at hε1
  obtain ⟨A, hA⟩ := h2 ((1 - 3 * ε) * n) (by nlinarith) (by change _ * (n : ℝ) ≤ _; nlinarith)
  refine ⟨A, ?_⟩
  have h4 : #(arcs G \ cross A) ≤ #(Γ \ cross A) + #L := by
    refine (card_le_card (t := (Γ \ cross A) ∪ L) fun q hq => ?_).trans (card_union_le _ _)
    simp only [Γ, mem_union, mem_sdiff] at hq ⊢; tauto
  have h4' : (#(arcs G \ cross A) : ℝ) ≤ #(Γ \ cross A) + #L := by exact_mod_cast h4
  change _ ≤ 2 * (ε * n) * (n : ℝ) + 2 * (n + ε * n - (1 - 3 * ε) * n) * n at hA
  have h0 : (0 : ℝ) ≤ ε * (n : ℝ) ^ 2 := by positivity
  nlinarith

end EdgeCriticalTreeTriples
