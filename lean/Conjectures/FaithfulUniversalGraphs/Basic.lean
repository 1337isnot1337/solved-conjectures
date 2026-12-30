import Conjectures.ApexForestBlowups.Edges
import Conjectures.TreePartitionsPathwidth.Defs

/-!
# Clique minors, sparsity and the number of cliques

* `not_noMinor`: disjoint connected sets that touch pairwise give a complete minor.
* `exists_mem_card_lt`: a graph without a `K_t` minor has a vertex of degree less than `2 ^ t` in every
  nonempty set of vertices.
* `card_cliques_le`: such a graph on `N` vertices has at most `2 ^ 2 ^ t * N` nonempty cliques.
-/

namespace FaithfulUniversalGraphs

open Finset SimpleGraph
open scoped Classical

universe u

export PathwidthFourBlowups (NoMinor Conn conn_singleton)
open PathwidthFourBlowups KrillMinorClass ApexForestBlowups

variable {V : Type u} {G : SimpleGraph V} {t : ℕ}

/-- At least `t` disjoint connected sets that touch pairwise give a `K_t` minor. -/
lemma not_noMinor {W ι : Type*} {G : SimpleGraph W} [Fintype ι] (ht : t ≤ Fintype.card ι)
    (B : ι → Set W) (h1 : ∀ i, Conn G (B i)) (h2 : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (h3 : ∀ i j, i ≠ j → ∃ a ∈ B i, ∃ b ∈ B j, G.Adj a b) : ¬ NoMinor t G := by
  obtain ⟨f⟩ : Nonempty (Fin t ↪ ι) := Function.Embedding.nonempty_of_card_le (by simpa using ht)
  exact fun hG => hG ⟨fun i => B (f i), fun i => h1 _, fun i j hij => h2 _ _ (f.injective.ne hij),
    fun i j hij => h3 _ _ (f.injective.ne hij.ne)⟩

lemma noMinor_of_isContained {W W' : Type*} {G : SimpleGraph W} {H : SimpleGraph W'}
    (hH : NoMinor t H) (h : G ⊑ H) : NoMinor t G := fun hG => hH (hG.mono h)

lemma noMinor_induce {W : Type*} {G : SimpleGraph W} (hG : NoMinor t G) (s : Set W) :
    NoMinor t (G.induce s) :=
  noMinor_of_isContained hG ⟨(Embedding.induce s).toCopy⟩

lemma noMinor_mono {W : Type*} {G : SimpleGraph W} {s : ℕ} (hG : NoMinor s G) (h : s ≤ t) :
    NoMinor t G := by
  rintro ⟨B, hB⟩
  exact not_noMinor (ι := Fin t) (by simpa using h) B hB.connected hB.disjoint
    (fun i j hij => hB.edge i j hij) hG

/-- Every nonempty set of vertices contains a vertex with fewer than `2 ^ t` neighbours in it. -/
lemma exists_mem_card_lt [Fintype V] (hG : NoMinor t G) {W : Finset V} (hW : W.Nonempty) :
    ∃ v ∈ W, (W.filter (G.Adj v)).card < 2 ^ t := by
  by_contra! hc
  have h0 : 0 < Fintype.card (W : Set V) := Fintype.card_pos_iff.2 (hW.to_subtype)
  refine noMinor_induce hG (W : Set V) (isMinor_of_arcs t _ (G.induce (W : Set V)) rfl h0 ?_)
  rw [arcs_eq_sum, mul_comm, ← smul_eq_mul, ← card_univ]
  refine card_nsmul_le_sum _ _ _ fun y _ => (hc y y.2).trans ?_
  rw [← card_map (Function.Embedding.subtype (· ∈ (W : Set V)))]
  refine card_le_card fun z hz => ?_
  obtain ⟨h1, h2⟩ := mem_filter.1 hz
  exact mem_map.2 ⟨⟨z, h1⟩, mem_filter.2 ⟨mem_univ _, h2⟩, rfl⟩

/-- The nonempty cliques inside `W`. -/
noncomputable def cliquesIn (G : SimpleGraph V) (W : Finset V) : Finset (Finset V) :=
  W.powerset.filter fun S => S.Nonempty ∧ G.IsClique S

lemma mem_cliquesIn {W S : Finset V} :
    S ∈ cliquesIn G W ↔ S ⊆ W ∧ S.Nonempty ∧ G.IsClique (S : Set V) := by
  simp [cliquesIn]

/-- The bound for the number of cliques if every nonempty set contains a vertex with fewer than `D` neighbours
in it. -/
lemma card_cliquesIn_le {D : ℕ}
    (h : ∀ W : Finset V, W.Nonempty → ∃ v ∈ W, (W.filter (G.Adj v)).card < D) (n : ℕ) :
    ∀ W : Finset V, W.card = n → (cliquesIn G W).card ≤ 2 ^ D * n := by
  induction n with
  | zero =>
    intro W hW
    rw [card_eq_zero.1 hW, mul_zero, Nat.le_zero, card_eq_zero, eq_empty_iff_forall_notMem]
    intro S hS
    obtain ⟨h1, h2, -⟩ := mem_cliquesIn.1 hS
    exact h2.ne_empty (subset_empty.1 h1)
  | succ n ih =>
    intro W hW
    obtain ⟨v, hv, hd⟩ := h W (card_pos.1 (by omega : 0 < W.card))
    have h1 := ih (W.erase v) (by rw [card_erase_of_mem hv, hW]; rfl)
    have h2 : cliquesIn G W ⊆
        cliquesIn G (W.erase v) ∪ (W.filter (G.Adj v)).powerset.image (insert v) := by
      intro S hS
      obtain ⟨hS1, hS2, hS3⟩ := mem_cliquesIn.1 hS
      by_cases hvS : v ∈ S
      · refine mem_union_right _ (mem_image.2 ⟨S.erase v, mem_powerset.2 fun x hx => ?_,
          insert_erase hvS⟩)
        obtain ⟨hx1, hx2⟩ := mem_erase.1 hx
        exact mem_filter.2 ⟨hS1 hx2, hS3 hvS hx2 hx1.symm⟩
      · exact mem_union_left _ (mem_cliquesIn.2 ⟨fun x hx =>
          mem_erase.2 ⟨fun h => hvS (h ▸ hx), hS1 hx⟩, hS2, hS3⟩)
    have h3 : ((W.filter (G.Adj v)).powerset.image (insert v)).card ≤ 2 ^ D :=
      card_image_le.trans (by rw [card_powerset]; exact Nat.pow_le_pow_right (by omega) hd.le)
    calc _ ≤ _ := card_le_card h2
      _ ≤ _ := card_union_le _ _
      _ ≤ 2 ^ D * n + 2 ^ D := Nat.add_le_add h1 h3
      _ = _ := by ring

/-- **The number of cliques.** A graph with `N` vertices and without a `K_t` minor has at most `D_t N`
nonempty cliques, here with `D_t = 2 ^ 2 ^ t`. -/
theorem card_cliques_le [Fintype V] (hG : NoMinor t G) :
    (cliquesIn G univ).card ≤ 2 ^ 2 ^ t * Fintype.card V :=
  card_cliquesIn_le (fun _ => exists_mem_card_lt hG) _ univ card_univ

end FaithfulUniversalGraphs
