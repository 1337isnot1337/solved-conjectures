import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Tactic

/-!
# Two disjoint odd cycles obstruct near bipartiteness

An independent set meets a cycle of length 2k + 1 in at most k vertices.
Shifting the chosen indices by one gives an equally large, disjoint subset of
the cycle. Applying this twice rules out two vertex-disjoint odd cycles.
This is one reduction in the proof of Gyárfás's conjecture.
-/

namespace GyarfasNearlyBipartite

open Finset

/-! ## Section 1: Nearly bipartite graphs and forbidden subgraphs -/

/-- A simple graph is nearly bipartite if every set of `2 * t` vertices contains an
independent set of size `t`. -/
def NearlyBipartite {V : Type*} [DecidableEq V] (G : SimpleGraph V) : Prop :=
  ∀ (S : Finset V) (t : ℕ), S.card = 2 * t →
    ∃ I : Finset V, I ⊆ S ∧ I.card = t ∧ ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v

/-- A simple odd cycle of length `2 * k + 1` in `G`. -/
structure OddCycle {V : Type*} (G : SimpleGraph V) where
  k : ℕ
  v : Fin (2 * k + 1) → V
  inj : Function.Injective v
  adj : ∀ i : Fin (2 * k + 1), G.Adj (v i) (v ⟨(i.val + 1) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩)

/-- Any independent set intersects an odd cycle of length `2 * k + 1` in at most `k` vertices. -/
lemma OddCycle.card_inter_indep_le {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (C : OddCycle G) (I : Finset V) (hI : ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) :
    (I ∩ Finset.univ.image C.v).card ≤ C.k := by
  let n := 2 * C.k + 1
  let T := univ.filter (fun i : Fin n => C.v i ∈ I)
  let shift : Fin n → Fin n := fun i => i + ⟨1 % n, Nat.mod_lt _ (by unfold n; omega)⟩
  have step (i : Fin n) : G.Adj (C.v i) (C.v (shift i)) := by
    have he : shift i = ⟨(i.val + 1) % n, Nat.mod_lt _ (by unfold n; omega)⟩ := by
      ext
      simp [shift, Fin.val_add]
    rw [he]
    exact C.adj i
  have hi : Function.Injective shift := fun _ _ h => add_right_cancel h
  have hd : Disjoint T (T.image shift) := by
    rw [disjoint_left]
    intro i h₁ h₂
    obtain ⟨j, hj, rfl⟩ := mem_image.mp h₂
    exact hI _ (mem_filter.mp hj).2 _ (mem_filter.mp h₁).2 (step j)
  have ht := card_le_univ (T ∪ T.image shift)
  rw [card_union_of_disjoint hd, card_image_of_injective _ hi, Fintype.card_fin] at ht
  have he : I ∩ univ.image C.v = T.image C.v := by
    ext x
    simp only [mem_inter, mem_image, mem_univ, true_and, T, mem_filter]
    constructor
    · rintro ⟨hx, i, rfl⟩
      exact ⟨i, hx, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨hi, i, rfl⟩
  rw [he, card_image_of_injective _ C.inj]
  unfold n at ht
  omega

/-- The union of two disjoint odd cycles has even size and cannot contain an
independent set of half that size. -/
theorem NearlyBipartite.no_disjoint_odd_cycles {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} (hg : NearlyBipartite G) (C D : OddCycle G) :
    ¬ Disjoint (univ.image C.v) (univ.image D.v) := by
  intro hd
  have hu : (univ.image C.v ∪ univ.image D.v).card = 2 * (C.k + D.k + 1) := by
    rw [card_union_of_disjoint hd, card_image_of_injective _ C.inj,
      card_image_of_injective _ D.inj, card_univ, card_univ, Fintype.card_fin, Fintype.card_fin]
    omega
  obtain ⟨I, hI, hc, hi⟩ := hg _ _ hu
  have hb : I ⊆ (I ∩ univ.image C.v) ∪ (I ∩ univ.image D.v) := by
    intro i h
    rcases mem_union.mp (hI h) with h' | h'
    · exact mem_union_left _ (mem_inter.mpr ⟨h, h'⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨h, h'⟩)
  have h := (card_le_card hb).trans (card_union_le _ _)
  have h₁ := C.card_inter_indep_le I hi
  have h₂ := D.card_inter_indep_le I hi
  omega

end GyarfasNearlyBipartite
