import Conjectures.TreePartitionsPathwidth.Fold
import Conjectures.TreePartitionsPathwidth.Lower
import Mathlib.Combinatorics.SimpleGraph.Sum

/-!
# Exact pathwidth and exact maximum degree

The graph of the lower bound can be chosen with pathwidth exactly `k` and maximum degree exactly
`d`. We add a graph of maximum degree at most three with pathwidth `k`, and a star.
-/

namespace TreePartitionsPathwidth

open Finset
open scoped Classical SimpleGraph

variable {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}

/-- The tree-partition-width does not increase when a graph is mapped injectively into another. -/
lemma treePartitionWidth_mono (φ : W → V) (hφ : Function.Injective φ)
    (hadj : ∀ u v, H.Adj u v → G.Adj (φ u) (φ v)) : treePartitionWidth H ≤ treePartitionWidth G := by
  obtain ⟨q, T, f, h1, h2⟩ := exists_treePartition G
  refine treePartitionWidth_le (T := T) (f := fun w => f (φ w))
    ⟨h1.isTree, fun u v huv => h1.edge _ _ (hadj u v huv)⟩ fun x => ?_
  refine (card_le_card_of_injOn φ (fun w hw => ?_) hφ.injOn).trans (h2 x)
  simpa using hw

/-- The pathwidth of a disjoint union. -/
lemma pathwidthLE_sum {k : ℕ} (hG : PathwidthLE G k) (hH : PathwidthLE H k) :
    PathwidthLE (G ⊕g H) k := by
  obtain ⟨lo, hi, -, h1, h2, h3⟩ := hG.exists_intervals
  obtain ⟨lo', hi', -, h1', h2', h3'⟩ := hH.exists_intervals
  let a := univ.sup hi + 1
  have ha : ∀ v, hi v < a := fun v => Nat.lt_succ_of_le (le_sup (mem_univ v))
  refine pathwidthLE_of_intervals (Sum.elim lo fun w => a + lo' w)
    (Sum.elim hi fun w => a + hi' w) ?_ ?_ ?_
  · rintro (v | w)
    · exact h1 v
    · exact Nat.add_le_add_left (h1' w) a
  · rintro (u | u) (v | v) huv
    · exact h2 u v (by simpa using huv)
    · simp at huv
    · simp at huv
    · exact Nat.add_le_add_left (h2' u v (by simpa using huv)) a
  · intro p
    by_cases hp : p < a
    · refine le_trans (card_le_card (t := (univ.filter fun v => lo v ≤ p ∧ p ≤ hi v).map
        ⟨Sum.inl, Sum.inl_injective⟩) ?_) ((card_map _).trans_le (h3 p))
      rintro (v | w) hv
      · simpa using hv
      · simp only [mem_filter, mem_univ, true_and, Sum.elim_inr] at hv
        omega
    · refine le_trans (card_le_card (t := (univ.filter fun v => lo' v ≤ p - a ∧ p - a ≤ hi' v).map
        ⟨Sum.inr, Sum.inr_injective⟩) ?_) ((card_map _).trans_le (h3' (p - a)))
      rintro (v | w) hv
      · simp only [mem_filter, mem_univ, true_and, Sum.elim_inl] at hv
        have := ha v
        omega
      · simp only [mem_filter, mem_univ, true_and, Sum.elim_inr] at hv
        simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coeFn_mk,
          Sum.inr.injEq, exists_eq_right]
        omega

lemma card_adj_inl (v : V) : (univ.filter fun u => (G ⊕g H).Adj (.inl v) u).card =
    (univ.filter fun u => G.Adj v u).card := by
  rw [← card_map ⟨Sum.inl, Sum.inl_injective⟩ (β := V ⊕ W)]
  congr 1
  ext (u | u) <;> simp

lemma card_adj_inr (v : W) : (univ.filter fun u => (G ⊕g H).Adj (.inr v) u).card =
    (univ.filter fun u => H.Adj v u).card := by
  rw [← card_map ⟨Sum.inr, Sum.inr_injective⟩ (β := V ⊕ W)]
  congr 1
  ext (u | u) <;> simp

/-- For every `k ≥ 1` there is a graph with maximum degree at most three and pathwidth `k`. -/
lemma exists_pathwidth_eq {k : ℕ} (hk : 1 ≤ k) :
    ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W), PathwidthLE H k ∧ ¬ PathwidthLE H (k - 1) ∧
      ∀ v, (univ.filter fun u => H.Adj v u).card ≤ 3 := by
  obtain ⟨n, G, -, h2, h3⟩ := lower_aux (k := 96 * 222 * k + 3) (d := 3) (by omega) le_rfl
  have h4 : ¬ PathwidthLE G (k - 1) := by
    intro h4
    obtain ⟨q, T, f, g1, -, g3⟩ := upper_aux h2 (by norm_num) 0 h4
    have := h3 _ T f _ g1 g3
    rw [Nat.sub_add_cancel hk] at this
    omega
  let Bad : Finset (Fin n) → Prop := fun S => ¬ PathwidthLE (G.induce (S : Set (Fin n))) (k - 1)
  have hbad : (univ.filter Bad).Nonempty := by
    refine ⟨univ, mem_filter.2 ⟨mem_univ _, fun h => h4 ?_⟩⟩
    exact h.of_injective (fun v => ⟨v, by simp⟩) (fun u v huv => by simpa using huv)
      fun u v huv => huv
  obtain ⟨S, hS, hmin⟩ := exists_min_image _ card hbad
  have hS' := (mem_filter.1 hS).2
  have hne : S.Nonempty := by
    by_contra hc
    rw [not_nonempty_iff_eq_empty] at hc
    subst hc
    refine hS' (pathwidthLE_of_intervals (fun _ => 0) (fun _ => 0) (by simp) (by simp) fun p => ?_)
    rw [filter_eq_empty_iff.2 fun v => absurd v.2 (by simp)]
    simp
  obtain ⟨v₀, hv₀⟩ := hne
  have h5 : PathwidthLE (G.induce ((S.erase v₀ : Finset (Fin n)) : Set (Fin n))) (k - 1) := by
    by_contra hc
    have := hmin _ (mem_filter.2 ⟨mem_univ _, hc⟩)
    have := card_erase_lt_of_mem hv₀
    omega
  refine ⟨(S : Set (Fin n)), inferInstance, G.induce (S : Set (Fin n)), ?_, hS', ?_⟩
  · -- the vertex `v₀` is added to all bags
    obtain ⟨lo, hi, -, g1, g2, g3⟩ := h5.exists_intervals
    let a := univ.sup hi
    have ha : ∀ v, hi v ≤ a := fun v => le_sup (mem_univ v)
    have hmem : ∀ v : ↥(S : Set (Fin n)), (v : Fin n) ≠ v₀ →
        (v : Fin n) ∈ ((S.erase v₀ : Finset (Fin n)) : Set (Fin n)) := fun v hv => by
      simp [hv]
    let lo' : ↥(S : Set (Fin n)) → ℕ := fun v => if hv : (v : Fin n) ≠ v₀ then lo ⟨v, hmem v hv⟩ else 0
    let hi' : ↥(S : Set (Fin n)) → ℕ := fun v => if hv : (v : Fin n) ≠ v₀ then hi ⟨v, hmem v hv⟩ else a
    refine pathwidthLE_of_intervals lo' hi' ?_ ?_ ?_
    · intro v
      by_cases hv : (v : Fin n) ≠ v₀
      · simpa only [lo', hi', dite_true, hv, ne_eq, not_false_eq_true] using g1 _
      · simp only [lo', hv, dite_false, zero_le]
    · intro u v huv
      by_cases hu : (u : Fin n) ≠ v₀
      · by_cases hv : (v : Fin n) ≠ v₀
        · simp only [lo', hi', dite_true, hu, hv, ne_eq, not_false_eq_true]
          exact g2 _ _ huv
        · simp only [lo', hi', dite_true, dite_false, hu, hv, ne_eq, not_false_eq_true]
          exact (g1 _).trans (ha _)
      · simp only [lo', hu, dite_false, zero_le]
    · intro p
      have hsub : (univ.filter fun v => lo' v ≤ p ∧ p ≤ hi' v) ⊆ insert ⟨v₀, hv₀⟩
          ((univ.filter fun v => lo v ≤ p ∧ p ≤ hi v).map
            ⟨fun v : ↥((S.erase v₀ : Finset (Fin n)) : Set (Fin n)) => ⟨v.1, erase_subset _ _ v.2⟩,
              fun u v huv => Subtype.ext (Subtype.mk.inj huv)⟩) := by
        intro v hv
        rw [mem_insert]
        by_cases hv' : (v : Fin n) ≠ v₀
        · refine Or.inr (mem_map.2 ⟨⟨v, hmem v hv'⟩, ?_, rfl⟩)
          simpa only [mem_filter, mem_univ, true_and, lo', hi', dite_true, hv', ne_eq,
            not_false_eq_true] using hv
        · exact Or.inl (Subtype.ext (not_not.1 hv'))
      refine (card_le_card hsub).trans ((card_insert_le _ _).trans ?_)
      rw [card_map]
      have := g3 p
      omega
  · intro v
    refine (card_le_card_of_injOn (Subtype.val : ↥(S : Set (Fin n)) → Fin n) (fun u hu => ?_)
      Subtype.val_injective.injOn).trans (h2 v)
    simpa using hu

/-- The star with `d` leaves. -/
def star (d : ℕ) : SimpleGraph (Option (Fin d)) where
  Adj u v := u ≠ v ∧ (u = none ∨ v = none)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma star_pathwidthLE (d : ℕ) : PathwidthLE (star d) 1 := by
  refine pathwidthLE_of_intervals (fun v => v.elim 0 fun i => i) (fun v => v.elim d fun i => i) ?_ ?_ ?_
  · rintro (_ | i) <;> simp
  · rintro (_ | i) (_ | j) huv
    · simp
    · simp
    · simp
    · exact absurd huv.2 (by simp)
  · intro p
    refine (card_le_card_of_injOn (t := range 2) (fun v : Option (Fin d) => if v = none then 0 else 1)
      ?_ ?_).trans (card_range 2).le
    · intro v _
      simp only [coe_range, Set.mem_Iio]
      split_ifs <;> decide
    · rintro (_ | i) hi (_ | j) hj hij
      · rfl
      · simp at hij
      · simp at hij
      · simp only [coe_filter, Option.elim_some, mem_univ, true_and, Set.mem_ofPred_eq] at hi hj
        rw [Fin.ext (by omega : (i : ℕ) = j)]

lemma star_center (d : ℕ) : (univ.filter fun u => (star d).Adj none u).card = d := by
  have : (univ.filter fun u => (star d).Adj none u) = univ.erase none := by
    ext u
    simp [star, eq_comm]
  rw [this, card_erase_of_mem (mem_univ _)]
  simp

lemma star_leaf {d : ℕ} (i : Fin d) : (univ.filter fun u => (star d).Adj (some i) u).card ≤ 1 := by
  refine (card_le_card (t := {none}) fun u hu => ?_).trans (card_singleton _).le
  have := (mem_filter.1 hu).2.2
  simpa using this

/-- The lower bound with exact parameters. -/
lemma lower_exact_aux {k d : ℕ} (hk : 3 ≤ k) (hd : 3 ≤ d) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)), pathwidth G = k ∧
      (∀ v, (univ.filter fun u => G.Adj v u).card ≤ d) ∧
      (∃ v, (univ.filter fun u => G.Adj v u).card = d) ∧ k * d ≤ 96 * treePartitionWidth G := by
  obtain ⟨n, G, g1, g2, g3⟩ := lower_aux hk hd
  obtain ⟨W, _, H, h1, h2, h3⟩ := exists_pathwidth_eq (k := k) (by omega)
  let K := (G ⊕g H) ⊕g star d
  let e := Fintype.equivFin ((Fin n ⊕ W) ⊕ Option (Fin d))
  have hKdeg : ∀ v, (univ.filter fun u => K.Adj v u).card ≤ d := by
    rintro ((v | v) | (_ | i))
    · rw [card_adj_inl, card_adj_inl]; exact g2 v
    · rw [card_adj_inl, card_adj_inr]; exact (h3 v).trans hd
    · rw [card_adj_inr, star_center]
    · rw [card_adj_inr]; exact (star_leaf i).trans (by omega)
  have hdeg : ∀ v, (univ.filter fun u => (K.comap e.symm).Adj v u).card =
      (univ.filter fun u => K.Adj (e.symm v) u).card := by
    intro v
    rw [← card_map e.symm.toEmbedding]
    congr 1
    ext u
    simp only [mem_map_equiv, mem_filter, mem_univ, true_and, SimpleGraph.comap_adj]
    simp
  refine ⟨_, K.comap e.symm, ?_, fun v => (hdeg v).trans_le (hKdeg _), ⟨e (.inr none), ?_⟩, ?_⟩
  · refine le_antisymm ?_ ?_
    · rw [pathwidth_le_iff]
      exact (pathwidthLE_sum (pathwidthLE_sum g1 h1) ((star_pathwidthLE d).mono (by omega))).of_injective
        e.symm e.symm.injective fun _ _ h => h
    · by_contra hc
      have h4 : PathwidthLE (K.comap e.symm) (k - 1) := pathwidth_le_iff.1 (by omega)
      refine h2 (h4.of_injective (fun w => e (.inl (.inr w))) ?_ ?_)
      · intro u v huv
        simpa using huv
      · intro u v huv
        simpa [K] using huv
  · exact (hdeg _).trans (by rw [Equiv.symm_apply_apply, card_adj_inr, star_center])
  · obtain ⟨q, T, f, f1, f2⟩ := exists_treePartition G
    refine (g3 _ T f _ f1 f2).trans (Nat.mul_le_mul_left _ ?_)
    refine treePartitionWidth_mono (fun w => e (.inl (.inl w))) ?_ ?_
    · intro u v huv
      simpa using huv
    · intro u v huv
      simpa [K] using huv

end TreePartitionsPathwidth
