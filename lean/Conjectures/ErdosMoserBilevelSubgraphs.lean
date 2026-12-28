import Conjectures.ErdosMoserBilevelSubgraphs.Guarantee
import Conjectures.ErdosMoserBilevelSubgraphs.Structure

/-!
# The largest guaranteed bilevel subgraph (Erdős–Moser)

A bilevel subgraph is a vertex-disjoint union of complete bipartite subgraphs;
`HasBilevelSize G k` says that `G` has one with exactly `k` edges.  Write `X = √m`,
`h = log X` and `c = e/√2` (`cst`).

* `Basic`, `Descent`, `Numerics`: the definitions, filling a packing down to an exact size,
  the sampling bound and the descending construction.
* `Lower`, `Sharp`, `Upper`, `Main`: Theorem 1 (`theorem_one`, `lower_bound`, `upper_bound`),
  its deficit form `sharp_bilevel_bounds`, and the four-cycle example `four_cycle`.
* `Structure`: Theorem 2 (`theorem_two`, `theorem_two_maxSize`).
* `Density`: Theorem 3 (`theorem_three`).
* `Algorithm`, `Guarantee`: the construction of Theorem 4 as computable functions, its update
  count (`finalBlocks_spec`) and guarantees (`sparse_guarantee`, `dense_guarantee`).  Running
  time in a model of computation is not formalized, and the final step, cutting the packing
  down to a requested size, is proved as an existence statement only.
-/

namespace ErdosMoserBilevelSubgraphs

/-! # Further statements: deficit for all three quantities, the four-cycle, update count, star forest -/

open Finset Real Filter

/-- The deficit from `(e/(2√2)) √m log m` has order `√m log log m` for `s₋`, `s` and `s₊`. -/
theorem deficit_extremal : ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ᶠ m : ℕ in atTop,
    leadingTerm m - C * deficitScale m ≤ sMinus m ∧
    sMinus m ≤ sCommon m ∧ sCommon m ≤ sPlus m ∧
    (sPlus m : ℝ) ≤ leadingTerm m - c * deficitScale m := by
  classical
  obtain ⟨c, C, hc, hcC, M, h⟩ := sharp_bilevel_bounds.{0}
  refine ⟨c, C, hc, hcC, eventually_atTop.2 ⟨M, fun m hm => ?_⟩⟩
  obtain ⟨⟨t, ht, hlow⟩, n, G, hG, hup⟩ := h m hm
  refine ⟨?_, sMinus_le_sCommon m, sCommon_le_sPlus m, ?_⟩
  · have hne : {x | ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
        Nat.card G.edgeSet = m ∧ initialInterval G = x}.Nonempty := ⟨_, n, G, hG, rfl⟩
    obtain ⟨n', G', hG', ha⟩ := Nat.sInf_mem hne
    have h1 : t ≤ sMinus m := by
      unfold sMinus
      rw [← ha]
      exact le_initialInterval G' (hlow _ G' inferInstance hG')
    exact ht.trans (by exact_mod_cast h1)
  · have h1 : sPlus m ≤ maxSize G := Nat.sInf_le ⟨n, G, hG, rfl⟩
    exact le_trans (by exact_mod_cast h1) (hup _ (hasBilevelSize_maxSize G))

/-- The attainable sizes of the four-cycle are exactly `0, 1, 2, 4`. -/
theorem four_cycle_sizes (k : ℕ) :
    HasBilevelSize (SimpleGraph.cycleGraph 4) k ↔ k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 4 := by
  have h2 : HasBilevelSize (SimpleGraph.cycleGraph 4) 2 :=
    hasBilevelSize_of_two_mul_le _ (by decide) (by simp)
  have h1 : HasBilevelSize (SimpleGraph.cycleGraph 4) 1 :=
    hasBilevelSize_of_two_mul_le _ (by decide) (by simp)
  constructor
  · intro h
    have hle := h.le_card_edges
    have hE : Nat.card (SimpleGraph.cycleGraph 4).edgeSet = 4 := by
      rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]; decide
    have h3 : k ≠ 3 := fun e => four_cycle.2 (e ▸ h)
    omega
  · rintro (rfl | rfl | rfl | rfl)
    exacts [hasBilevelSize_zero _, h1, h2, four_cycle.1]

/-- `a(C₄) = 2` and `b(C₄) = 4`. -/
theorem four_cycle_invariants :
    initialInterval (SimpleGraph.cycleGraph 4) = 2 ∧
      maxSize (SimpleGraph.cycleGraph 4) = 4 := by
  constructor
  · refine le_antisymm ?_ (le_initialInterval _ fun j hj => (four_cycle_sizes j).2 (by omega))
    by_contra h
    exact four_cycle.2 (hasBilevelSize_of_le_initialInterval _ (show 3 ≤ _ by omega))
  · refine le_antisymm ?_ (le_maxSize _ four_cycle.1)
    have := (four_cycle_sizes _).1 (hasBilevelSize_maxSize (SimpleGraph.cycleGraph 4))
    omega

section Updates

variable {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (Res : Finset (Fin N))
  (L T : ℕ)

/-- One pass of the loop: update at the first pair passing the test, if there is one. -/
def stepOnce (β : Blocks (Fin N)) : Blocks (Fin N) :=
  match findPair G Res L T β with
  | none => β
  | some ij => update G Res L β ij

/-- Every update adds exactly one block. -/
theorem card_update {β : Blocks (Fin N)} (h : Inv G Res L T β) {i j : ℕ}
    (ht : test G Res L T β (i, j) = true) :
    (update G Res L β (i, j)).card = β.card + 1 := by
  classical
  have h := h.1
  unfold test at ht
  simp only [decide_eq_true_eq] at ht
  obtain ⟨-, -, hBc, hsc⟩ := ht
  obtain ⟨hSB, hSc, -⟩ := tset_spec G L hBc hsc
  set S := (newBlock G Res L β (i, j)).1 with hS
  have hS' : S = (pick G (classOf Res β i) (classOf Res β j) (i + 1))^[i + 1] ∅ := rfl
  rw [← hS'] at hSB hSc
  rw [classOf_eq_cls] at hSB
  have hroot : ∀ x ∈ S, x ∉ roots β := fun x hx =>
    ((mem_elig Res).1 (cls_subset_elig h j (hSB hx))).2
  have hne : ∀ b ∈ β, b.1.Nonempty := fun b hb =>
    card_pos.1 (by have := h.low b hb; omega)
  unfold update
  set p := newBlock G Res L β (i, j) with hp
  have hinj : Set.InjOn (fun b : Finset (Fin N) × Finset (Fin N) =>
      (b.1, b.2 \ (p.1 ∪ p.2))) β := by
    intro b hb c hc hbc
    by_contra hcon
    have h1 := (h.disj b hb c hc hcon).1
    have h2 : b.1 = c.1 := (Prod.mk.inj hbc).1
    rw [h2, disjoint_self_iff_empty] at h1
    exact (hne c hc).ne_empty h1
  have hnew : p ∉ β.image fun b => (b.1, b.2 \ (p.1 ∪ p.2)) := by
    intro hc
    obtain ⟨b, hb, hbc⟩ := mem_image.1 hc
    have h2 : b.1 = S := (Prod.mk.inj hbc).1
    obtain ⟨x, hx⟩ := hne b hb
    exact hroot x (h2 ▸ hx) (mem_roots.2 ⟨b, hb, hx⟩)
  rw [card_insert_of_notMem hnew, card_image_of_injOn hinj]

private theorem run_eq_iterate (hTL : T ^ 2 < L) (f : ℕ) (β : Blocks (Fin N))
    (h : Inv G Res L T β) :
    ∃ n, run G Res L T f β = (stepOnce G Res L T)^[n] β ∧
      (run G Res L T f β).card = β.card + n ∧
      ∀ k < n, findPair G Res L T ((stepOnce G Res L T)^[k] β) ≠ none := by
  induction f generalizing β with
  | zero => exact ⟨0, rfl, rfl, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
  | succ f ih =>
    rw [run]
    split
    · exact ⟨0, rfl, rfl, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
    · rename_i ij hs
      obtain ⟨i, j⟩ := ij
      have ht := List.find?_some hs
      have hstep : stepOnce G Res L T β = update G Res L β (i, j) := by
        unfold stepOnce; rw [hs]
      obtain ⟨n, h1, h2, h3⟩ := ih _ (update_spec G Res L T hTL h ht).1
      refine ⟨n + 1, ?_, ?_, fun k hk => ?_⟩
      · rw [Function.iterate_succ_apply, hstep, h1]
      · rw [h2, card_update G Res L T h ht]; omega
      · cases k with
        | zero => simp [hs]
        | succ k =>
          rw [Function.iterate_succ_apply, hstep]
          exact h3 k (by omega)

/-- The number of updates actually performed is the number of final blocks, so it is at most
`T N / (L - T²)`, and the loop stops because no pair passes the test, not for lack of fuel. -/
theorem finalBlocks_updates (hTL : T ^ 2 < L) :
    let n := (finalBlocks G Res L T).card
    finalBlocks G Res L T = (stepOnce G Res L T)^[n] ∅ ∧
      (L - T ^ 2) * n ≤ T * N ∧
      findPair G Res L T ((stepOnce G Res L T)^[n] ∅) = none ∧
      ∀ k < n, findPair G Res L T ((stepOnce G Res L T)^[k] ∅) ≠ none := by
  intro n
  have h0 : Inv G Res L T ∅ := by
    refine ⟨⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp,
      by simp [roots, used]⟩, by simp [total]⟩
  obtain ⟨m, h1, h2, h3⟩ := run_eq_iterate G Res L T hTL (T * N + 1) ∅ h0
  have hm : n = m := by
    change (run G Res L T (T * N + 1) ∅).card = m
    simpa using h2
  have h4 : finalBlocks G Res L T = (stepOnce G Res L T)^[n] ∅ := hm ▸ h1
  refine ⟨h4, (finalBlocks_spec G Res L T hTL).2.1, ?_, hm ▸ h3⟩
  rw [← h4]
  exact (run_spec G Res L T hTL (T * N + 1) ∅ h0 (by omega)).2

end Updates

/-- The other branch of the sparse regime: without isolated vertices and with more than `10 X b`
vertices, a star forest already gives every size up to `c X h`. -/
theorem sparse_star_forest (m N : ℕ) (hm : 0 < m) (G : SimpleGraph (Fin N))
    (hiso : ∀ v, ∃ u, G.Adj v u) (hN : 10 * √m * harmonicCeil (ceilSqrt m) < (N : ℝ))
    (k : ℕ) (hk : (k : ℝ) ≤ cst * √m * log √m) : HasBilevelSize G k := by
  have hX0 : (0 : ℝ) < √m := sqrt_pos.2 (by exact_mod_cast hm)
  have hX1 : (1 : ℝ) ≤ √m := one_le_sqrt.2 (by exact_mod_cast hm)
  have hceil : √(m : ℝ) ≤ ceilSqrt m := by
    unfold ceilSqrt
    split_ifs with hs
    · refine (sqrt_le_left (Nat.cast_nonneg _)).2 ?_
      rw [sq]; exact_mod_cast hs.ge
    · push_cast
      exact Real.real_sqrt_le_nat_sqrt_succ
  have hb : log √(m : ℝ) ≤ harmonicCeil (ceilSqrt m) := log_le_harmonicCeil hX0 hceil
  have hlog : 0 ≤ log √(m : ℝ) := log_nonneg hX1
  refine hasBilevelSize_of_two_mul_le G hiso ?_
  have h1 : cst * √m * log √m ≤ 2 * √m * harmonicCeil (ceilSqrt m) :=
    mul_le_mul (mul_le_mul_of_nonneg_right cst_bounds.2 hX0.le) hb hlog
      (mul_nonneg zero_le_two hX0.le)
  have h2 : 0 ≤ √(m : ℝ) * harmonicCeil (ceilSqrt m) := mul_nonneg hX0.le (Nat.cast_nonneg _)
  have h3 : ((2 * k : ℕ) : ℝ) ≤ (N : ℝ) := by push_cast; linarith
  rw [Fintype.card_fin]
  exact_mod_cast h3

end ErdosMoserBilevelSubgraphs
