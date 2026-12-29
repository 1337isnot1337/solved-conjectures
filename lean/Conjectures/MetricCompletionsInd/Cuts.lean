import Conjectures.WeakSelectionsMetrizable.Example
import Mathlib.Topology.UnitInterval

/-!
# Cuts in the cube and labels

Lemma 1 and Lemma 2 of `results/metric-completions-ind/PROOF.md`. The cuts of the line and the
diagonal argument for the labels are reused from `Conjectures/WeakSelectionsMetrizable`.
-/

open Set Topology

namespace MetricCompletionsInd

universe u

/-- The cube `I^n`, `I = [0,1]`. -/
abbrev Cube (n : ℕ) : Type := Fin n → unitInterval

/-- **Lemma 1.** There are `2n` sequences of open subsets of `I^n` such that the boundary of an
earlier set of a sequence misses the closure of every later set of this sequence, and such that any
two points `x ≠ y` are distinguished by a relatively clopen subset `W` of one of the sets. -/
theorem lemma_1 (n : ℕ) : ∃ U : Fin (2 * n) → ℕ → Set (Cube n), (∀ k i, IsOpen (U k i)) ∧
    (∀ k j i, j < i → closure (U k i) ∩ frontier (U k j) = ∅) ∧
    ∀ x y, x ≠ y → ∃ k i, ∃ W ⊆ U k i, IsOpen W ∧ closure W ∩ U k i ⊆ W ∧ x ∈ W ∧
      y ∉ closure W := by
  obtain ⟨V, hV, -, -, hcut, hsep⟩ := WeakSelectionsMetrizable.exists_cuts
  let pr : Fin n → Cube n → ℝ := fun l x => x l
  have hpr : ∀ l, Continuous (pr l) := fun l => continuous_subtype_val.comp (continuous_apply l)
  let U' : Fin 2 × Fin n → ℕ → Set (Cube n) := fun p i => pr p.2 ⁻¹' V (decide (p.1 = 0)) i
  have key : ∀ x y : Cube n, x ≠ y → ∃ p i, ∃ W ⊆ U' p i, IsOpen W ∧ closure W ∩ U' p i ⊆ W ∧
      x ∈ W ∧ y ∉ closure W := by
    intro x y hxy
    obtain ⟨l, hl⟩ := Function.ne_iff.1 hxy
    have hl' : pr l x ≠ pr l y := fun h => hl (Subtype.ext h)
    have hbool : ∀ b : Bool, ∃ c : Fin 2, decide (c = 0) = b := by decide
    rcases lt_or_gt_of_ne hl' with h | h
    · obtain ⟨i, h1, h2⟩ := hsep _ _ h
      obtain ⟨b, hb⟩ := h2 (pr l x)
      obtain ⟨r, hr, hrU⟩ := h1 b
      obtain ⟨c, rfl⟩ := hbool b
      have hcl : closure (U' (c, l) i ∩ {z | pr l z < r}) ⊆ {z | pr l z ≤ r} :=
        closure_minimal (fun z hz => le_of_lt (mem_ofPred.1 hz.2))
          (isClosed_le (hpr l) continuous_const)
      refine ⟨(c, l), i, U' (c, l) i ∩ {z | pr l z < r}, inter_subset_left,
        ((hV _ i).preimage (hpr l)).inter (isOpen_lt (hpr l) continuous_const), ?_, ⟨hb, hr.1⟩,
        fun hy => not_lt.2 (mem_ofPred.1 (hcl hy)) hr.2⟩
      rintro z ⟨hz, hzU⟩
      refine ⟨hzU, lt_of_le_of_ne (mem_ofPred.1 (hcl hz)) fun e => hrU ?_⟩
      rw [← e]; exact hzU
    · obtain ⟨i, h1, h2⟩ := hsep _ _ h
      obtain ⟨b, hb⟩ := h2 (pr l x)
      obtain ⟨r, hr, hrU⟩ := h1 b
      obtain ⟨c, rfl⟩ := hbool b
      have hcl : closure (U' (c, l) i ∩ {z | r < pr l z}) ⊆ {z | r ≤ pr l z} :=
        closure_minimal (fun z hz => le_of_lt (mem_ofPred.1 hz.2))
          (isClosed_le continuous_const (hpr l))
      refine ⟨(c, l), i, U' (c, l) i ∩ {z | r < pr l z}, inter_subset_left,
        ((hV _ i).preimage (hpr l)).inter (isOpen_lt continuous_const (hpr l)), ?_, ⟨hb, hr.2⟩,
        fun hy => not_lt.2 (mem_ofPred.1 (hcl hy)) hr.1⟩
      rintro z ⟨hz, hzU⟩
      refine ⟨hzU, lt_of_le_of_ne (mem_ofPred.1 (hcl hz)) fun e => hrU ?_⟩
      rw [e]; exact hzU
  refine ⟨fun k => U' (finProdFinEquiv.symm k), fun k i => (hV _ i).preimage (hpr _), ?_, ?_⟩
  · intro k j i hji
    refine eq_empty_of_forall_notMem fun x hx => ?_
    exact (hcut _ j i hji).le_bot ⟨(hpr _).closure_preimage_subset _ hx.1,
      (hpr _).frontier_preimage_subset _ hx.2⟩
  · intro x y hxy
    obtain ⟨p, i, h⟩ := key x y hxy
    exact ⟨finProdFinEquiv p, i, by simpa using h⟩

/-- **Lemma 2.** For a nonempty set `P` there are a discrete space `D` and a subset `B` of
`C = D^ℕ`, neither empty nor all of `C`, such that for every family `(R p)` of closed subsets of
`C × C^ℕ` without points over `B` there is `c ∉ B` over which no `R p` has a point. -/
theorem lemma_2 (P : Type u) [Nonempty P] : ∃ (D : Type u) (_ : TopologicalSpace D)
    (_ : DiscreteTopology D) (B : Set (ℕ → D)), B.Nonempty ∧ B ≠ univ ∧
      ∀ R : P → Set ((ℕ → D) × (ℕ → ℕ → D)), (∀ p, IsClosed (R p)) →
        (∀ p, ∀ q ∈ R p, q.1 ∉ B) → ∃ c, c ∉ B ∧ ∀ p t, (c, t) ∉ R p := by
  obtain ⟨D, tD, dD, B, hB⟩ := WeakSelectionsMetrizable.exists_labels P
  have key : ∀ R : P → Set ((ℕ → D) × (ℕ → ℕ → D)), (∀ p, IsClosed (R p)) →
        (∀ p, ∀ q ∈ R p, q.1 ∉ B 0) → ∃ c, c ∉ B 0 ∧ ∀ p t, (c, t) ∉ R p := by
    intro R hR hRB
    let f : (ℕ → ℕ → D) → (ℕ → D) × (ℕ → ℕ → D) := fun b => (b 0, fun j => b (j + 1))
    have hf : Continuous f := by fun_prop
    obtain ⟨c, hc, h⟩ := hB 0 (fun p => f ⁻¹' R p) (fun p => (hR p).preimage hf)
      fun p b hb => hRB p _ hb
    refine ⟨c, hc, fun p t ht => h p (fun j => Nat.casesOn j c t) ?_ rfl⟩
    exact ht
  refine ⟨D, tD, dD, B 0, ?_, ?_, key⟩
  · by_contra hn
    rw [not_nonempty_iff_eq_empty] at hn
    obtain ⟨c, -, h⟩ := key (fun _ => univ) (fun _ => isClosed_univ) fun p q _ => by simp [hn]
    exact h (Classical.arbitrary P) (fun _ => c) (mem_univ _)
  · intro hn
    obtain ⟨c, hc, -⟩ := key (fun _ => ∅) (fun _ => isClosed_empty) (by simp)
    exact hc (hn ▸ mem_univ c)

end MetricCompletionsInd
