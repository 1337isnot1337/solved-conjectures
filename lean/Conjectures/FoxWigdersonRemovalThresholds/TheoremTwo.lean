import Conjectures.FoxWigdersonRemovalThresholds.LemmaSix
import Conjectures.FoxWigdersonRemovalThresholds.LemmaFour

/-!
# Which orders occur

Theorem 2 of the text: each of the five strict orders of the four thresholds that Theorem 1 allows
occurs. The base graphs are two disjoint five-cycles, with thresholds `0 < 1/5 < 1/2`, and the graph
of Lemma 6.
-/

namespace FoxWigdersonRemovalThresholds

open Finset SimpleGraph K123HomThreshold PolynomialRemovalThresholdsDense

theorem chromaticThreshold_cycleGraph_five : chromaticThreshold (cycleGraph 5) = 0 := by
  refine le_antisymm (chromaticThreshold_le le_rfl fun α hα => ?_) (chromaticThreshold_nonneg _)
  let F : Set (Fin 5) := {v | v ≠ 0 ∧ v ≠ 2}
  have hF : ∀ v, v ∈ F ↔ v ≠ 0 ∧ v ≠ 2 := fun _ => Iff.rfl
  have h := chromBounded_of_near (cycleGraph 5) 0 F (fun _ => none) ?_ ?_ ?_ hα
  · simpa using h
  · refine isAcyclic_of_edge (x := (⟨3, by simp [hF]⟩ : F)) (y := ⟨4, by simp [hF]⟩) ?_
    rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
    have hab : (cycleGraph 5).Adj a b := hab
    rw [hF] at ha hb
    simp only [Subtype.mk.injEq]
    rw [cycleGraph_adj] at hab
    revert a b
    decide
  · intro u hu v hv huv
    rw [hF] at hu hv
    rw [cycleGraph_adj] at huv
    revert u v
    decide
  · intro s _ v hv _ a b ha hb hab
    have hstep : ∀ x y : Fin 5, x ≠ 0 ∧ x ≠ 2 → y ≠ 0 ∧ y ≠ 2 → x - y = 1 ∨ y - x = 1 →
      (x = 1 ↔ y = 1) := by decide
    have hinv : ∀ x y : F, ((cycleGraph 5).induce F).Reachable x y → (x.1 = 1 ↔ y.1 = 1) := by
      rintro x y ⟨w⟩
      induction w with
      | nil => rfl
      | @cons x y z hxy _ ih =>
        exact (hstep x.1 y.1 x.2 y.2 (cycleGraph_adj.1 hxy)).trans ih
    have h1 := hinv a b hab
    congr 1
    obtain ⟨a, ha'⟩ := a
    obtain ⟨b, hb'⟩ := b
    rw [Subtype.mk.injEq]
    rw [hF] at ha' hb' hv
    rw [cycleGraph_adj] at ha hb
    clear hinv hab hstep
    dsimp only at h1 ha hb
    revert v a b
    decide

/-- The first base graph, two disjoint five-cycles. -/
theorem thresholds_two_five_cycles : (cycleGraph 5 ⊕g cycleGraph 5).chromaticNumber = 3 ∧
    chromaticThreshold (cycleGraph 5 ⊕g cycleGraph 5) = 0 ∧
      polyRemovalThreshold (cycleGraph 5 ⊕g cycleGraph 5) = 1 / 5 ∧
        linRemovalThreshold (cycleGraph 5 ⊕g cycleGraph 5) = 1 / 2 := by
  have h3 : (cycleGraph 5).chromaticNumber = 3 :=
    chromaticNumber_cycleGraph_of_odd 5 (by norm_num) (by decide)
  refine ⟨chromaticNumber_double h3, ?_, polyRemovalThreshold_eq_fifth ⟨Embedding.sumInl.toHom⟩
    ⟨⟨Sum.elim id id, fun {u v} h => ?_⟩⟩, linRemovalThreshold_double h3⟩
  · rw [chromaticThreshold_double, chromaticThreshold_cycleGraph_five]
  · rcases u with u | u <;> rcases v with v | v <;> simp only [sum_adj] at h <;> exact h

/-- Lemmas 4 and 5 together: the homomorphism threshold can be moved to any place above the
chromatic threshold while the other three thresholds are kept. -/
theorem exists_homThreshold_mem {W : Type} [Fintype W] (A : SimpleGraph W)
    (hA : A.chromaticNumber = 3) {x y : ℝ} (hx : chromaticThreshold A < x) (hxy : x < y)
    (hy : y < 1) : ∃ (W' : Type) (_ : Fintype W') (H : SimpleGraph W'),
      chromaticThreshold H = chromaticThreshold A ∧
      fwPolyRemovalThreshold H = polyRemovalThreshold A ∧
      linRemovalThreshold H = linRemovalThreshold A ∧ x ≤ homThreshold H ∧ homThreshold H ≤ y := by
  obtain ⟨s, m, -, h1, h2⟩ := (lemma_4 A hx hxy hy).exists
  have hB : (completeBipartiteGraph (Fin s) (Fin (s ^ 3))).IsBipartite := .completeBipartiteGraph _ _
  have hE : ∃ u v, A.Adj u v := by
    have h : 2 ≤ A.chromaticNumber := by rw [hA]; norm_num
    rwa [two_le_chromaticNumber_iff_ne_bot, ne_bot_iff_exists_adj] at h
  have hE' : ∃ u v, (A ⊕g completeBipartiteGraph (Fin s) (Fin (s ^ 3))).Adj u v := by
    obtain ⟨u, v, h⟩ := hE
    exact ⟨.inl u, .inl v, by simpa using h⟩
  have hE'' : ∃ u v, ((A ⊕g completeBipartiteGraph (Fin s) (Fin (s ^ 3))) ⊕g
      (⊥ : SimpleGraph (Fin m))).Adj u v := by
    obtain ⟨u, v, h⟩ := hE'
    exact ⟨.inl u, .inl v, by simpa using h⟩
  refine ⟨_, inferInstance, _, ?_, ?_, ?_, h1, h2⟩
  · rw [chromaticThreshold_sum _ (IsBipartite.bot _), chromaticThreshold_sum _ hB]
  · rw [fwPolyRemovalThreshold_eq hE'', polyRemovalThreshold_sum _ (IsBipartite.bot _) hE',
      polyRemovalThreshold_sum _ hB hE]
  · rw [linRemovalThreshold_sum _ (IsBipartite.bot _), linRemovalThreshold_sum _ hB]

/-- **Theorem 2.** Each of the five strict orders in which the chromatic threshold is below the
homomorphism threshold and the linear removal threshold, and the polynomial removal threshold is
below the linear one, occurs. -/
theorem theorem_2 :
    (∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W),
      chromaticThreshold H < homThreshold H ∧ homThreshold H < fwPolyRemovalThreshold H ∧
        fwPolyRemovalThreshold H < linRemovalThreshold H) ∧
    (∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W),
      chromaticThreshold H < fwPolyRemovalThreshold H ∧
        fwPolyRemovalThreshold H < homThreshold H ∧ homThreshold H < linRemovalThreshold H) ∧
    (∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W),
      chromaticThreshold H < fwPolyRemovalThreshold H ∧
        fwPolyRemovalThreshold H < linRemovalThreshold H ∧
          linRemovalThreshold H < homThreshold H) ∧
    (∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W),
      fwPolyRemovalThreshold H < chromaticThreshold H ∧ chromaticThreshold H < homThreshold H ∧
        homThreshold H < linRemovalThreshold H) ∧
    (∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W),
      fwPolyRemovalThreshold H < chromaticThreshold H ∧
        chromaticThreshold H < linRemovalThreshold H ∧
          linRemovalThreshold H < homThreshold H) := by
  obtain ⟨a0, a1, a2, a3⟩ := thresholds_two_five_cycles
  obtain ⟨b0, b2, b1, b3⟩ := lemma_6
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨W, i, H, h1, h2, h3, h4, h5⟩ := exists_homThreshold_mem _ a0 (x := 1 / 20) (y := 1 / 10)
      (by rw [a1]; norm_num) (by norm_num) (by norm_num)
    refine ⟨W, i, H, ?_, ?_, ?_⟩ <;> linarith
  · obtain ⟨W, i, H, h1, h2, h3, h4, h5⟩ := exists_homThreshold_mem _ a0 (x := 3 / 10) (y := 2 / 5)
      (by rw [a1]; norm_num) (by norm_num) (by norm_num)
    refine ⟨W, i, H, ?_, ?_, ?_⟩ <;> linarith
  · obtain ⟨W, i, H, h1, h2, h3, h4, h5⟩ := exists_homThreshold_mem _ a0 (x := 3 / 5) (y := 4 / 5)
      (by rw [a1]; norm_num) (by norm_num) (by norm_num)
    refine ⟨W, i, H, ?_, ?_, ?_⟩ <;> linarith
  · obtain ⟨W, i, H, h1, h2, h3, h4, h5⟩ := exists_homThreshold_mem _ b0 (x := 2 / 5) (y := 9 / 20)
      (by rw [b1]; norm_num) (by norm_num) (by norm_num)
    refine ⟨W, i, H, ?_, ?_, ?_⟩ <;> linarith
  · obtain ⟨W, i, H, h1, h2, h3, h4, h5⟩ := exists_homThreshold_mem _ b0 (x := 3 / 5) (y := 4 / 5)
      (by rw [b1]; norm_num) (by norm_num) (by norm_num)
    refine ⟨W, i, H, ?_, ?_, ?_⟩ <;> linarith

/-- The remaining order allowed by the two trivial constraints does not occur. This is a
consequence of `chromaticThreshold_le_linRemovalThreshold`. -/
theorem sixth_order_impossible {W : Type} [Fintype W] (H : SimpleGraph W) :
    ¬ (fwPolyRemovalThreshold H < linRemovalThreshold H ∧
      linRemovalThreshold H < chromaticThreshold H ∧ chromaticThreshold H < homThreshold H) :=
  fun h => (h.2.1.trans_le (chromaticThreshold_le_linRemovalThreshold H)).false

end FoxWigdersonRemovalThresholds
