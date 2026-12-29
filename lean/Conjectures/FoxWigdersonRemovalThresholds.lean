import Conjectures.FoxWigdersonRemovalThresholds.Spectrum
import Conjectures.FoxWigdersonRemovalThresholds.TheoremTwo

/-!
# Orders of removal thresholds and values of the linear removal threshold

This is a formalization of the texts `PROOF.md` ("the text" or "the first text") and `SPECTRUM.md`
("the second text") in `results/fox-wigderson-removal-thresholds`. The thresholds of Fox and
Wigderson are defined in `Defs`. The main results about their orders are

* `chromaticThreshold_le_linRemovalThreshold` (in `TheoremOne`): the chromatic threshold of every
  graph is at most its linear removal threshold, and `sixth_order_impossible` (in `TheoremTwo`);
* `le_linRemovalThreshold_of_not_near` (in `LowerBounds`): Proposition 3;
* `theorem_2` (in `TheoremTwo`): the five other strict orders of the four thresholds occur.

For `r ≥ 4` the main results about the values of the linear removal threshold, in `Spectrum`, are

* `spectrum_theorem_1`: the graphs `H_i` have chromatic number `r`, a critical edge and linear removal
  thresholds that are greater than `(2 r - 5)/(2 r - 3)` and tend to this number;
* `infinite_linSpectrum`, `accPt_linSpectrum`: infinitely many values occur for chromatic number `r`,
  and `(2 r - 5)/(2 r - 3)` is an accumulation point;
* `spectrum_theorem_9`: the linear removal threshold can increase when passing to a subgraph.

The parts of the cited published theorems that the proofs need are proved here. In particular `CliqueEdges` contains the lemma of Fox and Wigderson on heavy edges, `LemmaSeven` the
theorem of Goddard and Lyle, and `Luczak` the theorem of Łuczak.
-/

namespace FoxWigdersonRemovalThresholds

open SimpleGraph K123HomThreshold PolynomialRemovalThresholdsDense

/-- The first trivial constraint: the chromatic threshold is at most the homomorphism threshold. -/
theorem chromaticThreshold_le_homThreshold {W : Type} [Nonempty W] (H : SimpleGraph W) :
    chromaticThreshold H ≤ homThreshold H := by
  refine le_csInf (homSet_nonempty H) fun α hα => csInf_le ⟨0, fun _ h => h.1⟩ ⟨hα.1, ?_⟩
  obtain ⟨-, X, _, F, -, h⟩ := hα
  classical
  refine ⟨Fintype.card X, fun V _ G _ hG hd => ?_⟩
  obtain ⟨f⟩ := h V G hG hd
  exact F.colorable_of_fintype.of_hom f

/-- The second trivial constraint: the polynomial removal threshold is at most the linear one. -/
theorem fwPolyRemovalThreshold_le_linRemovalThreshold {W : Type*} [Fintype W] (H : SimpleGraph W) :
    fwPolyRemovalThreshold H ≤ linRemovalThreshold H := by
  refine csInf_le_csInf ⟨0, fun _ h => h.1⟩ ⟨1, one_mem_linRemovalSet H⟩ fun γ hγ => ?_
  rw [mem_linRemovalSet_iff] at hγ
  obtain ⟨h0, h1, c, hc, h⟩ := hγ
  rw [mem_fwPolyRemovalSet_iff]
  exact ⟨h0, h1, hasRate_poly hc one_pos (by simpa using h)⟩

/-- **Lemma 5** for the polynomial removal threshold as defined by Fox and Wigderson. -/
theorem fwPolyRemovalThreshold_sum {W₁ W₂ : Type} [Fintype W₁] [Fintype W₂] (A : SimpleGraph W₁)
    (B : SimpleGraph W₂) (hA : A.chromaticNumber = 3) (hB : B.IsBipartite) :
    fwPolyRemovalThreshold (A ⊕g B) = fwPolyRemovalThreshold A := by
  have hE : ∃ u v, A.Adj u v := by
    have h : 2 ≤ A.chromaticNumber := by rw [hA]; norm_num
    rwa [two_le_chromaticNumber_iff_ne_bot, ne_bot_iff_exists_adj] at h
  obtain ⟨u, v, h⟩ := hE
  rw [fwPolyRemovalThreshold_eq ⟨.inl u, .inl v, by simpa using h⟩,
    fwPolyRemovalThreshold_eq ⟨u, v, h⟩, (lemma_5 A B hA hB).2.1]

/-- **Lemma 6** for the polynomial removal threshold as defined by Fox and Wigderson. -/
theorem fwPolyRemovalThreshold_pathStars :
    fwPolyRemovalThreshold (pathStars ⊕g pathStars) = 1 / 5 := by
  have h : pathStars.Adj (.inl 0) (.inl 1) := Or.inl rfl
  rw [fwPolyRemovalThreshold_eq ⟨.inl (.inl 0), .inl (.inl 1), by simpa using h⟩, lemma_6.2.1]

/-- The two trivial constraints and Theorem 1 together: every graph with a vertex satisfies these
three inequalities. By `theorem_2` they are the only restrictions on the strict orders. -/
theorem threshold_constraints {W : Type} [Fintype W] [Nonempty W] (H : SimpleGraph W) :
    chromaticThreshold H ≤ homThreshold H ∧ fwPolyRemovalThreshold H ≤ linRemovalThreshold H ∧
      chromaticThreshold H ≤ linRemovalThreshold H :=
  ⟨chromaticThreshold_le_homThreshold H, fwPolyRemovalThreshold_le_linRemovalThreshold H,
    chromaticThreshold_le_linRemovalThreshold H⟩

end FoxWigdersonRemovalThresholds
