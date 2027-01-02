import Conjectures.Erdos951Shapiro.Constants
import Conjectures.Erdos951Shapiro.Selberg
import Conjectures.Erdos951Shapiro.Signed
import Conjectures.Erdos951Shapiro.Box
import Conjectures.Erdos951Shapiro.FixedField
import Conjectures.Erdos951Shapiro.Main
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.NumberTheory.NumberField.Units.Regulator

/-!
# Shapiro's separated generators (Erdős 951): the totally real partial results

This module collects a partial formalization of `results/erdos-951-shapiro`.

Proved without the three conditional ingredients listed below:

* `Constants`: every rational enclosure checked by `check_uniform.py`, including
  `0.642 < cPos < 0.643`, `0.793 < cSigned < 0.794` and `0.713 < cSep < 0.715`.
* `Selberg`: the Selberg quadratic form identity over squarefree ideals, the choice of weights
  (`λ_𝒪 = 1`, `|λ_E| ≤ N E`, main form `1/G`), the resulting upper bound with relative errors
  (`selberg_upper_bound`) and the harmonic lower bound `G ≥ ∑_{N I ≤ z} 1 / N I`.
* `Signed`: separation of every product in the signed golden-ratio construction
  (`signed_products_separated`), for any family with the construction's properties.
* `Box`: separated box families are independent, positive independent families are separated,
  the degree bound `4^(d-1) ≤ X^4`, and Schinzel's unit height inequality (`schinzel_unit`).
* `FixedField`: the real quadratic regulator bound (`quadratic_unit_log_bound`), the integrals
  `I_r` (`integralI_one`, `integralI_le_chord`) and the resulting proportions below `0.675` and
  `0.588`, for the class number and regulator of a real quadratic field in
  `quadratic_field_proportions` below; for degree at least three the regulator bound `R ≥ (d a/2)^r/r!` is an explicit
  hypothesis (`higher_degree_proportions`).

Conditional:

* `Main`: the statements of the uniform extremum, and their derivation
  `uniform_extremum_of_ingredients` from `FixedFieldBounds`, `GoldenFieldBounds` and
  `FinitenessAssertion`, which rest on the prime ideal theorem, Mitsui's prime element theorem,
  lattice point counts in varying dimension and a sieve, and are not formalized.
-/

noncomputable section

namespace Erdos951Shapiro

open NumberField Real Filter Module

open scoped goldenRatio

/-- The generators of a Shapiro system grow at least linearly. -/
theorem IsShapiroSystem.natCast_lt {g : ℕ → ℝ} (hg : IsShapiroSystem g) (n : ℕ) :
    (n : ℝ) < g n := by
  induction n with
  | zero => have := hg.2.1 0; push_cast; linarith
  | succ n ih =>
    have hlt : g n < g (n + 1) := hg.1 (Nat.lt_succ_self n)
    have h := hg.2.2 (Finsupp.single (n + 1) 1) (Finsupp.single n 1) (by
      intro h
      have := DFunLike.congr_fun h n
      simp at this)
    rw [Finsupp.prod_single_index (by simp), Finsupp.prod_single_index (by simp), pow_one,
      pow_one, abs_of_pos (by linarith)] at h
    push_cast
    linarith

/-- Only finitely many generators lie below a cutoff, so `Nat.card` in `ShapiroEventual` is the
true generator count and never the junk value of an infinite type. -/
theorem IsShapiroSystem.finite_le {g : ℕ → ℝ} (hg : IsShapiroSystem g) (X : ℝ) :
    Finite {i // g i ≤ X} := by
  refine Set.Finite.to_subtype (s := {i | g i ≤ X})
    ((Set.finite_Iic ⌊X⌋₊).subset fun i hi => ?_)
  exact Nat.le_floor ((hg.natCast_lt i).le.trans hi)

/-- The elements of a golden field are the numbers `a + b φ` with `a, b` rational. -/
theorem IsGolden.mem_iff {L : Subfield ℝ} (hL : IsGolden L) (x : ℝ) :
    x ∈ L ↔ ∃ a b : ℚ, x = a + b * φ := by
  constructor
  · intro hx
    have : FiniteDimensional ℚ L := FiniteDimensional.of_finrank_pos (by rw [hL.2]; norm_num)
    have hli : LinearIndependent ℚ ![(1 : L), ⟨φ, hL.1⟩] := by
      rw [LinearIndependent.pair_iff]
      intro s t h
      have h' : (s : ℝ) + t * φ = 0 := by
        have := congrArg (fun z : L => (z : ℝ)) h
        simpa [Algebra.smul_def] using this
      have ht : t = 0 := by
        by_contra ht
        refine goldenRatio_irrational ⟨-s / t, ?_⟩
        have : (t : ℝ) ≠ 0 := by exact_mod_cast ht
        push_cast
        rw [div_eq_iff this]; linarith
      subst ht
      exact ⟨by simpa using h', rfl⟩
    have hspan := hli.span_eq_top_of_card_eq_finrank (by simp [hL.2])
    have hm : (⟨x, hx⟩ : L) ∈ Submodule.span ℚ (Set.range ![(1 : L), ⟨φ, hL.1⟩]) := by
      rw [hspan]; trivial
    rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
      Set.singleton_union, Submodule.mem_span_pair] at hm
    obtain ⟨a, b, h⟩ := hm
    refine ⟨a, b, ?_⟩
    have := congrArg (fun z : L => (z : ℝ)) h
    simpa [Algebra.smul_def] using this.symm
  · rintro ⟨a, b, rfl⟩
    exact L.add_mem (SubfieldClass.ratCast_mem L a)
      (L.mul_mem (SubfieldClass.ratCast_mem L b) hL.1)

/-- There is at most one golden field, so `GoldenUniquelyMaximal` names a single field. -/
theorem IsGolden.unique {L L' : Subfield ℝ} (hL : IsGolden L) (hL' : IsGolden L') : L = L' := by
  ext x; rw [hL.mem_iff, hL'.mem_iff]

/-- In a quadratic subfield that is not golden, `x² = x + 1` has no root. -/
theorem sq_ne_add_one_of_not_isGolden {L : Subfield ℝ} (hd : finrank ℚ L = 2)
    (hL : ¬ IsGolden L) (x : L) : x ^ 2 ≠ x + 1 := by
  intro h
  refine hL ⟨?_, hd⟩
  have hx : (x : ℝ) ^ 2 = x + 1 := by
    have := congrArg (fun z : L => (z : ℝ)) h
    simpa using this
  have h1 : φ + ψ = 1 := goldenRatio_add_goldenConj
  have h2 : φ * ψ = -1 := goldenRatio_mul_goldenConj
  have : ((x : ℝ) - φ) * (x - ψ) = 0 := by linear_combination hx - (x : ℝ) * h1 + h2
  rcases mul_eq_zero.mp this with h | h
  · rw [← sub_eq_zero.mp h]; exact x.2
  · have : φ = 1 - x := by linarith
    rw [this]; exact L.sub_mem L.one_mem x.2

/-- **Regulator of a real quadratic field.** With Mathlib's regulator, `R ≥ log (1 + √2)` in
every real quadratic field with no root of `x² = x + 1`. -/
theorem quadratic_regulator_bound {K : Type*} [Field K] [NumberField K] [IsTotallyReal K]
    (hd : finrank ℚ K = 2) (hK5 : ∀ x : K, x ^ 2 ≠ x + 1) :
    log (1 + √2) ≤ Units.regulator K := by
  classical
  have hcard : Fintype.card (InfinitePlace K) = 2 := by
    rw [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
      IsTotallyReal.nrComplexPlaces_eq_zero, add_zero, ← IsTotallyReal.finrank, hd]
  let w' : InfinitePlace K := Classical.arbitrary _
  have hc1 : Fintype.card {w : InfinitePlace K // w ≠ w'} = 1 := by
    rw [Fintype.card_subtype_compl, hcard, Fintype.card_subtype_eq]
  have hr : Units.rank K = 1 := by rw [Units.rank, hcard]
  let e : {w : InfinitePlace K // w ≠ w'} ≃ Fin (Units.rank K) :=
    Fintype.equivOfCardEq (by rw [hc1, Fintype.card_fin, hr])
  obtain ⟨_⟩ := Fintype.card_eq_one_iff_nonempty_unique.mp hc1
  have hreg := Units.regulator_eq_det K w' e
  rw [Matrix.det_unique] at hreg
  have hw : (default : {w : InfinitePlace K // w ≠ w'}).val.IsReal := IsTotallyReal.isReal _
  set v := (default : {w : InfinitePlace K // w ≠ w'})
  set u := Units.fundSystem K (e v)
  have hval : v.val ((u : 𝓞 K) : K) =
      |InfinitePlace.embedding_of_isReal hw ((u : 𝓞 K) : K)| := by
    rw [← Real.norm_eq_abs, InfinitePlace.norm_embedding_of_isReal]
  have hreg' : Units.regulator K =
      |log (|InfinitePlace.embedding_of_isReal hw ((u : 𝓞 K) : K)|)| := by
    rw [hreg, ← hval]
    rw [Matrix.of_apply, InfinitePlace.mult, ite_eq_left hw, Nat.cast_one, one_mul]
  rw [hreg']
  refine quadratic_unit_log_bound hd hK5 u _ fun h1 => ?_
  have := Units.regulator_pos K
  rw [hreg', h1, log_one, abs_zero] at this
  exact lt_irrefl _ this

/-- The two limiting proportions below `0.675` and `0.588`, for the actual class number and
regulator of a real quadratic field other than `ℚ(√5)`. -/
theorem quadratic_field_proportions {K : Type*} [Field K] [NumberField K] [IsTotallyReal K]
    (hd : finrank ℚ K = 2) (hK5 : ∀ x : K, x ^ 2 ≠ x + 1) :
    1 / 2 + integralI 1 / (classNumber K * Units.regulator K) < 0.675 ∧
      1 / 2 + integralI 1 / (2 * classNumber K * Units.regulator K) < 0.588 :=
  quadratic_proportions (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (classNumber_ne_zero K))
    (quadratic_regulator_bound hd hK5)

end Erdos951Shapiro

end
