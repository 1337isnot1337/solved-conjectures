import Conjectures.RandomMonomialLefschetz.CorollaryTwo
import Conjectures.RandomMonomialLefschetz.ConstantP
import Conjectures.RandomMonomialLefschetz.Thresholds

/-!
# When random monomial algebras have the weak Lefschetz property

This module collects the formal proof of the results in `results/random-monomial-lefschetz`.

First model (`prob₁`), in which every nonconstant monomial of degree at most `D` is a relation with
probability `p`:

* `theorem_1`: the weak Lefschetz property has probability tending to `0` if `p → 0` and
  `p D^n → ∞`;
* `conjecture_3_9`: the case `p = 1 / D^2` with the added powers `x_i^D`;
* `corollary_2` and `corollary_2_limit_one`: the exact range in characteristic zero;
* `lemma_7`, `lemma_8` and `theorem_3`: three variables, where the probability that the Hilbert
  function is unimodal tends to `0`;
* `krullDim_zero_not_unimodal` and `constant_p_not_unimodal`: algebras of Krull dimension zero.

Second model (`prob₂`), the random level algebras:

* `theorem_4_part_1`, `theorem_4_part_2` and `theorem_4_part_3`;
* `corollary_5_part_1`, `corollary_5_part_1_optimal`, `corollary_5_part_2` and `corollary_5_part_3`
  on lower and upper thresholds, and `question_5_4_i`.

The deterministic criterion is `not_hasWLP` (Lemma 6). The theorem of Stanley and Watanabe that
monomial complete intersections have the weak Lefschetz property in characteristic zero is proved in
`hasWLP_of_box`. No result is assumed as a hypothesis.
-/

namespace RandomMonomialLefschetz

open Filter Topology

/-- A sequence is unimodal in the sense of `IsUnimodal` if and only if it is monotone, or it
increases up to some place and decreases from there on. -/
theorem isUnimodal_iff (h : ℕ → ℕ) :
    IsUnimodal h ↔ Monotone h ∨ HollebenSkeletonQuestions.Unimodal h := by
  classical
  constructor
  · intro H
    by_cases hf : ∃ i, h (i + 1) < h i
    · right
      refine ⟨Nat.find hf, ?_, ?_⟩
      · refine monotoneOn_of_le_succ Set.ordConnected_Iic fun a _ _ ha => ?_
        exact not_lt.mp (Nat.find_min hf (Nat.lt_of_succ_le ha))
      · refine antitoneOn_of_succ_le Set.ordConnected_Ici fun a _ ha _ => ?_
        exact H _ a ha (Nat.find_spec hf)
    · push Not at hf
      exact .inl (monotone_nat_of_le_succ hf)
  · rintro (hm | ⟨k, h1, h2⟩) i j hij hi
    · exact absurd (hm (Nat.le_succ i)) (not_le.mpr hi)
    · have hk : k ≤ i := by
        by_contra hk
        exact absurd (h1 (Set.mem_Iic.mpr (by omega)) (Set.mem_Iic.mpr (by omega)) (Nat.le_succ i))
          (not_le.mpr hi)
      exact h2 (Set.mem_Ici.mpr (by omega)) (Set.mem_Ici.mpr (by omega)) (Nat.le_succ j)

/-- The probability of having no loss in degree `d` is at least the constant of Lemma 7, stated with
the measure of the first model. -/
theorem lossConst_le_prob₁ {p : unitInterval} (hp : 0 < (p : ℝ)) (hp2 : (p : ℝ) ≤ 1 / 2) {d D : ℕ}
    (hd : 16 ≤ d) (hpd : (p : ℝ) * d ^ 2 ≤ 1) (hdD : d + 1 ≤ D) :
    lossConst ≤ prob₁ 3 D p fun B => ¬ HasLoss B d := by
  obtain ⟨G, -, h1, h2⟩ := lemma_7 hp hp2 hd hpd hdD
  rw [prob₁_eq]
  exact h1.trans (Pr_mono p.2.1 p.2.2 fun B _ hB => h2 B hB)

/-- Theorem 1 with the added powers `x_i^(e D)`, where `e D ≥ D`. The choices `e D = D` and
`e D = D + 1` are the two families of Artinian algebras in the paper. -/
theorem theorem_1_purePowers {n : ℕ} (K : Type*) [Field K] (hn : 3 ≤ n) {l : Filter ℕ}
    {p : ℕ → unitInterval} (hp : Tendsto (fun D => (p D : ℝ)) l (𝓝 0))
    (hpD : Tendsto (fun D => (p D : ℝ) * (D : ℝ) ^ n) l atTop) {e : ℕ → ℕ} (he : ∀ D, D ≤ e D) :
    Tendsto (fun D => prob₁ n D (p D) fun B => HasWLP (monIdeal K B ⊔ purePowers n K (e D)))
      l (𝓝 0) := by
  simp only [purePowers_eq]
  refine theorem_1 K hn hp hpD ?_
  rintro D _ ⟨i, rfl⟩
  simpa using he D

end RandomMonomialLefschetz
