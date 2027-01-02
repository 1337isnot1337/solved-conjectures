import Conjectures.Erdos810TypicalLatin.Exponent

/-!
# Lower bounds with high probability, assuming the intercalate count of Kwan, Sah and Sawhney

The deterministic lower bounds hold for every Latin square with few intercalates.  The notes pass
to the uniform random Latin square through Theorem 1.1 of Kwan, Sah and Sawhney
(arXiv:2106.11932): with high probability a uniform Latin square of order `n` has
`(1 + o(1)) n^2/4` intercalates.  That published theorem is not proved here; it is the explicit
hypothesis `KwanSahSawhney`.
-/

namespace Erdos810TypicalLatin

open Finset LatinSquareSymbolCoverage Real Filter Topology

/-- **Kwan–Sah–Sawhney, Theorem 1.1** (hypothesis, not proved here): for every `ε > 0`, with
probability tending to one the uniform Latin square of order `n` has
`|I(L) - n^2/4| ≤ ε n^2`. -/
def KwanSahSawhney : Prop :=
  ∀ ε : ℝ, 0 < ε →
    Tendsto (fun n : ℕ => prob n fun L => |(I L : ℝ) - (n : ℝ) ^ 2 / 4| ≤ ε * (n : ℝ) ^ 2) atTop
      (𝓝 1)

lemma prob_le_one (n : ℕ) (P : Square n → Prop) : prob n P ≤ 1 := by
  classical
  unfold prob
  rcases Nat.eq_zero_or_pos (latinSquares n).card with h0 | h0
  · simp [h0]
  rw [div_le_one (by exact_mod_cast h0)]
  exact_mod_cast Finset.card_filter_le _ _

lemma prob_mono {n : ℕ} {P Q : Square n → Prop} (h : ∀ L, IsLatin L → P L → Q L) :
    prob n P ≤ prob n Q := by
  classical
  unfold prob
  gcongr with L hL
  exact h L (mem_latinSquares.1 hL)

/-- An event implied, for all large `n`, by having at most `D n^2` intercalates with `D > 1/4`
holds with high probability. -/
theorem tendsto_prob_of_intercalates (hK : KwanSahSawhney) {D : ℝ} (hD : 1 / 4 < D)
    (P : (n : ℕ) → Square n → Prop)
    (hP : ∀ᶠ n : ℕ in atTop, ∀ L : Square n, IsLatin L → (I L : ℝ) ≤ D * (n : ℝ) ^ 2 → P n L) :
    Tendsto (fun n : ℕ => prob n (P n)) atTop (𝓝 1) := by
  have hε : 0 < D - 1 / 4 := by linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hK _ hε) tendsto_const_nhds ?_
    (Eventually.of_forall fun n => prob_le_one n _)
  filter_upwards [hP] with n hn
  refine prob_mono fun L hL hI => hn L hL ?_
  have := (abs_le.1 hI).2
  nlinarith

/-- **`LATIN-DEVIATIONS.md`, Theorem, lower bound**, assuming `KwanSahSawhney`: with probability
tending to one, `R(L) ≥ n^{7/4} exp(-10 √log n)`. -/
theorem block_lower_whp (hK : KwanSahSawhney) :
    Tendsto (fun n : ℕ => prob n fun L => (n : ℝ) ^ ((7 : ℝ) / 4) * exp (-10 * √(log n)) ≤ R L)
      atTop (𝓝 1) := by
  refine tendsto_prob_of_intercalates hK (D := 1) (by norm_num) _ ?_
  filter_upwards [block_lower_bound, eventually_ge_atTop 1] with n hn hn1 L hL hI
  refine hn L hL (hI.trans ?_)
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  rw [one_mul, show (n : ℝ) ^ 2 = (n : ℝ) ^ ((2 : ℕ) : ℝ) by rw [Real.rpow_natCast]]
  exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)

/-- **`LATIN-EXPONENT.md`, lower half of the convergence in probability**, assuming
`KwanSahSawhney`: for every `η > 0`, with probability tending to one, `R(L) ≥ n^{β - η}`. -/
theorem exponent_lower_whp (hK : KwanSahSawhney) (η : ℝ) (hη : 0 < η) :
    Tendsto (fun n : ℕ => prob n fun L => (n : ℝ) ^ (beta - η) ≤ R L) atTop (𝓝 1) :=
  tendsto_prob_of_intercalates hK (D := 1) (by norm_num) _
    (exponent_lower_bound 1 η zero_le_one hη)

/-- **`LATIN-PROFILE.md`, Theorem 1, lower bound**, assuming `KwanSahSawhney`: with probability
tending to one, `R(L) ≥ n^2 P_n / 8`. -/
theorem profile_lower_whp (hK : KwanSahSawhney) :
    Tendsto (fun n : ℕ => prob n fun L => (n : ℝ) ^ 2 * Pn n / 8 ≤ R L) atTop (𝓝 1) :=
  tendsto_prob_of_intercalates hK (D := 1) (by norm_num) _
    (Eventually.of_forall fun _ _ hL hI => profile_lower_bound hL (by simpa using hI))

end Erdos810TypicalLatin
