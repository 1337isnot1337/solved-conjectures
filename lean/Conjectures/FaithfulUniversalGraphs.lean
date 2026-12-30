import Conjectures.FaithfulUniversalGraphs.LowerBound
import Conjectures.FaithfulUniversalGraphs.UpperBound

/-!
# Faithful universal graphs for graphs without a complete minor

A graph without a `K_t` minor that contains all graphs with `n` vertices and without a `K_t` minor is a faithful
universal graph. `minOrder t n` is the smallest number of vertices of such a graph.

* `theorem_one`: a graph without a `K_t` minor that contains all graphs with `n` vertices and pathwidth at most
  `t - 2` has at least `C⁻¹ (t - 2) ^ ((n - t + 1) / 2)` vertices, where `C` depends only on `t`.
* `theorem_two`: `2 ^ (c t n) ≤ minOrder t n ≤ 2 ^ (C t (log t) ^ (3 / 2) n)` for `t ≥ 4` and all large `n`.
* `theorem_two_pathwidth`: the lower bound, if only the graphs of pathwidth less than `2 t` have to be contained.
* `problem_6_3`: there is no constant `c` such that for every `t ≥ 4` there are faithful universal graphs with at
  most `2 ^ (c n)` vertices. This answers Problem 6.3 of Bastide, Esperet, Groenland, Hilaire, Rambaud and Wesolek.
-/

namespace FaithfulUniversalGraphs

open SimpleGraph TreePartitionsPathwidth

universe u

/-- `U` has no `K_t` minor and contains every graph with `n` vertices and without a `K_t` minor as a subgraph,
not necessarily induced. -/
def IsFaithfulUniversal {V : Type u} (t n : ℕ) (U : SimpleGraph V) : Prop :=
  NoMinor t U ∧ ∀ G : SimpleGraph (Fin n), NoMinor t G → G ⊑ U

/-- The number `u_t(n)`: the smallest number of vertices of a faithful universal graph. -/
noncomputable def minOrder (t n : ℕ) : ℕ :=
  sInf {N | ∃ U : SimpleGraph (Fin N), IsFaithfulUniversal t n U}

/-- The minimum in the definition of `minOrder` is attained. -/
theorem exists_minOrder {t : ℕ} (ht : 0 < t) (n : ℕ) :
    ∃ U : SimpleGraph (Fin (minOrder t n)), IsFaithfulUniversal t n U :=
  Nat.sInf_mem (s := {N | ∃ U : SimpleGraph (Fin N), IsFaithfulUniversal t n U}) ⟨_, exists_universal ht n⟩

/-- Every faithful universal graph has at least `minOrder t n` vertices. -/
theorem minOrder_le {V : Type u} [Fintype V] {t n : ℕ} {U : SimpleGraph V} (hU : IsFaithfulUniversal t n U) :
    minOrder t n ≤ Fintype.card V := by
  let i := Iso.map (Fintype.equivFin V) U
  exact Nat.sInf_le ⟨_, noMinor_of_isContained hU.1 ⟨i.symm.toCopy⟩, fun G hG => (hU.2 G hG).trans ⟨i.toCopy⟩⟩

/-- `u_t(n) ≤ n g(n)`. -/
theorem minOrder_le_numClasses {t : ℕ} (ht : 0 < t) (n : ℕ) : minOrder t n ≤ numClasses t n * n :=
  Nat.sInf_le (exists_universal ht n)

/-- The consequence of Theorem 1 for `u_t(n)`. -/
theorem minOrder_ge (t : ℕ) (ht : 4 ≤ t) : ∃ C : ℝ, 0 < C ∧ ∀ n, t ≤ n →
    C⁻¹ * ((t : ℝ) - 2) ^ (((n : ℝ) - t + 1) / 2) ≤ minOrder t n := by
  obtain ⟨C, hC, h⟩ := theorem_one.{0} t ht
  refine ⟨C, hC, fun n hn => ?_⟩
  obtain ⟨U, hU⟩ := exists_minOrder (by omega : 0 < t) n
  simpa using h n hn U hU.1 fun G hG => hU.2 G (noMinor_of_pathwidthLE (by omega) hG)

/-- **The lower bound in Theorem 2, in the stronger form.** The graph `U` without a `K_t` minor only has to contain
the graphs with `n` vertices, without a `K_t` minor and with pathwidth less than `2 t`. -/
theorem theorem_two_pathwidth : ∃ c : ℝ, 0 < c ∧ ∀ t : ℕ, 4 ≤ t → ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ {V : Type u} [Fintype V] (U : SimpleGraph V), NoMinor t U →
      (∀ G : SimpleGraph (Fin n), NoMinor t G → PathwidthLE G (2 * t - 1) → G ⊑ U) →
      (2 : ℝ) ^ (c * t * n) ≤ Fintype.card V :=
  lower_bound

/-- **Theorem 2.** -/
theorem theorem_two : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ t : ℕ, 4 ≤ t → ∃ n₀ : ℕ, ∀ n ≥ n₀,
    (2 : ℝ) ^ (c * t * n) ≤ minOrder t n ∧
      (minOrder t n : ℝ) ≤ 2 ^ (C * t * Real.logb 2 t ^ (3 / 2 : ℝ) * n) := by
  obtain ⟨c, hc, h1⟩ := theorem_two_pathwidth.{0}
  obtain ⟨C, hC, h2⟩ := numClasses_le_two_pow
  refine ⟨c, C, hc, hC, fun t ht => ?_⟩
  obtain ⟨n₀, h1⟩ := h1 t ht
  refine ⟨n₀, fun n hn => ⟨?_, ?_⟩⟩
  · obtain ⟨U, hU⟩ := exists_minOrder (by omega : 0 < t) n
    simpa using h1 n hn U hU.1 fun G hG _ => hU.2 G hG
  · refine le_trans ?_ (h2 t ht n)
    exact_mod_cast minOrder_le_numClasses (by omega) n

/-- For every constant `c` there is a `t ≥ 4` such that `u_t(n)` is larger than `2 ^ (c n)` for all large `n`. -/
theorem exists_lt_minOrder (c : ℝ) : ∃ t : ℕ, 4 ≤ t ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, (2 : ℝ) ^ (c * n) < minOrder t n := by
  obtain ⟨c₁, _, hc₁, -, h⟩ := theorem_two
  obtain ⟨m, hm⟩ := exists_nat_gt (c / c₁)
  obtain ⟨n₀, h⟩ := h (max m 4) (le_max_right _ _)
  refine ⟨max m 4, le_max_right _ _, max n₀ 1, fun n hn => ?_⟩
  refine lt_of_lt_of_le ?_ (h n ((le_max_left _ _).trans hn)).1
  refine Real.rpow_lt_rpow_of_exponent_lt (by norm_num) ?_
  have hn1 : (0 : ℝ) < n := by exact_mod_cast (le_max_right _ _).trans hn
  have h1 : (m : ℝ) ≤ (max m 4 : ℕ) := by exact_mod_cast le_max_left _ _
  refine mul_lt_mul_of_pos_right ?_ hn1
  calc c < m * c₁ := (div_lt_iff₀ hc₁).1 hm
    _ ≤ c₁ * (max m 4 : ℕ) := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left h1 hc₁.le

/-- **The answer to Problem 6.3 is no.** There is no constant `c` such that for every `t ≥ 4` and all large `n`
there is a faithful universal graph with at most `2 ^ (c n)` vertices. -/
theorem problem_6_3 : ¬ ∃ c : ℝ, ∀ t : ℕ, 4 ≤ t → ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∃ (N : ℕ) (U : SimpleGraph (Fin N)), IsFaithfulUniversal t n U ∧ (N : ℝ) ≤ 2 ^ (c * n) := by
  rintro ⟨c, hc⟩
  obtain ⟨t, ht, n₀, h⟩ := exists_lt_minOrder c
  obtain ⟨n₁, hc⟩ := hc t ht
  obtain ⟨N, U, hU, hN⟩ := hc (max n₀ n₁) (le_max_right _ _)
  have h1 := h (max n₀ n₁) (le_max_left _ _)
  have h2 : (minOrder t (max n₀ n₁) : ℝ) ≤ N := by exact_mod_cast (by simpa using minOrder_le hU)
  linarith

open SimpleGraph

/-- Problem 6.3 as in the source, for all `t ≥ 1` and all `n`: there is no absolute constant `c` with faithful
universal graphs of order at most `2 ^ (c n)`. -/
theorem problem_6_3_all : ¬ ∃ c : ℝ, ∀ t : ℕ, 1 ≤ t → ∀ n : ℕ,
    ∃ (N : ℕ) (U : SimpleGraph (Fin N)), IsFaithfulUniversal t n U ∧ (N : ℝ) ≤ 2 ^ (c * n) :=
  fun ⟨c, h⟩ => problem_6_3 ⟨c, fun t ht => ⟨0, fun n _ => h t (by omega) n⟩⟩

/-- A graph without a `K_t` minor that contains all such graphs with `n` vertices has at least `n` vertices. -/
theorem le_minOrder {t : ℕ} (ht : 2 ≤ t) (n : ℕ) : n ≤ minOrder t n := by
  obtain ⟨U, hU⟩ := exists_minOrder (by omega : 0 < t) n
  obtain ⟨f⟩ := hU.2 ⊥ (noMinor_of_no_adj ht fun _ _ h => h)
  simpa using Fintype.card_le_of_injective f f.injective

end FaithfulUniversalGraphs
