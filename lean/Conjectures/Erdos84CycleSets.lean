import Conjectures.Erdos84CycleSets.Encoding
import Conjectures.Erdos84CycleSets.LowerBound
import Conjectures.Erdos84CycleSets.Power
import Conjectures.Erdos84CycleSets.Weight
import Conjectures.Erdos84CycleSets.WeightSharp

/-!
# The number of sets of cycle lengths (Erdős 84)

Formalization of `results/erdos-84-cycle-sets`. Let `f(n) = numSpectra n` be the number of sets that
occur as the set of cycle lengths of a simple graph on `n` vertices. The modules prove the following
without assumptions.

* `power_saving`: `f(n) ≤ 2 ^ (n - n ^ θ)` for every `θ < 1 / α` and all large `n`, where `α` is the
  root of `x³ - 4 x + 2` in `(1, 2)`. `power_saving_explicit` is the case `θ = 0.5969`.
* `sqrt_saving`: `f(n) ≤ 2 ^ (n - η √n)` for every `η` and all large `n`.
* `lower_bound`: `2 ^ (n / 2) ≤ f(n)` for even `n ≥ 4`.
* `support_lemma` and `thinning_lemma`: the two graph-theoretic steps of the power bound.
* `few_rich` and `katz_tao`: the count of rich lengths and the projection theorem behind it.
* `cut_lemma` and `encoding_bound`: the counts of sets of links across one cut and along a rim.
* `weighted_cover` and `weighted_cover_sharp`: the covering family for Hamiltonian graphs with
  `n + p` edges, and the optimality of its exponent.
-/

set_option linter.style.header false

namespace Erdos84CycleSets

open Filter Topology SimpleGraph

/-- The first question of Erdős and Faudree: `f(n) = o(2 ^ n)`. -/
theorem tendsto_numSpectra_div :
    Tendsto (fun n : ℕ => (numSpectra n : ℝ) / 2 ^ n) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => (2 : ℝ) ^ (-√(n : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_atBot_of_base_gt_one 2 (by norm_num)).comp
      (tendsto_neg_atTop_atBot.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
  refine squeeze_zero' (.of_forall fun n => by positivity) ?_ h1
  filter_upwards [sqrt_saving 1] with n hn
  rw [div_le_iff₀ (by positivity), ← Real.rpow_natCast, ← Real.rpow_add (by norm_num)]
  exact hn.trans_eq (by congr 1; ring)

/-- A graph on at most two vertices has no cycle, so there is one cycle set. -/
theorem numSpectra_of_lt_three {n : ℕ} (hn : n < 3) : numSpectra n = 1 := by
  have h : ∀ G : SimpleGraph (Fin n), cycleLengths G = ∅ := fun G =>
    Set.eq_empty_of_forall_notMem fun k hk => by
      have := cycleLengths_subset_Icc G hk
      rw [Set.mem_Icc] at this; omega
  rw [numSpectra, show (cycleLengths : SimpleGraph (Fin n) → Set ℕ) = fun _ => ∅ from funext h,
    Set.range_const, Set.ncard_singleton]

/-- On three vertices the cycle sets are `∅` and `{3}`. -/
theorem numSpectra_three : numSpectra 3 = 2 := by
  have h3 : 3 ∈ cycleLengths (⊤ : SimpleGraph (Fin 3)) := by
    refine ⟨0, .cons (v := 1) (by simp) (.cons (v := 2) (by simp) (.cons (v := 0) (by simp) .nil)),
      ?_, rfl⟩
    rw [Walk.isCycle_def]
    refine ⟨?_, by simp, by simp⟩
    rw [Walk.isTrail_def]
    simp
  have h0 : cycleLengths (⊥ : SimpleGraph (Fin 3)) = ∅ :=
    Set.eq_empty_of_forall_notMem fun k ⟨v, p, hp, _⟩ => by
      cases p with
      | nil => exact hp.ne_nil rfl
      | cons h _ => exact h
  have hr : Set.range (cycleLengths : SimpleGraph (Fin 3) → Set ℕ) = {∅, {3}} := by
    ext A
    constructor
    · rintro ⟨G, rfl⟩
      have h := cycleLengths_subset_Icc G
      rw [Set.Icc_self] at h
      exact Set.subset_singleton_iff_eq.1 h
    · rintro (rfl | rfl)
      · exact ⟨⊥, h0⟩
      · refine ⟨⊤, ?_⟩
        have h := cycleLengths_subset_Icc (⊤ : SimpleGraph (Fin 3))
        rw [Set.Icc_self] at h
        exact h.antisymm (Set.singleton_subset_iff.2 h3)
  rw [numSpectra, hr, Set.ncard_pair (Set.singleton_ne_empty 3).symm]

end Erdos84CycleSets
