import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# The cost of a lacunary family of forbidden distances

This part of the planar estimate takes two bounds on a kernel as hypotheses.
The negative terms occur after the first scaled distance exceeding one. Their
total size is bounded independently of the length of the family.
-/

namespace BukhIndependentDistances

open Finset Filter Topology

/-! ## 1. Planar Bessel-decay cost bound (`planar.md` §2) -/

/-- Geometric series bound `∑_{i < n} (1/2)^i ≤ 2`. -/
lemma geom_sum_half_le_two (n : ℕ) : ∑ i ∈ Finset.range n, ((1 / 2 : ℝ) ^ i) ≤ 2 := by
  have h := geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1) n
  rw [h]
  have hpow : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n := by positivity
  rw [div_le_iff_of_neg (by norm_num)]
  linarith only [hpow]

/-- A `4`-lacunary positive sequence satisfies `4^(j - i) * d i ≤ d j` for `i ≤ j`. -/
lemma lacunary_pow_le {k : ℕ} (d : Fin k → ℝ)
    (hstep : ∀ (i : ℕ) (h : i + 1 < k), 4 * d ⟨i, Nat.lt_of_succ_lt h⟩ ≤ d ⟨i + 1, h⟩)
    (i j : Fin k) (hij : (i : ℕ) ≤ j) :
    (4 : ℝ) ^ ((j : ℕ) - i) * d i ≤ d j := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hij
  have hm' : (j : ℕ) - (i : ℕ) = m := by omega
  rw [hm']
  clear hij hm'
  induction m generalizing j with
  | zero =>
    have : j = i := Fin.ext (by omega)
    subst this
    simp
  | succ m ih =>
    have hj1 : (i : ℕ) + m < k := by omega
    have hstep' := hstep ((i : ℕ) + m) (by omega)
    have hih := ih ⟨(i : ℕ) + m, hj1⟩ rfl
    have hj_eq : (⟨(i : ℕ) + m + 1, by omega⟩ : Fin k) = j := Fin.ext (by change (i : ℕ) + m + 1 = (j : ℕ); omega)
    rw [hj_eq] at hstep'
    calc (4 : ℝ) ^ (m + 1) * d i = 4 * ((4 : ℝ) ^ m * d i) := by ring
      _ ≤ 4 * d ⟨(i : ℕ) + m, hj1⟩ := by linarith
      _ ≤ d j := hstep'

/-- **Bessel-decay cost bound (`planar.md` §2).**
If `J : ℝ → ℝ` is nonnegative on `[0, 1]` and satisfies `J t ≥ -3 / √t` for `t > 1`, then for
every `4`-lacunary sequence `0 < d 0 < ... < d (k-1)` and every `r > 0`,
`∑ i, J (d i * r) ≥ -6`. -/
theorem bessel_cost_bound {k : ℕ} (J : ℝ → ℝ)
    (hJ0 : ∀ t, 0 ≤ t → t ≤ 1 → 0 ≤ J t)
    (hJ1 : ∀ t, 1 < t → -3 / Real.sqrt t ≤ J t)
    (d : Fin k → ℝ) (hdpos : ∀ i, 0 < d i)
    (hstep : ∀ (i : ℕ) (h : i + 1 < k), 4 * d ⟨i, Nat.lt_of_succ_lt h⟩ ≤ d ⟨i + 1, h⟩)
    (r : ℝ) (hr : 0 < r) :
    -6 ≤ ∑ i : Fin k, J (d i * r) := by
  classical
  set S : Finset (Fin k) := Finset.univ.filter (fun i => 1 < d i * r)
  have hnonneg : ∀ i ∈ Finset.univ \ S, 0 ≤ J (d i * r) := by
    intro i hi
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, S, Finset.mem_filter, not_lt] at hi
    exact hJ0 _ (mul_nonneg (hdpos i).le hr.le) hi
  have hsplit : ∑ i : Fin k, J (d i * r) =
      (∑ i ∈ S, J (d i * r)) + ∑ i ∈ Finset.univ \ S, J (d i * r) := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ S)]
  have htail : 0 ≤ ∑ i ∈ Finset.univ \ S, J (d i * r) := Finset.sum_nonneg hnonneg
  suffices hS : -6 ≤ ∑ i ∈ S, J (d i * r) by linarith
  by_cases hne : S.Nonempty
  · set i0 : Fin k := S.min' hne
    have hi0S : i0 ∈ S := Finset.min'_mem S hne
    have hi0_gt : 1 < d i0 * r := (Finset.mem_filter.1 hi0S).2
    have hterm : ∀ i ∈ S, -3 * ((1 / 2 : ℝ) ^ ((i : ℕ) - (i0 : ℕ))) ≤ J (d i * r) := by
      intro i hi
      have hi_gt : 1 < d i * r := (Finset.mem_filter.1 hi).2
      have hle : i0 ≤ i := Finset.min'_le S i hi
      have hpow : (4 : ℝ) ^ ((i : ℕ) - (i0 : ℕ)) ≤ d i * r := by
        have h1 := lacunary_pow_le d hstep i0 i hle
        have h2 : (4 : ℝ) ^ ((i : ℕ) - (i0 : ℕ)) * (d i0 * r) ≤ d i * r := by
          have := mul_le_mul_of_nonneg_right h1 hr.le
          linarith
        have h4pos : (0 : ℝ) < (4 : ℝ) ^ ((i : ℕ) - (i0 : ℕ)) := by positivity
        nlinarith
      have hsqrt_ge : (2 : ℝ) ^ ((i : ℕ) - (i0 : ℕ)) ≤ Real.sqrt (d i * r) := by
        have h4eq : (4 : ℝ) ^ ((i : ℕ) - (i0 : ℕ)) = ((2 : ℝ) ^ ((i : ℕ) - (i0 : ℕ))) ^ 2 := by
          rw [← pow_mul, mul_comm, pow_mul]; norm_num
        rw [h4eq] at hpow
        exact (Real.le_sqrt (by positivity) (by positivity)).2 hpow
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ ((i : ℕ) - (i0 : ℕ)) := by positivity
      have hdiv : 3 / Real.sqrt (d i * r) ≤ 3 / (2 : ℝ) ^ ((i : ℕ) - (i0 : ℕ)) :=
        div_le_div_of_nonneg_left (by norm_num) h2pos hsqrt_ge
      have hrew : -3 * ((1 / 2 : ℝ) ^ ((i : ℕ) - (i0 : ℕ))) =
          -(3 / (2 : ℝ) ^ ((i : ℕ) - (i0 : ℕ))) := by
        rw [one_div, inv_pow]; ring
      have hJ := hJ1 (d i * r) hi_gt
      rw [hrew]
      rw [neg_div] at hJ
      exact (neg_le_neg hdiv).trans hJ
    have hsum1 : ∑ i ∈ S, (-3 * ((1 / 2 : ℝ) ^ ((i : ℕ) - (i0 : ℕ)))) ≤ ∑ i ∈ S, J (d i * r) :=
      Finset.sum_le_sum hterm
    have hsum2 : ∑ i ∈ S, ((1 / 2 : ℝ) ^ ((i : ℕ) - (i0 : ℕ))) ≤
        ∑ m ∈ Finset.range k, ((1 / 2 : ℝ) ^ m) := by
      let f : Fin k → ℕ := fun i => i.val - i0.val
      have hinj : Set.InjOn f (S : Set (Fin k)) := by
        intro a ha b hb h
        have h₁ : i0 ≤ a := min'_le S _ ha
        have h₂ : i0 ≤ b := min'_le S _ hb
        unfold f at h
        exact Fin.ext (by omega)
      have ht : S.image f ⊆ range k := by
        intro n hn
        obtain ⟨i, _, rfl⟩ := mem_image.mp hn
        exact mem_range.mpr ((Nat.sub_le i.val i0.val).trans_lt i.isLt)
      have h := sum_le_sum_of_subset_of_nonneg (f := fun m : ℕ => (1 / 2 : ℝ) ^ m)
        ht (by intros; positivity)
      rw [sum_image hinj] at h
      exact h
    rw [← Finset.mul_sum] at hsum1
    linarith [geom_sum_half_le_two k]
  · rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.sum_empty]
    norm_num

/-- The atom at zero has mass at least the reciprocal of the number of colors.
Combining that with the integrated cost bound gives the linear lower bound. -/
theorem planar_color_bound_algebraic {k : ℕ} {p q : ℝ} (hq : 0 < q)
    (hp : 1 / q ≤ p) (hcost : k * p - 6 * (1 - p) ≤ 0) :
    1 + k / 6 ≤ q := by
  have hl := mul_le_mul_of_nonneg_left hp (show 0 ≤ (k : ℝ) + 6 by positivity)
  have ht : ((k : ℝ) + 6) / q ≤ 6 := by
    rw [← mul_one_div]
    linarith
  linarith [(div_le_iff₀ hq).mp ht]

end BukhIndependentDistances
