import Conjectures.YanPengSparsePerfection.Basic

/-!
# Independent sampling of a finite set (finite expectations)
-/

open Finset

set_option linter.unusedSectionVars false

namespace YanPengSparsePerfection

variable {V : Type*} [DecidableEq V]

/-- Probability of sampling exactly `Q` from `L` with independent inclusion probabilities `p`. -/
noncomputable def ωt (L : Finset V) (p : V → ℝ) (Q : Finset V) : ℝ :=
  (∏ i ∈ Q, p i) * ∏ i ∈ L \ Q, (1 - p i)

theorem ωt_nonneg {L : Finset V} {p : V → ℝ} (hp0 : ∀ i ∈ L, 0 ≤ p i) (hp1 : ∀ i ∈ L, p i ≤ 1)
    {Q : Finset V} (hQ : Q ⊆ L) : 0 ≤ ωt L p Q :=
  mul_nonneg (prod_nonneg fun i hi => hp0 i (hQ hi))
    (prod_nonneg fun i hi => by linarith [hp1 i (mem_sdiff.1 hi).1])

theorem sum_ωt_subset (L : Finset V) (p : V → ℝ) {S : Finset V} (hS : S ⊆ L) :
    ∑ Q ∈ L.powerset, (if S ⊆ Q then ωt L p Q else 0) = ∏ i ∈ S, p i := by
  set g : V → ℝ := fun i => if i ∈ S then 0 else 1 - p i with hg
  have h1 : ∀ Q ∈ L.powerset, (if S ⊆ Q then ωt L p Q else 0) =
      (∏ i ∈ Q, p i) * ∏ i ∈ L \ Q, g i := by
    intro Q hQ
    by_cases hSQ : S ⊆ Q
    · rw [iteT hSQ, ωt]
      congr 1
      refine prod_congr rfl fun i hi => ?_
      have : i ∉ S := fun h => (mem_sdiff.1 hi).2 (hSQ h)
      simp [hg, this]
    · rw [iteF hSQ]
      obtain ⟨i, hiS, hiQ⟩ := not_subset.1 hSQ
      have hi : i ∈ L \ Q := mem_sdiff.2 ⟨hS hiS, hiQ⟩
      rw [prod_eq_zero hi (by simp [hg, hiS]), mul_zero]
  rw [sum_congr rfl h1, ← prod_add, ← prod_sdiff hS]
  have h2 : ∏ i ∈ L \ S, (p i + g i) = 1 :=
    prod_eq_one fun i hi => by simp [hg, (mem_sdiff.1 hi).2]
  have h3 : ∏ i ∈ S, (p i + g i) = ∏ i ∈ S, p i := prod_congr rfl fun i hi => by simp [hg, hi]
  rw [h2, h3, one_mul]

theorem sum_ωt (L : Finset V) (p : V → ℝ) : ∑ Q ∈ L.powerset, ωt L p Q = 1 := by
  have := sum_ωt_subset L p (empty_subset L)
  simpa using this

theorem sum_ωt_card (L : Finset V) (p : V → ℝ) :
    ∑ Q ∈ L.powerset, ωt L p Q * (Q.card : ℝ) = ∑ i ∈ L, p i := by
  have h1 : ∀ Q ∈ L.powerset, ωt L p Q * (Q.card : ℝ) =
      ∑ i ∈ L, (if {i} ⊆ Q then ωt L p Q else 0) := by
    intro Q hQ
    have hQL := mem_powerset.1 hQ
    have hf : L.filter (fun i => {i} ⊆ Q) = Q := by
      ext i; simp only [mem_filter, singleton_subset_iff]
      exact ⟨fun h => h.2, fun h => ⟨hQL h, h⟩⟩
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm, hf]
  rw [sum_congr rfl h1, sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_ωt_subset L p (singleton_subset_iff.2 hi), prod_singleton]

theorem exists_ge_sum_ωt (L : Finset V) {p : V → ℝ} (hp0 : ∀ i ∈ L, 0 ≤ p i)
    (hp1 : ∀ i ∈ L, p i ≤ 1) (f : Finset V → ℝ) :
    ∃ Q ∈ L.powerset, ∑ Q' ∈ L.powerset, ωt L p Q' * f Q' ≤ f Q := by
  obtain ⟨Q, hQ, hmax⟩ := exists_max_image L.powerset f ⟨∅, empty_mem_powerset L⟩
  refine ⟨Q, hQ, ?_⟩
  calc ∑ Q' ∈ L.powerset, ωt L p Q' * f Q' ≤ ∑ Q' ∈ L.powerset, ωt L p Q' * f Q :=
        sum_le_sum fun Q' hQ' =>
          mul_le_mul_of_nonneg_left (hmax Q' hQ') (ωt_nonneg hp0 hp1 (mem_powerset.1 hQ'))
    _ = f Q := by rw [← sum_mul, sum_ωt, one_mul]

end YanPengSparsePerfection
