import Conjectures.FerayWordMarkedCycle
import Conjectures.FerayWordParityEnergy

/-! A finite uniform error bound for the first cycle conjecture of Féray.
The limit follows from mixing in total variation. -/

namespace FerayConjugatePowerWord.Mixture

open Filter FerayConjugatePowerWord.Cycles
open scoped Classical Topology
noncomputable section

local notation "S" n:arg => Equiv.Perm (Fin n)

/-- The posted marked-cycle CDF on `n+1` letters, with mark zero. -/
def markedCycleCDF (n : ℕ) (x : ℝ) : ℝ :=
  ∑ π : S (n+1),
    if (cycleLength π 0 : ℝ) / (n+1) ≤ x then wordMass (n+1) π else 0

/-- Normalization of the actual word distribution, before taking any limit. -/
theorem sum_wordMass (n : ℕ) : ∑ π : S n, wordMass n π = 1 := by
  classical
  unfold wordMass
  rw [← Finset.sum_div]
  simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [Finset.sum_comm]
  simp [Fintype.card_prod, sq, Fintype.card_ne_zero]

/-- Any event under the word law differs from its uniform probability by
at most `wordTV`, with the factor one half preserved. -/
theorem word_event_le_tv {n : ℕ} (E : S n → Prop) [DecidablePred E] :
    |(∑ π, if E π then wordMass n π else 0) -
      ∑ π, if E π then 1 / (Fintype.card (S n) : ℝ) else 0| ≤ wordTV n := by
  let d (π : S n) := wordMass n π - 1 / (Fintype.card (S n) : ℝ)
  have hd : ∑ π, d π = 0 := by
    simp [d, Finset.sum_sub_distrib, sum_wordMass, Fintype.card_ne_zero]
  have he : (∑ π, if E π then d π else -d π) =
      2 * ((∑ π, if E π then wordMass n π else 0) -
        ∑ π, if E π then 1 / (Fintype.card (S n) : ℝ) else 0) := by
    rw [← sub_zero (2 * _), ← hd, ← Finset.sum_sub_distrib,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro π _
    by_cases h : E π <;> simp [h, d]
    ring
  have hh := Finset.abs_sum_le_sum_abs (fun π => if E π then d π else -d π) Finset.univ
  rw [he, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hh
  unfold wordTV
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2), mul_comm]
  refine hh.trans_eq (Finset.sum_congr rfl ?_)
  intro π _
  by_cases h : E π <;> simp [h, d, abs_sub_comm]

/-- The uniform permutation CDF is the discrete uniform grid, at every
real threshold, including both endpoints and thresholds outside the unit interval. -/
theorem uniform_marked_cdf (n : ℕ) (x : ℝ) :
    (∑ π : S (n+1), if (cycleLength π 0 : ℝ) / (n+1) ≤ x then
      1 / (Fintype.card (S (n+1)) : ℝ) else 0) =
      (⌊min 1 (max 0 x) * (n+1)⌋₊ : ℝ) / (n+1) := by
  let t := min 1 (max 0 x)
  let m := ⌊t * (n + 1)⌋₊
  have ht : 0 ≤ t := le_min zero_le_one (le_max_left _ _)
  have ht' : t ≤ 1 := min_le_left _ _
  have hn : 0 < (n : ℝ) + 1 := by positivity
  have hm : m ≤ n + 1 := by
    have h : t * (n + 1) ≤ ((n+1 : ℕ) : ℝ) := by
      push_cast
      exact mul_le_of_le_one_left hn.le ht'
    exact (Nat.floor_mono h).trans_eq (Nat.floor_natCast _)
  have he (k : ℕ) (hk : k < n+1) : ((k+1 : ℕ) : ℝ) / (n+1) ≤ x ↔ k < m := by
    have hp : 0 < ((k+1 : ℕ) : ℝ) / (n + 1) := by positivity
    have hl : ((k+1 : ℕ) : ℝ) / (n + 1) ≤ 1 := by
      rw [div_le_iff₀ hn, one_mul]
      exact_mod_cast hk
    change _ ↔ k + 1 ≤ ⌊t * (n + 1)⌋₊
    rw [Nat.le_floor_iff (mul_nonneg ht hn.le), ← div_le_iff₀ hn]
    simp only [t, le_min_iff, le_max_iff, hl, not_le.mpr hp, false_or, true_and]
  let F (a : ℕ) := if (a : ℝ) / (n+1) ≤ x then 1 / (Fintype.card (S (n+1)) : ℝ) else 0
  rw [sum_marked_cycleLength n F, Fin.sum_univ_eq_sum_range (fun k => F (k+1))]
  have hset : (Finset.range (n+1)).filter (fun k => ((k+1 : ℕ) : ℝ) / (n+1) ≤ x)
      = Finset.range m := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨fun h => (he k h.1).mp h.2,
      fun h => ⟨lt_of_lt_of_le h hm, (he k (lt_of_lt_of_le h hm)).mpr h⟩⟩
  simp only [F, ← Finset.sum_filter, hset, Finset.sum_const, nsmul_eq_mul, Finset.card_range]
  simp only [Fintype.card_perm, Fintype.card_fin, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  change _ = (m : ℝ) / (n+1)
  have hf : (Nat.factorial n : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  field_simp

/-- A simultaneous bound for all thresholds in the first cycle conjecture.
It assumes neither an asymptotic mixing rate nor an external cycle law. -/
theorem marked_cycle_cdf_error (n : ℕ) (x : ℝ) :
    |markedCycleCDF n x - min 1 (max 0 x)| ≤ wordTV (n+1) + 1 / (n+1) := by
  let t := min 1 (max 0 x)
  have h := word_event_le_tv (n := n+1) (fun π => (cycleLength π 0 : ℝ) / (n+1) ≤ x)
  rw [uniform_marked_cdf] at h
  refine (abs_sub_le _ _ _).trans (add_le_add h ?_)
  have ht : 0 ≤ t := le_min zero_le_one (le_max_left _ _)
  have hn : 0 < (n : ℝ) + 1 := by positivity
  have hle := (div_le_iff₀ hn).mpr (Nat.floor_le (mul_nonneg ht hn.le))
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle), sub_le_iff_le_add, ← add_div,
    le_div_iff₀ hn, add_comm (1 : ℝ) (⌊t * (n + 1)⌋₊ : ℝ)]
  exact (Nat.lt_floor_add_one (t * (n + 1))).le

/-- Féray's marked-cycle limit follows from the precise total-variation
convergence of the original word. -/
theorem marked_cycle_uniform_of_wordTV (h : Tendsto wordTV atTop (𝓝 0)) (x : ℝ) :
    Tendsto (fun n => markedCycleCDF n x) atTop (𝓝 (min 1 (max 0 x))) := by
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [Real.dist_eq]
  refine squeeze_zero (fun _ => abs_nonneg _) (fun n => marked_cycle_cdf_error n x) ?_
  have ht : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop := by
    simpa [Function.comp_def] using (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
  simpa [Function.comp_def] using (h.comp (tendsto_add_atTop_nat 1)).add
    ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop ht)

/-- The two symmetric-group estimates used in the word proof also suffice
for the first numbered conjecture, with no further cycle-law input. -/
theorem marked_cycle_uniform_of_character_growth_and_zeta (A B : ℝ)
    (hchar : ∀ᶠ n : ℕ in atTop, ∀ (i : NonlinearChar n) (g : S n),
      ‖(nonlinearRep n i).character g‖ ≤ (Module.finrank ℂ (nonlinearRep n i) : ℝ) ^
        ((Real.log (cycleCount g) + A) / Real.log n))
    (hzeta : ∀ᶠ n : ℕ in atTop,
      (∑ i : NonlinearChar n, (Module.finrank ℂ (nonlinearRep n i) : ℝ)⁻¹) ≤ B / n)
    (x : ℝ) :
    Tendsto (fun n => markedCycleCDF n x) atTop (𝓝 (min 1 (max 0 x))) :=
  marked_cycle_uniform_of_wordTV (tendsto_wordTV_of_class_mixing
    (typicalClassMixing_of_character_growth_and_zeta A B hchar hzeta)) x

end
end FerayConjugatePowerWord.Mixture
