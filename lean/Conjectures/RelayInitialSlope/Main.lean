import Conjectures.RelayInitialSlope.UnitSlope
import Conjectures.RelayInitialSlope.BlockConverse

/-!
# The unit-slope criterion
-/

set_option linter.unusedSectionVars false

open Finset Filter Topology
open scoped Classical

namespace RelayInitialSlope

variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z] {W : X → Y → ℝ} {V : X → Z → ℝ}
  {Ps : X → ℝ}

lemma nonempty_of_isLaw (h : IsLaw Ps) : Nonempty X := by
  obtain ⟨x, -, -⟩ := exists_ne_zero_of_sum_ne_zero (s := univ) (f := Ps)
    (by rw [h.sum_one]; exact one_ne_zero)
  exact ⟨x⟩

/-- A line of slope `s` above the capacity bounds the right derivative at zero. -/
lemma slope_le_of_capacity_le (hW : IsChannel W) (hV : IsChannel V) (hPs : CapacityAchieving W Ps)
    {s m : ℝ} (h : ∀ R, 0 ≤ R → capacity W V R ≤ mutInfo Ps W + s * R)
    (hm : HasDerivWithinAt (capacity W V) m (Set.Ici 0) 0) : m ≤ s := by
  have := nonempty_of_isLaw hPs.1
  have h1 := (hasDerivWithinAt_iff_tendsto_slope' (by simp)).1
    (hm.mono Set.Ioi_subset_Ici_self)
  refine le_of_tendsto h1 (eventually_mem_nhdsWithin.mono fun R hR => ?_)
  have hR' : (0 : ℝ) < R := hR
  rw [slope_def_field, capacity_zero hW hV hPs, sub_zero, div_le_iff₀ hR']
  linarith [h R hR'.le]

/-- **The theorem.** For a relay marginal which is a stochastic degradation of the direct channel, the
capacity has right derivative one at zero pipe rate exactly when the unit-slope test holds. -/
theorem unit_slope_iff (hW : IsChannel W) (hV : IsChannel V) (hd : Degraded W V)
    (hPs : CapacityAchieving W Ps) :
    HasDerivWithinAt (capacity W V) 1 (Set.Ici 0) 0 ↔ UnitSlopeTest W V Ps := by
  have := nonempty_of_isLaw hPs.1
  obtain ⟨T, hT⟩ := hd
  refine ⟨fun h => ?_, unit_slope_of_test hW hV hT hPs⟩
  by_contra ht
  obtain ⟨s, -, s1, hs⟩ := exists_strict_capacity hW hV hT hPs ht
  have := slope_le_of_capacity_le hW hV hPs hs h
  linarith

/-- A positive exponent bounds the success probability of every code, also of a randomized one, which
is a finite mixture of deterministic codes. -/
lemma decay_of_exponent_pos [Nonempty X] (hW : IsChannel W) (hV : IsChannel V) {r R : ℝ}
    (h : 0 < exponent (prim W V) r R) :
    ∃ E : ℝ, 0 < E ∧ ∀ (n M ℓ : ℕ) (S : Type) (_ : Fintype S) (σ : S → ℝ)
      (c : S → RelayCode X Unit Y Z n M ℓ), IsLaw σ → 0 < n → (2 : ℝ) ^ (n * r) ≤ M →
      (ℓ : ℝ) ≤ 2 ^ (n * R) → ∑ s, σ s * (c s).success (prim W V) ≤ 2 ^ (-(n * E)) := by
  have hK := prim_isRelayChannel hW hV
  refine ⟨_, h, fun n M ℓ S _ σ c hσ hn hM hℓ => ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hM' : (0 : ℝ) < M := (Real.rpow_pos_of_pos (by norm_num) _).trans_le hM
  refine (randomized_success_le hK hσ c hn (by exact_mod_cast hM') hℓ).trans ?_
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg ?_)
  refine mul_le_mul_of_nonneg_left (exponent_mono hK ?_ R) hn'.le
  rw [le_div_iff₀' hn']
  exact (Real.le_logb_iff_rpow_le (by norm_num) hM').2 hM

/-- **The strict converse.** If the right derivative is not one, then some `s < 1` bounds the capacity
by `C + s R` at every pipe rate. Above this line correct decoding is exponentially unlikely: for every
`r > C + s R` there is `E > 0` such that every code of positive block length `n`, with at least
`2 ^ (n r)` messages and at most `2 ^ (n R)` pipe indices, has success probability at most
`2 ^ (-n E)`. -/
theorem strict_converse (hW : IsChannel W) (hV : IsChannel V) (hd : Degraded W V)
    (hPs : CapacityAchieving W Ps) (h : ¬ HasDerivWithinAt (capacity W V) 1 (Set.Ici 0) 0) :
    ∃ s : ℝ, 0 ≤ s ∧ s < 1 ∧ (∀ R, 0 ≤ R → capacity W V R ≤ mutInfo Ps W + s * R) ∧
      ∀ R r, mutInfo Ps W + s * R < r → ∃ E : ℝ, 0 < E ∧ ∀ (n M ℓ : ℕ) (S : Type) (_ : Fintype S)
        (σ : S → ℝ) (c : S → RelayCode X Unit Y Z n M ℓ), IsLaw σ → 0 < n → (2 : ℝ) ^ (n * r) ≤ M →
        (ℓ : ℝ) ≤ 2 ^ (n * R) → ∑ s, σ s * (c s).success (prim W V) ≤ 2 ^ (-(n * E)) := by
  have := nonempty_of_isLaw hPs.1
  have ht : ¬ UnitSlopeTest W V Ps := fun h1 => h ((unit_slope_iff hW hV hd hPs).2 h1)
  obtain ⟨T, hT⟩ := hd
  obtain ⟨s, s0, s1, hs⟩ := exists_strict_threshold hW hV hT hPs ht
  exact ⟨s, s0, s1, fun R hR => (capacity_le_threshold hW hV hR).trans (hs R), fun R r hr =>
    decay_of_exponent_pos hW hV
      ((exponent_pos_iff (prim_isRelayChannel hW hV) r R).2 ((hs R).trans_lt hr))⟩

end RelayInitialSlope
