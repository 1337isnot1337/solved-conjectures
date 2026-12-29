import Conjectures.Erdos450DivisorWindows.Upper
import Conjectures.Erdos450DivisorWindows.Lower

/-!
# The two-sided bound (1) for the goal's densities

`density_upper` transfers the window count `marked_count_upper` to `openDensity` at every
natural start, to `halfOpenDensity` at every real start `x ≥ 0` (through `⌊x⌋`), and to the
supremum `worstDensity`.  `density_bounds` adds the lower bound at the origin.
-/

namespace Erdos450DivisorWindows

open Finset

theorem openDensity_le_count (n x y : ℕ) :
    openDensity n x y ≤ ((((Finset.Ioc x (x + y)).filter (Marked n)).card : ℕ) : ℝ) / y := by
  classical
  unfold openDensity
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg y)
  have hsub : {m : ℕ | x < m ∧ m < x + y ∧ Marked n m} ⊆
      ↑((Finset.Ioc x (x + y)).filter (Marked n)) := by
    intro m hm
    obtain ⟨h1, h2, h3⟩ := hm
    rw [Finset.coe_filter]
    exact ⟨Finset.mem_Ioc.2 ⟨h1, h2.le⟩, h3⟩
  have := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset] at this
  exact_mod_cast this

theorem halfOpenDensity_le_count (n : ℕ) {x : ℝ} (hx : 0 ≤ x) (y : ℕ) :
    halfOpenDensity n x y ≤
      ((((Finset.Ioc ⌊x⌋₊ (⌊x⌋₊ + y)).filter (Marked n)).card : ℕ) : ℝ) / y := by
  classical
  unfold halfOpenDensity
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg y)
  have hsub : {m : ℕ | x < (m : ℝ) ∧ (m : ℝ) ≤ x + (y : ℝ) ∧ Marked n m} ⊆
      ↑((Finset.Ioc ⌊x⌋₊ (⌊x⌋₊ + y)).filter (Marked n)) := by
    intro m hm
    obtain ⟨h1, h2, h3⟩ := hm
    rw [Finset.coe_filter]
    refine ⟨Finset.mem_Ioc.2 ⟨(Nat.floor_lt hx).2 h1, ?_⟩, h3⟩
    rw [← Nat.floor_add_natCast hx y]
    exact Nat.le_floor h2
  have := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset] at this
  exact_mod_cast this

/-- **The upper bound of (1)** (assuming Ford's divisor-log sum): uniformly in the start,
for open windows with natural start, half-open windows with real start `x ≥ 0`, and the
supremum `D_n(y)`. -/
theorem density_upper (hF : FordDivisorLogSum) : ∃ C ℓ0 : ℝ, 0 < C ∧ 6 ≤ ℓ0 ∧
    ∀ n y : ℕ, 0 < n → 0 < y → ℓ0 ≤ Real.log (windowScale n y) →
      (∀ x : ℕ, openDensity n x y ≤ C * densityOrder (windowScale n y)) ∧
      (∀ x : ℝ, 0 ≤ x → halfOpenDensity n x y ≤ C * densityOrder (windowScale n y)) ∧
      worstDensity n y ≤ C * densityOrder (windowScale n y) := by
  obtain ⟨C, ℓ0, hC, hℓ0, hup⟩ := marked_count_upper hF
  refine ⟨C, ℓ0, hC, hℓ0, fun n y hn hy hℓ => ?_⟩
  have hyR : (0 : ℝ) < y := by exact_mod_cast hy
  have hcnt : ∀ u : ℕ, ((((Finset.Ioc u (u + y)).filter (Marked n)).card : ℕ) : ℝ) / y ≤
      C * densityOrder (windowScale n y) := by
    intro u
    rw [div_le_iff₀ hyR]
    have := hup n y u hn hy hℓ
    linarith
  have hopen : ∀ x : ℕ, openDensity n x y ≤ C * densityOrder (windowScale n y) :=
    fun x => (openDensity_le_count n x y).trans (hcnt x)
  have hF0 : 0 ≤ densityOrder (windowScale n y) := by
    rw [densityOrder_eq]; exact (Fl_pos (by linarith)).le
  refine ⟨hopen, fun x hx => (halfOpenDensity_le_count n hx y).trans (hcnt _), ?_⟩
  apply Real.sSup_le
  · rintro _ ⟨x, rfl⟩; exact hopen x
  · positivity

theorem openDensity_le_worst {n y : ℕ} {B : ℝ} (hB : ∀ x : ℕ, openDensity n x y ≤ B) :
    openDensity n 0 y ≤ worstDensity n y :=
  le_csSup ⟨B, by rintro _ ⟨x, rfl⟩; exact hB x⟩ ⟨0, rfl⟩

/-- **The two-sided bound (1)**, assuming both inputs from Ford, in the form of the goal's
first conjunct. -/
theorem density_bounds (hF : FordDivisorLogSum) (hL : FordCorollary2Lower) :
    ∃ c C H₀ : ℝ, 0 < c ∧ 0 < C ∧ Real.exp 1 < H₀ ∧
      ∀ n y : ℕ, 0 < n → 0 < y → H₀ ≤ windowScale n y →
        c * densityOrder (windowScale n y) ≤ openDensity n 0 y ∧
        openDensity n 0 y ≤ worstDensity n y ∧
        worstDensity n y ≤ C * densityOrder (windowScale n y) ∧
        ∀ x : ℝ, 0 ≤ x → halfOpenDensity n x y ≤ C * densityOrder (windowScale n y) := by
  obtain ⟨C, ℓ0, hC, hℓ0, hup⟩ := density_upper hF
  obtain ⟨c, ℓ1, hc, hℓ1, hlow⟩ := lower_bound hL
  refine ⟨c, C, Real.exp (max ℓ0 ℓ1), hc, hC,
    Real.exp_lt_exp.2 (by linarith [le_max_left ℓ0 ℓ1]), fun n y hn hy hH => ?_⟩
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hyR : (0 : ℝ) < y := by exact_mod_cast hy
  have hH0 : 0 < windowScale n y := lt_min hnR (div_pos hyR hnR)
  have hℓ : max ℓ0 ℓ1 ≤ Real.log (windowScale n y) := by
    rw [Real.le_log_iff_exp_le hH0]; exact hH
  obtain ⟨hopen, hhalf, hworst⟩ := hup n y hn hy (le_trans (le_max_left _ _) hℓ)
  exact ⟨hlow n y hn hy (le_trans (le_max_right _ _) hℓ), openDensity_le_worst hopen, hworst,
    hhalf⟩

end Erdos450DivisorWindows
