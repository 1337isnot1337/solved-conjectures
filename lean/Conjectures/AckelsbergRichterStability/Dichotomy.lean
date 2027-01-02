import Conjectures.AckelsbergRichterStability.Freeze
import Conjectures.AckelsbergRichterStability.Reverse

/-!
# The structure of a single pair

`dichotomy` transfers the analysis of families to one pair of sets whose sumset has a density only
slightly larger than the sum of the densities.
-/

namespace AckelsbergRichterStability

open Finset Filter Topology
open scoped Pointwise

local notation "𝕋" => UnitAddCircle

/-- The sets are contained in slightly enlarged templates of the rotation form. -/
def NearRotation (α β η : ℝ) (A B : Set ℕ) (h : ℕ) : Prop :=
  0 < h * β - h + 1 ∧ ∃ r < h, ∃ y < h, ∃ θ d e : 𝕋, ¬ IsOfFinAddOrder θ ∧
    (∀ a ∈ A, a % h = r ∧ ‖a • θ - d‖ ≤ h * α / 2 + η) ∧
    ∀ b ∈ B, b % h = y → ‖b • θ - e‖ ≤ (h * β - h + 1) / 2 + η

open Classical in
/-- The first set lies in one class and the sumset contains almost every element of the other
classes along the given sequence. -/
def NearSparse (β : ℝ) (A B : Set ℕ) (N : ℕ → ℕ) (h : ℕ) : Prop :=
  h * β - h + 1 = 0 ∧ ∃ r < h, ∃ y < h, (∀ a ∈ A, a % h = r) ∧
    Tendsto (fun s => (#((Icc 1 (N s)).filter fun t => t % h ≠ (r + y) % h ∧ t ∉ A + B) : ℝ) / N s)
      nu (𝓝 0)

/-- **Structure of near equality.** -/
theorem dichotomy (hG : GriesmerTheorem) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hσ : α + β < 1)
    {η : ℕ → ℝ} (hη : ∀ h, 0 < η h) :
    ∃ δ > 0, ∀ (A B : Set ℕ) (N : ℕ → ℕ) (c : ℝ), 0 ∉ A → 0 ∉ B → HasDensity A α →
      HasDensity B β → MeetsAll B → Tendsto N nu atTop →
      Tendsto (fun s => dens (A + B) (N s)) nu (𝓝 c) → α + β ≤ c → c ≤ α + β + δ →
      ∃ h : ℕ, 0 < h ∧ h * α < 1 ∧ (NearRotation α β (η h) A B h ∨ NearSparse β A B N h) := by
  by_contra! hcon
  choose A B N c h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 using fun i : ℕ =>
    hcon (1 / ((i : ℝ) + 1)) (by positivity)
  have R : Rows α β A B (fun w => N w.1 w.2) := by
    refine ⟨hα, hβ, hσ, h1, h2, h3, h4, h5, h6, Metric.tendsto_nhds.2 fun ε hε => ?_⟩
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hε)
    refine eventually_bilim.2 (((eventually_ge_atTop k).filter_mono nu_le).mono fun i hi => ?_)
    filter_upwards [Metric.tendsto_nhds.1 (h7 i) (ε / 2) (half_pos hε)] with s hs
    have h11 : 1 / ((i : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) := by gcongr
    have h12 : |c i - (α + β)| ≤ ε / 2 := abs_le.2 ⟨by linarith [h8 i], by linarith [h9 i]⟩
    rw [Real.dist_eq] at hs ⊢
    calc |dens (A i + B i) (N i s) - (α + β)|
        ≤ |dens (A i + B i) (N i s) - c i| + |c i - (α + β)| := abs_sub_le _ _ _
      _ < ε := by linarith
  obtain ⟨H, wit, bad, S⟩ := R.exists_scale
  obtain ⟨n, h, x, y, B0, harc⟩ := exists_base hG R S
  have hh : 0 < h := by have := B0.hx; omega
  have hhα : h * α < 1 := by
    have h11 := mul_lt_mul_of_pos_left hσ (show (0 : ℝ) < h by exact_mod_cast hh)
    linarith [B0.nonneg]
  rcases B0.nonneg.eq_or_lt with hv | hv
  · obtain ⟨i, r, hr, h11, h12⟩ := (B0.sparse_rows S R hv.symm).exists
    exact (h10 i h hh hhα).2 ⟨hv.symm, r, hr, y, B0.hy, h11, h12⟩
  · obtain ⟨θ, d, e, D⟩ := harc hv
    obtain ⟨r, hr, d', hfr⟩ := D.frozen B0 S R hv
    obtain ⟨i, θ₀, h11, h12, h13⟩ := (hfr (η h) (hη h)).exists
    exact (h10 i h hh hhα).1 ⟨hv, r, hr, y, B0.hy, θ₀, d', e, h11, h12, h13⟩

end AckelsbergRichterStability
