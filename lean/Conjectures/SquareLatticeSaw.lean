import Conjectures.SquareLatticeSaw.Lower
import Conjectures.SquareLatticeSaw.ShortPieces
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Finite boxes and the connective constant

Formalization of Sections 1–3 of `results/square-lattice-saw/README.md`: for every dimension
`d ≥ 1` and width `w ≥ 1`, the finite box endpoint `b_w = 1 / z_w` satisfies

`1 ≤ b_w ≤ μ_{2w} ≤ μ ≤ b_w [(2d)^2 w^{2d}]^{1/w}`,  and  `b_w → μ`.

Here `μ` is the connective constant of `ℤ^d` and `μ_{2w}` the growth rate of walks in the
tube `{x | ∀ j ≠ a, 0 ≤ x j < 2w}` (maximum over starting vertices). Sections 4 and 5 (the
entropy endpoint `U_w` and the `o(log w / w)` rate) and `LOCALITY.md` are not formalized.
-/

namespace SquareLatticeSaw

open Filter Topology

variable {d : ℕ}

/-- **Box theorem, simpler bracket (Sections 1–3).** For `d ≥ 1`, `w ≥ 1` and any axis `a`,
`1 ≤ b_w ≤ μ_{2w} ≤ μ ≤ b_w [(2d)^2 w^{2d}]^{1/w}`, and `μ ≤ 2d`. -/
theorem box_bracket (hd : 1 ≤ d) (a : Fin d) {w : ℕ} (hw : 1 ≤ w) :
    1 ≤ bw d w ∧ bw d w ≤ muTube a (2 * w) ∧ muTube a (2 * w) ≤ mu d ∧
      mu d ≤ bw d w * ((2 * d : ℝ) ^ 2 * (w : ℝ) ^ (2 * d)) ^ ((w : ℝ)⁻¹) ∧ mu d ≤ 2 * d := by
  obtain ⟨h1, h2, h3, h4⟩ := one_le_bw_le_muTube_le_mu a hw
  exact ⟨h1, h2, h3, mu_le_bw_mul_rpow hd hw, h4⟩

theorem tendsto_Bconst_rpow (hd : 1 ≤ d) :
    Tendsto (fun w : ℕ => Bconst d w ^ ((w : ℝ)⁻¹)) atTop (𝓝 1) := by
  have hc : (0 : ℝ) < (2 * d : ℝ) ^ 2 := by
    have : (0 : ℝ) < d := by exact_mod_cast hd
    positivity
  have h1 : Tendsto (fun x : ℝ => ((2 * d : ℝ) ^ 2) ^ x⁻¹) atTop (𝓝 1) := by
    have := (tendsto_const_nhds (x := (2 * d : ℝ) ^ 2)).rpow tendsto_inv_atTop_zero
      (Or.inl hc.ne')
    simpa using this
  have h2 : Tendsto (fun x : ℝ => (x ^ (1 / x)) ^ (2 * d)) atTop (𝓝 1) := by
    simpa using (tendsto_rpow_div).pow (2 * d)
  have h3 : Tendsto (fun x : ℝ => ((2 * d : ℝ) ^ 2) ^ x⁻¹ * (x ^ (1 / x)) ^ (2 * d))
      atTop (𝓝 1) := by simpa using h1.mul h2
  refine (h3.comp tendsto_natCast_atTop_atTop).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with w hw
  have hw0 : (0 : ℝ) ≤ w := by positivity
  simp only [Function.comp, Bconst]
  rw [Real.mul_rpow hc.le (by positivity), ← Real.rpow_natCast ((w : ℝ) ^ (1 / (w : ℝ))),
    ← Real.rpow_mul hw0, ← Real.rpow_natCast (w : ℝ), ← Real.rpow_mul hw0]
  congr 2
  ring

/-- **`b_w → μ`** (Section 3: "the simpler bound already gives `b_w → μ`"). -/
theorem tendsto_bw (hd : 1 ≤ d) : Tendsto (fun w : ℕ => bw d w) atTop (𝓝 (mu d)) := by
  have hB := tendsto_Bconst_rpow hd
  have hlow : Tendsto (fun w : ℕ => mu d / Bconst d w ^ ((w : ℝ)⁻¹)) atTop (𝓝 (mu d)) := by
    have := (tendsto_const_nhds (x := mu d)).div hB one_ne_zero
    rw [div_one] at this
    exact this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with w hw
    have hpos : 0 < Bconst d w ^ ((w : ℝ)⁻¹) :=
      Real.rpow_pos_of_pos (zero_lt_one.trans_le (one_le_Bconst hd hw)) _
    rw [div_le_iff₀ hpos]
    exact mu_le_bw_mul_rpow hd hw
  · filter_upwards [eventually_ge_atTop 1] with w hw
    have a : Fin d := ⟨0, hd⟩
    obtain ⟨-, h2, h3, -⟩ := one_le_bw_le_muTube_le_mu a hw
    exact h2.trans h3

end SquareLatticeSaw


/-! ## Review additions: sanity checks on the definitions -/

namespace SquareLatticeSaw

open Finset

/-- `c_1 = 4` and `c_2 = 12` on `ℤ^2`. -/
example : sawCount 2 1 = 4 := by unfold sawCount; decide
example : sawCount 2 2 = 12 := by unfold sawCount; decide

/-- Nontriviality of `b_w`: in `d = 2` the `2 × 2` box already contains two weak bridges from
`(0,0)` to `(1,0)` in direction `0`, so `z = 1` is not admissible and `b_1 > 1`. -/
theorem one_lt_bw_two_one : 1 < bw 2 1 := by
  classical
  let p : Pt 2 := ![0, 0]
  let q : Pt 2 := ![1, 0]
  let γ₁ : List (Pt 2) := [p, q]
  let γ₂ : List (Pt 2) := [p, ![0, 1], ![1, 1], q]
  have h₁ : γ₁ ∈ bridges (2 * 1) p q 0 := by
    rw [mem_bridges]; unfold IsSAW Adj dir; decide
  have h₂ : γ₂ ∈ bridges (2 * 1) p q 0 := by
    rw [mem_bridges]; unfold IsSAW Adj dir; decide
  have hne : γ₁ ≠ γ₂ := by decide
  have hsub : ({γ₁, γ₂} : Finset (List (Pt 2))) ⊆ bridges (2 * 1) p q 0 := by
    intro γ hγ; simp only [mem_insert, mem_singleton] at hγ
    rcases hγ with rfl | rfl <;> assumption
  have h2 : (2 : ℝ) ≤ bridgePoly (2 * 1) p q 0 1 := by
    unfold bridgePoly
    calc (2 : ℝ) = ∑ γ ∈ ({γ₁, γ₂} : Finset (List (Pt 2))), wt 1 γ := by
          rw [sum_pair hne]; simp [wt]; norm_num
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun γ _ _ => wt_nonneg zero_le_one γ
  have hz1 : zw 2 1 ≠ 1 := by
    intro h
    have := zw_mul_bridgePoly_le (d := 2) (w := 1) p q 0
    rw [h] at this; linarith
  exact one_lt_inv₀ (zw_pos 2 1) |>.mpr (lt_of_le_of_ne (zw_le_one 2 1) hz1)

end SquareLatticeSaw
