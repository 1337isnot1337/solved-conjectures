import Conjectures.OddEquationBalancedRound
import Conjectures.OddEquationMargin

namespace OddEquation
open Finset
noncomputable section

open Filter
variable {B : Type} [Fintype B] [Nonempty B] (E : B → Law) {r : ℕ}

theorem Law.size_pos (e : Law) {n : ℕ} (hn : 1 ≤ n) (h : 0 < e.density n) :
    0 < e.sizeCount n := by
  simpa only [Law.density,lt_div_iff₀ (pow_pos (Nat.cast_pos.mpr hn : (0:ℝ) < n) e.d),zero_mul]
    using h

/-- Weighted simultaneous saving. Each coordinate of the distribution is
within the prescribed tolerance of uniform. -/
theorem weighted (hr : 2 ≤ r) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∃ p : Paint r n, Distribution p ∧
      ExpectedBalanced p ∧ (∀ c j, |p c j - (r:ℝ)⁻¹| < ε) ∧ ∀ b, 0 < (E b).sizeCount n ∧
        (E b).colorFreq p ≤ (1-δ) * (r:ℝ)⁻¹^(E b).d := by
  obtain ⟨H,δ,hH,hδ,h⟩ := margins E hr hε
  refine ⟨δ,hδ,?_⟩
  apply ((eventually_ge_atTop 1).and h).mono
  rintro n ⟨hn,hm⟩
  have ht : |(1:ℝ)| ≤ 1 := by simp
  refine ⟨probs hr H 1 n,distribution hr H ht _,balanced_probs hr H ht _,
    fun c j => (near_probs hr H ht n c j).trans_lt hH,fun b =>
      ⟨(E b).size_pos hn (hδ.trans_le (hm b).1),(hm b).2.trans ?_⟩⟩
  change _ ≤ (1-δ) * (E b).baseline r
  linarith [mul_le_mul_of_nonneg_left ((E b).baseline_le hr) hδ.le]

theorem eventually_sqrt {x : ℝ} (hx : 0 < x) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C < x*Real.sqrt n := by
  obtain ⟨k,hk⟩ := exists_nat_gt ((C/x)^2)
  apply (eventually_ge_atTop k).mono
  intro n hn
  have hh := Real.sqrt_lt_sqrt (sq_nonneg _) (hk.trans_le (by exact_mod_cast hn : (k:ℝ) ≤ n))
  rw [Real.sqrt_sq_eq_abs] at hh
  exact (div_lt_iff₀' hx).mp ((le_abs_self _).trans_lt hh)

/-- Theorem 2. A common balanced coloring for the entire finite family.
The frequency counts ordered solutions, including repeated entries. -/
theorem simultaneous (hr : 2 ≤ r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∃ χ : Fin n → Fin r, Balanced χ ∧
      ∀ b, 0 < (E b).sizeCount n ∧ (E b).colorFreq (indicate χ) ≤
        (1-δ) * (r:ℝ)⁻¹^(E b).d := by
  obtain ⟨H,δ,_,hδ,h⟩ := margins E hr zero_lt_one
  have ha : ∀ᶠ n : ℕ in atTop, ∀ b, budget E r b / δ < (δ/2) * Real.sqrt n :=
    eventually_all.mpr fun b => eventually_sqrt (half_pos hδ) _
  refine ⟨δ/2,half_pos hδ,?_⟩
  apply (((eventually_ge_atTop 1).and h).and ha).mono
  rintro n ⟨⟨hn,hm⟩,hb⟩
  have ht : |(1:ℝ)| ≤ 1 := by simp
  obtain ⟨χ,hχ,hc⟩ := round_colors E (by omega : 0 < r) hn
    (distribution hr H ht n) (balanced_probs hr H ht n) hδ (fun b => (hm b).1)
  refine ⟨χ,hχ,fun b => ⟨(E b).size_pos hn (hδ.trans_le (hm b).1),(hc b).trans ?_⟩⟩
  have he := (div_lt_iff₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn : (0:ℝ) < n))).mpr (hb b)
  change _ ≤ (1-δ/2) * (E b).baseline r
  linarith [(hm b).2,mul_le_mul_of_nonneg_left ((E b).baseline_le hr) hδ.le]

end
end OddEquation
