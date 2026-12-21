import Conjectures.LogBasisDiagonal

/-!
The additional conclusions in the repository entry for Erdős #66.
Approach a prescribed positive constant from the two sides, using a
different nested family (and hence a potentially different set) each time.
-/

namespace LogBasis
open Finset Filter Real
open scoped Classical Topology
noncomputable section

private theorem approach {c : ℝ} (hc : 0 < c) (up : Bool) :
    ∃ b : ℕ → ℝ, (∀ k, 0 < b k) ∧ (∀ k, b k ≤ 2*c) ∧
      (∀ k, Along up (b k) (b (k+1))) ∧ Tendsto b atTop (𝓝 c) ∧
      ∀ k, if up then b k < c else c < b k := by
  let e (k : ℕ) := c / 2 * (1 / ((k:ℝ) + 1))
  have he (k : ℕ) : 0 < e k := by unfold e; positivity
  have hb (k : ℕ) : e k ≤ c / 2 := by
    apply mul_le_of_le_one_right (by positivity)
    exact div_le_self (by norm_num) (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have hm (k : ℕ) : e (k+1) ≤ e k := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)
  have ht : Tendsto e atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds (x := c/2)).mul tendsto_one_div_add_atTop_nhds_zero_nat
  cases up
  · refine ⟨fun k => c + e k, fun k => add_pos hc (he k), fun k => by linarith [hb k],
      fun k => add_le_add le_rfl (hm k), ?_, fun k => show c < c + e k by linarith [he k]⟩
    simpa only [add_zero] using (tendsto_const_nhds (x := c)).add ht
  refine ⟨fun k => c - e k, fun k => by linarith [hb k], fun k => by linarith [he k],
    fun k => sub_le_sub_left (hm k) c, ?_, fun k => show c - e k < c by linarith [he k]⟩
  simpa only [sub_zero] using (tendsto_const_nhds (x := c)).sub ht

theorem prescribed_side (c : ℝ) (hc : 0 < c) (up : Bool) :
    ∃ A : Set ℕ, A.Infinite ∧ (∀ a ∈ A, 0 < a) ∧
      Tendsto (ratio A) atTop (𝓝 c) ∧ ∀ᶠ n in atTop,
        if up then ((pairs A n).card : ℝ) ≤ c * log n
        else c * log n ≤ ((pairs A n).card : ℝ) := by
  obtain ⟨b, hp, hb, hm, ht, hs⟩ := approach hc up
  obtain ⟨M, hpos, hlim, hdir⟩ := nested b hp hb hm
  obtain ⟨A, hA, h, hside⟩ := diagonal ht hs hpos hlim hdir
  refine ⟨A, Erdos66.infinite_of_ordered hc h, hA, h, ?_⟩
  filter_upwards [hside, eventually_gt_atTop 1] with n hn h1
  have hl := log_pos (show (1:ℝ) < n by exact_mod_cast h1)
  cases up
  · exact (le_div_iff₀ hl).mp hn
  exact (div_le_iff₀ hl).mp hn

/-- Ordered counts include the diagonal. Both bounds hold on the whole
tail of the naturals, each for its own positive-integer set. -/
theorem one_sided (c : ℝ) (hc : 0 < c) :
    let r := fun (A : Set ℕ) (n : ℕ) =>
      (((antidiagonal n).filter (fun p => p.1 ∈ A ∧ p.2 ∈ A)).card : ℝ)
    ∃ A B : Set ℕ, A.Infinite ∧ B.Infinite ∧ (∀ x ∈ A, 0 < x) ∧ (∀ x ∈ B, 0 < x) ∧
      Tendsto (fun n => r A n / log n) atTop (𝓝 c) ∧
      Tendsto (fun n => r B n / log n) atTop (𝓝 c) ∧
      ∀ᶠ n in atTop, r A n ≤ c * log n ∧ c * log n ≤ r B n := by
  obtain ⟨A, hA, hp, h, hi⟩ := prescribed_side c hc true
  obtain ⟨B, hB, hq, h', hi'⟩ := prescribed_side c hc false
  exact ⟨A, B, hA, hB, hp, hq, h, h', hi.and hi'⟩

end
end LogBasis
