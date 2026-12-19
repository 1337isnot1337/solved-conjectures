import Conjectures.NonpowerWordIteration

/-! The square-mass identity averaged over the intermediate phases of a stack.
No assumption on limiting measures or conservation of mass is used here. -/

namespace FerayNonpower

open Finset Equiv Equiv.Perm Filter Topology
open scoped Classical
noncomputable section

variable {N n : ℕ} [NeZero N] [NeZero n]

omit [NeZero N] in
theorem oneCut_sub (F G : Perm (Fin N) → ℝ) (W : Perm (Fin N)) :
    oneCut (fun P => F P - G P) W = oneCut F W - oneCut G W := by
  simp only [oneCut, pairMean, mean_sub]

theorem oneCut_affine (F : Perm (Fin N) → ℝ) (a b : ℝ) (W : Perm (Fin N)) :
    oneCut (fun P => a * F P - b) W = a * oneCut F W - b := by
  simp only [oneCut, pairMean, mean_sub, mean_const, mean_smul]

theorem step_after (j : ℕ) (W : Perm (Fin N)) :
    (oneCut^[j+1] (cycleStatistic N)) W - (oneCut^[j] (cycleStatistic N)) W =
      2 * (oneCut^[j] cycleMassSquares) W - (1 + 1 / (N : ℝ)) := by
  induction j generalizing W with
  | zero => rw [Function.iterate_succ_apply', Function.iterate_zero_apply,
      Function.iterate_zero_apply, sub_add_eq_sub_sub, one_cut_drift]
  | succ j ih =>
    let G := oneCut^[j] (cycleStatistic N)
    let H := oneCut^[j+1] (cycleStatistic N)
    have h : (fun P => H P - G P) = (fun P =>
        2 * (oneCut^[j] cycleMassSquares) P - (1 + 1 / (N : ℝ))) := funext ih
    calc
      _ = oneCut H W - oneCut G W := by
        simp only [H,G,Function.iterate_succ_apply']
      _ = _ := by
        rw [← oneCut_sub, h, oneCut_affine, Function.iterate_succ_apply']

def phaseSquares (r : ℕ) (W : Perm (Fin N)) : ℝ :=
  ∑ j ∈ range r, (oneCut^[j] cycleMassSquares) W

theorem cycle_telescope (r : ℕ) (W : Perm (Fin N)) :
    (oneCut^[r] (cycleStatistic N)) W - cycleStatistic N W =
      2 * phaseSquares r W - r * (1 + 1 / (N : ℝ)) := by
  have h := sum_congr (s₁ := range r) rfl (fun j _ => step_after j W)
  rw [sum_range_sub (fun j => (oneCut^[j] (cycleStatistic N)) W), Function.iterate_zero_apply, sum_sub_distrib, ← mul_sum, sum_const,
    card_range, nsmul_eq_mul] at h
  exact h

/-- Expectation over the two generators of the sum of the r intermediate
same-cycle probabilities, starting at the original word permutation. -/
def wordSquares (w : Fin n → Bool) (b : Bool) (N : ℕ) : ℝ :=
  uniformMean (fun g : Bool → Perm (Fin N) =>
    phaseSquares (occurrences w b n) (prefixPerm w g n))

theorem word_telescope (w : Fin n → Bool) (b : Bool) :
    drift w b (cycleStatistic N) =
      2 * wordSquares w b N - occurrences w b n * (1 + 1 / (N : ℝ)) := by
  rw [drift_iterate]
  simp only [cycle_telescope, mean_sub, mean_smul, mean_const, wordSquares]

theorem wordSquares_limit {w : Fin n → Bool} (hw : NonPower w) (b : Bool) :
    Tendsto (wordSquares w b) atTop (𝓝 ((occurrences w b n : ℝ) / 2)) := by
  have hz : Tendsto (fun N : ℕ => (1 : ℝ) / N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hm := ((cycle_drift_tendsto_zero hw b).add
    (((tendsto_const_nhds (x := (1 : ℝ))).add hz).const_mul (occurrences w b n : ℝ))).div_const 2
  rw [add_zero, mul_one, zero_add] at hm
  refine hm.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm'
  have : NeZero m := ⟨hm'.ne'⟩
  change (drift w b (cycleStatistic m) + _)/2 = _
  rw [word_telescope]
  ring

/-- Intermediate phases matter here. This does not assert convergence of the
initial second moment separately when a chosen letter occurs several times. -/
theorem mean_square_limit {w : Fin n → Bool} (hw : NonPower w) {b : Bool}
    (hb : 0 < occurrences w b n) :
    Tendsto (fun N => wordSquares w b N / occurrences w b n) atTop (𝓝 (1/2)) := by
  have h := (wordSquares_limit hw b).div_const (occurrences w b n : ℝ)
  have he : (occurrences w b n : ℝ) ≠ 0 := by positivity
  convert h using 2
  field_simp

/-- A chosen occurrence really gives a positive number of independent steps. -/
theorem occurrences_positive {w : Fin n → Bool} {b : Bool} {i : Fin n} (hi : w i = b) :
    0 < occurrences w b n := by
  have h (k : ℕ) (hk : i.val < k) : 0 < occurrences w b k := by
    induction k with
    | zero => omega
    | succ k ih =>
      rw [occurrences]
      split
      · omega
      · next hn =>
        have hne : i.val ≠ k := by
          intro e
          rw [← e, Fin.cast_val_eq_self, hi] at hn
          exact hn rfl
        exact ih (by omega)
  exact h n i.isLt

theorem used_letter_square_limit {w : Fin n → Bool} (hw : NonPower w) (i : Fin n) :
    Tendsto (fun N => wordSquares w (w i) N / occurrences w (w i) n) atTop (𝓝 (1/2)) :=
  mean_square_limit hw (occurrences_positive (i := i) rfl)

end
end FerayNonpower
