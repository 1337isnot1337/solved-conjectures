import FortJensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Interpolating the survivor counts

Suppose at most `r * (l - k)` vertices are lost on average. Let `A j` count
the surviving `j`-sets with multiplicity. By Chebyshev's sum inequality,
`(j + 1) * A (j + 1) ≥ A j * ((1 - r) * (l - j) + r * (k - j))`.
Concavity of the logarithm then interpolates between the subset counts for
`l` and for `k`.
-/

namespace Boyer

open Finset Real

variable {ι : Type*}

/-- Rewrite the binomial recurrence on taking logarithms. -/
private theorem log_choose_next {x j : ℕ} (hj : j < x) :
    log (x.choose (j + 1) : ℝ) =
      log (x.choose j : ℝ) + log ((x - j : ℕ) : ℝ) - log ((j + 1 : ℕ) : ℝ) := by
  have h₁ : 0 < (x.choose (j + 1) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hj)
  have h₂ : 0 < (x.choose j : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hj.le)
  have h₃ : 0 < ((x - j : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hj)
  rw [eq_sub_iff_add_eq, ← log_mul h₁.ne' (by positivity), ← log_mul h₂.ne' h₃.ne',
    ← Nat.cast_mul, ← Nat.cast_mul, Nat.choose_succ_right_eq]

/-- Lower bound on the weighted average number of extensions. -/
private theorem interpolated_step (s : Finset ι) (z : ι → ℕ) {k l j : ℕ}
    (hs : 0 < s.card) (hj : j < k) (hkl : k < l) {r : ℝ}
    (hb : (↑(∑ i ∈ s, z i) : ℝ) ≤ s.card * r * ((l : ℝ) - k)) :
    (↑(∑ i ∈ s, (l - z i).choose j) : ℝ) *
        ((1 - r) * ((l - j : ℕ) : ℝ) + r * ((k - j : ℕ) : ℝ)) ≤
      (↑(∑ i ∈ s, (l - z i).choose (j + 1)) : ℝ) * ((j + 1 : ℕ) : ℝ) := by
  have hx : (s.card : ℝ) * ((l - j : ℕ) : ℝ) ≤
      (↑(∑ i ∈ s, (l - z i - j)) : ℝ) + (↑(∑ i ∈ s, z i) : ℝ) := by
    exact_mod_cast extension_sum s z l j
  have he : (s.card : ℝ) * ((1 - r) * ((l - j : ℕ) : ℝ) + r * ((k - j : ℕ) : ℝ)) ≤
      (↑(∑ i ∈ s, (l - z i - j)) : ℝ) := by
    rw [Nat.cast_sub (hj.trans hkl).le, Nat.cast_sub hj.le]
    rw [Nat.cast_sub (hj.trans hkl).le] at hx
    linarith only [hx, hb]
  apply (mul_le_mul_iff_right₀ (show 0 < (s.card : ℝ) by exact_mod_cast hs)).mp
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)).trans ?_
  exact_mod_cast extension_weight s (fun i => l - z i) j

/-- The logarithmic interpolation holds simultaneously with positivity of the count. -/
private theorem log_levels (A : ℕ → ℕ) {k l : ℕ} (hkl : k < l)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (h₀ : 0 < A 0)
    (hstep : ∀ j < k, (A j : ℝ) * ((1 - r) * ((l - j : ℕ) : ℝ) + r * ((k - j : ℕ) : ℝ)) ≤
      (A (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ)) (t : ℕ) (ht : t ≤ k) :
    0 < (A t : ℝ) ∧ log (A 0 : ℝ) + (1 - r) * log (l.choose t : ℝ) +
      r * log (k.choose t : ℝ) ≤ log (A t : ℝ) := by
  induction t with
  | zero => simp [h₀]
  | succ j ih =>
    have hj : j < k := ht
    obtain ⟨ha, hprev⟩ := ih hj.le
    have hl : 0 < ((l - j : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt (hj.trans hkl))
    have hk : 0 < ((k - j : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hj)
    have hsum : 1 - r + r = 1 := sub_add_cancel _ _
    have hmix : 0 < (1 - r) * ((l - j : ℕ) : ℝ) + r * ((k - j : ℕ) : ℝ) := by
      simpa only [smul_eq_mul, Set.mem_Ioi] using
        (convex_Ioi (0 : ℝ)) hl hk (sub_nonneg.mpr hr1) hr0 hsum
    have hconc : (1 - r) * log ((l - j : ℕ) : ℝ) + r * log ((k - j : ℕ) : ℝ) ≤
        log ((1 - r) * ((l - j : ℕ) : ℝ) + r * ((k - j : ℕ) : ℝ)) := by
      simpa only [smul_eq_mul] using
        strictConcaveOn_log_Ioi.concaveOn.2 hl hk (sub_nonneg.mpr hr1) hr0 hsum
    have hj' : 0 < ((j + 1 : ℕ) : ℝ) := by positivity
    have hp : 0 < (A (j + 1) : ℝ) :=
      (mul_pos_iff_of_pos_right hj').mp ((mul_pos ha hmix).trans_le (hstep j hj))
    have hlog := log_le_log (mul_pos ha hmix) (hstep j hj)
    rw [log_mul ha.ne' hmix.ne', log_mul hp.ne' hj'.ne'] at hlog
    refine ⟨hp, ?_⟩
    rw [log_choose_next (hj.trans hkl), log_choose_next hj]
    linarith only [hprev, hlog, hconc]

/-- A logarithmic criterion for the stronger count `(n - k).choose k`,
including the multiplicity of each `k`-set in the family of larger sets. -/
theorem log_jensen_strong (s : Finset ι) (z : ι → ℕ) {n k l : ℕ} (hk : 0 < k)
    (hn : 2 * k < n) (hkl : k < l) (hln : l < n) (hc : s.card = n.choose l)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hb : (↑(∑ i ∈ s, z i) : ℝ) ≤ s.card * r * ((l : ℝ) - k))
    (hlog : r * log (l.choose k : ℝ) ≤
      log (n.choose k : ℝ) - log ((n - k).choose k : ℝ)) :
    (n - k).choose k * (n - k).choose (l - k) ≤ ∑ i ∈ s, (l - z i).choose k := by
  let A : ℕ → ℕ := fun j => ∑ i ∈ s, (l - z i).choose j
  have h₀ : A 0 = s.card := by simp [A]
  have hs : 0 < s.card := hc.symm ▸ Nat.choose_pos hln.le
  obtain ⟨ha, hlevels⟩ := log_levels A hkl hr0 hr1 (h₀.symm ▸ hs)
    (fun _ hj => interpolated_step s z hs hj hkl hb) k le_rfl
  rw [h₀, Nat.choose_self, Nat.cast_one, log_one, mul_zero, add_zero] at hlevels
  have hd : k < 2 * k := by
    rw [two_mul]
    exact Nat.lt_add_of_pos_right hk
  have hc₁ : 0 < (s.card : ℝ) := Nat.cast_pos.mpr hs
  have hc₂ : 0 < (l.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkl.le)
  have hc₃ : 0 < ((n - k).choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hc₄ : 0 < (n.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (hd.trans hn).le)
  apply cancel_level (hd.trans hn).le hkl.le
  rw [← hc]
  change s.card * l.choose k * (n - k).choose k ≤ n.choose k * A k
  rw [← Nat.cast_le (α := ℝ), Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
    ← log_le_log_iff (mul_pos (mul_pos hc₁ hc₂) hc₃) (mul_pos hc₄ ha),
    log_mul (mul_pos hc₁ hc₂).ne' hc₃.ne', log_mul hc₁.ne' hc₂.ne', log_mul hc₄.ne' ha.ne']
  linarith only [hlog, hlevels]

end Boyer
