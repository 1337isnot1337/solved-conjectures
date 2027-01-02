import Conjectures.Erdos132RareDistances.ConvexPairs
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# The perimeter of a strictly convex set

If `m` points in strictly convex position have mutual distances between `a` and `D`, then
`m * a ≤ π * D`.
-/

namespace Erdos132RareDistances

open Finset

noncomputable section
open Classical

theorem integral_abs_cos (θ : ℝ) : ∫ φ in (0 : ℝ)..Real.pi, |Real.cos (θ - φ)| = 2 := by
  have hper : Function.Periodic (fun x => |Real.cos x|) Real.pi := fun x => by
    simp only [Real.cos_add_pi, abs_neg]
  rw [intervalIntegral.integral_comp_sub_left (fun x => |Real.cos x|) θ]
  have h := hper.intervalIntegral_add_eq (θ - Real.pi) (-(Real.pi / 2))
  rw [show θ - Real.pi + Real.pi = θ - 0 by ring, show -(Real.pi / 2) + Real.pi = Real.pi / 2 by ring] at h
  rw [h]
  have : ∫ x in (-(Real.pi / 2))..(Real.pi / 2), |Real.cos x| = ∫ x in (-(Real.pi / 2))..(Real.pi / 2), Real.cos x := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hx
    exact abs_of_nonneg (Real.cos_nonneg_of_mem_Icc hx)
  rw [this, integral_cos, Real.sin_neg, Real.sin_pi_div_two]; norm_num

private theorem sum_shift {N : ℕ} {f : ℕ → ℝ} (hf : ∀ s, f (s + N) = f s) (p : ℕ) :
    ∑ s ∈ range N, f (p + s) = ∑ s ∈ range N, f s := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [← ih]
    have h1 := sum_range_succ (fun s => f (p + s)) N
    have h2 := sum_range_succ' (fun s => f (p + s)) N
    rw [h1, hf] at h2
    simp only [add_zero] at h2
    have h3 : ∀ s, f (p + 1 + s) = f (p + (s + 1)) := fun s => by congr 1; omega
    simp only [h3]; linarith

namespace Cyclic
variable {N : ℕ} {v : ℕ → ℂ} {α : ℕ → ℝ}

/-- The projection of the boundary in a fixed direction covers the projected segment twice. -/
theorem sum_abs_cos_le (h : Cyclic N v α) (hN : 1 < N) {a D : ℝ} (hs : Sep N v a)
    (hD : ∀ s t, dist (v s) (v t) ≤ D) (φ : ℝ) :
    a * ∑ s ∈ range N, |Real.cos (ang v α s (s + 1) - φ)| ≤ 2 * D := by
  have hpi := Real.pi_pos
  let F : ℕ → ℝ := fun s => Real.cos φ * (v s).re + Real.sin φ * (v s).im
  have hFper : ∀ s, F (s + N) = F s := fun s => by simp only [F, h.period]
  have hstep : ∀ s, F (s + 1) - F s = dist (v s) (v (s + 1)) * Real.cos (ang v α s (s + 1) - φ) := by
    intro s
    obtain ⟨-, -, a3, a4⟩ := h.ang_spec (Nat.lt_succ_self s) (by omega : s + 1 < s + N)
    simp only [Nat.succ_eq_add_one] at a3 a4
    simp only [F]; rw [Real.cos_sub]
    linear_combination Real.cos φ * a3 + Real.sin φ * a4
  have hFD : ∀ s t, F t - F s ≤ D := by
    intro s t
    have h1 : F t - F s ≤ dist (v s) (v t) := by
      refine le_trans (le_of_eq ?_) ((abs_le.1 (abs_dt_le ⟨Real.cos φ, Real.sin φ⟩ (v t - v s))).2.trans ?_)
      · simp only [F, dt, Complex.sub_re, Complex.sub_im]; ring
      · rw [norm_eq_one_of_sq (by simp only; exact Real.cos_sq_add_sin_sq φ), one_mul, norm_sub_rev']
    exact h1.trans (hD s t)
  obtain ⟨p, -, hp⟩ := exists_min_image (range N) F ⟨0, mem_range.2 (by omega)⟩
  have hmin : ∀ s, F p ≤ F s := by
    intro s
    have hP : Function.Periodic F N := hFper
    rw [← hP.map_mod_nat s]
    exact hp _ (mem_range.2 (Nat.mod_lt _ (by omega)))
  have hcos : ∀ s, F s ≤ F (s + 1) → 0 ≤ Real.cos (ang v α s (s + 1) - φ) := fun s h1 => by
    refine nonneg_of_mul_nonneg_right ?_ (h.dist_pos (Nat.lt_succ_self s) (by omega : s + 1 < s + N))
    have := hstep s
    simp only [Nat.succ_eq_add_one]; linarith
  have hcos' : ∀ s, F (s + 1) ≤ F s → Real.cos (ang v α s (s + 1) - φ) ≤ 0 := fun s h1 => by
    by_contra h2
    have := mul_pos (h.dist_pos (Nat.lt_succ_self s) (by omega : s + 1 < s + N)) (not_le.1 h2)
    have := hstep s
    simp only [Nat.succ_eq_add_one] at *; linarith
  -- choose the branch of the angle at the lowest vertex
  obtain ⟨m, hm⟩ : ∃ m : ℤ, -(Real.pi / 2) ≤ ang v α p (p + 1) - φ - m * (2 * Real.pi) ∧
      ang v α p (p + 1) - φ - m * (2 * Real.pi) ≤ Real.pi / 2 := by
    have h2 := toIocMod_mem_Ioc Real.two_pi_pos (-Real.pi) (ang v α p (p + 1) - φ)
    have e : toIocMod Real.two_pi_pos (-Real.pi) (ang v α p (p + 1) - φ) = ang v α p (p + 1) - φ -
        toIocDiv Real.two_pi_pos (-Real.pi) (ang v α p (p + 1) - φ) * (2 * Real.pi) := by rw [toIocMod, zsmul_eq_mul]
    rw [e] at h2
    refine ⟨toIocDiv Real.two_pi_pos (-Real.pi) (ang v α p (p + 1) - φ), abs_le.1 ?_⟩
    have h3 := hcos p (hmin _)
    rw [← Real.cos_sub_int_mul_two_pi _ (toIocDiv Real.two_pi_pos (-Real.pi) (ang v α p (p + 1) - φ)),
      ← Real.cos_abs] at h3
    by_contra h4
    have h5 : |ang v α p (p + 1) - φ - toIocDiv Real.two_pi_pos (-Real.pi) (ang v α p (p + 1) - φ) * (2 * Real.pi)|
      ≤ Real.pi := abs_le.2 ⟨h2.1.le, by linarith [h2.2]⟩
    exact absurd h3 (not_le.2 (Real.cos_neg_of_pi_div_two_lt_of_lt (not_le.1 h4) (by linarith)))
  set ψ : ℕ → ℝ := fun s => ang v α (p + s) (p + s + 1) - φ - m * (2 * Real.pi) with hψ
  have hψcos : ∀ s, Real.cos (ang v α (p + s) (p + s + 1) - φ) = Real.cos (ψ s) := fun s => by
    rw [hψ]; exact (Real.cos_sub_int_mul_two_pi _ _).symm
  have hψmono : ∀ s t, s ≤ t → ψ s ≤ ψ t := fun s t hst => by
    have := h.edge_mono hN (by omega : p + s ≤ p + t); simp only [hψ]; linarith
  have hψ0 : ψ 0 = ang v α p (p + 1) - φ - m * (2 * Real.pi) := rfl
  have hlast : ψ (N - 1) ≤ 3 * Real.pi / 2 := by
    by_contra h1
    push Not at h1
    have h2 := h.edge_lt_turn hN (by omega : p + (N - 1) < p + N)
    have h3 : ψ (N - 1) < 5 * Real.pi / 2 := by simp only [hψ]; linarith [hm.2]
    have h4 : 0 < Real.cos (ψ (N - 1)) := by
      rw [← Real.cos_sub_two_pi]; exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    rw [← hψcos] at h4
    refine absurd h4 (not_lt.2 (hcos' _ ?_))
    rw [show p + (N - 1) + 1 = p + N by omega, hFper]; exact hmin _
  have hup : ∀ s, ψ s ≤ Real.pi / 2 → 0 ≤ Real.cos (ψ s) := fun s h1 =>
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by have := hψmono 0 s (Nat.zero_le _); rw [hψ0] at this; linarith [hm.1]) h1
  have hdown : ∀ s, s < N → Real.pi / 2 < ψ s → Real.cos (ψ s) ≤ 0 := fun s h0 h1 =>
    Real.cos_nonpos_of_pi_div_two_le_of_le h1.le (by have := hψmono s (N - 1) (by omega); linarith)
  have key : ∀ n, n ≤ N → ∑ s ∈ range n, |F (p + s + 1) - F (p + s)| ≤ F (p + n) - F p ∨
      (∑ s ∈ range n, |F (p + s + 1) - F (p + s)| ≤ 2 * D - (F (p + n) - F p) ∧ Real.pi / 2 < ψ (n - 1)) := by
    intro n
    induction n with
    | zero => intro _; left; simp
    | succ n ih =>
      intro hn
      have e := hstep (p + n)
      have hd := dist_nonneg (x := v (p + n)) (y := v (p + n + 1))
      rw [hψcos] at e
      rw [sum_range_succ, ← add_assoc]
      have neg : Real.pi / 2 < ψ n → |F (p + n + 1) - F (p + n)| = F (p + n) - F (p + n + 1) := fun h1 => by
        rw [abs_of_nonpos, neg_sub]
        rw [e]; exact mul_nonpos_of_nonneg_of_nonpos hd (hdown n (by omega) h1)
      rcases ih (by omega) with h1 | ⟨h1, h2⟩
      · rcases le_or_gt (ψ n) (Real.pi / 2) with h3 | h3
        · left
          rw [abs_of_nonneg (by rw [e]; exact mul_nonneg hd (hup n h3))]; linarith
        · right
          refine ⟨?_, h3⟩
          rw [neg h3]; linarith [hFD p (p + n)]
      · right
        have h3 : Real.pi / 2 < ψ n := h2.trans_le (hψmono _ _ (by omega))
        refine ⟨?_, h3⟩
        rw [neg h3]; linarith
  have hD0 : 0 ≤ D := dist_nonneg.trans (hD 0 0)
  have hfin : ∑ s ∈ range N, |F (p + s + 1) - F (p + s)| ≤ 2 * D := by
    rcases key N le_rfl with h1 | ⟨h1, -⟩ <;> rw [hFper] at h1 <;> linarith
  have hsh := sum_shift (N := N) (f := fun s => |F (s + 1) - F s|) (fun s => by
    have : F (s + N + 1) = F (s + 1) := by rw [show s + N + 1 = s + 1 + N by omega, hFper]
    simp only [this, hFper]) p
  rw [hsh] at hfin
  refine le_trans ?_ hfin
  rw [mul_sum]
  refine sum_le_sum fun s _ => ?_
  rw [hstep, abs_mul, abs_of_nonneg dist_nonneg]
  exact mul_le_mul_of_nonneg_right (hs s (s + 1) (Nat.lt_succ_self s) (by omega)) (abs_nonneg _)

end Cyclic

/-- The perimeter bound for points in strictly convex position. -/
theorem Exposed.card_mul_le {P : Finset ℂ} (h : Exposed P) (hP : 2 ≤ P.card) {a D : ℝ}
    (hmin : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → a ≤ dist x y) (hD : ∀ x ∈ P, ∀ y ∈ P, dist x y ≤ D) :
    P.card * a ≤ Real.pi * D := by
  obtain ⟨v, α, hv, hP'⟩ := h.exists_cyclic hP
  have hmem : ∀ s, v s ∈ P := fun s => by
    have hp : Function.Periodic v P.card := hv.period
    rw [← hp.map_mod_nat]
    have := mem_image_of_mem v (mem_range.2 (Nat.mod_lt s hv.pos))
    rwa [hP'] at this
  have key := hv.sum_abs_cos_le (by omega) (fun s t h3 h4 =>
    hmin _ (hmem s) _ (hmem t) (dist_pos.1 (hv.dist_pos h3 h4))) fun s t => hD _ (hmem s) _ (hmem t)
  have hcont : ∀ s, Continuous fun φ : ℝ => |Real.cos (Cyclic.ang v α s (s + 1) - φ)| := fun s =>
    (Real.continuous_cos.comp (continuous_const.sub continuous_id)).abs
  have h1 : ∫ φ in (0 : ℝ)..Real.pi, a * ∑ s ∈ range P.card, |Real.cos (Cyclic.ang v α s (s + 1) - φ)|
      ≤ ∫ _ in (0 : ℝ)..Real.pi, 2 * D :=
    intervalIntegral.integral_mono_on Real.pi_pos.le
      ((continuous_const.mul (continuous_finsetSum _ fun s _ => hcont s)).intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _) fun φ _ => key φ
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum
    (fun s _ => (hcont s).intervalIntegrable _ _), sum_congr rfl (fun s _ => integral_abs_cos _), sum_const,
    card_range, intervalIntegral.integral_const, nsmul_eq_mul, smul_eq_mul, sub_zero] at h1
  linarith

end

end Erdos132RareDistances
