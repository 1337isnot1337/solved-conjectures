import Conjectures.Erdos295UnitFractionLength.Statements
import Conjectures.HarmonicOvershoots.Harmonic

/-!
# The first crossing and the case of two tail terms (Section 4)

* `h_pos`, `recip_lt_one_of_lt_h`, `h_upper`: `1 ≤ h(N) < (e-1)N + 1`.
* `near_e_of_two_tails`: if a representing set at `N ≥ 2` has at most `h(N) + 1` terms and at
  least two above `N²`, then `|2M_h - 1 - e(2N-1)| ≤ 36/N` with `M_h = N + h(N) - 1`.
* `F_pos`, `F_le`: `0 < F(d) ≤ d + 2√(dX)` for `0 < d ≤ X`.
-/

namespace Erdos295UnitFractionLength

open Finset Real

lemma recip_Ico_mono (N : ℕ) {m m' : ℕ} (h : m ≤ m') :
    recip (Ico N (N + m)) ≤ recip (Ico N (N + m')) :=
  sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico_right (by omega)) (fun _ _ _ => by positivity)

lemma h_pos {N : ℕ} (hN : 1 ≤ N) : 1 ≤ h N := by
  by_contra h0
  have := h_mem hN
  rw [show h N = 0 by omega] at this
  norm_num [recip] at this

lemma recip_lt_one_of_lt_h {N m : ℕ} (hm : m < h N) : recip (Ico N (N + m)) < 1 :=
  lt_of_not_ge fun hge => (Nat.not_lt.2 (Nat.sInf_le hge)) hm

/-- `h(N) < (e - 1)N + 1`. -/
theorem h_upper {N : ℕ} (hN : 1 ≤ N) : (h N : ℝ) < (Real.exp 1 - 1) * N + 1 := by
  have hh := h_pos hN
  have hlt := recip_lt_one_of_lt_h (N := N) (m := h N - 1) (by omega)
  have hlog := log_le_recip_block hN (h N - 1)
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hltR : ((recip (Ico N (N + (h N - 1))) : ℚ) : ℝ) < 1 := by exact_mod_cast hlt
  have h1 : Real.log ((((N + (h N - 1)) : ℕ) : ℝ) / N) < 1 := by
    rw [Real.log_div (by positivity) (by positivity)]; linarith
  have h2 : (((N + (h N - 1)) : ℕ) : ℝ) / N < Real.exp 1 := by
    rw [← Real.exp_log (by positivity : (0 : ℝ) < (((N + (h N - 1)) : ℕ) : ℝ) / N)]
    exact Real.exp_lt_exp.2 h1
  rw [div_lt_iff₀ (by positivity)] at h2
  have e : (((N + (h N - 1)) : ℕ) : ℝ) = N + h N - 1 := by
    rw [Nat.cast_add, Nat.cast_sub hh]; push_cast; ring
  rw [e] at h2
  linarith

/-- **Two tail terms (Section 4).** If a representing set at `N ≥ 2` has at most `h(N) + 1`
terms, two of them above `N²`, then `|(2M_h - 1) - e(2N - 1)| ≤ 36/N`, where
`M_h = N + h(N) - 1`. -/
theorem near_e_of_two_tails {N : ℕ} (hN : 2 ≤ N) {D : Finset ℕ} (hD : IsRep N D)
    (hcard : D.card ≤ h N + 1) (htail : 2 ≤ (tail N D).card) :
    |(2 * ((N + h N : ℕ) : ℝ) - 3) - Real.exp 1 * (2 * N - 1)| ≤ 36 / N := by
  obtain ⟨y1, hy1, y2, hy2, hne⟩ := Finset.one_lt_card.1 (show 1 < (tail N D).card by omega)
  simp only [tail, mem_filter] at hy1 hy2
  have hN1 : 1 ≤ N := by omega
  have hh := h_pos hN1
  set D2 := (D.erase y1).erase y2 with hD2
  have hy2' : y2 ∈ D.erase y1 := mem_erase.2 ⟨hne.symm, hy2.1⟩
  have hcard2 : D2.card = D.card - 2 := by
    rw [hD2, card_erase_of_mem hy2', card_erase_of_mem hy1.1]; omega
  have hsum : recip D = recip D2 + 1 / (y2 : ℚ) + 1 / (y1 : ℚ) := by
    unfold recip
    rw [← sum_erase_add _ _ hy1.1, ← sum_erase_add _ _ hy2']
  have hNQ : (2 : ℚ) ≤ N := by exact_mod_cast hN
  have hy : ∀ y : ℕ, N ^ 2 < y → (1 : ℚ) / y ≤ 1 / (N : ℚ) ^ 2 := fun y hy =>
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hy.le)
  have hlow : 1 - 2 / (N : ℚ) ^ 2 ≤ recip D2 := by
    have := hy y1 hy1.2; have := hy y2 hy2.2
    rw [hD.2] at hsum
    have e : 2 / (N : ℚ) ^ 2 = 1 / (N : ℚ) ^ 2 + 1 / (N : ℚ) ^ 2 := by ring
    linarith
  have hD2N : ∀ b ∈ D2, N ≤ b := fun b hb => hD.1 b (mem_of_mem_erase (mem_of_mem_erase hb))
  have hup : recip D2 ≤ recip (Ico N (N + (h N - 1))) :=
    (recip_le_block hN1 D2.card D2 rfl hD2N).trans (recip_Ico_mono N (by omega))
  have hS1 := recip_lt_one_of_lt_h (N := N) (m := h N - 1) (by omega)
  set S := recip (Ico N (N + (h N - 1))) with hS
  -- `h(N) ≥ 2`
  have hh2 : 2 ≤ h N := by
    by_contra hc
    have h1 : h N = 1 := by omega
    have hS0 : S = 0 := by rw [hS, h1]; simp [recip]
    rw [hS0] at hup
    have : (0 : ℚ) < 1 - 2 / (N : ℚ) ^ 2 := by
      rw [sub_pos, div_lt_one (by positivity)]; nlinarith
    linarith
  set m := N + h N - 2 with hm
  have hIco : Ico N (N + (h N - 1)) = Icc N m := by
    rw [show N + (h N - 1) = m + 1 by omega]; exact Finset.Ico_add_one_right_eq_Icc N m
  have hSR : ((S : ℚ) : ℝ) = HarmonicOvershoots.blockSum N m := by
    rw [hS, hIco, recip, HarmonicOvershoots.blockSum]; push_cast; rfl
  have hexp := HarmonicOvershoots.blockSum_expansion (n := N) (m := m) hN1 (by omega)
  rw [← hSR] at hexp
  have hNR : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hmR : (m : ℝ) = N + h N - 2 := by
    rw [hm, Nat.cast_sub (by omega)]; push_cast; ring
  have hh2R : (2 : ℝ) ≤ h N := by exact_mod_cast hh2
  have hmN : (N : ℝ) ≤ m := by rw [hmR]; linarith
  have hq : 0 < 2 * (N : ℝ) - 1 := by linarith
  have hp : 0 < 2 * (m : ℝ) + 1 := by linarith
  have hqN : (N : ℝ) ^ 2 ≤ (2 * (N : ℝ) - 1) ^ 2 := by nlinarith
  set L := Real.log (2 * m + 1) - Real.log (2 * N - 1) with hL
  -- `|S - L| ≤ 1/N²`
  have hsmall1 : 0 ≤ 1 / (2 * (m : ℝ) + 1) ^ 2 := by positivity
  have hsmall2 : 1 / (2 * (m : ℝ) + 1) ^ 2 ≤ 1 / (2 * (N : ℝ) - 1) ^ 2 :=
    one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have hq2 : 1 / (2 * (N : ℝ) - 1) ^ 2 ≤ 1 / (N : ℝ) ^ 2 :=
    one_div_le_one_div_of_le (by positivity) hqN
  have hq4 : 1 / (2 * (N : ℝ) - 1) ^ 4 ≤ 1 / (4 * (N : ℝ) ^ 2) := by
    apply one_div_le_one_div_of_le (by positivity)
    have : (2 * (N : ℝ) - 1) ^ 4 = ((2 * (N : ℝ) - 1) ^ 2) ^ 2 := by ring
    rw [this]; nlinarith
  have hq4' : 0 ≤ 1 / (2 * (m : ℝ) + 1) ^ 4 := by positivity
  have hSL : |((S : ℚ) : ℝ) - L| ≤ 1 / (N : ℝ) ^ 2 := by
    have h1 := abs_le.1 hexp
    have e : 1 / (4 * (N : ℝ) ^ 2) = 1 / (N : ℝ) ^ 2 / 4 := by field_simp
    rw [abs_le]; constructor <;> nlinarith
  have hSlow : (1 : ℝ) - 2 / (N : ℝ) ^ 2 ≤ ((S : ℚ) : ℝ) := by
    have h := hlow.trans hup
    have : ((1 - 2 / (N : ℚ) ^ 2 : ℚ) : ℝ) ≤ ((S : ℚ) : ℝ) := by exact_mod_cast h
    push_cast at this; linarith
  have hShigh : ((S : ℚ) : ℝ) < 1 := by exact_mod_cast hS1
  have e2 : 2 / (N : ℝ) ^ 2 = 2 * (1 / (N : ℝ) ^ 2) := by ring
  have e3 : 3 / (N : ℝ) ^ 2 = 3 * (1 / (N : ℝ) ^ 2) := by ring
  have hL1 : |L - 1| ≤ 3 / (N : ℝ) ^ 2 := by
    rw [abs_le] at hSL ⊢; rw [e2] at hSlow; rw [e3]
    constructor <;> linarith [hSL.1, hSL.2]
  have hN2 : 3 / (N : ℝ) ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
  have hexpL : Real.exp L = (2 * (m : ℝ) + 1) / (2 * N - 1) := by
    rw [hL, ← Real.log_div hp.ne' hq.ne', Real.exp_log (div_pos hp hq)]
  have hr : |(2 * (m : ℝ) + 1) / (2 * N - 1) - Real.exp 1| ≤ 18 / (N : ℝ) ^ 2 := by
    rw [← hexpL]
    have e : Real.exp L - Real.exp 1 = Real.exp 1 * (Real.exp (L - 1) - 1) := by
      rw [mul_sub, ← Real.exp_add]; ring_nf
    rw [e, abs_mul, abs_of_pos (Real.exp_pos 1)]
    have h1 := Real.abs_exp_sub_one_le (hL1.trans hN2)
    have h3 := Real.exp_one_lt_d9
    have : Real.exp 1 * |Real.exp (L - 1) - 1| ≤ 3 * (2 * (3 / (N : ℝ) ^ 2)) := by
      apply mul_le_mul (by linarith) (h1.trans (by linarith)) (abs_nonneg _) (by norm_num)
    have e4 : 3 * (2 * (3 / (N : ℝ) ^ 2)) = 18 / (N : ℝ) ^ 2 := by ring
    linarith
  have hfin : |(2 * (m : ℝ) + 1) - Real.exp 1 * (2 * N - 1)| ≤ 36 / N := by
    have e : (2 * (m : ℝ) + 1) - Real.exp 1 * (2 * N - 1) =
        (2 * N - 1) * ((2 * (m : ℝ) + 1) / (2 * N - 1) - Real.exp 1) := by
      field_simp
    rw [e, abs_mul, abs_of_pos hq]
    calc (2 * (N : ℝ) - 1) * |(2 * (m : ℝ) + 1) / (2 * N - 1) - Real.exp 1|
        ≤ (2 * N) * (18 / (N : ℝ) ^ 2) := mul_le_mul (by linarith) hr (abs_nonneg _) (by linarith)
      _ = 36 / N := by field_simp; ring
  have e2 : 2 * ((N + h N : ℕ) : ℝ) - 3 = 2 * (m : ℝ) + 1 := by rw [hmR]; push_cast; ring
  rw [e2]; exact hfin

/-- `F(d) > 0` for `0 < d ≤ X`. -/
lemma F_pos {X d : ℝ} (hd : 0 < d) (hdX : d ≤ X) : 0 < F X d := by
  unfold F
  apply mul_pos hd
  apply Real.log_pos
  rw [lt_div_iff₀ hd, one_mul]
  have : 1 < Real.exp 1 := by have := Real.add_one_lt_exp (x := 1) (by norm_num); linarith
  nlinarith

/-- `F(d) ≤ d + 2√(dX)` for `0 < d ≤ X`. -/
lemma F_le {X d : ℝ} (hd : 0 < d) (hdX : d ≤ X) : F X d ≤ d + 2 * Real.sqrt (d * X) := by
  have hX : 0 < X := lt_of_lt_of_le hd hdX
  unfold F
  rw [mul_div_assoc, Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp, mul_add,
    mul_one]
  -- `log y ≤ 2 √y`
  have hy : 0 < X / d := by positivity
  have h1 : Real.log (X / d) = 2 * Real.log (Real.sqrt (X / d)) := by
    rw [← Real.log_rpow (Real.sqrt_pos.2 hy)]
    congr 1
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.sq_sqrt hy.le]
  have h2 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hy)
  have h3 : d * Real.sqrt (X / d) = Real.sqrt (d * X) := by
    rw [Real.sqrt_div' _ hd.le, Real.sqrt_mul hd.le]
    have : Real.sqrt d ≠ 0 := (Real.sqrt_pos.2 hd).ne'
    field_simp
    rw [Real.sq_sqrt hd.le]
  rw [h1]
  have h4 := mul_le_mul_of_nonneg_left h2 hd.le
  nlinarith [Real.sqrt_nonneg (X / d)]

end Erdos295UnitFractionLength
