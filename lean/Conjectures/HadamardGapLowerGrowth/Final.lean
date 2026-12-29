import Conjectures.HadamardGapLowerGrowth.Limit
import Conjectures.HadamardGapLowerGrowth.Variance

/-!
# The contradiction for a finite positive lower limit

This file goes down to the level at which the terms with large frequencies have relative size `ε`,
and it applies `no_perturbation` there. The cases `λ = 0` and `λ > 0` of the written proof share the
lemma `Resc.no_level`.
-/

open MeasureTheory Real Complex Filter Topology Finset

namespace HadamardGapLowerGrowth

/-- The exponential `e^{i l_k w}`. -/
noncomputable def E (l : ℕ → ℝ) (k : ℕ) (w : ℂ) : ℂ := cexp (I * l k * w)

lemma norm_E (l : ℕ → ℝ) (k : ℕ) (w : ℂ) : ‖E l k w‖ = rexp (-(l k * w.im)) := by
  rw [E, Complex.norm_exp]; congr 1; simp

lemma norm_E_sub_one_le {l : ℕ → ℝ} {k : ℕ} (hl : 0 < l k) {w : ℂ} (hw : w.im ≤ 0) :
    ‖E l k w - 1‖ ≤ rexp (-(l k * w.im)) * (l k * ‖w‖) := by
  have h := norm_cexp_sub_le (z := I * l k * w) (w := 0) (M := -(l k * w.im)) (by simp)
    (by simpa using mul_nonpos_of_nonneg_of_nonpos hl.le hw)
  rwa [Complex.exp_zero, sub_zero, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hl] at h

lemma tsum_sq_le_sq {f : ℕ → ℝ} (h0 : ∀ i, 0 ≤ f i) (hf : Summable f) :
    ∑' i, f i ^ 2 ≤ (∑' i, f i) ^ 2 := by
  have h1 : ∀ i, f i ^ 2 ≤ (∑' i, f i) * f i := fun i => by
    rw [sq]; exact mul_le_mul_of_nonneg_right (hf.le_tsum i fun j _ => h0 j) (h0 i)
  have h2 := hf.mul_left (∑' i, f i)
  refine ((Summable.of_nonneg_of_le (fun i => sq_nonneg _) h1 h2).tsum_le_tsum h1 h2).trans_eq ?_
  rw [tsum_mul_left, sq]

namespace Resc
variable {q ℓ p : ℝ} {b : ℕ → ℂ} {l : ℕ → ℝ} {ν : ℕ} {B : Set ℝ} {Y : ℝ}
variable (H : Resc q ℓ p b l ν B Y)
include H

lemma summ_b : Summable fun k => ‖b k‖ := by
  have := H.summ 0 (by linarith [H.one_lt])
  simpa [c] using this

omit H in
/-- The value at `0` is the sum of the coefficients. -/
lemma Phi_zero : F b l 0 0 = ∑' k, b k := by
  have := Phi_eq b l 0
  simpa [Phi] using this

/-- A bound for the sum of the coefficients with large frequencies. -/
lemma tail_le {k0 : ℕ} (hk : ν < k0) {κ : ℝ} (hκ0 : 0 < κ) (hκ : ∀ k, k0 ≤ k → κ ≤ l k) :
    ∑' j, ‖b (k0 + j)‖ ≤ (∑' k, wt b l ν k) / κ := by
  have hi : Function.Injective fun j => k0 + j := fun i j h => Nat.add_left_cancel h
  have hw := H.summable_wt
  rw [← tsum_div_const]
  refine ((H.summ_b.comp_injective hi).tsum_le_tsum (fun j => ?_)
    ((hw.div_const κ).comp_injective hi)).trans
    (tsum_comp_le_tsum_of_inj (hw.div_const κ)
      (fun k => div_nonneg (wt_nonneg H.freq ν k) hκ0.le) hi)
  have h1 := hκ (k0 + j) (by omega)
  have h2 : k0 + j ≠ ν := by omega
  have h3 : 1 ≤ rexp (l (k0 + j) / 2) := Real.one_le_exp (by linarith)
  simp only [Function.comp, wt, ite_eq_right h2]
  rw [le_div_iff₀ hκ0]
  gcongr
  nlinarith

/-- The terms before the index `k0` differ little from the single term `F(0) e^{i l_ν w}`. -/
lemma low_le {k0 : ℕ} (hk : ν < k0) {κ C D : ℝ} (hκ0 : 0 < κ) (hκ : ∀ k, k0 ≤ k → κ ≤ l k)
    (hC0 : 0 ≤ C) {w : ℂ}
    (hC : ∀ k, k < k0 → k ≠ ν → ‖E l k w - 1‖ ≤ C * l k * ‖E l ν w‖)
    (hD : ‖E l ν w - 1‖ ≤ D * ‖E l ν w‖) :
    ‖∑ k ∈ range k0, b k * E l k w - F b l 0 0 * E l ν w‖
      ≤ (C * (∑' k, wt b l ν k) + (‖F b l 0 0 - b ν‖ + (∑' k, wt b l ν k) / κ) * D
        + (∑' k, wt b l ν k) / κ) * ‖E l ν w‖ := by
  have hi : Function.Injective fun j => k0 + j := fun i j h => Nat.add_left_cancel h
  have hsT := H.summ_b.comp_injective hi
  set W := ∑' k, wt b l ν k
  set T := ∑' j, b (k0 + j)
  have hT : ‖T‖ ≤ W / κ := (norm_tsum_le_tsum_norm hsT).trans (H.tail_le hk hκ0 hκ)
  have h0 : F b l 0 0 = ∑ k ∈ range k0, b k + T := by
    rw [Phi_zero, ← H.summ_b.of_norm.sum_add_tsum_nat_add k0]
    congr 1; exact tsum_congr fun j => by rw [add_comm]
  have hν : ν ∈ range k0 := mem_range.2 hk
  have hS : F b l 0 0 - b ν - T = ∑ k ∈ (range k0).erase ν, b k := by
    rw [h0, ← add_sum_erase _ _ hν]; ring
  have e : ∑ k ∈ range k0, b k * E l k w - F b l 0 0 * E l ν w
      = ∑ k ∈ (range k0).erase ν, b k * (E l k w - 1)
        - (F b l 0 0 - b ν - T) * (E l ν w - 1) - T * E l ν w := by
    rw [← add_sum_erase _ _ hν]
    simp only [mul_sub, mul_one, sum_sub_distrib]
    rw [← hS]; ring
  have h1 : ‖∑ k ∈ (range k0).erase ν, b k * (E l k w - 1)‖ ≤ C * W * ‖E l ν w‖ := by
    calc _ ≤ ∑ k ∈ (range k0).erase ν, C * ‖E l ν w‖ * wt b l ν k := by
          refine norm_sum_le_of_le _ fun k hk => ?_
          have h2 := ne_of_mem_erase hk
          have h3 := hC k (mem_range.1 (mem_of_mem_erase hk)) h2
          have hl := H.freq.pos k
          rw [norm_mul, wt, ite_eq_right h2]
          calc _ ≤ ‖b k‖ * (C * l k * ‖E l ν w‖) := by gcongr
            _ = C * ‖E l ν w‖ * (‖b k‖ * (l k * 1)) := by ring
            _ ≤ _ := by gcongr; exact Real.one_le_exp (by linarith)
      _ = C * ‖E l ν w‖ * ∑ k ∈ (range k0).erase ν, wt b l ν k := by rw [mul_sum]
      _ ≤ C * ‖E l ν w‖ * W := by
          gcongr; exact H.summable_wt.sum_le_tsum _ fun k _ => wt_nonneg H.freq ν k
      _ = _ := by ring
  have h2 : ‖F b l 0 0 - b ν - T‖ ≤ ‖F b l 0 0 - b ν‖ + W / κ :=
    (norm_sub_le _ _).trans (by gcongr)
  rw [e]
  calc _ ≤ C * W * ‖E l ν w‖ + (‖F b l 0 0 - b ν‖ + W / κ) * (D * ‖E l ν w‖)
        + W / κ * ‖E l ν w‖ := by
        refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add h1 ?_)) ?_)
        · rw [norm_mul]
          exact mul_le_mul h2 hD (norm_nonneg _) ((norm_nonneg _).trans h2)
        · rw [norm_mul]; gcongr
    _ = _ := by ring

/-- There is a level `y` at which the terms from the index `k0` on, relative to the term `ν`, have
the sum of squares `s`. -/
lemma exists_level {k0 : ℕ} (hk : ν < k0) {y1 s : ℝ} (hy : -Y < y1) (hy1 : y1 ≤ 0)
    (hA : ∃ k, k0 ≤ k ∧ c b l ν y1 ≤ c b l k y1) (hs1 : s ≤ 1)
    (hs : (∑' j, ‖b (k0 + j)‖) ^ 2 ≤ s) :
    ∃ y, y1 ≤ y ∧ y ≤ 0 ∧
      (Summable fun j => ‖b (k0 + j)‖ * rexp (-((l (k0 + j) - l ν) * y))) ∧
      ∑' j, (‖b (k0 + j)‖ * rexp (-((l (k0 + j) - l ν) * y))) ^ 2 = s := by
  have hi : Function.Injective fun j => k0 + j := fun i j h => Nat.add_left_cancel h
  let f : ℕ → ℝ → ℝ := fun j y => ‖b (k0 + j)‖ * rexp (-((l (k0 + j) - l ν) * y))
  have hf0 : ∀ j y, 0 ≤ f j y := fun j y => by positivity
  have hs1' : Summable fun j => f j y1 := by
    refine (((H.summ y1 hy).comp_injective hi).mul_right (rexp (l ν * y1))).congr fun j => ?_
    simp only [f, Function.comp, c]
    rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hle : ∀ j y, y1 ≤ y → f j y ≤ f j y1 := fun j y h => by
    have : l ν < l (k0 + j) := H.freq.strictMono (by omega)
    simp only [f]; gcongr
  have hsum : ∀ y, y1 ≤ y → Summable fun j => f j y := fun y h =>
    Summable.of_nonneg_of_le (fun j => hf0 j y) (fun j => hle j y h) hs1'
  have hsq : ∀ y, y1 ≤ y → Summable fun j => f j y ^ 2 := fun y h => by
    have := summable_sq (h := fun j => ((f j y : ℝ) : ℂ)) (by simpa using (hsum y h).norm)
    simpa using this
  have hcont : ContinuousOn (fun y => ∑' j, f j y ^ 2) (Set.Icc y1 0) := by
    refine continuousOn_tsum (u := fun j => f j y1 ^ 2) (fun j => by fun_prop) (hsq y1 le_rfl)
      fun j y hy => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (hf0 j y) (hle j y hy.1) 2
  have h0 : ∑' j, f j 0 ^ 2 ≤ s := by
    refine le_trans ?_ hs
    have := tsum_sq_le_sq (fun j => norm_nonneg (b (k0 + j))) (H.summ_b.comp_injective hi)
    simpa [f] using this
  have h1 : 1 ≤ ∑' j, f j y1 ^ 2 := by
    obtain ⟨k, hk0, hk1⟩ := hA
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk0
    refine le_trans ?_ ((hsq y1 le_rfl).le_tsum j fun i _ => sq_nonneg _)
    rw [c, H.top, one_mul, c] at hk1
    have h2 : 1 ≤ f j y1 := by
      have e : f j y1 = ‖b (k0 + j)‖ * rexp (-(l (k0 + j) * y1)) * rexp (l ν * y1) := by
        simp only [f]; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      calc (1 : ℝ) = rexp (-(l ν * y1)) * rexp (l ν * y1) := by rw [← Real.exp_add]; simp
        _ ≤ _ := by rw [e]; gcongr
    exact one_le_pow₀ h2
  obtain ⟨y, hyI, hyv⟩ := intermediate_value_Icc' hy1 hcont ⟨h0, hs1.trans h1⟩
  exact ⟨y, hyI.1, hyI.2, hsum y hyI.1, hyv⟩

/-- The common part of the two cases. The hypothesis `hN` is the conclusion of `no_perturbation` for
the given `ε` and `η`. -/
lemma no_level (hℓ : 0 < ℓ) (hp : 3 ≤ p) {ε η : ℝ} (hε0 : 0 < ε) (hε : ε * (2 * ℓ) ≤ 1)
    (hN : ∀ (u v : ℝ) (l : ℕ → ℝ) (h : ℕ → ℂ) (e : ℝ → ℂ) (B : Set ℝ), u < v →
      Freq q l → 2 / (v - u) / l 0 ≤ η → (Summable fun i => ‖h i‖) → ∑' i, ‖h i‖ ^ 2 = ε ^ 2 →
      MeasurableSet B → (iv u v).real B ≤ η → (∀ t ∈ Set.Ioc u v, ‖e t‖ ≤ η) →
      ¬ ∀ t ∈ Set.Ioc u v, t ∉ B → 1 - η ≤ ‖1 + G h l t + e t‖)
    (hpη : 4 / p ≤ η) {R : ℝ} (hR : 0 < R) (hRp : R ≤ p) {k0 : ℕ} (hk : ν < k0)
    (hfreq : Freq q fun j => l (k0 + j) - l ν) (hRη : 1 / R / (l k0 - l ν) ≤ η)
    {κ C D y1 : ℝ} (hκ0 : 0 < κ) (hκ : ∀ k, k0 ≤ k → κ ≤ l k) (hC0 : 0 ≤ C)
    (hy : -Y < y1) (hy1 : y1 ≤ 0) (hA : ∃ k, k0 ≤ k ∧ c b l ν y1 ≤ c b l k y1)
    (hC : ∀ w : ℂ, |w.re| ≤ R → y1 ≤ w.im → w.im ≤ 0 → ∀ k, k < k0 → k ≠ ν →
      ‖E l k w - 1‖ ≤ C * l k * ‖E l ν w‖)
    (hD : ∀ w : ℂ, |w.re| ≤ R → y1 ≤ w.im → w.im ≤ 0 → ‖E l ν w - 1‖ ≤ D * ‖E l ν w‖)
    (hW : (∑' k, wt b l ν k) / κ ≤ ε * (ℓ / 3))
    (hsum : C * (∑' k, wt b l ν k) + (‖F b l 0 0 - b ν‖ + (∑' k, wt b l ν k) / κ) * D
        + (∑' k, wt b l ν k) / κ ≤ η * (ℓ / 3)) : False := by
  have hp0 : 0 < p := by linarith
  have hlt : -R < R := by linarith
  set Φ₀ := F b l 0 0 with hΦ
  have h2p : 2 / p ≤ 2 / 3 := by gcongr
  have hge : ℓ / 3 ≤ ‖Φ₀‖ := le_trans (by nlinarith) H.ge_zero
  have hle : ‖Φ₀‖ ≤ 2 * ℓ := H.le_zero.trans (by nlinarith)
  have hΦ0 : 0 < ‖Φ₀‖ := lt_of_lt_of_le (by positivity) hge
  have hΦne : Φ₀ ≠ 0 := norm_pos_iff.1 hΦ0
  have hWnn : 0 ≤ ∑' j, ‖b (k0 + j)‖ := tsum_nonneg fun _ => norm_nonneg _
  obtain ⟨y, hyl, hy0, hysum, hyv⟩ := H.exists_level hk hy hy1 hA (s := (ε * ‖Φ₀‖) ^ 2)
    (pow_le_one₀ (by positivity) (le_trans (by gcongr) hε))
    (pow_le_pow_left₀ hWnn (((H.tail_le hk hκ0 hκ).trans hW).trans (by gcongr)) 2)
  let h : ℕ → ℂ := fun j => b (k0 + j) * ((rexp (-((l (k0 + j) - l ν) * y)) : ℝ) : ℂ) / Φ₀
  have hh : ∀ j, ‖h j‖ = ‖b (k0 + j)‖ * rexp (-((l (k0 + j) - l ν) * y)) / ‖Φ₀‖ := fun j => by
    simp only [h]
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  let e : ℝ → ℂ := fun t =>
    (∑ k ∈ range k0, b k * E l k ⟨t, y⟩ - Φ₀ * E l ν ⟨t, y⟩) / (Φ₀ * E l ν ⟨t, y⟩)
  have hη : 0 < η := lt_of_lt_of_le (by positivity) hpη
  have hEn : ∀ t, 0 < ‖E l ν ⟨t, y⟩‖ := fun t => by rw [norm_E]; positivity
  refine hN (-R) R _ h e B hlt hfreq ?_ ?_ ?_ H.meas ?_ ?_ ?_
  · refine le_trans (le_of_eq ?_) hRη
    rw [add_zero]; congr 1; field_simp; ring
  · simp only [hh]; exact hysum.div_const _
  · simp only [hh, div_pow]
    rw [tsum_div_const, hyv]; field_simp
  · have h1 := H.bad R hR hRp
    have h2 : (iv (-R) R).real B = (2 * R)⁻¹ * volume.real (B ∩ Set.Ioc (-R) R) := by
      have h3 : (0 : ℝ) ≤ (R - -R)⁻¹ := by rw [inv_nonneg]; linarith
      rw [iv, measureReal_def, Measure.smul_apply, Measure.restrict_apply H.meas, smul_eq_mul,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal h3, ← measureReal_def]
      congr 2; ring
    rw [h2]
    calc _ ≤ (2 * R)⁻¹ * (2 * R / p ^ 2) := by gcongr
      _ = 1 / p ^ 2 := by field_simp
      _ ≤ 4 / p := by rw [div_le_div_iff₀ (by positivity) hp0]; nlinarith
      _ ≤ η := hpη
  · intro t ht
    have hre : |(⟨t, y⟩ : ℂ).re| ≤ R := abs_le.2 ⟨ht.1.le, ht.2⟩
    have h1 := H.low_le hk hκ0 hκ hC0 (hC ⟨t, y⟩ hre hyl hy0) (hD ⟨t, y⟩ hre hyl hy0)
    simp only [e]
    rw [norm_div, norm_mul, div_le_iff₀ (mul_pos hΦ0 (hEn t))]
    refine h1.trans ?_
    calc _ ≤ η * (ℓ / 3) * ‖E l ν ⟨t, y⟩‖ := by gcongr
      _ ≤ η * ‖Φ₀‖ * ‖E l ν ⟨t, y⟩‖ := by gcongr
      _ = _ := by ring
  · intro t _ htB
    have hYy : -Y < y := by linarith
    have hEne : E l ν ⟨t, y⟩ ≠ 0 := norm_pos_iff.1 (hEn t)
    have hterm : ∀ k, coef b l y k * ex (l k) t = b k * E l k ⟨t, y⟩ := fun k =>
      term_eq b l k ⟨t, y⟩
    have hsF := summable_term (H.summ_coef hYy) l t
    have e1 : F b l y t = ∑ k ∈ range k0, b k * E l k ⟨t, y⟩
        + G h (fun j => l (k0 + j) - l ν) t * (Φ₀ * E l ν ⟨t, y⟩) := by
      rw [F, G, ← hsF.sum_add_tsum_nat_add k0, G, ← tsum_mul_right]
      simp only [hterm]
      congr 1
      refine tsum_congr fun j => ?_
      rw [add_comm j k0]
      have e2 : E l (k0 + j) ⟨t, y⟩ = ((rexp (-((l (k0 + j) - l ν) * y)) : ℝ) : ℂ)
          * ex (l (k0 + j) - l ν) t * E l ν ⟨t, y⟩ := by
        have ht := term_eq (fun _ => 1) l (k0 + j) ⟨t, y⟩
        have hn := term_eq (fun _ => 1) l ν ⟨t, y⟩
        rw [one_mul, coef, one_mul] at ht hn
        rw [E, E, ← ht, ← hn]
        simp only [ex]
        rw [Complex.ofReal_exp, Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_add,
          ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
        congr 1; push_cast; ring
      rw [e2]; simp only [h]; field_simp
    have e2 : 1 + G h (fun j => l (k0 + j) - l ν) t + e t
        = F b l y t / (Φ₀ * E l ν ⟨t, y⟩) := by
      rw [e1]; simp only [e]; field_simp; ring
    rw [e2, norm_div, norm_mul, le_div_iff₀ (mul_pos hΦ0 (hEn t))]
    have h1 := H.lower t y htB hYy (hy0.trans hp0.le) ν
    rw [c, H.top, one_mul] at h1
    rw [norm_E]
    refine le_trans ?_ h1
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have h3 : 0 < 2 / p := by positivity
    have h4 : 4 / p = 2 * (2 / p) := by ring
    rcases le_total (1 - η) 0 with h5 | h5
    · refine (mul_nonpos_of_nonpos_of_nonneg h5 hΦ0.le).trans ?_
      have : 0 ≤ 1 - 2 / p := by linarith
      positivity
    · calc _ ≤ (1 - η) * ((1 + 2 / p) * ℓ) := by gcongr; exact H.le_zero
        _ ≤ (1 - 2 * (2 / p)) * ((1 + 2 / p) * ℓ) := by gcongr; linarith
        _ ≤ _ := by nlinarith [mul_pos (mul_pos h3 h3) hℓ, mul_pos h3 hℓ]

end Resc

lemma Freq.exists_gt {q : ℝ} {l : ℕ → ℝ} (H : Freq q l) (Λ : ℝ) : ∃ k, Λ < l k := by
  have h : ∀ k, q ^ k * l 0 ≤ l k := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      have := H.one_lt
      calc _ = q * (q ^ k * l 0) := by ring
        _ ≤ q * l k := by gcongr
        _ ≤ _ := H.gap k
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (Λ / l 0) H.one_lt
  exact ⟨k, ((div_lt_iff₀ H.zero).1 hk).trans_le (h k)⟩

lemma one_le_norm_E {l : ℕ → ℝ} {k : ℕ} (hl : 0 < l k) {w : ℂ} (hw : w.im ≤ 0) :
    1 ≤ ‖E l k w‖ := by
  rw [norm_E]
  exact Real.one_le_exp (neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos hl.le hw))

/-- There is no sequence of rescaled series with the properties `Resc` for a positive `ℓ`. -/
theorem no_resc {q ℓ : ℝ} (hℓ : 0 < ℓ) {b : ℕ → ℕ → ℂ} {l : ℕ → ℕ → ℝ} {ν : ℕ → ℕ}
    {B : ℕ → Set ℝ} {Y : ℕ → ℝ} (H : ∀ m, Resc q ℓ (pm m) (b m) (l m) (ν m) (B m) (Y m)) :
    False := by
  have hq := (H 0).freq.one_lt
  have hg := one_lt_gc hq
  obtain ⟨lam, ζ, hlam0, -, -, hlam, hconv⟩ := exists_limit hℓ H
  have hW := wt_tendsto hlam0 H hlam hconv
  obtain ⟨ε₀, hε₀, hP⟩ := no_perturbation hq
  obtain ⟨ε, hε0, hεε, hε⟩ : ∃ ε, 0 < ε ∧ ε ≤ ε₀ ∧ ε * (2 * ℓ) ≤ 1 :=
    ⟨min ε₀ (1 / (2 * ℓ)), lt_min hε₀ (by positivity), min_le_left _ _, by
      calc _ ≤ 1 / (2 * ℓ) * (2 * ℓ) := by gcongr; exact min_le_right _ _
        _ = 1 := by field_simp⟩
  obtain ⟨η, hη, hN⟩ := hP ε hε0 hεε
  have hpη : ∀ᶠ m in UF, 4 / pm m ≤ η := by
    have : Tendsto (fun m => 4 / pm m) UF (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_pm
    exact this.eventually_le_const hη
  rcases hlam0.eq_or_lt with h0 | h0
  · -- the case `λ = 0`
    rw [← h0] at hlam
    obtain ⟨Λ, hΛ1, hΛ2⟩ : ∃ Λ : ℝ, 1 ≤ Λ ∧ 1 / η + 1 ≤ Λ :=
      ⟨max 1 (1 / η + 1), le_max_left _ _, le_max_right _ _⟩
    have t1 : Tendsto (fun m => (∑' k, wt (b m) (l m) (ν m) k) / 1) UF (𝓝 (0 / 1)) :=
      hW.div_const 1
    have t2 : Tendsto (fun m => 2 * rexp Λ * (∑' k, wt (b m) (l m) (ν m) k)
        + (2 * ℓ + 1 + (∑' k, wt (b m) (l m) (ν m) k) / 1) * (2 * l m (ν m))
        + (∑' k, wt (b m) (l m) (ν m) k) / 1) UF
        (𝓝 (2 * rexp Λ * 0 + (2 * ℓ + 1 + 0 / 1) * (2 * 0) + 0 / 1)) :=
      ((hW.const_mul _).add ((tendsto_const_nhds.add t1).mul (hlam.const_mul 2))).add t1
    rw [zero_div] at t1
    rw [show 2 * rexp Λ * 0 + (2 * ℓ + 1 + 0 / 1) * (2 * 0) + 0 / 1 = (0 : ℝ) by simp] at t2
    obtain ⟨m, h1, h2, h3, h4, h5⟩ := (hpη.and ((t1.eventually_le_const
      (show 0 < ε * (ℓ / 3) by positivity)).and ((t2.eventually_le_const
      (show 0 < η * (ℓ / 3) by positivity)).and ((hlam.eventually_lt_const
      (show (0 : ℝ) < 1 / 2 by norm_num)).and (coef_small le_rfl H hlam (by rwa [← h0] at hconv)
      (show (0 : ℝ) < 1 / 2 by norm_num) (Real.exp_pos (-Λ))))))).exists
    have hF := (H m).freq
    have hp := three_le_pm m
    have hν := hF.pos (ν m)
    classical
    let k0 := Nat.find (hF.exists_gt Λ)
    have hk0 : Λ < l m k0 := Nat.find_spec (hF.exists_gt Λ)
    have hlow : ∀ k, k < k0 → l m k ≤ Λ := fun k hk => not_lt.1 (Nat.find_min _ hk)
    have hhigh : ∀ k, k0 ≤ k → Λ < l m k := fun k hk => hk0.trans_le (hF.strictMono.monotone hk)
    have hk : ν m < k0 := by
      by_contra hc
      linarith [hhigh _ (not_lt.1 hc)]
    have hgap : q * l m (ν m) ≤ l m (k0 + 0) := hF.lt_gap hk
    have hnorm : ∀ w : ℂ, |w.re| ≤ 1 → -1 ≤ w.im → w.im ≤ 0 → ‖w‖ ≤ 2 := fun w a1 a2 a3 =>
      (Complex.norm_le_abs_re_add_abs_im w).trans (by rw [abs_of_nonpos a3]; linarith)
    refine (H m).no_level hℓ hp hε0 hε hN h1 one_pos (by linarith) hk
      ((hF.shift k0).sub hν.le hgap) ?_ (κ := 1) (C := 2 * rexp Λ) (D := 2 * l m (ν m)) (y1 := -1)
      one_pos (fun k hk => hΛ1.trans (hhigh k hk).le) (by positivity)
      (by linarith [(H m).one_lt]) (by norm_num) ?_ ?_ ?_ h2 ?_
    · have h6 : 1 / η ≤ l m k0 - l m (ν m) := by linarith
      rw [div_one]
      calc _ ≤ 1 / (1 / η) := by gcongr
        _ = η := one_div_one_div η
    · obtain ⟨k, hk2⟩ := (H m).two
      have hle1 := (H m).le_one k
      refine ⟨k, ?_, ?_⟩
      · by_contra hc
        have h6 := hlow k (not_le.1 hc)
        have h7 : 1 / 2 ≤ l m k := by
          linarith [Real.add_one_le_exp (-l m k)]
        rcases eq_or_ne k (ν m) with h8 | h8
        · rw [h8] at h7; linarith
        · have h9 := h5 k h8 h7
          have h10 : rexp (-Λ) ≤ rexp (-l m k) := by gcongr
          linarith [Real.exp_pos (-Λ)]
      · rw [c, c, (H m).top, hk2, mul_assoc, ← Real.exp_add]
        have h6 : rexp (l m (ν m)) ≤ 2 := by
          have h7 := Real.add_one_le_exp (-l m (ν m))
          have h8 : rexp (l m (ν m)) * rexp (-l m (ν m)) = 1 := by rw [← Real.exp_add]; simp
          nlinarith [Real.exp_pos (l m (ν m))]
        rw [show -l m k + -(l m k * -1) = 0 by ring, Real.exp_zero,
          show -(l m (ν m) * -1) = l m (ν m) by ring]
        linarith
    · intro w hw1 hw2 hw3 k hk _
      have hl := hF.pos k
      calc _ ≤ rexp (-(l m k * w.im)) * (l m k * ‖w‖) := norm_E_sub_one_le hl hw3
        _ ≤ rexp Λ * (l m k * 2) := by
            gcongr
            · nlinarith [hlow k hk]
            · exact hnorm w hw1 hw2 hw3
        _ = 2 * rexp Λ * l m k * 1 := by ring
        _ ≤ _ := by gcongr; exact one_le_norm_E hν hw3
    · intro w hw1 hw2 hw3
      have h6 := norm_E_sub_one_le hν hw3
      rw [← norm_E] at h6
      calc _ ≤ ‖E (l m) (ν m) w‖ * (l m (ν m) * 2) := by
            refine h6.trans ?_
            gcongr; exact hnorm w hw1 hw2 hw3
        _ = _ := by ring
    · refine le_trans ?_ h3
      have h6 : ‖F (b m) (l m) 0 0 - b m (ν m)‖ ≤ 2 * ℓ + 1 := by
        refine (norm_sub_le _ _).trans (add_le_add ((H m).le_zero.trans ?_) (H m).top.le)
        have : 2 / pm m ≤ 1 := by rw [div_le_one (by linarith)]; linarith
        nlinarith
      gcongr
  · -- the case `λ > 0`
    have hb := top_tendsto h0 H hlam hconv
    have hΦ : Tendsto (fun m => F (b m) (l m) 0 0) UF (𝓝 ζ) := by
      have := (hconv {0} (by simp) isCompact_singleton).tendsto_at (Set.mem_singleton 0)
      simpa [Lim, Phi] using this
    obtain ⟨κ, hκ⟩ : ∃ κ, κ = lam / 2 := ⟨_, rfl⟩
    have hκ0 : 0 < κ := by rw [hκ]; positivity
    have hq1 : 0 < q - 1 := by linarith
    obtain ⟨R, hR⟩ : ∃ R, R = 1 / (η * ((q - 1) * κ)) := ⟨_, rfl⟩
    have hR0 : 0 < R := by rw [hR]; positivity
    have t1 : Tendsto (fun m => (∑' k, wt (b m) (l m) (ν m) k) / κ) UF (𝓝 (0 / κ)) :=
      hW.div_const κ
    have t2 : Tendsto (fun m => (R + gc q / κ) * (∑' k, wt (b m) (l m) (ν m) k)
        + (‖F (b m) (l m) 0 0 - b m (ν m)‖ + (∑' k, wt (b m) (l m) (ν m) k) / κ) * 2
        + (∑' k, wt (b m) (l m) (ν m) k) / κ) UF
        (𝓝 ((R + gc q / κ) * 0 + (‖ζ - ζ‖ + 0 / κ) * 2 + 0 / κ)) :=
      ((hW.const_mul _).add (((hΦ.sub hb).norm.add t1).mul_const 2)).add t1
    rw [zero_div] at t1
    rw [show (R + gc q / κ) * 0 + (‖ζ - ζ‖ + 0 / κ) * 2 + 0 / κ = (0 : ℝ) by simp] at t2
    obtain ⟨m, h1, h2, h3, h4, h5⟩ := (hpη.and ((t1.eventually_le_const
      (show 0 < ε * (ℓ / 3) by positivity)).and ((t2.eventually_le_const
      (show 0 < η * (ℓ / 3) by positivity)).and ((hlam.eventually_const_le
      (show κ < lam by linarith)).and (tendsto_pm.eventually_ge_atTop R))))).exists
    have hF := (H m).freq
    have hν := hF.pos (ν m)
    have hgap : q * l m (ν m) ≤ l m (ν m + 1 + 0) := hF.lt_gap (Nat.lt_succ_self _)
    obtain ⟨y1, hy1, hy2, k, hk1, hk2⟩ := (H m).later
    refine (H m).no_level hℓ (three_le_pm m) hε0 hε hN h1 hR0 h5 (Nat.lt_succ_self (ν m))
      ((hF.shift (ν m + 1)).sub hν.le hgap) ?_ (κ := κ) (C := R + gc q / κ) (D := 2) (y1 := y1)
      hκ0 (fun k hk => h4.trans (hF.strictMono.monotone (by omega))) (by positivity)
      hy1 hy2 ⟨k, hk1, hk2⟩ ?_ ?_ h2 h3
    · have h6 : (q - 1) * κ ≤ l m (ν m + 1) - l m (ν m) := by
        rw [add_zero] at hgap; nlinarith
      calc _ ≤ 1 / R / ((q - 1) * κ) := by gcongr
        _ = η := by rw [hR]; field_simp
    · intro w hw1 _ hw3 k hk hkν
      have hl := hF.pos k
      have hkν' : k < ν m := by omega
      obtain ⟨d, hd⟩ : ∃ d, d = l m (ν m) - l m k := ⟨_, rfl⟩
      have hd1 : κ / gc q ≤ d := by
        have h6 := hF.le_abs_sub hkν h4
        rwa [abs_sub_comm, abs_of_pos (sub_pos.2 (hF.strictMono hkν')), ← hd] at h6
      have hd0 : 0 < d := lt_of_lt_of_le (by positivity) hd1
      have h7 : -w.im ≤ gc q / κ * rexp (-(d * w.im)) := by
        have h8 : -(d * w.im) ≤ rexp (-(d * w.im)) := by
          linarith [Real.add_one_le_exp (-(d * w.im))]
        calc _ = 1 / d * (-(d * w.im)) := by field_simp
          _ ≤ 1 / d * rexp (-(d * w.im)) := by gcongr
          _ ≤ 1 / (κ / gc q) * rexp (-(d * w.im)) := by gcongr
          _ = _ := by rw [one_div_div]
      have h9 : 1 ≤ rexp (-(d * w.im)) :=
        Real.one_le_exp (neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos hd0.le hw3))
      have h10 : ‖w‖ ≤ (R + gc q / κ) * rexp (-(d * w.im)) := by
        refine (Complex.norm_le_abs_re_add_abs_im w).trans ?_
        rw [abs_of_nonpos hw3, add_mul]
        refine add_le_add (hw1.trans ?_) h7
        exact le_mul_of_one_le_right hR0.le h9
      calc _ ≤ rexp (-(l m k * w.im)) * (l m k * ‖w‖) := norm_E_sub_one_le hl hw3
        _ ≤ rexp (-(l m k * w.im)) * (l m k * ((R + gc q / κ) * rexp (-(d * w.im)))) := by gcongr
        _ = (R + gc q / κ) * l m k * (rexp (-(l m k * w.im)) * rexp (-(d * w.im))) := by ring
        _ = _ := by rw [norm_E, ← Real.exp_add, hd]; congr 2; ring
    · intro w _ _ hw3
      have h6 := one_le_norm_E hν hw3
      refine (norm_sub_le _ _).trans ?_
      rw [norm_one]; linarith

end HadamardGapLowerGrowth
