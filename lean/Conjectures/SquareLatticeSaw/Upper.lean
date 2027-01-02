import Conjectures.SquareLatticeSaw.GridBound

/-!
# The simpler upper endpoint `μ ≤ b_w [(2d)^2 w^{2d}]^{1/w}`
-/

namespace SquareLatticeSaw

open Finset Filter Topology

variable {d : ℕ}

/-- `B = (2d)^2 w^{2d}`. -/
noncomputable def Bconst (d w : ℕ) : ℝ := (2 * d : ℝ) ^ 2 * (w : ℝ) ^ (2 * d)

theorem one_le_Bconst (hd : 1 ≤ d) (hw : 1 ≤ w) : 1 ≤ Bconst d w := by
  unfold Bconst
  have h1 : (1 : ℝ) ≤ 2 * d := by have : (1 : ℝ) ≤ d := by exact_mod_cast hd
                                  linarith
  have h2 : (1 : ℝ) ≤ (w : ℝ) ^ (2 * d) := one_le_pow₀ (by exact_mod_cast hw)
  nlinarith [one_le_pow₀ (n := 2) h1]

theorem bw_le_two_d (hd : 1 ≤ d) (hw : 1 ≤ w) : bw d w ≤ 2 * d := by
  obtain ⟨-, h1, h2, h3⟩ := one_le_bw_le_muTube_le_mu (⟨0, hd⟩ : Fin d) hw
  linarith

theorem Bconst_nonneg (d w : ℕ) : 0 ≤ Bconst d w := by unfold Bconst; positivity

theorem exitWeight_le_B {o : Pt d} {w : ℕ} (hd : 1 ≤ d) (hw : 1 ≤ w) {x : Pt d}
    (hx : OnFace (corner o w x) w x) : exitWeight o w (zw d w) x ≤ Bconst d w := by
  refine (exitWeight_le_face hw hx).trans ?_
  unfold Bconst
  have := bw_le_two_d hd hw
  have h0 : (0 : ℝ) ≤ 2 * d * (w : ℝ) ^ (2 * d) := by positivity
  nlinarith

/-- One decomposition step for the weights. -/
theorem W_cutSaws_succ_le {o : Pt d} {w : ℕ} (hw : 1 ≤ w) {z : ℝ} (hz : 0 ≤ z) (x : Pt d)
    (m K : ℕ) {M : ℝ}
    (h : ∀ y, OnFace (corner o w y) w y → ∀ m', W z (cutSaws o w y m' K) ≤ M) :
    W z (cutSaws o w x m (K + 1)) ≤ exitWeight o w z x * M := by
  classical
  refine (W_mono hz (cutSaws_succ_subset hw x m K)).trans ?_
  unfold W
  refine (sum_biUnion_le' _ _ _ fun γ => wt_nonneg hz γ).trans ?_
  unfold exitWeight
  rw [sum_mul]
  refine sum_le_sum fun p hp => ?_
  split_ifs with hc
  · have hα := (mem_sawsIn.mp (mem_product.mp hp).1).1
    rw [sum_image (fun _ _ _ _ e => List.append_cancel_left e)]
    have hy := (onFace_of_cut hw
      (by simp only [nextEntry]; exact adj_add_dir _ _) hc).2
    calc ∑ τ ∈ cutSaws o w (nextEntry x p) (m - len p.1 - 1) K, wt z (p.1 ++ τ)
        = z ^ (len p.1 + 1) * W z (cutSaws o w (nextEntry x p) (m - len p.1 - 1) K) := by
          rw [W, mul_sum]
          refine sum_congr rfl fun τ hτ => ?_
          have hτs := (mem_saws.mp (mem_filter.mp hτ).1).1
          rw [wt, wt, len_append (List.ne_nil_of_length_pos hα.length_pos)
            (List.ne_nil_of_length_pos hτs.length_pos), ← pow_add]
          congr 1; ring
      _ ≤ z ^ (len p.1 + 1) * M := mul_le_mul_of_nonneg_left (h _ hy _) (by positivity)
  · simp

theorem W_cutSaws_zero_le {o : Pt d} {w : ℕ} (hw : 1 ≤ w) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1)
    (x : Pt d) (m : ℕ) : W z (cutSaws o w x m 0) ≤ crude d w := by
  refine le_trans (W_mono hz0 ?_) (W_cellSaws_le (o := o) hz0 hz1 x)
  intro γ hγ
  obtain ⟨h1, h2⟩ := mem_filter.mp hγ
  exact mem_cellSaws_of_cuts_zero hw (mem_saws.mp h1).1 h2

/-- Walks starting at an entry vertex. -/
theorem W_cutSaws_face_le {o : Pt d} {w : ℕ} (hd : 1 ≤ d) (hw : 1 ≤ w) (K : ℕ) :
    ∀ y, OnFace (corner o w y) w y → ∀ m,
      W (zw d w) (cutSaws o w y m K) ≤ crude d w * Bconst d w ^ K := by
  have hz := zw_pos d w
  have hz1 := zw_le_one d w
  induction K with
  | zero => intro y _ m; simpa using W_cutSaws_zero_le hw hz.le hz1 y m
  | succ K ih =>
    intro y hy m
    refine (W_cutSaws_succ_le hw hz.le y m K ih).trans ?_
    calc exitWeight o w (zw d w) y * (crude d w * Bconst d w ^ K)
        ≤ Bconst d w * (crude d w * Bconst d w ^ K) :=
          mul_le_mul_of_nonneg_right (exitWeight_le_B hd hw hy)
            (mul_nonneg (crude_nonneg d w) (pow_nonneg (Bconst_nonneg d w) K))
      _ = crude d w * Bconst d w ^ (K + 1) := by ring

/-- For a fixed grid, the walks of length `m` from any `x` with exactly `K` cuts have
weight at most `C_w B^K`, with `C_w = 2d · (crude d w)^2` independent of `m` and `K`. -/
theorem W_cutSaws_le {o : Pt d} {w : ℕ} (hd : 1 ≤ d) (hw : 1 ≤ w) (x : Pt d) (m K : ℕ) :
    W (zw d w) (cutSaws o w x m K) ≤ 2 * d * crude d w ^ 2 * Bconst d w ^ K := by
  have hz := zw_pos d w
  have hz1 := zw_le_one d w
  have hN := crude_one_le hd hw
  have hB := one_le_Bconst hd hw
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  cases K with
  | zero =>
    refine (W_cutSaws_zero_le hw hz.le hz1 x m).trans ?_
    simp only [pow_zero, mul_one]
    nlinarith
  | succ K =>
    have hN0 := crude_nonneg d w
    have hBK := pow_nonneg (Bconst_nonneg d w) K
    refine (W_cutSaws_succ_le hw hz.le x m K (W_cutSaws_face_le hd hw K)).trans ?_
    calc exitWeight o w (zw d w) x * (crude d w * Bconst d w ^ K)
        ≤ 2 * d * crude d w * (crude d w * Bconst d w ^ K) :=
          mul_le_mul_of_nonneg_right (exitWeight_le_crude hz.le hz1 x) (mul_nonneg hN0 hBK)
      _ ≤ 2 * d * crude d w * (crude d w * Bconst d w ^ K) * Bconst d w := by
          have : 0 ≤ 2 * d * crude d w * (crude d w * Bconst d w ^ K) := by
            have : (0 : ℝ) ≤ 2 * d := by positivity
            exact mul_nonneg (mul_nonneg this hN0) (mul_nonneg hN0 hBK)
          nlinarith
      _ = 2 * d * crude d w ^ 2 * Bconst d w ^ (K + 1) := by ring

/-- Exponential growth beats any linear factor. -/
theorem le_of_pow_le_linear_mul_pow {μ R A : ℝ} (hR : 0 < R)
    (h : ∀ n : ℕ, μ ^ n ≤ A * (n + 1) * R ^ n) : μ ≤ R := by
  by_contra hlt
  push Not at hlt
  set ρ := μ / R
  have hρ : 1 < ρ := by rw [lt_div_iff₀ hR]; linarith
  have h1 := tendsto_pow_const_div_const_pow_of_one_lt 1 hρ
  have h0 := tendsto_pow_const_div_const_pow_of_one_lt 0 hρ
  have hsum := ((h1.add h0).const_mul A)
  simp only [add_zero, mul_zero] at hsum
  obtain ⟨n, hn⟩ := (hsum.eventually (gt_mem_nhds (zero_lt_one' ℝ))).exists
  have hρn : 0 < ρ ^ n := pow_pos (by linarith) n
  have key := h n
  have hμ : μ = ρ * R := by simp only [ρ]; field_simp
  rw [hμ, mul_pow] at key
  have hRn : 0 < R ^ n := pow_pos hR n
  have : ρ ^ n ≤ A * (n + 1) := le_of_mul_le_mul_right (by linarith) hRn
  have e : A * ((n : ℝ) ^ 1 / ρ ^ n + (n : ℝ) ^ 0 / ρ ^ n) = A * (n + 1) / ρ ^ n := by
    field_simp
  rw [e, div_lt_one hρn] at hn
  linarith

/-- **Section 3.** The simpler upper endpoint: `μ ≤ b_w [(2d)^2 w^{2d}]^{1/w}`. -/
theorem mu_le_bw_mul_rpow (hd : 1 ≤ d) {w : ℕ} (hw : 1 ≤ w) :
    mu d ≤ bw d w * Bconst d w ^ ((w : ℝ)⁻¹) := by
  classical
  set z := zw d w
  have hz := zw_pos d w
  have hB := one_le_Bconst hd hw
  have hwpos : (0 : ℝ) < w := by exact_mod_cast hw
  set A := (w : ℝ) ^ d * (2 * d * crude d w ^ 2)
  set R := bw d w * Bconst d w ^ ((w : ℝ)⁻¹)
  have hRpos : 0 < R := mul_pos (bw_pos d w) (Real.rpow_pos_of_pos (by linarith) _)
  refine le_of_pow_le_linear_mul_pow (A := A) hRpos fun n => ?_
  refine (mu_pow_le n).trans ?_
  -- bound `c_n z^n`
  have hcover : saws (0 : Pt d) n ⊆ (box (0 : Pt d) w).biUnion fun o =>
      (range (n / w + 1)).biUnion fun K => cutSaws o w 0 n K := by
    intro γ hγ
    obtain ⟨hs, hl⟩ := mem_saws.mp hγ
    obtain ⟨o, ho, hK⟩ := exists_offset w hw hd hs
    have hlen : len γ = n := by simp [len, hl]
    refine mem_biUnion.mpr ⟨o, ho, mem_biUnion.mpr ⟨cuts o w γ, ?_, mem_filter.mpr ⟨hγ, rfl⟩⟩⟩
    rw [mem_range, Nat.lt_succ_iff, Nat.le_div_iff_mul_le (by omega)]
    omega
  have hcn : (sawCount d n : ℝ) * z ^ n ≤ A * (n + 1) * (Bconst d w ^ ((w : ℝ)⁻¹)) ^ n := by
    have e0 : (sawCount d n : ℝ) * z ^ n = W z (saws (0 : Pt d) n) := by
      rw [W, sawCount]
      rw [show (((saws (0 : Pt d) n).card : ℕ) : ℝ) * z ^ n = ∑ _γ ∈ saws (0 : Pt d) n, z ^ n by
        simp]
      refine sum_congr rfl fun γ hγ => ?_
      simp [wt, len, (mem_saws.mp hγ).2]
    rw [e0]
    refine (W_mono hz.le hcover).trans ?_
    unfold W
    refine (sum_biUnion_le' _ _ _ fun γ => wt_nonneg hz.le γ).trans ?_
    have hBn : Bconst d w ^ (n / w) ≤ (Bconst d w ^ ((w : ℝ)⁻¹)) ^ n := by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      apply Real.rpow_le_rpow_of_exponent_le hB
      rw [← div_eq_inv_mul]
      exact Nat.cast_div_le
    calc ∑ o ∈ box (0 : Pt d) w, ∑ γ ∈ (range (n / w + 1)).biUnion
          (fun K => cutSaws o w 0 n K), wt z γ
        ≤ ∑ o ∈ box (0 : Pt d) w, ∑ K ∈ range (n / w + 1), W z (cutSaws o w 0 n K) :=
          sum_le_sum fun o _ => sum_biUnion_le' _ _ _ fun γ => wt_nonneg hz.le γ
      _ ≤ ∑ _o ∈ box (0 : Pt d) w, ∑ _K ∈ range (n / w + 1),
            2 * d * crude d w ^ 2 * Bconst d w ^ (n / w) := by
          refine sum_le_sum fun o _ => sum_le_sum fun K hK => ?_
          refine (W_cutSaws_le hd hw 0 n K).trans ?_
          gcongr
          exact Nat.lt_succ_iff.mp (mem_range.mp hK)
      _ = (w : ℝ) ^ d * (n / w + 1 : ℕ) * (2 * d * crude d w ^ 2 * Bconst d w ^ (n / w)) := by
          rw [sum_const, sum_const, card_box, card_range, nsmul_eq_mul, nsmul_eq_mul]
          push_cast; ring
      _ ≤ (w : ℝ) ^ d * (n + 1) * (2 * d * crude d w ^ 2 * (Bconst d w ^ ((w : ℝ)⁻¹)) ^ n) := by
          gcongr
          · push_cast
            have : ((n / w : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.div_le_self n w
            linarith
      _ = A * (n + 1) * (Bconst d w ^ ((w : ℝ)⁻¹)) ^ n := by simp only [A]; ring
  -- divide by `z^n`
  have hzn : 0 < z ^ n := pow_pos hz n
  have hbz : bw d w ^ n * z ^ n = 1 := by
    rw [← mul_pow]; simp only [bw, z]; rw [inv_mul_cancel₀ hz.ne', one_pow]
  calc (sawCount d n : ℝ) = (sawCount d n : ℝ) * z ^ n * bw d w ^ n := by
        rw [mul_assoc, mul_comm (z ^ n), hbz, mul_one]
    _ ≤ A * (n + 1) * (Bconst d w ^ ((w : ℝ)⁻¹)) ^ n * bw d w ^ n :=
        mul_le_mul_of_nonneg_right hcn (pow_nonneg (bw_pos d w).le n)
    _ = A * (n + 1) * R ^ n := by simp only [R]; rw [mul_pow]; ring

end SquareLatticeSaw
