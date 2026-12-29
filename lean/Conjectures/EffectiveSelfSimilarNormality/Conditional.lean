import Conjectures.EffectiveSelfSimilarNormality.Averages

/-!
# Conditioning the orbit on two stopped prefixes
-/

open MeasureTheory Filter Topology Finset
open PisotRajchmanNormality
open scoped Finset

namespace EffectiveSelfSimilarNormality

variable {m : ℕ} {p l : Fin m → ℝ}

/-- A complex number is small if four real parts are small. -/
lemma norm_le_of_re {z : ℂ} {x : ℝ} (h1 : z.re ≤ x) (h2 : (-1 * z).re ≤ x)
    (h3 : (Complex.I * z).re ≤ x) (h4 : (-Complex.I * z).re ≤ x) : ‖z‖ ≤ 2 * x := by
  simp only [neg_mul, one_mul, Complex.neg_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    zero_mul, zero_sub, neg_neg] at h2 h3 h4
  refine (Complex.norm_le_abs_re_add_abs_im z).trans ?_
  have h5 : |z.re| ≤ x := abs_le.2 ⟨by linarith, h1⟩
  have h6 : |z.im| ≤ x := abs_le.2 ⟨by linarith, h4⟩
  linarith

/-- **The conditional averages at two levels.** For each `N` compare the conditional averages of the
functions `F k n` on the prefixes stopped at `v n + D N` and at `v n - K N`. The sums of the
differences are small, simultaneously over subexponentially many `k`. -/
theorem ae_condAvg_sub (hp : Weights p) (hl : ∀ j, 0 < l j) {κ : Type*} (F : κ → ℕ → Code m → ℂ)
    (hF : ∀ k n, Measurable (F k n)) (hF1 : ∀ k n ω, ‖F k n ω‖ ≤ 1) (G : ℕ → Finset κ)
    (hG : ∀ᶠ N : ℕ in atTop, (#(G N) : ℝ) ≤ Real.exp ((N : ℝ) ^ (1 / 4 : ℝ))) {v : ℕ} (hv : 1 ≤ v)
    (K D : ℕ → ℕ)
    (hKD : ∀ᶠ N : ℕ in atTop, (K N : ℝ) + D N + 1 ≤ 5 * (N : ℝ) ^ (1 / 4 : ℝ)) :
    ∀ᵐ ω ∂codeLaw p, ∀ᶠ N : ℕ in atTop, ∀ k ∈ G N,
      ‖∑ n ∈ range (N + 1), (condAvg p (hit l (v * n + D N)) (F k n) ω
        - condAvg p (hit l (v * n - K N)) (F k n) ω)‖ ≤ 2 * (N : ℝ) ^ (23 / 24 : ℝ) := by
  classical
  have hP := hp.isProbabilityMeasure_code
  let U : Finset ℂ := {1, -1, Complex.I, -Complex.I}
  have hU : #U ≤ 4 := (card_insert_le _ _).trans (by
    have := card_insert_le (-1 : ℂ) {Complex.I, -Complex.I}
    have := card_insert_le (Complex.I) ({-Complex.I} : Finset ℂ)
    simp only [card_singleton] at *; omega)
  have hU1 : ∀ ζ ∈ U, ‖ζ‖ = 1 := by
    intro ζ hζ
    simp only [U, mem_insert, mem_singleton] at hζ
    rcases hζ with rfl | rfl | rfl | rfl <;> simp
  let Z : ℕ → κ → ℕ → Code m → ℂ := fun N k n ω => condAvg p (hit l (v * n + D N)) (F k n) ω
    - condAvg p (hit l (v * n - K N)) (F k n) ω
  let E : ℕ → κ × ℂ → Set (Code m) := fun N x =>
    {ω | (N : ℝ) ^ (23 / 24 : ℝ) ≤ ∑ n ∈ range (N + 1), (x.2 * Z N x.1 n ω).re}
  have hae := ae_eventually_family (P := codeLaw p) E (fun N => G N ×ˢ U) (c := 1 / 280) (C := 5)
    (s := 1 / 2) (s' := 1 / 4) (by norm_num) (by norm_num) (by norm_num) (by
      filter_upwards [hG, eventually_ge_atTop 1] with N h1 hN
      have hN1 : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow (by exact_mod_cast hN) (by norm_num)
      rw [card_product]; push_cast
      calc (#(G N) : ℝ) * #U ≤ Real.exp ((N : ℝ) ^ (1 / 4 : ℝ)) * 4 := by
            gcongr; exact_mod_cast hU
        _ ≤ Real.exp ((N : ℝ) ^ (1 / 4 : ℝ)) * Real.exp (4 * (N : ℝ) ^ (1 / 4 : ℝ)) := by
            gcongr
            linarith [Real.add_one_le_exp (4 * (N : ℝ) ^ (1 / 4 : ℝ))]
        _ = _ := by rw [← Real.exp_add]; congr 1; ring) (by
      filter_upwards [hKD, eventually_ge_atTop 1] with N h1 hN x hx
      have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
      have hN0 : (0 : ℝ) < N := by linarith
      have hx2 := hU1 x.2 (mem_product.1 hx).2
      set L := K N + D N + 1 with hL
      have hLr : (L : ℝ) ≤ 5 * (N : ℝ) ^ (1 / 4 : ℝ) := by rw [hL]; push_cast; exact h1
      have hsc : ∀ n : ℕ, Stopping (hit l (v * n - K N)) := fun n => stopping_hit hl _
      have hsf : ∀ n : ℕ, Stopping (hit l (v * n + D N)) := fun n => stopping_hit hl _
      have hle : ∀ (n : ℕ) ω, hit l (v * n - K N) ω ≤ hit l (v * n + D N) ω := fun n ω =>
        hit_mono hl (by have : (0 : ℝ) ≤ K N := Nat.cast_nonneg _
                        have : (0 : ℝ) ≤ D N := Nat.cast_nonneg _
                        linarith) ω
      have hZb : ∀ n ω, ‖Z N x.1 n ω‖ ≤ 2 := fun n ω => by
        refine (norm_sub_le _ _).trans ?_
        have h2 := norm_condAvg_le hp (τ := hit l (v * n + D N)) (hF1 x.1 n) ω
        have h3 := norm_condAvg_le hp (τ := hit l (v * n - K N)) (hF1 x.1 n) ω
        linarith
      have hZd : ∀ n : ℕ, Determined (hit l (v * n + D N)) (Z N x.1 n) := fun n ω ω' h => by
        simp only [Z]
        rw [determined_condAvg (hsf n) _ ω ω' h,
          ((determined_condAvg (hsc n) (F x.1 n)).mono (hle n)) ω ω' h]
      have hXb : ∀ n ω, |(x.2 * Z N x.1 n ω).re| ≤ 2 := fun n ω => by
        refine (Complex.abs_re_le_norm _).trans ?_
        rw [norm_mul, hx2, one_mul]; exact hZb n ω
      have h4 := code_azuma hp (σ := fun n => hit l (v * n - K N)) (ρ := fun n => hit l (v * n + D N))
        hsf (L := L) (by omega) (fun n j hnj ω => hit_mono hl (by
          have h5 : (n : ℝ) + (K N + D N + 1) ≤ j := by
            have : ((n + L : ℕ) : ℝ) ≤ j := by exact_mod_cast hnj
            rw [hL] at this; push_cast at this; exact this
          have h6 : (1 : ℝ) ≤ v := by exact_mod_cast hv
          have h7 : (0 : ℝ) ≤ K N := Nat.cast_nonneg _
          have h8 : (0 : ℝ) ≤ D N := Nat.cast_nonneg _
          have h9 : (v : ℝ) * (n + (K N + D N + 1)) ≤ v * j := by gcongr
          have h10 : (K N + D N + 1 : ℝ) ≤ v * (K N + D N + 1) :=
            le_mul_of_one_le_left (by positivity) h6
          linarith) ω)
        (X := fun n ω => (x.2 * Z N x.1 n ω).re) (fun n ω ω' h => by simp only; rw [hZd n ω ω' h])
        (c := 2) two_pos hXb (fun n H C hH hHm hH0 hHC => ?_) (N + 1)
        (lam := (N : ℝ) ^ (23 / 24 : ℝ)) (by positivity)
      · refine h4.trans ?_
        have hq : (N : ℝ) ^ (1 / 4 : ℝ) ≤ N := Real.rpow_le_self_of_one_le hN1 (by norm_num)
        have hL0 : (0 : ℝ) < L := by rw [hL]; positivity
        refine mul_le_mul ?_ ?_ (Real.exp_pos _).le (Real.exp_pos _).le
        · linarith [Real.add_one_le_exp (5 * (N : ℝ) ^ (1 / 4 : ℝ))]
        · rw [Real.exp_le_exp, neg_le_neg_iff, le_div_iff₀ (by positivity)]
          have e1 : (N : ℝ) ^ (1 / 2 : ℝ) * ((N : ℝ) ^ (1 / 4 : ℝ) * N)
              ≤ ((N : ℝ) ^ (23 / 24 : ℝ)) ^ 2 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
            nth_rewrite 3 [← Real.rpow_one (N : ℝ)]
            rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]
            exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
          refine le_trans ?_ e1
          calc _ ≤ 1 / 280 * (N : ℝ) ^ (1 / 2 : ℝ)
                * (2 * 2 ^ 2 * (5 * (N : ℝ) ^ (1 / 4 : ℝ) * (7 * N))) := by
                gcongr
                push_cast; linarith
            _ = _ := by ring
      · -- the mean
        have hHc : Determined (hit l (v * n - K N)) fun ω => (H ω : ℂ) := fun ω ω' h => by
          simp only; rw [hH ω ω' h]
        have h5 := integral_mul_condAvg_sub hp (hsc n) (hsf n) (hle n) hHc (C := C)
          (fun ω => by rw [Complex.norm_real, Real.norm_of_nonneg (hH0 ω)]; exact hHC ω) (hF x.1 n)
          (hF1 x.1 n)
        have hZm : Measurable (Z N x.1 n) := (hZd n).measurable (hsf n)
        have h6 : Integrable (fun ω => (H ω : ℂ) * Z N x.1 n ω) (codeLaw p) :=
          Integrable.of_bound ((Complex.measurable_ofReal.comp hHm).mul hZm).aestronglyMeasurable
            (C * 2) (ae_of_all _ fun ω => by
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hH0 ω)]
              exact mul_le_mul (hHC ω) (hZb n ω) (norm_nonneg _) ((hH0 ω).trans (hHC ω)))
        have h7 : ∀ ω, H ω * (x.2 * Z N x.1 n ω).re = (x.2 * ((H ω : ℂ) * Z N x.1 n ω)).re := fun ω => by
          rw [mul_left_comm, Complex.re_ofReal_mul]
        simp only [h7]
        have h8 := integral_re (h6.const_mul x.2)
        simp only [RCLike.re_eq_complex_re] at h8
        rw [h8, integral_const_mul, h5]; simp)
  filter_upwards [hae] with ω hω
  filter_upwards [hω] with N hN k hk
  have key : ∀ ζ ∈ U, (ζ * ∑ n ∈ range (N + 1), Z N k n ω).re ≤ (N : ℝ) ^ (23 / 24 : ℝ) := by
    intro ζ hζ
    by_contra hc
    refine hN (k, ζ) (mem_product.2 ⟨hk, hζ⟩) ?_
    change _ ≤ ∑ n ∈ range (N + 1), (ζ * Z N k n ω).re
    rw [← Complex.re_sum, ← mul_sum]
    exact (not_le.1 hc).le
  refine norm_le_of_re ?_ (key _ (by simp [U])) (key _ (by simp [U])) (key _ (by simp [U]))
  have := key 1 (by simp [U])
  rwa [one_mul] at this

variable {μ : Measure ℝ} {r t : Fin m → ℝ}

/-- The squares of the Fourier terms at the overshoots are terms of the walk average. -/
lemma sum_sq_le [IsProbabilityMeasure μ] {b : ℝ} (hb : 1 < b) (hl : ∀ j, 0 < l j) {A : ℕ}
    (hA : ∀ j, l j < A) {v K : ℕ} (hv : 1 ≤ v) (β : ℝ) (ω : Code m) {J : ℕ} {I : Finset ℕ}
    (hI : ∀ n ∈ I, (K : ℝ) ≤ v * n ∧ hit l (v * n - K) ω < J) :
    ∑ n ∈ I, ‖ft μ (β * b ^ ((K : ℝ) - over l (v * n - K) ω))‖ ^ 2
      ≤ ∑ j ∈ range J, perio μ b A (β * b ^ K) (len l ω j) := by
  classical
  have hb0 : 0 < b := by linarith
  have hA0 : (0 : ℝ) ≤ A := Nat.cast_nonneg A
  let e : ℕ → ℕ × ℕ := fun n => (hit l (v * n - K) ω, ⌊over l (v * n - K) ω⌋₊)
  let g : ℕ × ℕ → ℝ := fun x =>
    ‖ft μ (β * b ^ K * b ^ (-(Int.fract (len l ω x.1) + x.2)))‖ ^ 2
  have hov0 : ∀ n, 0 ≤ over l (v * n - K) ω := fun n => over_nonneg hl _ _
  have hlen : ∀ n : ℕ, len l ω (hit l (v * n - K) ω) = over l (v * n - K) ω + ((v * n - K : ℤ) : ℝ) :=
    fun n => by unfold over; push_cast; ring
  have hfr : ∀ n : ℕ, Int.fract (len l ω (hit l (v * n - K) ω)) + ⌊over l (v * n - K) ω⌋₊
      = over l (v * n - K) ω := fun n => by
    rw [hlen, Int.fract_add_intCast]
    have h1 : ((⌊over l (v * n - K) ω⌋₊ : ℕ) : ℝ) = (⌊over l (v * n - K) ω⌋ : ℝ) := by
      rw [← Int.natCast_floor_eq_floor (hov0 n)]; simp
    rw [h1, Int.fract_add_floor]
  have hterm : ∀ n ∈ I, ‖ft μ (β * b ^ ((K : ℝ) - over l (v * n - K) ω))‖ ^ 2 = g (e n) := by
    intro n _
    simp only [g, e]
    rw [hfr, mul_assoc, ← Real.rpow_natCast b K, ← Real.rpow_add hb0, sub_eq_add_neg]
  have hinj : Set.InjOn e I := by
    intro n _ n' _ h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    simp only [e] at h1 h2
    have h3 := hfr n
    have h4 := hfr n'
    have h5 := hlen n
    have h6 := hlen n'
    rw [h1, h2, h4] at h3
    rw [h1, h6, h3] at h5
    have h7 : ((v * n' - K : ℤ) : ℝ) = ((v * n - K : ℤ) : ℝ) := by linarith
    have h8 : (v * n' - K : ℤ) = v * n - K := by exact_mod_cast h7
    have h9 : (v : ℤ) * n' = v * n := by linarith
    have h10 : (v : ℤ) ≠ 0 := by exact_mod_cast (by omega : v ≠ 0)
    exact_mod_cast (mul_left_cancel₀ h10 h9).symm
  have hmaps : ∀ n ∈ I, e n ∈ range J ×ˢ range A := by
    intro n hn
    obtain ⟨h1, h2⟩ := hI n hn
    refine mem_product.2 ⟨mem_range.2 h2, mem_range.2 ?_⟩
    rw [Nat.floor_lt (hov0 n)]
    by_cases hz : (v * n - K : ℝ) = 0
    · have h3 : hit l (v * n - K) ω = 0 := Nat.eq_zero_of_le_zero (Nat.sInf_le (by simp [len, hz]))
      have h4 : over l (v * n - K) ω = 0 := by unfold over; rw [h3, hz]; simp [len]
      rw [h4]
      exact (hl (ω 0)).trans (hA _)
    · -- the last step before the hit
      have hpos : 0 < (v * n - K : ℝ) := lt_of_le_of_ne (by linarith) (Ne.symm hz)
      have h3 : hit l (v * n - K) ω ≠ 0 := by
        intro h0
        have h4 := le_len_hit hl (v * n - K) ω
        rw [h0] at h4; simp only [len, range_zero, sum_empty] at h4; linarith
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h3
      have h4 := len_lt_of_lt_hit (l := l) (s := v * n - K) (ω := ω) (n := k) (by omega)
      unfold over
      rw [hk, Nat.succ_eq_add_one, len_succ]
      linarith [hA (ω k)]
  calc _ = ∑ n ∈ I, g (e n) := sum_congr rfl hterm
    _ = ∑ x ∈ I.image e, g x := (sum_image hinj).symm
    _ ≤ ∑ x ∈ range J ×ˢ range A, g x :=
        sum_le_sum_of_subset_of_nonneg (image_subset_iff.2 hmaps) fun _ _ _ => by positivity
    _ = _ := by rw [sum_product]; rfl

/-- The hitting index is at most linear in the level. -/
lemma hit_le {a₀ : ℝ} (ha₀ : 0 < a₀) (ha : ∀ j, a₀ ≤ l j) {s : ℝ} (hs : 0 ≤ s)
    (ω : Code m) : (hit l s ω : ℝ) ≤ s / a₀ + 1 := by
  rcases Nat.eq_zero_or_pos (hit l s ω) with h | h
  · rw [h]; push_cast; positivity
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
    have h1 := len_lt_of_lt_hit (l := l) (s := s) (ω := ω) (n := k) (by omega)
    have h2 : k * a₀ ≤ len l ω k := by
      calc k * a₀ = ∑ _i ∈ range k, a₀ := by simp
        _ ≤ _ := sum_le_sum fun i _ => ha _
    rw [hk]; push_cast
    have h3 : (k : ℝ) ≤ s / a₀ := by rw [le_div_iff₀ ha₀]; linarith
    linarith

end EffectiveSelfSimilarNormality
