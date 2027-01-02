import Conjectures.ErdosRuzsaPrimeCovers.Analytic

/-!
# Estimate (10): a uniform bound for the loss at each prime

For every prime `N^{1/3} ≤ p ≤ √N`,
`D_p ≤ (N/p) (2/(L - log p) - c₄ M'/L² - c₄ 1_{p ∉ P}/L + C₄/L²)`,
where `M'` is the sum of `log q / q` over the omitted primes `q < N^{1/3}` with `log q ≥ 14`.
-/

namespace ErdosRuzsaPrimeCovers

open Finset Real

/-- The omitted mass `M'` below the cube root. -/
noncomputable def Mcube (N : ℕ) (P : Finset ℕ) : ℝ := by
  classical exact ∑ q ∈ ((Nat.primesBelow ⌈(N : ℝ) ^ (1 / 3 : ℝ)⌉₊).filter
    (fun q => q ∉ P ∧ 14 ≤ Real.log q)), Real.log q / q

theorem Mcube_nonneg (N : ℕ) (P : Finset ℕ) : 0 ≤ Mcube N P := by
  unfold Mcube
  exact sum_nonneg fun q _ => div_nonneg (Real.log_natCast_nonneg q) (Nat.cast_nonneg q)

theorem Mcube_le {N : ℕ} (hL : 1800 ≤ Real.log N) (P : Finset ℕ) :
    Mcube N P ≤ Real.log N / 2 := by
  classical
  have hNpos : (0 : ℝ) < N := by
    by_contra h
    have : (N : ℝ) = 0 := le_antisymm (not_lt.1 h) (Nat.cast_nonneg N)
    rw [this, Real.log_zero] at hL; linarith
  set z := (N : ℝ) ^ (1 / 3 : ℝ)
  have hlz : Real.log z = Real.log N / 3 := by simp only [z]; rw [Real.log_rpow hNpos]; ring
  have hz1 : 1 ≤ z := by
    have : 0 ≤ Real.log z := by rw [hlz]; linarith
    exact (Real.log_nonneg_iff (Real.rpow_pos_of_pos hNpos _)).1 this
  have hsub : (Nat.primesBelow ⌈z⌉₊).filter (fun q => q ∉ P ∧ 14 ≤ Real.log q) ⊆ primesLe z := by
    intro q hq
    have h := (mem_filter.1 hq).1
    rw [mem_primesBelow_ceil] at h
    rw [mem_primesLe (by linarith)]
    exact ⟨h.1, h.2.le⟩
  unfold Mcube
  refine le_trans (sum_le_sum_of_subset_of_nonneg hsub fun q _ _ =>
    div_nonneg (Real.log_natCast_nonneg q) (Nat.cast_nonneg q)) ?_
  refine le_trans (logSum_primesLe_le hz1) ?_
  rw [hlz]; linarith

theorem aux_missing {A x y t v w : ℝ} (h1 : 3 * t ≤ A) (h2 : x ≤ 1 / 4 * t) (h3 : y ≤ 1 / 2 * t)
    (h4 : 0 ≤ w) (h5 : 0 ≤ t) : 2 * t + v ≤ A - x - y + (w + v) := by linarith

theorem aux_selected {A d x x' w v : ℝ} (h1 : x ≤ x') (h2 : x' ≤ d) (h4 : 0 ≤ v) :
    A - d + w ≤ A - x + (w + v) := by linarith

/-- **Estimate (10).** -/
theorem loss_uniform {c0 C0 Cb : ℝ} (hc0 : 0 < c0) (hC0 : 0 < C0) (hCb : 0 ≤ Cb)
    (hprod : ∀ y : ℝ, 2 ≤ y → c0 / Real.log y ≤ ∏ p ∈ primesLe y, (1 - 1 / (p : ℝ)) ∧
      ∏ p ∈ primesLe y, (1 - 1 / (p : ℝ)) ≤ C0 / Real.log y)
    {N : ℕ} (hL : 1800 ≤ Real.log N) (a : ℤ) (P : Finset ℕ) (r : ℕ → ℤ)
    (hB0 : Bm N a P r ⌈(N : ℝ) ^ (1 / 3 : ℝ)⌉₊ ≤
      (N / Real.log N) * (2 + Cb / Real.log N))
    {p : ℕ} (hp : p.Prime) (hpr : p ∈ Ioc (⌈(N : ℝ) ^ (1 / 3 : ℝ)⌉₊ - 1) ⌊Real.sqrt N⌋₊) :
    Bm N a P r p - Bm N a P r (p + 1) ≤
      (N / p) * (2 / (Real.log N - Real.log p)
        - min (3 * (c0 / (8000 * C0))) (1 / 2) * Mcube N P / Real.log N ^ 2
        - min (3 * (c0 / (8000 * C0))) (1 / 2) * (if p ∈ P then 0 else 1) / Real.log N
        + (14400 + Cb) / Real.log N ^ 2) := by
  classical
  obtain ⟨hA2, hA1, _, _, _, _, _, hrange, hL2⟩ := range_facts hL
  set L := Real.log N
  set c4 := min (3 * (c0 / (8000 * C0))) (1 / 2)
  have hc4a : c4 ≤ 3 * (c0 / (8000 * C0)) := min_le_left _ _
  have hc4b : c4 ≤ 1 / 2 := min_le_right _ _
  have hc4 : 0 ≤ c4 := le_min (by positivity) (by norm_num)
  have hLpos : 0 < L := by linarith
  obtain ⟨hp1, hp2⟩ := hrange p hpr
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hNpos : (0 : ℝ) < N := by
    by_contra h
    have : (N : ℝ) = 0 := le_antisymm (not_lt.1 h) (Nat.cast_nonneg N)
    simp only [L, this, Real.log_zero] at hL; linarith
  have hLp : 0 < L - Real.log p := by linarith
  have h23 : 3 / L ≤ 2 / (L - Real.log p) := by
    rw [div_le_div_iff₀ hLpos hLp]; linarith
  have hM' := Mcube_nonneg N P
  have hM'L := Mcube_le hL P
  have hNp : 0 ≤ (N : ℝ) / p := by positivity
  have hm0p : ⌈(N : ℝ) ^ (1 / 3 : ℝ)⌉₊ ≤ p := by
    have := (mem_Ioc.1 hpr).1; omega
  by_cases hpP : p ∈ P
  · simp only [hpP, ↓reduceIte, mul_zero, zero_div, sub_zero]
    have hD := D_selected N a P r hc0 hC0 hprod (by linarith) hL2 hp hpP hp1 hp2
    set Y := Real.sqrt (N / p)
    have hlY : Real.log Y = (L - Real.log p) / 2 := by
      simp only [Y]
      rw [Real.log_sqrt (by positivity), Real.log_div hNpos.ne' hp0.ne']
    rw [hlY] at hD
    -- the omitted mass below `p` contains `M'`
    set Mp := ∑ q ∈ (Nat.primesBelow p).filter (fun q => q ∉ P ∧ 14 ≤ Real.log q),
      Real.log q / q
    have hMp : Mcube N P ≤ Mp := by
      unfold Mcube
      apply sum_le_sum_of_subset_of_nonneg
      · intro q hq
        obtain ⟨h1, h2⟩ := mem_filter.1 hq
        refine mem_filter.2 ⟨?_, h2⟩
        rw [Nat.mem_primesBelow] at h1 ⊢
        exact ⟨lt_of_lt_of_le h1.1 hm0p, h1.2⟩
      · intro q _ _; exact div_nonneg (Real.log_natCast_nonneg q) (Nat.cast_nonneg q)
    set δ := c0 / (8000 * C0) * Mp / L
    have hδ : 3 * (c0 / (8000 * C0)) * Mcube N P / L ^ 2 ≤ δ * (2 / (L - Real.log p)) := by
      have h1 : 3 * (c0 / (8000 * C0)) * Mcube N P / L ^ 2 =
          (c0 / (8000 * C0) * Mcube N P / L) * (3 / L) := by field_simp
      rw [h1]
      apply mul_le_mul _ h23 (by positivity) (by positivity)
      apply div_le_div_of_nonneg_right _ hLpos.le
      exact mul_le_mul_of_nonneg_left hMp (by positivity)
    have e1 : (N : ℝ) / p * (1 - δ) / ((L - Real.log p) / 2) =
        (N / p) * (2 / (L - Real.log p) - δ * (2 / (L - Real.log p))) := by
      field_simp
    have e2 : 900 * ((N : ℝ) / p) / ((L - Real.log p) / 2) ^ 2 ≤ (N / p) * (14400 / L ^ 2) := by
      have : 900 / ((L - Real.log p) / 2) ^ 2 ≤ 14400 / L ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      calc 900 * ((N : ℝ) / p) / ((L - Real.log p) / 2) ^ 2 =
          (N / p) * (900 / ((L - Real.log p) / 2) ^ 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left this hNp
    rw [e1] at hD
    have e3 : c4 * Mcube N P / L ^ 2 ≤ 3 * (c0 / (8000 * C0)) * Mcube N P / L ^ 2 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_right hc4a hM'
    have hCbL : 0 ≤ Cb / L ^ 2 := by positivity
    refine le_trans hD ?_
    refine le_trans (add_le_add (le_refl _) e2) ?_
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ hNp
    rw [add_div]
    exact aux_selected e3 hδ hCbL
  · simp only [hpP, ↓reduceIte, mul_one]
    rw [D_missing N a P r hp hpP]
    have hBp : Bm N a P r p ≤ Bm N a P r ⌈(N : ℝ) ^ (1 / 3 : ℝ)⌉₊ := Bm_anti N a P r hm0p
    have h1 : Bm N a P r p / p ≤ (N / L) * (2 + Cb / L) / p :=
      div_le_div_of_nonneg_right (le_trans hBp hB0) hp0.le
    refine le_trans h1 ?_
    have e : (N / L) * (2 + Cb / L) / p = (N / p) * (2 * (1 / L) + Cb / L ^ 2) := by
      field_simp
    rw [e]
    apply mul_le_mul_of_nonneg_left _ hNp
    have k1 : c4 * Mcube N P / L ^ 2 ≤ 1 / 4 * (1 / L) := by
      rw [div_le_iff₀ (by positivity)]
      have : 1 / 4 * (1 / L) * L ^ 2 = L / 4 := by field_simp
      rw [this]
      nlinarith
    have k2 : c4 / L ≤ 1 / 2 * (1 / L) := by
      rw [show c4 / L = c4 * (1 / L) by ring]
      exact mul_le_mul_of_nonneg_right hc4b (by positivity)
    have k3 : 3 / L = 3 * (1 / L) := by ring
    have k5 : 0 ≤ (14400 : ℝ) / L ^ 2 := by positivity
    rw [add_div]
    rw [k3] at h23
    exact aux_missing h23 k1 k2 k5 (by positivity)

end ErdosRuzsaPrimeCovers
