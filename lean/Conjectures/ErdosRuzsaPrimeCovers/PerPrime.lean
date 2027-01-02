import Conjectures.ErdosRuzsaPrimeCovers.Telescope

/-!
# The loss at one prime

Estimates (4) and (5) combined with (7): the loss `D_m = B(m) - B(m+1)` at a prime
`N^{1/3} ≤ m ≤ √N`.
-/

namespace ErdosRuzsaPrimeCovers

open Finset Real

variable (N : ℕ) (a : ℤ) (P : Finset ℕ) (r : ℕ → ℤ)

/-- Estimate (4): at an omitted prime the loss is `B(m)/m`. -/
theorem D_missing {m : ℕ} (hm : m.Prime) (hmP : m ∉ P) :
    Bm N a P r m - Bm N a P r (m + 1) = Bm N a P r m / m := by
  rw [Bm_missing N a P r hm hmP]; ring

/-- Estimates (5) and (7): at a selected prime, with `Y = √(N/m)` and `M'` the sum of
`log q / q` over the omitted `q < m` with `log q ≥ 14`,
`D_m ≤ (N/m)(1 - c₁ M'/L)/log Y + 900 (N/m)/log² Y`. -/
theorem D_selected {c0 C0 : ℝ} (hc0 : 0 < c0) (hC0 : 0 < C0)
    (hprod : ∀ y : ℝ, 2 ≤ y → c0 / Real.log y ≤ ∏ p ∈ primesLe y, (1 - 1 / (p : ℝ)) ∧
      ∏ p ∈ primesLe y, (1 - 1 / (p : ℝ)) ≤ C0 / Real.log y)
    (hL : 280 ≤ Real.log N) (hL2 : 20 * Real.log N ≤ exp (3 / 20 * Real.log N))
    {m : ℕ} (hm : m.Prime) (hmP : m ∈ P)
    (hp1 : Real.log N / 3 ≤ Real.log m) (hp2 : Real.log m ≤ Real.log N / 2) :
    Bm N a P r m - Bm N a P r (m + 1) ≤
      (N / m) * (1 - c0 / (8000 * C0) * (∑ q ∈ (Nat.primesBelow m).filter
          (fun q => q ∉ P ∧ 14 ≤ Real.log q), Real.log q / q) / Real.log N) /
          Real.log (Real.sqrt (N / m)) +
        900 * (N / m) / Real.log (Real.sqrt (N / m)) ^ 2 := by
  classical
  set L := Real.log N
  set Y := Real.sqrt (N / m)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm.pos
  have hN0 : (0 : ℝ) < N := by
    by_contra h
    have : (N : ℝ) = 0 := le_antisymm (not_lt.1 h) (Nat.cast_nonneg N)
    simp only [L, this, Real.log_zero] at hL; linarith
  have hYsq : Y ^ 2 = N / m := Real.sq_sqrt (by positivity)
  have hYpos : 0 < Y := Real.sqrt_pos.2 (by positivity)
  have hYp : Y ^ 2 * m = N := by rw [hYsq]; field_simp
  have hlogY : 2 * Real.log Y + Real.log m = L := by
    have : L = Real.log (Y ^ 2 * m) := by rw [hYp]
    rw [this, Real.log_mul (by positivity) hm0.ne', Real.log_pow]; push_cast; ring
  have hlY1 : L / 4 ≤ Real.log Y := by linarith
  have hlYpos : 0 < Real.log Y := by linarith
  have hY2 : 2 ≤ Y := by
    have h := Real.exp_le_exp.2 hlY1
    rw [Real.exp_log hYpos] at h
    have : 2 ≤ exp (L / 4) := by linarith [Real.add_one_le_exp (L / 4)]
    linarith
  set Q := (Nat.primesBelow m).filter (· ∈ P)
  have hQ : ∀ q ∈ Q, q.Prime := fun q hq => Nat.prime_of_mem_primesBelow (mem_filter.1 hq).1
  have hmQ : m ∉ Q := fun h => lt_irrefl m (Nat.mem_primesBelow.1 (mem_filter.1 h).1).1
  -- the Selberg bound for the class of `m`
  have hsel := selberg_bound Q hQ hm hmQ hY2 a N (r m) r
  have hcnt : (classCnt N a P r m : ℝ) ≤ (N / m) / Gsum Q Y + 900 * Y ^ 2 / Real.log Y ^ 2 := by
    refine le_trans (le_of_eq ?_) hsel
    unfold classCnt
    congr 2
  rw [Bm_selected N a P r hm hmP]
  -- `Pim · (N/m)/G = (N/m) V_m / H_Q`
  set Vm := ∏ q ∈ Nat.primesBelow m, (1 - 1 / (q : ℝ))
  set VQ := ∏ q ∈ Q, (1 - 1 / (q : ℝ))
  have hsplit : Vm = VQ * Pim P m := by
    simp only [Vm, VQ, Q, Pim]
    rw [prod_filter_mul_prod_filter_not]
  have hVQ : 0 < VQ := prod_one_sub_pos Q hQ
  have hG : 1 ≤ Gsum Q Y := one_le_Gsum Q hQ (by linarith)
  have hcr := crossing hc0 hC0 hprod hYpos hL hL2 hm hYp hp1 hp2 P
  have hH1 := HQ_le_one Q hQ Y
  set M' := ∑ q ∈ (Nat.primesBelow m).filter (fun q => q ∉ P ∧ 14 ≤ Real.log q), Real.log q / q
  set δ := c0 / (8000 * C0) * M' / L
  have hδ : 0 ≤ δ := by
    have : 0 ≤ M' := sum_nonneg fun q _ => div_nonneg (Real.log_natCast_nonneg q) (Nat.cast_nonneg q)
    have : 0 < L := by linarith
    positivity
  set H := VQ * Gsum Q Y
  have hHpos : 0 < H := by positivity
  have hkey : Pim P m * ((N / m) / Gsum Q Y) ≤ (N / m) * (1 - δ) / Real.log Y := by
    have e : Pim P m * ((N / m) / Gsum Q Y) = (N / m) * (Vm / H) := by
      rw [hsplit]; simp only [H]; field_simp
    rw [e, mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [div_le_div_iff₀ hHpos hlYpos]
    have : Vm * Real.log Y + δ ≤ H := hcr
    nlinarith
  have hPim1 := Pim_le_one P m
  have hPim0 := Pim_pos P m
  have herr : Pim P m * (900 * Y ^ 2 / Real.log Y ^ 2) ≤ 900 * (N / m) / Real.log Y ^ 2 := by
    rw [hYsq]
    have : 0 ≤ 900 * (N / m) / Real.log Y ^ 2 := by positivity
    nlinarith
  calc Pim P m * (classCnt N a P r m : ℝ)
      ≤ Pim P m * ((N / m) / Gsum Q Y + 900 * Y ^ 2 / Real.log Y ^ 2) :=
        mul_le_mul_of_nonneg_left hcnt hPim0.le
    _ = Pim P m * ((N / m) / Gsum Q Y) + Pim P m * (900 * Y ^ 2 / Real.log Y ^ 2) := by ring
    _ ≤ _ := add_le_add hkey herr

end ErdosRuzsaPrimeCovers
