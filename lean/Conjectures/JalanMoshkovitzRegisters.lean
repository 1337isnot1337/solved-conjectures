import Conjectures.JalanMoshkovitzCore
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Jalan–Moshkovitz: Simultaneous Arithmetic Walk on Register Products (`registers.md`)

Formalizes the algebraic, combinatorial, and spectral theorems of
`results/jalan-moshkovitz-abelian-bias/registers.md`:
1. Nonbacktracking walk polynomials `B_j(x)` (`walkPoly`): closed-form geometric sum,
   Chebyshev bound `|B_j(x)| ≤ (j + 1) p^(j/2)` for `|x| ≤ 2√p`, and exponential growth
   `B_{2m}(x) ≥ ((|x| + √(x² - 4p))/2)^(2m)` for `|x| > 2√p`.
2. Even-index spectral deduction (`spectral_bound_of_trace_asymptotic`): given the
   modular-form trace asymptotic `tr B_j(A) = c(j) p^j + O((j+1) p^(j/2))` with `c` periodic,
   every eigenvalue `x` with `|x| < p + 1` satisfies `|x| ≤ 2√p`, and the length-2
   nonbacktracking operator has eigenvalues bounded by `5 / p`.
3. Goursat product theorem (`subgroup_eq_top_of_surj_simple_distinct_card`): a subgroup of a
   product of finite simple groups of distinct orders projecting onto each factor is the whole
   product.
4. Split quaternion representation over `ZMod q` (`j² = -1`) with determinant = norm, and
   single-coordinate projective injectivity for `q > 2 p`.
-/

namespace JalanMoshkovitz

open scoped BigOperators

/-! ## 1. Nonbacktracking walk polynomials `B_j(x)` -/

/-- Nonbacktracking walk polynomial sequence `B_0 = 1`, `B_1 = x`,
    `B_{j+2}(x) = x B_{j+1}(x) - p B_j(x)` (`registers.md`). -/
def walkPoly (p : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, x => x
  | j + 2, x => x * walkPoly p (j + 1) x - p * walkPoly p j x

/-- Complex-valued walk polynomial (matching `walkPoly` on reals). -/
def walkPolyC (p : ℂ) : ℕ → ℂ → ℂ
  | 0, _ => 1
  | 1, x => x
  | j + 2, x => x * walkPolyC p (j + 1) x - p * walkPolyC p j x

theorem walkPolyC_ofReal (p x : ℝ) (j : ℕ) :
    walkPolyC (p : ℂ) j (x : ℂ) = ((walkPoly p j x : ℝ) : ℂ) := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    match j with
    | 0 => simp [walkPoly, walkPolyC]
    | 1 => simp [walkPoly, walkPolyC]
    | j + 2 =>
      rw [walkPolyC, walkPoly, ih (j + 1) (by omega), ih j (by omega)]
      push_cast; rfl

theorem walkPolyC_sum_formula (p z : ℂ) (hz : z ≠ 0) (j : ℕ) :
    walkPolyC p j (z + p / z) = ∑ a ∈ Finset.range (j + 1), z ^ (j - a) * (p / z) ^ a := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    match j with
    | 0 => simp [walkPolyC]
    | 1 => simp [walkPolyC, Finset.sum_range_succ]
    | j + 2 =>
      rw [walkPolyC, ih (j + 1) (by omega), ih j (by omega)]
      have hsplit :
          ∑ a ∈ Finset.range (j + 3), z ^ (j + 2 - a) * (p / z) ^ a =
          z ^ (j + 2) + ∑ a ∈ Finset.range (j + 2), z ^ (j + 1 - a) * (p / z) ^ (a + 1) := by
        rw [Finset.sum_range_succ']
        simp only [Nat.sub_zero, pow_zero, mul_one, Nat.succ_sub_succ_eq_sub]
        ring
      have hterm1 :
          z * ∑ a ∈ Finset.range (j + 2), z ^ (j + 1 - a) * (p / z) ^ a =
          z ^ (j + 2) + p * ∑ a ∈ Finset.range (j + 1), z ^ (j - a) * (p / z) ^ a := by
        rw [Finset.sum_range_succ', mul_add, Finset.mul_sum, Finset.mul_sum, add_comm]
        simp only [Nat.sub_zero, pow_zero, mul_one, Nat.succ_sub_succ_eq_sub]
        congr 1
        · ring
        · apply Finset.sum_congr rfl; intro a _
          rw [pow_succ]; field_simp [hz]
      have hterm2 :
          (p / z) * ∑ a ∈ Finset.range (j + 2), z ^ (j + 1 - a) * (p / z) ^ a =
          ∑ a ∈ Finset.range (j + 2), z ^ (j + 1 - a) * (p / z) ^ (a + 1) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro a _; ring
      have hdist :
          (z + p / z) * ∑ a ∈ Finset.range (j + 2), z ^ (j + 1 - a) * (p / z) ^ a =
          z * (∑ a ∈ Finset.range (j + 2), z ^ (j + 1 - a) * (p / z) ^ a) +
          (p / z) * (∑ a ∈ Finset.range (j + 2), z ^ (j + 1 - a) * (p / z) ^ a) := by ring
      rw [hdist, hterm1, hterm2, hsplit]; ring

theorem walkPoly_sum_formula (p z : ℝ) (hz : z ≠ 0) (j : ℕ) :
    walkPoly p j (z + p / z) = ∑ a ∈ Finset.range (j + 1), z ^ (j - a) * (p / z) ^ a := by
  have h := walkPolyC_sum_formula (p : ℂ) (z : ℂ) (Complex.ofReal_ne_zero.mpr hz) j
  have h1 : (z : ℂ) + (p : ℂ) / (z : ℂ) = ((z + p / z : ℝ) : ℂ) := by push_cast; rfl
  rw [h1, walkPolyC_ofReal] at h
  have h2 : ∑ a ∈ Finset.range (j + 1), (z : ℂ) ^ (j - a) * ((p : ℂ) / (z : ℂ)) ^ a =
      ((∑ a ∈ Finset.range (j + 1), z ^ (j - a) * (p / z) ^ a : ℝ) : ℂ) := by
    push_cast; rfl
  rw [h2] at h
  exact Complex.ofReal_injective h

theorem walkPoly_ge_pow_of_pos {p z : ℝ} (hp : 0 ≤ p) (hz : 0 < z) (j : ℕ) :
    z ^ j ≤ walkPoly p j (z + p / z) := by
  rw [walkPoly_sum_formula p z (ne_of_gt hz) j]
  have hmem : (0 : ℕ) ∈ Finset.range (j + 1) := Finset.mem_range.mpr (Nat.succ_pos j)
  have hnonneg : ∀ a ∈ Finset.range (j + 1), 0 ≤ z ^ (j - a) * (p / z) ^ a :=
    fun _ _ => by positivity
  simpa using Finset.single_le_sum hnonneg hmem

theorem walkPoly_neg (p x : ℝ) (j : ℕ) :
    walkPoly p j (-x) = (-1 : ℝ) ^ j * walkPoly p j x := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    match j with
    | 0 => simp [walkPoly]
    | 1 => simp [walkPoly]
    | j + 2 =>
      rw [walkPoly, walkPoly, ih (j + 1) (by omega), ih j (by omega)]; ring

theorem walkPoly_even_ge_z_pow {p x : ℝ} (hp : 0 ≤ p) (hx : 4 * p < x ^ 2) (m : ℕ) :
    ((|x| + Real.sqrt (x ^ 2 - 4 * p)) / 2) ^ (2 * m) ≤ walkPoly p (2 * m) x := by
  set s := Real.sqrt (x ^ 2 - 4 * p)
  set z := (|x| + s) / 2
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hz_pos : 0 < z := by dsimp [z]; have := abs_nonneg x; linarith
  have hs_sq : s ^ 2 = x ^ 2 - 4 * p := Real.sq_sqrt (by linarith)
  have habs_sq : |x| ^ 2 = x ^ 2 := sq_abs x
  have hz_sum : z + p / z = |x| := by
    field_simp [ne_of_gt hz_pos]
    dsimp [z]; nlinarith [hs_sq, habs_sq]
  have hge_abs : z ^ (2 * m) ≤ walkPoly p (2 * m) |x| := by
    rw [← hz_sum]
    exact walkPoly_ge_pow_of_pos hp hz_pos (2 * m)
  rcases le_or_gt 0 x with hx0 | hx0
  · rwa [abs_of_nonneg hx0] at hge_abs
  · rw [abs_of_neg hx0, walkPoly_neg] at hge_abs
    have heven : (-1 : ℝ) ^ (2 * m) = 1 := by rw [pow_mul]; norm_num
    rwa [heven, one_mul] at hge_abs

/-- Endpoint value: for `|x| = p + 1` (`p > 1`), `walkPoly p (2 * m) x = (p^(2m+1) - 1)/(p - 1)`. -/
theorem walkPoly_even_endpoint {p x : ℝ} (hp : 1 < p) (hx : |x| = p + 1) (m : ℕ) :
    walkPoly p (2 * m) x = (p ^ (2 * m + 1) - 1) / (p - 1) := by
  have hp0 : p ≠ 0 := by linarith
  have hp1 : p - 1 ≠ 0 := by linarith
  have hgeom : walkPoly p (2 * m) (p + 1) = (p ^ (2 * m + 1) - 1) / (p - 1) := by
    have h1 := walkPoly_sum_formula p p hp0 (2 * m)
    rw [div_self hp0] at h1
    rw [h1]
    have hsum : ∑ a ∈ Finset.range (2 * m + 1), p ^ (2 * m - a) * 1 ^ a =
        ∑ k ∈ Finset.range (2 * m + 1), p ^ k := by
      simp only [one_pow, mul_one]
      refine Finset.sum_bij (fun a _ => 2 * m - a) ?_ ?_ ?_ ?_
      · intro a ha; rw [Finset.mem_range] at ha ⊢; omega
      · intro a₁ ha₁ a₂ ha₂ h; rw [Finset.mem_range] at ha₁ ha₂; omega
      · intro k hk; rw [Finset.mem_range] at hk
        exact ⟨2 * m - k, Finset.mem_range.mpr (by omega), by omega⟩
      · intro _ _; rfl
    rw [hsum]
    have hmul : (p - 1) * ∑ k ∈ Finset.range (2 * m + 1), p ^ k = p ^ (2 * m + 1) - 1 := by
      rw [mul_comm]; exact geom_sum_mul p (2 * m + 1)
    exact eq_div_of_mul_eq hp1 (by linarith)
  rcases eq_or_eq_neg_of_abs_eq hx with rfl | rfl
  · exact hgeom
  · rw [walkPoly_neg]
    have heven : (-1 : ℝ) ^ (2 * m) = 1 := by rw [pow_mul]; norm_num
    rw [heven, one_mul, hgeom]

/-- Ramanujan interval bound (`registers.md`): for `p ≥ 0` and `|x| ≤ 2 √p`,
    `|walkPoly p j x| ≤ (j + 1) * (√p) ^ j`. -/
theorem abs_walkPoly_le_of_le_two_sqrt {p x : ℝ} (hp : 0 ≤ p)
    (hx : |x| ≤ 2 * Real.sqrt p) (j : ℕ) :
    |walkPoly p j x| ≤ ((j + 1 : ℕ) : ℝ) * (Real.sqrt p) ^ j := by
  by_cases hp0 : p = 0
  · subst hp0
    simp only [Real.sqrt_zero, mul_zero, abs_le] at hx
    have hx0 : x = 0 := by linarith
    subst hx0
    match j with
    | 0 => simp [walkPoly]
    | 1 => simp [walkPoly]
    | j + 2 =>
      have hzero : ∀ n, 1 ≤ n → walkPoly 0 n 0 = 0 := by
        intro n hn
        induction n using Nat.strong_induction_on with
        | _ n ih =>
          match n with
          | 0 => omega
          | 1 => simp [walkPoly]
          | n + 2 => simp [walkPoly]
      simp [hzero (j + 2) (by omega)]
  · have hp_pos : 0 < p := lt_of_le_of_ne hp (Ne.symm hp0)
    set s := Real.sqrt p
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hp_pos
    have hs_sq : s ^ 2 = p := Real.sq_sqrt hp
    -- Choose `z = s * (t + I * √(1 - t^2))` where `t = x / (2 s) ∈ [-1, 1]`, so `‖z‖ = s` and `z + p/z = x`!
    set t := x / (2 * s)
    have ht_abs : |t| ≤ 1 := by
      have h2s : 0 < 2 * s := mul_pos two_pos hs_pos
      dsimp [t]; rw [abs_div, abs_of_pos h2s, div_le_one h2s]; exact hx
    have ht2 : t ^ 2 ≤ 1 := by
      rw [← sq_abs]; nlinarith [abs_nonneg t]
    set y := Real.sqrt (1 - t ^ 2)
    have hy_sq : y ^ 2 = 1 - t ^ 2 := Real.sq_sqrt (by linarith)
    let u : ℂ := ⟨t, y⟩
    have hu_norm : ‖u‖ = 1 := by
      have hnsq : Complex.normSq u = 1 := by
        simp [Complex.normSq_apply, u]; nlinarith [hy_sq]
      rw [Complex.norm_def, hnsq, Real.sqrt_one]
    have hu_inv : u⁻¹ = ⟨t, -y⟩ := by
      have hmul : u * ⟨t, -y⟩ = 1 := by
        apply Complex.ext
        · simp [u]; nlinarith [hy_sq]
        · simp [u]; ring
      exact (eq_inv_of_mul_eq_one_right hmul).symm
    let z : ℂ := (s : ℂ) * u
    have hz_ne : z ≠ 0 := by
      apply mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hs_pos))
      intro h0; rw [h0, norm_zero] at hu_norm; norm_num at hu_norm
    have hz_norm : ‖z‖ = s := by
      simp [z, hu_norm, abs_of_pos hs_pos]
    have hpz_norm : ‖(p : ℂ) / z‖ = s := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp_pos, hz_norm, ← hs_sq]
      field_simp [ne_of_gt hs_pos]
    have hz_sum : z + (p : ℂ) / z = (x : ℂ) := by
      have hpz : (p : ℂ) / z = (s : ℂ) * u⁻¹ := by
        have hpC : (p : ℂ) = (s : ℂ) * (s : ℂ) := by exact_mod_cast (sq s ▸ hs_sq.symm)
        rw [hpC]; dsimp [z]
        have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hs_pos)
        have huC : u ≠ 0 := by intro h0; rw [h0, norm_zero] at hu_norm; norm_num at hu_norm
        field_simp [hsC, huC]
      rw [hpz]
      dsimp [z]
      rw [← mul_add, hu_inv]
      apply Complex.ext
      · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          Complex.add_re, u]
        dsimp [t]; field_simp [ne_of_gt hs_pos]; ring
      · simp [u]
    have hform := walkPolyC_sum_formula (p : ℂ) z hz_ne j
    rw [hz_sum, walkPolyC_ofReal] at hform
    have hnorm : |walkPoly p j x| = ‖((walkPoly p j x : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm, hform]
    calc
      ‖∑ a ∈ Finset.range (j + 1), z ^ (j - a) * ((p : ℂ) / z) ^ a‖
          ≤ ∑ a ∈ Finset.range (j + 1), ‖z ^ (j - a) * ((p : ℂ) / z) ^ a‖ := norm_sum_le _ _
      _ = ∑ a ∈ Finset.range (j + 1), s ^ j := by
          apply Finset.sum_congr rfl; intro a ha
          have ha_le : a ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
          rw [norm_mul, norm_pow, norm_pow, hz_norm, hpz_norm, ← pow_add, Nat.sub_add_cancel ha_le]
      _ = ((j + 1 : ℕ) : ℝ) * s ^ j := by simp

/-! ## 2. Even-index spectral deduction & length-2 nonbacktracking bound (`registers.md`) -/

/-- Even-index spectral deduction (`registers.md`): if real eigenvalues `ev : Fin n → ℝ` all
    satisfy `|ev i| ≤ p + 1` (`p > 1`), and along even indices
    `∑ i, walkPoly p (2 * m) (ev i) = c m * p ^ (2 * m) + err m` with `c` periodic and
    `|err m| ≤ K * (2 * m + 1) * p ^ m`, then EVERY eigenvalue with `|ev i| < p + 1`
    satisfies `|ev i| ≤ 2 * √p`. -/
theorem spectral_bound_of_trace_asymptotic {n : ℕ} {p : ℝ} (hp : 1 < p)
    (ev : Fin n → ℝ) (hev_le : ∀ i, |ev i| ≤ p + 1)
    (c err : ℕ → ℝ) (T : ℕ) (hT : 1 ≤ T) (hper : ∀ m, c (m + T) = c m)
    (K : ℝ) (herr : ∀ m, |err m| ≤ K * ((2 * m + 1 : ℕ) : ℝ) * p ^ m)
    (htrace : ∀ m, ∑ i : Fin n, walkPoly p (2 * m) (ev i) = c m * p ^ (2 * m) + err m) :
    ∀ i : Fin n, |ev i| < p + 1 → |ev i| ≤ 2 * Real.sqrt p := by
  classical
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  -- Partition `Fin n` into Endpoints (`|ev i| = p + 1`), Good (`|ev i| ≤ 2√p`), and Bad (`2√p < |ev i| < p + 1`)
  set EndSet := Finset.univ.filter (fun i : Fin n => |ev i| = p + 1)
  set GoodSet := Finset.univ.filter (fun i : Fin n => |ev i| ≤ 2 * Real.sqrt p)
  set BadSet := Finset.univ.filter (fun i : Fin n => 2 * Real.sqrt p < |ev i| ∧ |ev i| < p + 1)
  -- Helper: for any `0 ≤ r < 1` and `C ≥ 0`, `(2 * m + 1) * r ^ m → 0` (explicit elementary bound:
  -- for `r = 1 / (1 + δ)` with `δ > 0`, `(1 + δ)^m ≥ 1 + m*δ + m*(m-1)/2 * δ^2`!)
  have hexp_beats_lin : ∀ {q : ℝ} (hq : 1 < q) (A : ℝ), ∃ m : ℕ, A * ((2 * m + 1 : ℕ) : ℝ) < q ^ m := by
    intro q hq A
    set δ := q - 1
    have hδ : 0 < δ := by linarith
    -- Bernoulli quadratic: for `m ≥ 2`, `(1 + δ)^m ≥ (m*(m-1)/2) * δ^2`!
    have hbern2 : ∀ m : ℕ, ((m * (m - 1) : ℕ) : ℝ) / 2 * δ ^ 2 ≤ q ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        by_cases hm0 : m = 0
        · subst hm0; simp; positivity
        have hbern1 : 1 + (m : ℝ) * δ ≤ q ^ m := by
          have := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ δ) m
          simpa [δ] using this
        rw [pow_succ q m]
        have h1 : (q ^ m) * q = q ^ m + q ^ m * δ := by dsimp [δ]; ring
        rw [h1]
        have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
        have hcast1 : ((m * (m - 1) : ℕ) : ℝ) = (m : ℝ) * ((m : ℝ) - 1) := by
          push_cast [Nat.cast_sub hm1]; rfl
        have hcast2 : (((m + 1) * m : ℕ) : ℝ) = ((m : ℝ) + 1) * (m : ℝ) := by
          push_cast; rfl
        simp only [Nat.add_sub_cancel]
        rw [hcast1] at ih
        rw [hcast2]
        nlinarith [sq_nonneg δ]
    set M := Nat.ceil (max 4 (6 * (|A| + 1) / δ ^ 2 + 2))
    refine ⟨M, ?_⟩
    have hM2 : 4 ≤ M := by
      have : (4 : ℝ) ≤ (M : ℝ) := le_trans (le_max_left _ _) (Nat.le_ceil _)
      exact_mod_cast this
    have hMbig : 6 * (|A| + 1) / δ ^ 2 + 2 ≤ (M : ℝ) := le_trans (le_max_right _ _) (Nat.le_ceil _)
    have hbern := hbern2 M
    have hcast : ((M * (M - 1) : ℕ) : ℝ) = (M : ℝ) * ((M : ℝ) - 1) := by
      have hM1 : 1 ≤ M := by omega
      push_cast [Nat.cast_sub hM1]; rfl
    rw [hcast] at hbern
    have hA_le : A ≤ |A| := le_abs_self A
    have h2M1 : ((2 * M + 1 : ℕ) : ℝ) ≤ 3 * ((M : ℝ) - 1) := by
      have hM2R : (4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM2
      push_cast; linarith
    have hMδ : 6 * (|A| + 1) < (M : ℝ) * δ ^ 2 := by
      have h1 : 6 * (|A| + 1) / δ ^ 2 < (M : ℝ) := by linarith
      exact (div_lt_iff₀ (sq_pos_of_pos hδ)).mp h1
    have hM1_pos : 0 < (M : ℝ) - 1 := by
      have hM2R : (4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM2
      linarith
    have hstep1 : A * ((2 * M + 1 : ℕ) : ℝ) ≤ (|A| + 1) * (3 * ((M : ℝ) - 1)) := by
      have : 0 ≤ ((2 * M + 1 : ℕ) : ℝ) := by positivity
      have h1 : A * ((2 * M + 1 : ℕ) : ℝ) ≤ (|A| + 1) * ((2 * M + 1 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) this
      have h2 : (|A| + 1) * ((2 * M + 1 : ℕ) : ℝ) ≤ (|A| + 1) * (3 * ((M : ℝ) - 1)) :=
        mul_le_mul_of_nonneg_left h2M1 (by positivity)
      linarith
    have hstep2 : (|A| + 1) * (3 * ((M : ℝ) - 1)) < (M : ℝ) * ((M : ℝ) - 1) / 2 * δ ^ 2 := by
      have := mul_lt_mul_of_pos_right hMδ hM1_pos
      linarith
    linarith
  -- Step 1: for any `i ∈ BadSet`, `z_i = (|ev i| + √(ev i^2 - 4p))/2` satisfies `√p < z_i < p`
  -- and `walkPoly p (2 * m) (ev i) ≤ (2 * m + 1) * z_i ^ (2 * m)`.
  have hBad_upper : ∀ i ∈ BadSet,
      ∃ z : ℝ, Real.sqrt p < z ∧ z < p ∧
        ∀ m : ℕ, z ^ (2 * m) ≤ walkPoly p (2 * m) (ev i) ∧
          walkPoly p (2 * m) (ev i) ≤ ((2 * m + 1 : ℕ) : ℝ) * z ^ (2 * m) := by
    intro i hi
    have ⟨hgt, hlt⟩ := (Finset.mem_filter.mp hi).2
    have hsq_gt : 4 * p < ev i ^ 2 := by
      have h1 : (2 * Real.sqrt p) ^ 2 < |ev i| ^ 2 :=
        pow_lt_pow_left₀ hgt (by positivity) (by norm_num)
      rw [mul_pow, Real.sq_sqrt (le_of_lt hp0), sq_abs] at h1
      linarith
    set s := Real.sqrt (ev i ^ 2 - 4 * p)
    set z := (|ev i| + s) / 2
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
    have hs_sq : s ^ 2 = ev i ^ 2 - 4 * p := Real.sq_sqrt (by linarith)
    have hz_gt : Real.sqrt p < z := by dsimp [z]; linarith
    have hz_lt : z < p := by
      have hsq_lt : ev i ^ 2 - 4 * p < (p - 1) ^ 2 := by
        have h1 : |ev i| ^ 2 < (p + 1) ^ 2 := pow_lt_pow_left₀ hlt (abs_nonneg _) (by norm_num)
        rw [sq_abs] at h1; nlinarith
      have hs_lt : s < p - 1 := by
        rw [show s = Real.sqrt (ev i ^ 2 - 4 * p) from rfl, Real.sqrt_lt' hp1]
        exact hsq_lt
      dsimp [z]; linarith
    refine ⟨z, hz_gt, hz_lt, fun m => ⟨walkPoly_even_ge_z_pow (le_of_lt hp0) hsq_gt m, ?_⟩⟩
    have hz_pos : 0 < z := lt_trans (Real.sqrt_pos.mpr hp0) hz_gt
    have hz_sum : z + p / z = |ev i| := by
      field_simp [ne_of_gt hz_pos]
      dsimp [z]; nlinarith [hs_sq, sq_abs (ev i)]
    have hwp_eq : walkPoly p (2 * m) (ev i) = walkPoly p (2 * m) |ev i| := by
      rcases le_or_gt 0 (ev i) with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_neg h, walkPoly_neg]
        have : (-1 : ℝ) ^ (2 * m) = 1 := by rw [pow_mul]; norm_num
        rw [this, one_mul]
    rw [hwp_eq, ← hz_sum, walkPoly_sum_formula p z (ne_of_gt hz_pos) (2 * m)]
    have hpz_le : p / z ≤ z := by
      rw [div_le_iff₀ hz_pos]
      have : Real.sqrt p ^ 2 < z ^ 2 := pow_lt_pow_left₀ hz_gt (by positivity) (by norm_num)
      rw [Real.sq_sqrt (le_of_lt hp0)] at this
      linarith
    calc
      ∑ a ∈ Finset.range (2 * m + 1), z ^ (2 * m - a) * (p / z) ^ a
          ≤ ∑ a ∈ Finset.range (2 * m + 1), z ^ (2 * m) := by
            apply Finset.sum_le_sum; intro a ha
            have ha_le : a ≤ 2 * m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
            have h1 : (p / z) ^ a ≤ z ^ a := pow_le_pow_left₀ (by positivity) hpz_le a
            have h2 := mul_le_mul_of_nonneg_left h1 (pow_nonneg (le_of_lt hz_pos) (2 * m - a))
            rwa [← pow_add, Nat.sub_add_cancel ha_le] at h2
      _ = ((2 * m + 1 : ℕ) : ℝ) * z ^ (2 * m) := by simp
  -- Step 2: prove `∀ m, c m = EndSet.card * p / (p - 1)` by periodicity!
  have hpart : ∀ m : ℕ, ∑ i : Fin n, walkPoly p (2 * m) (ev i) =
      (EndSet.card : ℝ) * ((p ^ (2 * m + 1) - 1) / (p - 1)) +
      (∑ i ∈ GoodSet, walkPoly p (2 * m) (ev i)) +
      (∑ i ∈ BadSet, walkPoly p (2 * m) (ev i)) := by
    intro m
    have hdisj1 : Disjoint EndSet GoodSet := by
      rw [Finset.disjoint_left]; intro i h1 h2
      have heq := (Finset.mem_filter.mp h1).2
      have hle := (Finset.mem_filter.mp h2).2
      have hsq : (2 * Real.sqrt p) ^ 2 < (p + 1) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (le_of_lt hp0)]; nlinarith
      nlinarith [Real.sqrt_nonneg p]
    have hdisj2 : Disjoint (EndSet ∪ GoodSet) BadSet := by
      rw [Finset.disjoint_left]; intro i h1 h2
      have ⟨hgt, hlt⟩ := (Finset.mem_filter.mp h2).2
      rcases Finset.mem_union.mp h1 with hE | hG
      · linarith [(Finset.mem_filter.mp hE).2]
      · linarith [(Finset.mem_filter.mp hG).2]
    have hunion : (EndSet ∪ GoodSet) ∪ BadSet = Finset.univ := by
      ext i
      simp only [EndSet, GoodSet, BadSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]
      rcases lt_or_eq_of_le (hev_le i) with hlt | heq
      · rcases le_or_gt |ev i| (2 * Real.sqrt p) with hle | hgt
        · left; right; exact hle
        · right; exact ⟨hgt, hlt⟩
      · left; left; exact heq
    rw [← hunion, Finset.sum_union hdisj2, Finset.sum_union hdisj1]
    congr 2
    have hEnd_eq : ∀ i ∈ EndSet, walkPoly p (2 * m) (ev i) = (p ^ (2 * m + 1) - 1) / (p - 1) :=
      fun i hi => walkPoly_even_endpoint hp (Finset.mem_filter.mp hi).2 m
    rw [Finset.sum_congr rfl hEnd_eq, Finset.sum_const, nsmul_eq_mul]
  -- Let `ρ < p` dominate all `z_i` for `i ∈ BadSet` (and `√p`)
  have hzMax_ex : ∃ ρ : ℝ, Real.sqrt p ≤ ρ ∧ ρ < p ∧
      ∀ i ∈ BadSet, ∀ m : ℕ, |walkPoly p (2 * m) (ev i)| ≤ ((2 * m + 1 : ℕ) : ℝ) * ρ ^ (2 * m) := by
    have hsq_lt : Real.sqrt p < p := by
      have h1 : Real.sqrt p ^ 2 < p ^ 2 := by rw [Real.sq_sqrt (le_of_lt hp0)]; nlinarith
      nlinarith [Real.sqrt_nonneg p]
    suffices hsub : ∀ S : Finset (Fin n), S ⊆ BadSet →
        ∃ ρ : ℝ, Real.sqrt p ≤ ρ ∧ ρ < p ∧
          ∀ i ∈ S, ∀ m : ℕ, |walkPoly p (2 * m) (ev i)| ≤ ((2 * m + 1 : ℕ) : ℝ) * ρ ^ (2 * m) from
      hsub BadSet Finset.Subset.rfl
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨Real.sqrt p, le_rfl, hsq_lt, fun _ h => (Finset.notMem_empty _ h).elim⟩
    | @insert i₀ s hi₀ ih =>
      intro hsub
      have hi₀_bad : i₀ ∈ BadSet := hsub (Finset.mem_insert_self _ _)
      obtain ⟨ρ₀, hρ₀_ge, hρ₀_lt, hρ₀_dom⟩ := ih (Finset.Subset.trans (Finset.subset_insert _ _) hsub)
      obtain ⟨z₀, hz₀_gt, hz₀_lt, hz₀_bds⟩ := hBad_upper i₀ hi₀_bad
      refine ⟨max ρ₀ z₀, le_trans hρ₀_ge (le_max_left _ _), max_lt hρ₀_lt hz₀_lt, ?_⟩
      intro i hi m
      rcases Finset.mem_insert.mp hi with rfl | his
      · have ⟨hlo, hhi⟩ := hz₀_bds m
        have hz₀_pos : 0 < z₀ := lt_trans (Real.sqrt_pos.mpr hp0) hz₀_gt
        have hnn : 0 ≤ walkPoly p (2 * m) (ev i) := le_trans (by positivity) hlo
        rw [abs_of_nonneg hnn]
        have hpow := pow_le_pow_left₀ (le_of_lt hz₀_pos) (le_max_right ρ₀ z₀) (2 * m)
        exact hhi.trans (mul_le_mul_of_nonneg_left hpow (by positivity))
      · have hρ₀_pos : 0 < ρ₀ := lt_of_lt_of_le (Real.sqrt_pos.mpr hp0) hρ₀_ge
        have hpow := pow_le_pow_left₀ (le_of_lt hρ₀_pos) (le_max_left ρ₀ z₀) (2 * m)
        exact (hρ₀_dom i his m).trans (mul_le_mul_of_nonneg_left hpow (by positivity))
  obtain ⟨ρ, hρ_ge, hρ_lt, hBad_dom⟩ := hzMax_ex
  have hρ_pos : 0 < ρ := lt_of_lt_of_le (Real.sqrt_pos.mpr hp0) hρ_ge
  have hper_mul : ∀ (m k : ℕ), c (m + k * T) = c m := by
    intro m k
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.succ_mul, ← add_assoc, hper, ih]
  have hc_const : ∀ m : ℕ, c m = (EndSet.card : ℝ) * p / (p - 1) := by
    intro m₀
    by_contra hne
    set gap := |c m₀ - (EndSet.card : ℝ) * p / (p - 1)|
    have hgap_pos : 0 < gap := abs_pos.mpr (sub_ne_zero.mpr hne)
    -- Choose `q = p / ρ > 1` (since `ρ < p`), and bound `|c(m) - E p/(p-1)| * p^(2m)` by `C' * (2m+1) * ρ^(2m)`!
    have hdiff_bound : ∀ m : ℕ,
        |c m - (EndSet.card : ℝ) * p / (p - 1)| * p ^ (2 * m) ≤
          ((EndSet.card : ℝ) / (p - 1) + |K| + (n : ℝ)) * ((2 * m + 1 : ℕ) : ℝ) * ρ ^ (2 * m) := by
      intro m
      have htr := htrace m
      rw [hpart m] at htr
      have hEnd_split : (EndSet.card : ℝ) * ((p ^ (2 * m + 1) - 1) / (p - 1)) =
          ((EndSet.card : ℝ) * p / (p - 1)) * p ^ (2 * m) - (EndSet.card : ℝ) / (p - 1) := by
        rw [pow_succ]; field_simp [ne_of_gt hp1]
      rw [hEnd_split] at htr
      have hdiff_eq : (c m - (EndSet.card : ℝ) * p / (p - 1)) * p ^ (2 * m) =
          -(EndSet.card : ℝ) / (p - 1) + (∑ i ∈ GoodSet, walkPoly p (2 * m) (ev i)) +
          (∑ i ∈ BadSet, walkPoly p (2 * m) (ev i)) - err m := by
        have hsub : (c m - (EndSet.card : ℝ) * p / (p - 1)) * p ^ (2 * m) =
            c m * p ^ (2 * m) - (EndSet.card : ℝ) * p / (p - 1) * p ^ (2 * m) := by ring
        have hneg : -(EndSet.card : ℝ) / (p - 1) = -((EndSet.card : ℝ) / (p - 1)) := neg_div _ _
        linarith
      have hρ2m_ge : p ^ m ≤ ρ ^ (2 * m) := by
        rw [pow_mul]
        have h1 : p ≤ ρ ^ 2 := by
          have := pow_le_pow_left₀ (by positivity) hρ_ge 2
          rwa [Real.sq_sqrt (le_of_lt hp0)] at this
        exact pow_le_pow_left₀ (le_of_lt hp0) h1 m
      have hρ2m_ge1 : 1 ≤ ρ ^ (2 * m) := le_trans (one_le_pow₀ (le_of_lt hp)) hρ2m_ge
      have hGood_sum : |∑ i ∈ GoodSet, walkPoly p (2 * m) (ev i)| ≤
          (GoodSet.card : ℝ) * ((2 * m + 1 : ℕ) : ℝ) * ρ ^ (2 * m) := by
        calc
          |∑ i ∈ GoodSet, walkPoly p (2 * m) (ev i)|
              ≤ ∑ i ∈ GoodSet, |walkPoly p (2 * m) (ev i)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i ∈ GoodSet, ((2 * m + 1 : ℕ) : ℝ) * ρ ^ (2 * m) := by
              apply Finset.sum_le_sum; intro i hi
              have h1 := abs_walkPoly_le_of_le_two_sqrt (le_of_lt hp0) (Finset.mem_filter.mp hi).2 (2 * m)
              have hsq_eq : (Real.sqrt p) ^ (2 * m) = p ^ m := by
                rw [pow_mul, Real.sq_sqrt (le_of_lt hp0)]
              rw [hsq_eq] at h1
              exact h1.trans (mul_le_mul_of_nonneg_left hρ2m_ge (by positivity))
          _ = (GoodSet.card : ℝ) * ((2 * m + 1 : ℕ) : ℝ) * ρ ^ (2 * m) := by simp [mul_assoc]
      have hBad_sum : |∑ i ∈ BadSet, walkPoly p (2 * m) (ev i)| ≤
          (BadSet.card : ℝ) * ((2 * m + 1 : ℕ) : ℝ) * ρ ^ (2 * m) := by
        calc
          |∑ i ∈ BadSet, walkPoly p (2 * m) (ev i)|
              ≤ ∑ i ∈ BadSet, |walkPoly p (2 * m) (ev i)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i ∈ BadSet, ((2 * m + 1 : ℕ) : ℝ) * ρ ^ (2 * m) :=
              Finset.sum_le_sum (fun i hi => hBad_dom i hi m)
          _ = (BadSet.card : ℝ) * ((2 * m + 1 : ℕ) : ℝ) * ρ ^ (2 * m) := by simp [mul_assoc]
      have hGB_card : (GoodSet.card : ℝ) + (BadSet.card : ℝ) ≤ (n : ℝ) := by
        have hdisj : Disjoint GoodSet BadSet := by
          rw [Finset.disjoint_left]; intro i h1 h2
          linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2.1]
        have hnat : GoodSet.card + BadSet.card ≤ n := by
          rw [← Finset.card_union_of_disjoint hdisj]
          exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
        exact_mod_cast hnat
      have herr_le : |err m| ≤ |K| * ((2 * m + 1 : ℕ) : ℝ) * ρ ^ (2 * m) := by
        have h1 := herr m
        have h2 : K * ((2 * m + 1 : ℕ) : ℝ) * p ^ m ≤ |K| * ((2 * m + 1 : ℕ) : ℝ) * ρ ^ (2 * m) := by
          calc
            K * ((2 * m + 1 : ℕ) : ℝ) * p ^ m ≤ |K| * ((2 * m + 1 : ℕ) : ℝ) * p ^ m :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)) (by positivity)
            _ ≤ |K| * ((2 * m + 1 : ℕ) : ℝ) * ρ ^ (2 * m) :=
              mul_le_mul_of_nonneg_left hρ2m_ge (by positivity)
        exact h1.trans h2
      have hEnd_term : |-(EndSet.card : ℝ) / (p - 1)| ≤
          (EndSet.card : ℝ) / (p - 1) * ((2 * m + 1 : ℕ) : ℝ) * ρ ^ (2 * m) := by
        rw [neg_div, abs_neg, abs_of_nonneg (by positivity)]
        have h1 : (1 : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) * ρ ^ (2 * m) := by
          have : (1 : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 2 * m + 1 by omega)
          nlinarith
        nlinarith [show (0 : ℝ) ≤ (EndSet.card : ℝ) / (p - 1) by positivity]
      have hmul_abs : |c m - (EndSet.card : ℝ) * p / (p - 1)| * p ^ (2 * m) =
          |(c m - (EndSet.card : ℝ) * p / (p - 1)) * p ^ (2 * m)| := by
        rw [abs_mul, abs_of_pos (pow_pos hp0 (2 * m))]
      rw [hmul_abs, hdiff_eq]
      have htri : |-(EndSet.card : ℝ) / (p - 1) + (∑ i ∈ GoodSet, walkPoly p (2 * m) (ev i)) +
          (∑ i ∈ BadSet, walkPoly p (2 * m) (ev i)) - err m| ≤
          |-(EndSet.card : ℝ) / (p - 1)| + |∑ i ∈ GoodSet, walkPoly p (2 * m) (ev i)| +
          |∑ i ∈ BadSet, walkPoly p (2 * m) (ev i)| + |err m| := by
        have ht1 := abs_sub
          (-(EndSet.card : ℝ) / (p - 1) + (∑ i ∈ GoodSet, walkPoly p (2 * m) (ev i)) +
            (∑ i ∈ BadSet, walkPoly p (2 * m) (ev i))) (err m)
        have ht2 := abs_add_le
          (-(EndSet.card : ℝ) / (p - 1) + ∑ i ∈ GoodSet, walkPoly p (2 * m) (ev i))
          (∑ i ∈ BadSet, walkPoly p (2 * m) (ev i))
        have ht3 := abs_add_le (-(EndSet.card : ℝ) / (p - 1))
          (∑ i ∈ GoodSet, walkPoly p (2 * m) (ev i))
        linarith
      have hcomb_nn : 0 ≤ ((2 * m + 1 : ℕ) : ℝ) * ρ ^ (2 * m) := by positivity
      have hGB_mul : ((GoodSet.card : ℝ) + (BadSet.card : ℝ)) * (((2 * m + 1 : ℕ) : ℝ) * ρ ^ (2 * m)) ≤
          (n : ℝ) * (((2 * m + 1 : ℕ) : ℝ) * ρ ^ (2 * m)) :=
        mul_le_mul_of_nonneg_right hGB_card hcomb_nn
      have hdist : ((EndSet.card : ℝ) / (p - 1) + |K| + (n : ℝ)) * ((2 * m + 1 : ℕ) : ℝ) * ρ ^ (2 * m) =
          (EndSet.card : ℝ) / (p - 1) * ((2 * m + 1 : ℕ) : ℝ) * ρ ^ (2 * m) +
          |K| * ((2 * m + 1 : ℕ) : ℝ) * ρ ^ (2 * m) +
          (n : ℝ) * (((2 * m + 1 : ℕ) : ℝ) * ρ ^ (2 * m)) := by ring
      have hGB_dist : ((GoodSet.card : ℝ) + (BadSet.card : ℝ)) * (((2 * m + 1 : ℕ) : ℝ) * ρ ^ (2 * m)) =
          (GoodSet.card : ℝ) * ((2 * m + 1 : ℕ) : ℝ) * ρ ^ (2 * m) +
          (BadSet.card : ℝ) * ((2 * m + 1 : ℕ) : ℝ) * ρ ^ (2 * m) := by ring
      linarith
    -- Apply `hexp_beats_lin` to `q = (p / ρ)^2 > 1` on `m' = m₀ + k * T`!
    have hq_gt1 : 1 < (p / ρ) ^ 2 := by
      have h1 : 1 < p / ρ := (one_lt_div hρ_pos).mpr hρ_lt
      nlinarith
    set A := ((EndSet.card : ℝ) / (p - 1) + |K| + (n : ℝ)) / gap
    obtain ⟨k, hk⟩ := hexp_beats_lin hq_gt1 (|A| * ((2 * m₀ + 2 * T + 1 : ℕ) : ℝ))
    set m' := m₀ + k * T
    have hdb' := hdiff_bound m'
    rw [hper_mul m₀ k] at hdb'
    have hdiv_db : ((p / ρ) ^ 2) ^ m' ≤ A * ((2 * m' + 1 : ℕ) : ℝ) := by
      have hpow_eq : ((p / ρ) ^ 2) ^ m' = p ^ (2 * m') / ρ ^ (2 * m') := by
        rw [← pow_mul, mul_comm 2 m', div_pow]
      rw [hpow_eq, div_le_iff₀ (by positivity)]
      dsimp [A, gap] at *
      have h1 : p ^ (2 * m') ≤ ((EndSet.card : ℝ) / (p - 1) + |K| + (n : ℝ)) / gap *
          ((2 * m' + 1 : ℕ) : ℝ) * ρ ^ (2 * m') := by
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hgap_pos]
        linarith
      linarith
    have hq_mono : ((p / ρ) ^ 2) ^ k ≤ ((p / ρ) ^ 2) ^ m' :=
      pow_le_pow_right₀ (le_of_lt hq_gt1) (by
        have : k ≤ k * T := Nat.le_mul_of_pos_right k hT
        omega)
    have hlin_le : A * ((2 * m' + 1 : ℕ) : ℝ) ≤
        |A| * ((2 * m₀ + 2 * T + 1 : ℕ) : ℝ) * ((2 * k + 1 : ℕ) : ℝ) := by
      have hnat : 2 * m' + 1 ≤ (2 * m₀ + 2 * T + 1) * (2 * k + 1) := by
        dsimp [m']; nlinarith
      have hnatR : ((2 * m' + 1 : ℕ) : ℝ) ≤
          ((2 * m₀ + 2 * T + 1 : ℕ) : ℝ) * ((2 * k + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      have hA_le : A ≤ |A| := le_abs_self A
      have hnn : 0 ≤ ((2 * m' + 1 : ℕ) : ℝ) := by positivity
      calc
        A * ((2 * m' + 1 : ℕ) : ℝ) ≤ |A| * ((2 * m' + 1 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right hA_le hnn
        _ ≤ |A| * (((2 * m₀ + 2 * T + 1 : ℕ) : ℝ) * ((2 * k + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hnatR (abs_nonneg A)
        _ = _ := by ring
    linarith
  -- Step 3: Now `c m = EndSet.card * p / (p - 1)` for ALL `m`, so `BadSet` must be empty!
  intro i hi_lt
  by_contra hgt
  push Not at hgt
  have hiBad : i ∈ BadSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, hi_lt⟩
  obtain ⟨z₀, hz₀_gt, _, hz₀_bds⟩ := hBad_upper i hiBad
  have hbad_sum_bound : ∀ m : ℕ,
      z₀ ^ (2 * m) ≤ ((EndSet.card : ℝ) / (p - 1) + |K| + (n : ℝ)) * ((2 * m + 1 : ℕ) : ℝ) * p ^ m := by
    intro m
    have htr := htrace m
    rw [hpart m, hc_const m] at htr
    have hEnd_split : (EndSet.card : ℝ) * ((p ^ (2 * m + 1) - 1) / (p - 1)) =
        ((EndSet.card : ℝ) * p / (p - 1)) * p ^ (2 * m) - (EndSet.card : ℝ) / (p - 1) := by
      rw [pow_succ]; field_simp [ne_of_gt hp1]
    rw [hEnd_split] at htr
    have hBad_eq : ∑ j ∈ BadSet, walkPoly p (2 * m) (ev j) =
        (EndSet.card : ℝ) / (p - 1) - (∑ j ∈ GoodSet, walkPoly p (2 * m) (ev j)) + err m := by
      linarith
    have hterm_nn : ∀ j ∈ BadSet, 0 ≤ walkPoly p (2 * m) (ev j) := by
      intro j hj
      obtain ⟨zj, hzj_gt, _, hzj_bds⟩ := hBad_upper j hj
      have hzj_pos : 0 < zj := lt_trans (Real.sqrt_pos.mpr hp0) hzj_gt
      exact le_trans (pow_nonneg (le_of_lt hzj_pos) _) (hzj_bds m).1
    have hsingle : z₀ ^ (2 * m) ≤ ∑ j ∈ BadSet, walkPoly p (2 * m) (ev j) :=
      (hz₀_bds m).1.trans (Finset.single_le_sum hterm_nn hiBad)
    have hGood_le : |∑ j ∈ GoodSet, walkPoly p (2 * m) (ev j)| ≤
        (n : ℝ) * ((2 * m + 1 : ℕ) : ℝ) * p ^ m := by
      calc
        |∑ j ∈ GoodSet, walkPoly p (2 * m) (ev j)|
            ≤ ∑ j ∈ GoodSet, |walkPoly p (2 * m) (ev j)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j ∈ GoodSet, ((2 * m + 1 : ℕ) : ℝ) * p ^ m := by
            apply Finset.sum_le_sum; intro j hj
            have h1 := abs_walkPoly_le_of_le_two_sqrt (le_of_lt hp0) (Finset.mem_filter.mp hj).2 (2 * m)
            rwa [pow_mul, Real.sq_sqrt (le_of_lt hp0)] at h1
        _ = (GoodSet.card : ℝ) * ((2 * m + 1 : ℕ) : ℝ) * p ^ m := by simp [mul_assoc]
        _ ≤ (n : ℝ) * ((2 * m + 1 : ℕ) : ℝ) * p ^ m := by
            have hc : (GoodSet.card : ℝ) ≤ (n : ℝ) := by
              exact_mod_cast (Finset.card_le_univ GoodSet).trans_eq (Fintype.card_fin n)
            have hnn : 0 ≤ ((2 * m + 1 : ℕ) : ℝ) * p ^ m := by positivity
            have hmul := mul_le_mul_of_nonneg_right hc hnn
            linarith [show (GoodSet.card : ℝ) * (((2 * m + 1 : ℕ) : ℝ) * p ^ m) =
                (GoodSet.card : ℝ) * ((2 * m + 1 : ℕ) : ℝ) * p ^ m by ring,
              show (n : ℝ) * (((2 * m + 1 : ℕ) : ℝ) * p ^ m) =
                (n : ℝ) * ((2 * m + 1 : ℕ) : ℝ) * p ^ m by ring]
    have hEnd_le : (EndSet.card : ℝ) / (p - 1) ≤
        (EndSet.card : ℝ) / (p - 1) * ((2 * m + 1 : ℕ) : ℝ) * p ^ m := by
      have ha : (1 : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 2 * m + 1 by omega)
      have hb : (1 : ℝ) ≤ p ^ m := one_le_pow₀ (le_of_lt hp)
      have h1 : (1 : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) * p ^ m :=
        by simpa using mul_le_mul ha hb zero_le_one (by positivity)
      have hmul := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ (EndSet.card : ℝ) / (p - 1) by positivity)
      linarith [show (EndSet.card : ℝ) / (p - 1) * (((2 * m + 1 : ℕ) : ℝ) * p ^ m) =
          (EndSet.card : ℝ) / (p - 1) * ((2 * m + 1 : ℕ) : ℝ) * p ^ m by ring]
    have herr_le : err m ≤ |K| * ((2 * m + 1 : ℕ) : ℝ) * p ^ m := by
      have h1 := (le_abs_self (err m)).trans (herr m)
      have h2 : K * ((2 * m + 1 : ℕ) : ℝ) * p ^ m ≤ |K| * ((2 * m + 1 : ℕ) : ℝ) * p ^ m :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_abs_self K) (Nat.cast_nonneg (2 * m + 1)))
          (pow_nonneg (le_of_lt hp0) m)
      linarith
    have hneg_good : -(∑ j ∈ GoodSet, walkPoly p (2 * m) (ev j)) ≤
        |∑ j ∈ GoodSet, walkPoly p (2 * m) (ev j)| := neg_le_abs _
    have hdist : ((EndSet.card : ℝ) / (p - 1) + |K| + (n : ℝ)) * ((2 * m + 1 : ℕ) : ℝ) * p ^ m =
        (EndSet.card : ℝ) / (p - 1) * ((2 * m + 1 : ℕ) : ℝ) * p ^ m +
        |K| * ((2 * m + 1 : ℕ) : ℝ) * p ^ m +
        (n : ℝ) * ((2 * m + 1 : ℕ) : ℝ) * p ^ m := by ring
    linarith
  have hq_gt1 : 1 < z₀ ^ 2 / p := by
    rw [one_lt_div hp0]
    have h1 := pow_lt_pow_left₀ hz₀_gt (by positivity) (by norm_num : 2 ≠ 0)
    rwa [Real.sq_sqrt (le_of_lt hp0)] at h1
  obtain ⟨m, hm⟩ := hexp_beats_lin hq_gt1 ((EndSet.card : ℝ) / (p - 1) + |K| + (n : ℝ))
  have hbm := hbad_sum_bound m
  have hdiv : (z₀ ^ 2 / p) ^ m ≤ ((EndSet.card : ℝ) / (p - 1) + |K| + (n : ℝ)) * ((2 * m + 1 : ℕ) : ℝ) := by
    rw [div_pow, ← pow_mul, div_le_iff₀ (by positivity)]
    exact hbm
  linarith

/-- Length-2 nonbacktracking eigenvalue bound (`registers.md` §"Taking two steps"):
    for `p ≥ 5` and `|x| ≤ 2√p`, `|(x² - (p + 1)) / (p (p + 1))| ≤ 5 / p`. -/
theorem two_step_nonbacktracking_eigenvalue_le {p x : ℝ} (hp : 5 ≤ p)
    (hx : |x| ≤ 2 * Real.sqrt p) :
    |(x ^ 2 - (p + 1)) / (p * (p + 1))| ≤ 5 / p := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p + 1 := by linarith
  have hx2 : x ^ 2 ≤ 4 * p := by
    have h1 := pow_le_pow_left₀ (abs_nonneg x) hx 2
    rw [sq_abs, mul_pow, Real.sq_sqrt (le_of_lt hp0)] at h1
    linarith
  have hle : |x ^ 2 - (p + 1)| ≤ 5 * (p + 1) := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg x]
  rw [abs_div, abs_of_pos (mul_pos hp0 hp1), div_le_div_iff₀ (mul_pos hp0 hp1) hp0]
  nlinarith

/-! ## 3. Goursat product theorem for distinct finite simple groups (`registers.md`) -/

/-- A subgroup of a finite product of finite simple groups of pairwise distinct orders that
    projects surjectively onto every coordinate equals the whole product (`registers.md`). -/
theorem subgroup_eq_top_of_surj_simple_distinct_card :
    ∀ {s : ℕ} (G : Fin s → Type*) [∀ i, Group (G i)] [∀ i, Fintype (G i)]
      [∀ i, IsSimpleGroup (G i)],
      (∀ i j : Fin s, i ≠ j → Fintype.card (G i) ≠ Fintype.card (G j)) →
      ∀ (H : Subgroup ((i : Fin s) → G i)),
        (∀ i : Fin s, Function.Surjective (fun h : H => h.1 i)) →
        H = ⊤ := by
  intro s
  induction s with
  | zero =>
    intro G _ _ _ _ H _
    ext x; simp only [Subgroup.mem_top, iff_true]
    have hx : x = 1 := by funext i; exact Fin.elim0 i
    rw [hx]; exact H.one_mem
  | succ s ih =>
    intro G _ _ _ hcard H hsurj
    let P := (i : Fin s) → G i.castSucc
    let Glast := G (Fin.last s)
    let projP : ((i : Fin (s + 1)) → G i) →* P :=
      { toFun := fun x i => x i.castSucc
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    let projLast : ((i : Fin (s + 1)) → G i) →* Glast := Pi.evalMonoidHom G (Fin.last s)
    -- Image of `H` in `P` projects onto every factor `i : Fin s`, so by IH equals `⊤`!
    have hH_projP : H.map projP = ⊤ := by
      apply ih (fun i => G i.castSucc)
        (fun i j hij => hcard i.castSucc j.castSucc (fun h => hij (Fin.castSucc_injective s h)))
      intro i g
      obtain ⟨⟨h, hh⟩, hhg⟩ := hsurj i.castSucc g
      exact ⟨⟨projP h, Subgroup.mem_map.mpr ⟨h, hh, rfl⟩⟩, hhg⟩
    -- Kernel slice `N = {g ∈ Glast | (1, g) ∈ H}` is normal in `Glast`
    let embedLast : Glast →* ((i : Fin (s + 1)) → G i) := MonoidHom.mulSingle G (Fin.last s)
    let N : Subgroup Glast := H.comap embedLast
    have hN_normal : N.Normal := by
      refine ⟨fun g hg x => ?_⟩
      obtain ⟨⟨h, hh⟩, hhx⟩ := hsurj (Fin.last s) x
      dsimp only at hhx
      have hconj_eq : embedLast (x * g * x⁻¹) = h * embedLast g * h⁻¹ := by
        funext i
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · simp [embedLast, hhx]
        · simp [embedLast, Fin.castSucc_ne_last]
      change embedLast (x * g * x⁻¹) ∈ H
      rw [hconj_eq]
      exact H.mul_mem (H.mul_mem hh hg) (H.inv_mem hh)
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal N with hNbot | hNtop
    · -- Case `N = ⊥`: then `H` is the graph of a surjective homomorphism `φ : P →* Glast`!
      exfalso
      have hex_unique : ∀ p : P, ∃! g : Glast, ∃ h ∈ H, projP h = p ∧ projLast h = g := by
        intro p
        have hp : p ∈ H.map projP := hH_projP ▸ Subgroup.mem_top p
        rcases Subgroup.mem_map.mp hp with ⟨h, hh, rfl⟩
        refine ⟨projLast h, ⟨h, hh, rfl, rfl⟩, ?_⟩
        rintro g ⟨h', hh', hp', hg'⟩
        have hdiff_P : projP (h' * h⁻¹) = 1 := by simp [map_mul, map_inv, hp']
        have hdiff_eq : h' * h⁻¹ = embedLast (g * (projLast h)⁻¹) := by
          funext i
          refine Fin.lastCases ?_ (fun i' => ?_) i
          · dsimp [projLast] at hg'
            simp [embedLast, projLast, hg']
          · have h1 : h' i'.castSucc * (h i'.castSucc)⁻¹ = 1 := congrFun hdiff_P i'
            simpa [embedLast, Fin.castSucc_ne_last] using h1
        have hmemN : g * (projLast h)⁻¹ ∈ N := by
          change embedLast (g * (projLast h)⁻¹) ∈ H
          rw [← hdiff_eq]
          exact H.mul_mem hh' (H.inv_mem hh)
        rw [hNbot, Subgroup.mem_bot] at hmemN
        exact mul_inv_eq_one.mp hmemN
      let φFun (p : P) : Glast := Classical.choose (hex_unique p)
      have hφ_spec : ∀ p : P, ∃ h ∈ H, projP h = p ∧ projLast h = φFun p :=
        fun p => (Classical.choose_spec (hex_unique p)).1
      have hφ_uniq : ∀ p g, (∃ h ∈ H, projP h = p ∧ projLast h = g) → g = φFun p :=
        fun p g hg => (Classical.choose_spec (hex_unique p)).2 g hg
      let φ : P →* Glast :=
        { toFun := φFun
          map_one' := (hφ_uniq 1 1 ⟨1, H.one_mem, rfl, rfl⟩).symm
          map_mul' := fun p₁ p₂ => by
            obtain ⟨h₁, hh₁, hp₁, hg₁⟩ := hφ_spec p₁
            obtain ⟨h₂, hh₂, hp₂, hg₂⟩ := hφ_spec p₂
            exact (hφ_uniq (p₁ * p₂) (φFun p₁ * φFun p₂)
              ⟨h₁ * h₂, H.mul_mem hh₁ hh₂, by simp [hp₁, hp₂], by simp [hg₁, hg₂]⟩).symm }
      have hφ_surj : Function.Surjective φ := by
        intro g
        obtain ⟨⟨h, hh⟩, hhg⟩ := hsurj (Fin.last s) g
        exact ⟨projP h, (hφ_uniq (projP h) g ⟨h, hh, rfl, hhg⟩).symm⟩
      -- Some factor `j : Fin s` has nontrivial image under `φ ∘ mulSingle j`
      have hex_j : ∃ j : Fin s, ∃ a : G j.castSucc, φ (MonoidHom.mulSingle (fun i : Fin s => G i.castSucc) j a) ≠ 1 := by
        by_contra hall
        push Not at hall
        have htriv_prefix : ∀ k : ℕ, ∀ p : P, (∀ i : Fin s, k ≤ i.val → p i = 1) → φ p = 1 := by
          intro k
          induction k with
          | zero =>
            intro p hp
            have hp1 : p = 1 := funext (fun i => hp i (Nat.zero_le _))
            rw [hp1, map_one]
          | succ k ih =>
            intro p hp
            by_cases hk : k < s
            · let idx : Fin s := ⟨k, hk⟩
              let q : P := fun i => if i = idx then 1 else p i
              have hp_eq : p = MonoidHom.mulSingle (fun i : Fin s => G i.castSucc) idx (p idx) * q := by
                funext i
                change p i = (MonoidHom.mulSingle (fun i : Fin s => G i.castSucc) idx (p idx) i) * q i
                by_cases hi : i = idx
                · subst hi; simp [q]
                · simp [q, hi]
              have hq1 : φ q = 1 := ih q (fun i hi => by
                dsimp [q]
                split_ifs with h
                · rfl
                · exact hp i (by have : i.val ≠ k := fun heq => h (Fin.ext heq); omega))
              rw [hp_eq, map_mul, hall idx (p idx), hq1, one_mul]
            · exact ih p (fun i hi => hp i (by omega))
        have htriv : ∀ p : P, φ p = 1 := fun p =>
          htriv_prefix s p (fun i hi => absurd i.isLt (not_lt.mpr hi))
        -- Contradicts surjectivity onto nontrivial `Glast`!
        obtain ⟨g, hg⟩ := exists_ne (1 : Glast)
        obtain ⟨p, hp⟩ := hφ_surj g
        exact hg (hp ▸ htriv p)
      obtain ⟨j, a, ha⟩ := hex_j
      let ψ : G j.castSucc →* Glast := φ.comp (MonoidHom.mulSingle (fun i : Fin s => G i.castSucc) j)
      have hψ_ker : ψ.ker = ⊥ := by
        rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal ψ.ker with h | h
        · exact h
        · exfalso
          have : a ∈ ψ.ker := h ▸ Subgroup.mem_top a
          exact ha this
      have hψ_inj : Function.Injective ψ := (MonoidHom.ker_eq_bot_iff ψ).mp hψ_ker
      have hψ_range_normal : ψ.range.Normal := by
        refine ⟨fun y hy g => ?_⟩
        rcases hy with ⟨b, rfl⟩
        obtain ⟨p, rfl⟩ := hφ_surj g
        refine ⟨p j * b * (p j)⁻¹, ?_⟩
        dsimp [ψ]
        rw [← map_inv, ← map_mul, ← map_mul]
        congr 1
        funext i
        change (MonoidHom.mulSingle (fun k : Fin s => G k.castSucc) j (p j * b * (p j)⁻¹) i) =
          p i * (MonoidHom.mulSingle (fun k : Fin s => G k.castSucc) j b i) * (p i)⁻¹
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
      have hψ_range : ψ.range = ⊤ := by
        rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal ψ.range with h | h
        · exfalso
          have : ψ a ∈ ψ.range := ⟨a, rfl⟩
          rw [h, Subgroup.mem_bot] at this
          exact ha this
        · exact h
      have hψ_surj : Function.Surjective ψ := fun g => by
        have : g ∈ ψ.range := hψ_range ▸ Subgroup.mem_top g
        exact this
      have hcard_eq : Fintype.card (G j.castSucc) = Fintype.card Glast :=
        Fintype.card_congr (Equiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩)
      exact hcard j.castSucc (Fin.last s) (Fin.castSucc_ne_last j) hcard_eq
    · -- Case `N = ⊤`: `embedLast g ∈ H` for all `g`, combined with `H.map projP = ⊤` gives `H = ⊤`!
      ext x
      simp only [Subgroup.mem_top, iff_true]
      have hp : projP x ∈ H.map projP := hH_projP ▸ Subgroup.mem_top _
      rcases Subgroup.mem_map.mp hp with ⟨h, hh, hph⟩
      have hlastN : x (Fin.last s) * (h (Fin.last s))⁻¹ ∈ N := hNtop ▸ Subgroup.mem_top _
      have hlast : embedLast (x (Fin.last s) * (h (Fin.last s))⁻¹) ∈ H := hlastN
      have hx_eq : x = embedLast (x (Fin.last s) * (h (Fin.last s))⁻¹) * h := by
        funext i
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · simp [embedLast]
        · have h1 := congrFun hph i'
          simpa [projP, embedLast, Fin.castSucc_ne_last] using h1.symm
      rw [hx_eq]
      exact H.mul_mem hlast hh

/-! ## 4. Split quaternion representation and single-coordinate injectivity (`registers.md`) -/

/-- Integral Lipschitz quaternion `(a, b, c, e) ∈ ℤ⁴`. -/
@[ext]
structure IntQuat where
  a : ℤ
  b : ℤ
  c : ℤ
  e : ℤ

namespace IntQuat

/-- Quaternion multiplication. -/
def mul (x y : IntQuat) : IntQuat :=
  ⟨x.a * y.a - x.b * y.b - x.c * y.c - x.e * y.e,
   x.a * y.b + x.b * y.a + x.c * y.e - x.e * y.c,
   x.a * y.c - x.b * y.e + x.c * y.a + x.e * y.b,
   x.a * y.e + x.b * y.c - x.c * y.b + x.e * y.a⟩

/-- Reduced norm `a² + b² + c² + e²`. -/
def normSq (x : IntQuat) : ℤ :=
  x.a ^ 2 + x.b ^ 2 + x.c ^ 2 + x.e ^ 2

theorem normSq_mul (x y : IntQuat) : normSq (mul x y) = normSq x * normSq y := by
  dsimp [normSq, mul]; ring

/-- Cauchy–Schwarz coordinate bound: each coefficient of `mul x y` has absolute value at most
    `√(normSq x * normSq y)` (in particular `≤ p` when `normSq x = normSq y = p`). -/
theorem coeff_sq_le_normSq_mul (x y : IntQuat) :
    (mul x y).a ^ 2 ≤ normSq x * normSq y ∧
    (mul x y).b ^ 2 ≤ normSq x * normSq y ∧
    (mul x y).c ^ 2 ≤ normSq x * normSq y ∧
    (mul x y).e ^ 2 ≤ normSq x * normSq y := by
  have h := normSq_mul x y
  dsimp [normSq] at h ⊢
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg (mul x y).a, sq_nonneg (mul x y).b,
    sq_nonneg (mul x y).c, sq_nonneg (mul x y).e]

/-- Split quaternion `2×2` representation over `ZMod q` using `j : ZMod q` with `j² = -1`
    (`registers.md` §"The simultaneous quotient"). -/
def toMat {q : ℕ} (j : ZMod q) (x : IntQuat) : Matrix (Fin 2) (Fin 2) (ZMod q) :=
  !![(x.a : ZMod q) + j * (x.b : ZMod q), (x.c : ZMod q) + j * (x.e : ZMod q);
     -(x.c : ZMod q) + j * (x.e : ZMod q), (x.a : ZMod q) - j * (x.b : ZMod q)]

theorem toMat_mul {q : ℕ} {j : ZMod q} (hj : j ^ 2 = -1) (x y : IntQuat) :
    toMat j (mul x y) = toMat j x * toMat j y := by
  ext r k
  fin_cases r <;> fin_cases k <;>
    simp [toMat, mul, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination -((x.b : ZMod q) * (y.b : ZMod q) + (x.e : ZMod q) * (y.e : ZMod q)) * hj
  · linear_combination ((x.e : ZMod q) * (y.b : ZMod q) - (x.b : ZMod q) * (y.e : ZMod q)) * hj
  · linear_combination ((x.b : ZMod q) * (y.e : ZMod q) - (x.e : ZMod q) * (y.b : ZMod q)) * hj
  · linear_combination -((x.b : ZMod q) * (y.b : ZMod q) + (x.e : ZMod q) * (y.e : ZMod q)) * hj

theorem det_toMat {q : ℕ} {j : ZMod q} (hj : j ^ 2 = -1) (x : IntQuat) :
    (toMat j x).det = (normSq x : ZMod q) := by
  simp only [toMat, normSq, Matrix.det_fin_two_of, Int.cast_add, Int.cast_pow]
  have hj2 : j * j = -1 := by simpa [sq] using hj
  linear_combination -((x.b : ZMod q) ^ 2 + (x.e : ZMod q) ^ 2) * hj2

/-- Single-coordinate projective injectivity (`registers.md` §"Taking two steps"):
    for an odd prime `q > 2 p` with `j² = -1` in `ZMod q`, if two integral quaternions `x, y`
    of norm `p²` (with `p < q` and all coordinates in `[-p, p]`) have proportional matrices
    `toMat j x = λ • toMat j y` over `ZMod q`, then `x = y` or `x = -y` over `ℤ`. -/
theorem eq_or_neg_of_proportional_toMat {p q : ℕ} (hq : Nat.Prime q) (hpq : 2 * p < q)
    (hp_pos : 0 < p) {j : ZMod q} (hj : j ^ 2 = -1)
    {x y : IntQuat} (hx_norm : normSq x = (p : ℤ) ^ 2) (hy_norm : normSq y = (p : ℤ) ^ 2)
    (hx_bds : |x.a| ≤ p ∧ |x.b| ≤ p ∧ |x.c| ≤ p ∧ |x.e| ≤ p)
    (hy_bds : |y.a| ≤ p ∧ |y.b| ≤ p ∧ |y.c| ≤ p ∧ |y.e| ≤ p)
    {lam : ZMod q} (hprop : toMat j x = lam • toMat j y) :
    x = y ∨ x = ⟨-y.a, -y.b, -y.c, -y.e⟩ := by
  have : NeZero q := ⟨hq.ne_zero⟩
  have hmul0 : ∀ u v : ZMod q, u * v = 0 → u = 0 ∨ v = 0 := by
    intro u v huv
    have hdvd : q ∣ u.val * v.val := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      exact huv
    rcases hq.dvd_mul.mp hdvd with hu | hv
    · left; rw [← ZMod.natCast_zmod_val u]; exact (ZMod.natCast_eq_zero_iff _ _).mpr hu
    · right; rw [← ZMod.natCast_zmod_val v]; exact (ZMod.natCast_eq_zero_iff _ _).mpr hv
  have hcancel : ∀ c u v : ZMod q, c ≠ 0 → c * u = c * v → u = v := by
    intro c u v hc hcu
    have h0 : c * (u - v) = 0 := by linear_combination hcu
    exact sub_eq_zero.mp ((hmul0 c (u - v) h0).resolve_left hc)
  have hdet := congrArg Matrix.det hprop
  rw [Matrix.det_smul, Fintype.card_fin, det_toMat hj, det_toMat hj, hx_norm, hy_norm] at hdet
  have hp_ne0 : (((p : ℤ) ^ 2 : ℤ) : ZMod q) ≠ 0 := by
    intro h0
    have hdvd : (q : ℤ) ∣ (p : ℤ) ^ 2 := (ZMod.intCast_zmod_eq_zero_iff_dvd ((p : ℤ) ^ 2) q).mp h0
    have hdvd_nat : q ∣ p ^ 2 := by exact_mod_cast hdvd
    have hqp : q ∣ p := hq.dvd_of_dvd_pow hdvd_nat
    exact Nat.not_dvd_of_pos_of_lt hp_pos (by omega) hqp
  have hlam2 : lam ^ 2 = 1 := by
    have h1 : (lam ^ 2 - 1) * (((p : ℤ) ^ 2 : ℤ) : ZMod q) = 0 := by
      have : (((p : ℤ) ^ 2 : ℤ) : ZMod q) = lam ^ 2 * (((p : ℤ) ^ 2 : ℤ) : ZMod q) := by simpa using hdet
      linear_combination -this
    exact sub_eq_zero.mp ((hmul0 _ _ h1).resolve_right hp_ne0)
  have hlam_pm : lam = 1 ∨ lam = -1 := by
    have hfac : (lam - 1) * (lam + 1) = 0 := by linear_combination hlam2
    rcases hmul0 _ _ hfac with h1 | h2
    · left; exact sub_eq_zero.mp h1
    · right; exact eq_neg_of_add_eq_zero_left h2
  have h2_ne0 : (2 : ZMod q) ≠ 0 := by
    intro h0
    have hdvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h0
    have hq_ge3 : 3 ≤ q := by omega
    exact Nat.not_dvd_of_pos_of_lt (by norm_num) (by omega) hdvd
  have hj_ne0 : j ≠ 0 := by
    intro h0; rw [h0, zero_pow (by norm_num)] at hj
    have h1 : (1 : ZMod q) = 0 := neg_eq_zero.mp hj.symm
    have hdvd : q ∣ 1 := (ZMod.natCast_eq_zero_iff 1 q).mp (by simpa using h1)
    exact hq.not_dvd_one hdvd
  -- Extract coordinate equalities mod `q` from the 4 matrix entries using `2 ≠ 0` and `2 j ≠ 0`
  have hcoords_mod : ∀ (s : ℤ), lam = (s : ZMod q) → |s| = 1 →
      (x.a : ZMod q) = (s * y.a : ZMod q) ∧ (x.b : ZMod q) = (s * y.b : ZMod q) ∧
      (x.c : ZMod q) = (s * y.c : ZMod q) ∧ (x.e : ZMod q) = (s * y.e : ZMod q) := by
    intro s hs _
    have h00 : (x.a : ZMod q) + j * (x.b : ZMod q) = (s : ZMod q) * ((y.a : ZMod q) + j * (y.b : ZMod q)) := by
      simpa [toMat, hs] using congrFun (congrFun hprop 0) 0
    have h11 : (x.a : ZMod q) - j * (x.b : ZMod q) = (s : ZMod q) * ((y.a : ZMod q) - j * (y.b : ZMod q)) := by
      simpa [toMat, hs] using congrFun (congrFun hprop 1) 1
    have h01 : (x.c : ZMod q) + j * (x.e : ZMod q) = (s : ZMod q) * ((y.c : ZMod q) + j * (y.e : ZMod q)) := by
      simpa [toMat, hs] using congrFun (congrFun hprop 0) 1
    have h10 : -(x.c : ZMod q) + j * (x.e : ZMod q) = (s : ZMod q) * (-(y.c : ZMod q) + j * (y.e : ZMod q)) := by
      simpa [toMat, hs] using congrFun (congrFun hprop 1) 0
    have h2j_ne0 : (2 : ZMod q) * j ≠ 0 := fun h0 =>
      (hmul0 _ _ h0).elim h2_ne0 hj_ne0
    have ha : (x.a : ZMod q) = (s * y.a : ZMod q) :=
      hcancel 2 _ _ h2_ne0 (by linear_combination h00 + h11)
    have hb : (x.b : ZMod q) = (s * y.b : ZMod q) :=
      hcancel (2 * j) _ _ h2j_ne0 (by linear_combination h00 - h11)
    have hc : (x.c : ZMod q) = (s * y.c : ZMod q) :=
      hcancel 2 _ _ h2_ne0 (by linear_combination h01 - h10)
    have he : (x.e : ZMod q) = (s * y.e : ZMod q) :=
      hcancel (2 * j) _ _ h2j_ne0 (by linear_combination h01 + h10)
    exact ⟨ha, hb, hc, he⟩
  have hlift : ∀ u v : ℤ, |u| ≤ p → |v| ≤ p → (u : ZMod q) = (v : ZMod q) → u = v := by
    intro u v hu hv hmod
    have hdvd : (q : ℤ) ∣ (u - v) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; exact sub_eq_zero.mpr hmod
    rcases hdvd with ⟨t, ht⟩
    have habs : |u - v| ≤ 2 * (p : ℤ) := by
      calc |u - v| ≤ |u| + |v| := abs_sub u v
      _ ≤ (p : ℤ) + (p : ℤ) := add_le_add hu hv
      _ = 2 * (p : ℤ) := by ring
    have hq_gt : 2 * (p : ℤ) < (q : ℤ) := by exact_mod_cast hpq
    have ht0 : t = 0 := by
      rw [ht, abs_mul, abs_of_pos (by omega : (0 : ℤ) < (q : ℤ))] at habs
      by_contra hne
      have h1 : 1 ≤ |t| := Int.one_le_abs hne
      nlinarith
    rw [ht0, mul_zero] at ht
    omega
  rcases hlam_pm with h1 | hm1
  · obtain ⟨ha, hb, hc, he⟩ := hcoords_mod 1 (by simpa using h1) (by norm_num)
    left; ext
    · exact hlift x.a y.a hx_bds.1 hy_bds.1 (by simpa using ha)
    · exact hlift x.b y.b hx_bds.2.1 hy_bds.2.1 (by simpa using hb)
    · exact hlift x.c y.c hx_bds.2.2.1 hy_bds.2.2.1 (by simpa using hc)
    · exact hlift x.e y.e hx_bds.2.2.2 hy_bds.2.2.2 (by simpa using he)
  · obtain ⟨ha, hb, hc, he⟩ := hcoords_mod (-1) (by simpa using hm1) (by norm_num)
    right; ext
    · exact hlift x.a (-y.a) hx_bds.1 (by simpa using hy_bds.1) (by simpa using ha)
    · exact hlift x.b (-y.b) hx_bds.2.1 (by simpa using hy_bds.2.1) (by simpa using hb)
    · exact hlift x.c (-y.c) hx_bds.2.2.1 (by simpa using hy_bds.2.2.1) (by simpa using hc)
    · exact hlift x.e (-y.e) hx_bds.2.2.2 (by simpa using hy_bds.2.2.2) (by simpa using he)

end IntQuat

end JalanMoshkovitz
