import Conjectures.Erdos467TwoPrimeCovers.Split
import Conjectures.Erdos467TwoPrimeCovers.Asymp

/-!
# The smooth split: `H(x) ≫ x log₃ x / log₂ x`

Written theorem (`smooth-split.md`): there is an absolute `c > 0` such that for all
sufficiently large `x`, `H(x) ≥ c x log₃ x / log₂ x`.

The only cited theorem that is not proved here is the uniform smooth-number estimate, the
explicit hypothesis `SmoothNumberBound`.  Mertens' upper bound `∏_{p ≤ z} (1 - 1/p) ≤ e / log z`
is proved in `Erdos450DivisorWindows.dprod_le`, and the prime counts come from Chebyshev's
bounds in Mathlib.  We use the construction of the written proof with the constants changed:
`u = 4 log₂ x / log₃ x`, `z = ⌊x^{1/u}⌋`, `y = ⌊x / (100 u)⌋`; blue primes `p ≤ z` with averaged
classes, red primes in `(z, y]` with the zero class, and the primes in `(y, x]` repair the misses
one by one.  (The written proof uses `u = 3 log₂ x / log₃ x`, `y = ⌊x / (10 u)⌋` and the primes in
`(x/2, x]`; the prime number theorem is needed for its constants, not for ours.)
-/

namespace Erdos467TwoPrimeCovers

open Real Filter Finset

/-- **Uniform smooth-number upper bound** (de Bruijn; Rankin's method; see Hildebrand and
Tenenbaum, *Integers without large prime factors*, J. Théor. Nombres Bordeaux 5 (1993),
p. 415, (1.7)–(1.10) and Theorem 1.1 with the estimate for the Dickman function):
`Ψ(x, x^{1/u}) ≤ x exp(-(1 + o(1)) u log u)` as `u → ∞`, uniformly in the range
`x^{1/u} ≥ (log x)²`.  Written with an explicit `ε`: for every `ε > 0` there is `u₀` such that
`Ψ(x, x^{1/u}) ≤ x exp(-(1 - ε) u log u)` whenever `x ≥ 1`, `u ≥ u₀`, `x^{1/u} ≥ 2` and
`x^{1/u} ≥ (log x)²`.  The condition `x^{1/u} ≥ 2` excludes `x = 1`, where the count is `1`. -/
def SmoothNumberBound : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ u₀ : ℝ, ∀ x u : ℝ, 1 ≤ x → u₀ ≤ u → 2 ≤ x ^ (1 / u) →
    Real.log x ^ 2 ≤ x ^ (1 / u) →
    (smoothCount x (x ^ (1 / u)) : ℝ) ≤ x * Real.exp (-(1 - ε) * (u * Real.log u))

/-- `exp(-a) ≤ 1/10` for `a ≥ 3.5`. -/
theorem exp_neg_le_tenth {a : ℝ} (ha : 3.5 ≤ a) : Real.exp (-a) ≤ 0.1 := by
  have h := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ a by linarith)
  have h2 : 10 ≤ Real.exp a := by nlinarith
  rw [Real.exp_neg]
  rw [inv_le_comm₀ (Real.exp_pos a) (by norm_num)]
  linarith

section core

variable {X L1 L2 L3 u : ℝ}

theorem core_sizes (hX0 : 0 ≤ X) (hL1 : L1 = Real.log X) (hL2d : L2 = Real.log L1)
    (hL2 : 5 ≤ L2) (hc : 8 * L2 ^ 2 ≤ L1) :
    0 < L1 ∧ 0 < X ∧ L1 = Real.exp L2 ∧ 200 ≤ L1 ∧ L2 ≤ L1 := by
  have hL1p : 0 < L1 := by nlinarith
  have hXp : 0 < X := by
    rcases hX0.lt_or_eq with h | h
    · exact h
    · rw [← h, Real.log_zero] at hL1; linarith
  refine ⟨hL1p, hXp, ?_, by nlinarith, ?_⟩
  · rw [hL2d, Real.exp_log hL1p]
  · have := Real.log_le_sub_one_of_pos hL1p; rw [hL2d]; linarith

theorem core_u {a : ℝ} (ha3 : 3 ≤ a) (ha4 : a ≤ 4) (hL3d : L3 = Real.log L2) (hL3 : 1 ≤ L3)
    (hL2 : 5 ≤ L2) (hc : 8 * L2 ^ 2 ≤ L1) (hu : u = a * L2 / L3) :
    2 ≤ u ∧ u ≤ 4 * L2 ∧ u * L3 = a * L2 ∧ 2 * L2 ≤ L1 / u := by
  have hL2p : 0 < L2 := by linarith
  have hL32 : L3 ≤ L2 := by have := Real.log_le_sub_one_of_pos hL2p; rw [hL3d]; linarith
  have hu2 : 2 ≤ u := by rw [hu, le_div_iff₀ (by linarith)]; nlinarith
  have hu4 : u ≤ 4 * L2 := by rw [hu, div_le_iff₀ (by linarith)]; nlinarith
  have huL3 : u * L3 = a * L2 := by rw [hu]; field_simp
  refine ⟨hu2, hu4, huL3, ?_⟩
  rw [le_div_iff₀ (by linarith)]
  have h1 : 2 * L2 * u * L3 = 2 * a * L2 ^ 2 := by rw [mul_assoc, huL3]; ring
  have h2 : 2 * L2 * u ≤ 2 * L2 * u * L3 := le_mul_of_one_le_right (by positivity) hL3
  nlinarith

theorem core_w (hXp : 0 < X) (hL1 : L1 = Real.log X) (hL1p : 0 < L1) (hL1e : L1 = Real.exp L2)
    (hL2 : 5 ≤ L2) (hu2 : 2 ≤ u) (hLu : 2 * L2 ≤ L1 / u) :
    Real.log X ^ 2 ≤ X ^ (1 / u) ∧ 4 ≤ X ^ (1 / u) ∧ X ^ (1 / u) ≤ √X ∧
      2 ≤ ⌊X ^ (1 / u)⌋₊ ∧ L1 / (2 * u) ≤ Real.log ⌊X ^ (1 / u)⌋₊ := by
  have hupos : 0 < u := by linarith
  have hw : X ^ (1 / u) = Real.exp (L1 / u) := by
    rw [Real.rpow_def_of_pos hXp, hL1]; congr 1; ring
  have hsqrt : √X = Real.exp (L1 / 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hXp, hL1]; congr 1; ring
  have hlogsq : Real.log X ^ 2 ≤ X ^ (1 / u) := by
    have e : Real.log X ^ 2 = Real.exp (2 * L2) := by
      rw [← hL1, hL1e, ← Real.exp_nat_mul]; norm_num
    rw [e, hw]; exact Real.exp_le_exp.2 hLu
  have hw4 : 4 ≤ X ^ (1 / u) := by
    have h1 : (4 : ℝ) ≤ L1 ^ 2 := by
      have : (2 : ℝ) ≤ L1 := by
        have := Real.add_one_le_exp L2; rw [← hL1e] at this; linarith
      nlinarith
    rw [hL1] at h1; linarith
  have hwsqrt : X ^ (1 / u) ≤ √X := by
    rw [hw, hsqrt]
    exact Real.exp_le_exp.2 (div_le_div_of_nonneg_left hL1p.le (by norm_num) hu2)
  set w := X ^ (1 / u)
  have hzw' : w - 1 < (⌊w⌋₊ : ℝ) := Nat.sub_one_lt_floor w
  have hz2 : 2 ≤ ⌊w⌋₊ := by
    have : (1 : ℝ) < ⌊w⌋₊ := by linarith
    exact_mod_cast this
  refine ⟨hlogsq, hw4, hwsqrt, hz2, ?_⟩
  have h1 : w / 2 ≤ (⌊w⌋₊ : ℝ) := by linarith
  have h2 : Real.log (w / 2) ≤ Real.log ⌊w⌋₊ := Real.log_le_log (by linarith) h1
  have hlw : Real.log w = L1 / u := by rw [hw, Real.log_exp]
  rw [Real.log_div (by linarith) (by norm_num), hlw] at h2
  have h4 : Real.log 2 ≤ L1 / (2 * u) := by
    have : L1 / (2 * u) = (L1 / u) / 2 := by field_simp
    rw [this]
    have := Real.log_two_lt_d9
    linarith
  have h3 : L1 / (2 * u) = L1 / u - L1 / (2 * u) := by field_simp; ring
  linarith

theorem core_y0 (hXp : 0 < X) (hL21 : L2 ≤ L1) (hu2 : 2 ≤ u)
    (hu4 : u ≤ 4 * L2) (hu : u = 4 * L2 / L3) (hL2p : 0 < L2) (hL3 : 1 ≤ L3)
    (hf : √X + 1 ≤ X / (400 * L1)) (hg : 1 ≤ X * L3 / (800 * L2)) :
    √X ≤ (⌊X / (100 * u)⌋₊ : ℝ) ∧ (⌊X / (100 * u)⌋₊ : ℝ) ≤ X / (100 * u) ∧
      (⌊X / (100 * u)⌋₊ : ℝ) ≤ X / 200 ∧ X * L3 / (800 * L2) ≤ ⌊X / (100 * u)⌋₊ := by
  have hupos : 0 < u := by linarith
  have hy0le : (⌊X / (100 * u)⌋₊ : ℝ) ≤ X / (100 * u) :=
    Nat.floor_le (div_nonneg hXp.le (by linarith))
  have hy0ge : X / (100 * u) - 1 < (⌊X / (100 * u)⌋₊ : ℝ) := Nat.sub_one_lt_floor _
  have hXu : X / (400 * L1) ≤ X / (100 * u) :=
    div_le_div_of_nonneg_left hXp.le (by linarith) (by nlinarith)
  refine ⟨by linarith, hy0le,
    hy0le.trans (div_le_div_of_nonneg_left hXp.le (by norm_num) (by nlinarith)), ?_⟩
  have h1 : X / (100 * u) = 2 * (X * L3 / (800 * L2)) := by
    rw [hu]; field_simp; ring
  linarith

theorem core_blue {y0 z : ℝ} (hXp : 0 < X) (hL1p : 0 < L1) (hupos : 0 < u)
    (hy0le : y0 ≤ X / (100 * u)) (hlogz : L1 / (2 * u) ≤ Real.log z) :
    y0 * (Real.exp 1 / Real.log z) ≤ 0.06 * X / L1 := by
  have hlz : 0 < Real.log z := lt_of_lt_of_le (div_pos hL1p (by linarith)) hlogz
  have hexp : Real.exp 1 < 3 := by have := Real.exp_one_lt_d9; linarith
  calc y0 * (Real.exp 1 / Real.log z) ≤ X / (100 * u) * (3 / (L1 / (2 * u))) := by
        apply mul_le_mul hy0le _ (by positivity) (by positivity)
        exact div_le_div₀ (by norm_num) hexp.le (by positivity) hlogz
    _ = 0.06 * X / L1 := by field_simp; ring

theorem core_red (hXp : 0 < X) (hL1p : 0 < L1) (hL1e : L1 = Real.exp L2) (hL2 : 5 ≤ L2)
    (hL3d : L3 = Real.log L2) (hL3 : 1 ≤ L3) (hu : u = 4 * L2 / L3) (hupos : 0 < u)
    (huL3 : u * L3 = 4 * L2) :
    X * Real.exp (-(1 - 1 / 2) * (u * Real.log u)) ≤ 0.1 * X / L1 := by
  have hL2p : 0 < L2 := by linarith
  have hlu : 0.85 * L3 ≤ Real.log (4 * L2 / L3) :=
    log_ratio_ge (a := 4) (t := L2) (L := L3) (by norm_num) hL3 hL3d hL2p
  rw [← hu] at hlu
  have h3 : 3.4 * L2 ≤ u * Real.log u := by
    have := mul_le_mul_of_nonneg_left hlu hupos.le
    have e : u * (0.85 * L3) = 3.4 * L2 := by rw [mul_left_comm, huL3]; ring
    linarith
  have h4 : Real.exp (-(1 - 1 / 2) * (u * Real.log u)) ≤ Real.exp (-(1.7 * L2)) :=
    Real.exp_le_exp.2 (by linarith)
  have h5 : Real.exp (-(1.7 * L2)) * L1 ≤ 0.1 := by
    rw [hL1e, ← Real.exp_add]
    have e : -(1.7 * L2) + L2 = -(0.7 * L2) := by ring
    rw [e]; exact exp_neg_le_tenth (by linarith)
  rw [le_div_iff₀ hL1p]
  calc X * Real.exp (-(1 - 1 / 2) * (u * Real.log u)) * L1
      ≤ X * Real.exp (-(1.7 * L2)) * L1 := by gcongr
    _ = X * (Real.exp (-(1.7 * L2)) * L1) := by ring
    _ ≤ X * 0.1 := mul_le_mul_of_nonneg_left h5 hXp.le
    _ = 0.1 * X := by ring

theorem core_piy {y0 : ℕ} (hXp : 0 < X) (hL1 : L1 = Real.log X) (hL1p : 0 < L1)
    (hsq4 : 4 ≤ √X) (hy0sqrt : √X ≤ (y0 : ℝ)) (hy0X : (y0 : ℝ) ≤ X / 200)
    (hf : √X + 1 ≤ X / (400 * L1)) :
    (Nat.primeCounting y0 : ℝ) ≤ 0.031 * X / L1 := by
  have hy02 : 2 ≤ y0 := by
    have : (2 : ℝ) ≤ y0 := by linarith
    exact_mod_cast this
  have h1 := pi_nat_le hy02
  have hY : 0 < (y0 : ℝ) := by linarith
  have hsqrt : √X = Real.exp (L1 / 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hXp, hL1]; congr 1; ring
  have hlogY : L1 / 2 ≤ Real.log y0 := by
    have := Real.log_le_log (by positivity) hy0sqrt
    rwa [hsqrt, Real.log_exp] at this
  have hl4 : Real.log 4 < 1.39 := by
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have := Real.log_two_lt_d9; linarith
  have hl40 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have h2 : 2 * Real.log 4 * y0 / Real.log y0 ≤ 0.028 * X / L1 := by
    rw [div_le_div_iff₀ (by linarith) hL1p]
    have h5 : 2 * Real.log 4 * (y0 : ℝ) ≤ 2 * 1.39 * (X / 200) := by
      have := mul_le_mul hl4.le hy0X hY.le (by norm_num)
      linarith
    have h6 : 2 * Real.log 4 * (y0 : ℝ) * L1 ≤ 2 * 1.39 * (X / 200) * (2 * Real.log y0) :=
      mul_le_mul h5 (by linarith) hL1p.le (by positivity)
    have h7 : 0 ≤ X * Real.log y0 := mul_nonneg hXp.le (by linarith)
    nlinarith
  have h3 : √(y0 : ℝ) ≤ 0.003 * X / L1 := by
    have : √(y0 : ℝ) ≤ √X := Real.sqrt_le_sqrt (by linarith)
    have h4 : X / (400 * L1) ≤ 0.003 * X / L1 := by
      rw [div_le_div_iff₀ (by linarith) hL1p]; nlinarith
    linarith
  calc (Nat.primeCounting y0 : ℝ) ≤ 2 * Real.log 4 * y0 / Real.log y0 + √(y0 : ℝ) := h1
    _ ≤ 0.028 * X / L1 + 0.003 * X / L1 := add_le_add h2 h3
    _ = 0.031 * X / L1 := by ring

end core

/-- The deterministic core of the smooth split, under explicit inequalities on `x`. -/
theorem split_core (u₀ : ℝ)
    (hΨ : ∀ x u : ℝ, 1 ≤ x → u₀ ≤ u → 2 ≤ x ^ (1 / u) → Real.log x ^ 2 ≤ x ^ (1 / u) →
      (smoothCount x (x ^ (1 / u)) : ℝ) ≤ x * Real.exp (-(1 - 1 / 2) * (u * Real.log u)))
    (x : ℕ)
    (hL3 : 1 ≤ Real.log (Real.log (Real.log x)))
    (hL2 : 5 ≤ Real.log (Real.log x))
    (hu0 : u₀ ≤ 4 * Real.log (Real.log x) / Real.log (Real.log (Real.log x)))
    (hc : 8 * Real.log (Real.log x) ^ 2 ≤ Real.log x)
    (he : 0.6 * (x : ℝ) ≤ ((x : ℝ) - 1) * Real.log 2 - Real.log (x + 2))
    (hf : √(x : ℝ) + 1 ≤ x / (400 * Real.log x))
    (hg : 1 ≤ x * Real.log (Real.log (Real.log x)) / (800 * Real.log (Real.log x))) :
    ∀ y : ℕ, (y : ℝ) ≤ x * Real.log (Real.log (Real.log x)) / (800 * Real.log (Real.log x)) →
      CoverableBoth x y := by
  intro y hy
  generalize hXd : (x : ℝ) = X at *
  generalize hL1d : Real.log X = L1 at *
  generalize hL2d : Real.log L1 = L2 at *
  generalize hL3d : Real.log L2 = L3 at *
  generalize hud : 4 * L2 / L3 = u at *
  obtain ⟨hL1p, hXp, hL1e, hL1big, hL21⟩ :=
    core_sizes (hXd ▸ Nat.cast_nonneg x) hL1d.symm hL2d.symm hL2 hc
  obtain ⟨hu2, hu4, huL3, hLu⟩ := core_u (a := 4) (by norm_num) le_rfl hL3d.symm hL3 hL2 hc hud.symm
  have hupos : 0 < u := by linarith
  obtain ⟨hlogsq, hw4, hwsqrt, hz2, hlogz⟩ := core_w hXp hL1d.symm hL1p hL1e hL2 hu2 hLu
  obtain ⟨hy0sqrt, hy0le, hy0X, hyy0⟩ :=
    core_y0 hXp hL21 hu2 hu4 hud.symm (by linarith) hL3 hf hg
  set w := X ^ (1 / u)
  set z := ⌊w⌋₊
  set y0 := ⌊X / (100 * u)⌋₊
  have hzw : (z : ℝ) ≤ w := Nat.floor_le (by linarith)
  have hy0x : y0 ≤ x := by
    have : (y0 : ℝ) ≤ x := by rw [hXd]; linarith
    exact_mod_cast this
  have hzy0 : z ≤ y0 := by
    have : (z : ℝ) ≤ y0 := by linarith
    exact_mod_cast this
  obtain ⟨r, hS⟩ := exists_split z y0 y0 hz2 hzy0 le_rfl
  set S := splitSystem z r
  have hblue := core_blue hXp hL1p hupos hy0le hlogz
  have hred : (smoothCount y0 z : ℝ) ≤ 0.1 * X / L1 := by
    have h1 : smoothCount y0 z ≤ smoothCount X w := smoothCount_mono (by linarith) hzw
    have h2 := hΨ X u (by nlinarith [Real.sq_sqrt hXp.le]) (hud ▸ hu0) (by linarith) hlogsq
    have h3 := core_red hXp hL1p hL1e hL2 hL3d.symm hL3 hud.symm hupos huL3
    have h1' : (smoothCount y0 z : ℝ) ≤ smoothCount X w := by exact_mod_cast h1
    linarith
  -- the repair pool
  set R := Nat.primesLE x \ Nat.primesLE y0 with hRdef
  have hsub : Nat.primesLE y0 ⊆ Nat.primesLE x := by
    intro p hp; rw [Nat.mem_primesLE] at hp ⊢; exact ⟨hp.1.trans hy0x, hp.2⟩
  have hRcard : (R.card : ℝ) = Nat.primeCounting x - Nat.primeCounting y0 := by
    rw [hRdef, card_sdiff_of_subset hsub, Nat.primesLE_card_eq_primeCounting,
      Nat.primesLE_card_eq_primeCounting, Nat.cast_sub (by
        rw [← Nat.primesLE_card_eq_primeCounting, ← Nat.primesLE_card_eq_primeCounting]
        exact card_le_card hsub)]
  have hx2 : 2 ≤ x := by
    have : (2 : ℝ) ≤ x := by
      have : (4 : ℝ) ≤ √X := hw4.trans hwsqrt
      nlinarith [Real.sq_sqrt hXp.le]
    exact_mod_cast this
  have hpix : 0.6 * X / L1 ≤ Nat.primeCounting x := by
    have := pi_nat_ge hx2
    rw [hXd, hL1d] at this
    exact le_trans (div_le_div_of_nonneg_right he hL1p.le) this
  have hpiy := core_piy hXp hL1d.symm hL1p (hw4.trans hwsqrt) hy0sqrt hy0X hf
  have hrep : missIn S (Nat.primesLE y0) y0 ≤ R.card := by
    have : (missIn S (Nat.primesLE y0) y0 : ℝ) ≤ R.card := by
      have hXL : 0 ≤ X / L1 := div_nonneg hXp.le hL1p.le
      have e1 : 0.06 * X / L1 = 0.06 * (X / L1) := by ring
      have e2 : 0.1 * X / L1 = 0.1 * (X / L1) := by ring
      have e3 : 0.6 * X / L1 = 0.6 * (X / L1) := by ring
      have e4 : 0.031 * X / L1 = 0.031 * (X / L1) := by ring
      rw [e1] at hblue; rw [e2] at hred; rw [e3] at hpix; rw [e4] at hpiy
      rw [hRcard]; linarith
    exact_mod_cast this
  obtain ⟨S', hS', -⟩ := repair S (Nat.primesLE y0) R y0 disjoint_sdiff hrep
  rw [hRdef, union_sdiff_of_subset hsub] at hS'
  have hyy : y ≤ y0 := by
    have : (y : ℝ) ≤ y0 := by linarith
    exact_mod_cast this
  exact ⟨S', fun n h1 h2 c => hS' n h1 (h2.trans hyy) c⟩

theorem eventually_hg : ∀ᶠ x : ℕ in atTop,
    1 ≤ x * Real.log (Real.log (Real.log x)) / (800 * Real.log (Real.log x)) := by
  have hX := (tendsto_natCast_atTop_atTop : Tendsto (fun x : ℕ => (x : ℝ)) atTop atTop)
  have hsq : ∀ᶠ x : ℕ in atTop, Real.log x ≤ 1 / 1000 * √(x : ℝ) :=
    hX.eventually (ev_log_le_sqrt (by norm_num))
  filter_upwards [hsq, hX.eventually (eventually_ge_atTop (4 : ℝ)),
    tendsto_L3.eventually (eventually_ge_atTop (1 : ℝ)),
    tendsto_L1.eventually (eventually_gt_atTop (0 : ℝ)),
    tendsto_L2.eventually (eventually_gt_atTop (0 : ℝ))] with x h1 h2 h3 h4 h6
  have h5 : Real.log (Real.log x) ≤ Real.log x := by
    have := Real.log_le_sub_one_of_pos h4; linarith
  rw [le_div_iff₀ (by positivity)]
  have hs : (2 : ℝ) ≤ √(x : ℝ) := by
    rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt h2
  have hss := Real.sq_sqrt (show (0 : ℝ) ≤ x by linarith)
  nlinarith

/-- `log₂ x / log₃ x → ∞`. -/
theorem eventually_ratio (M : ℝ) : ∀ᶠ x : ℕ in atTop,
    M ≤ Real.log (Real.log x) / Real.log (Real.log (Real.log x)) := by
  have h1 := tendsto_L2.eventually (ev_mul_log_le (max M 1))
  filter_upwards [h1, tendsto_L3.eventually (eventually_ge_atTop (1 : ℝ))] with x h1 h2
  rw [le_div_iff₀ (by linarith)]
  have : M * Real.log (Real.log (Real.log x)) ≤ max M 1 * Real.log (Real.log (Real.log x)) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
  linarith

theorem eventually_sq8 : ∀ᶠ x : ℕ in atTop, 8 * Real.log (Real.log x) ^ 2 ≤ Real.log x := by
  filter_upwards [tendsto_L2.eventually (ev_sq_le_exp 8),
    tendsto_L1.eventually (eventually_gt_atTop (0 : ℝ))] with x h1 h2
  rwa [Real.exp_log h2] at h1

/-- Chebyshev's lower bound is eventually at least `0.6 t / log t`. -/
theorem ev_chebyshev_lower : ∀ᶠ t : ℝ in atTop,
    0.6 * t ≤ (t - 1) * Real.log 2 - Real.log (t + 2) := by
  have h1 : ∀ᶠ t : ℝ in atTop, Real.log t ≤ 1 / 100 * t := by
    filter_upwards [ev_mul_log_le 100] with t ht; linarith
  filter_upwards [h1, eventually_ge_atTop (100 : ℝ)] with t h1 h2
  have hl2 := Real.log_two_gt_d9
  have h3 : Real.log (t + 2) ≤ Real.log 2 + Real.log t := by
    rw [← Real.log_mul (by norm_num) (by linarith)]
    exact Real.log_le_log (by linarith) (by linarith)
  have hl2' := Real.log_two_lt_d9
  nlinarith

/-- The smooth split with the explicit constant `c = 1/800`. -/
theorem smooth_split_explicit (hΨ : SmoothNumberBound) :
    ∀ᶠ x : ℕ in atTop, ∀ y : ℕ,
      (y : ℝ) ≤ 1 / 800 * x * (Real.log (Real.log (Real.log x)) / Real.log (Real.log x)) →
        CoverableBoth x y := by
  obtain ⟨u₀, hu₀⟩ := hΨ (1 / 2) (by norm_num)
  have hX := (tendsto_natCast_atTop_atTop : Tendsto (fun x : ℕ => (x : ℝ)) atTop atTop)
  have hratio : ∀ᶠ x : ℕ in atTop, u₀ ≤ 4 * Real.log (Real.log x) /
      Real.log (Real.log (Real.log x)) := by
    filter_upwards [eventually_ratio (u₀ / 4)] with x hx
    rw [mul_div_assoc]; linarith
  have hc := eventually_sq8
  have hsq : ∀ᶠ x : ℕ in atTop, Real.log x ≤ 1 / 1000 * √(x : ℝ) :=
    hX.eventually (ev_log_le_sqrt (by norm_num))
  have he : ∀ᶠ x : ℕ in atTop,
      0.6 * (x : ℝ) ≤ ((x : ℝ) - 1) * Real.log 2 - Real.log (x + 2) :=
    hX.eventually ev_chebyshev_lower
  have hf : ∀ᶠ x : ℕ in atTop, √(x : ℝ) + 1 ≤ x / (400 * Real.log x) := by
    filter_upwards [hsq, hX.eventually (eventually_ge_atTop (4 : ℝ)),
      tendsto_L1.eventually (eventually_gt_atTop (0 : ℝ))] with x h1 h2 h3
    rw [le_div_iff₀ (by positivity)]
    have hs : (2 : ℝ) ≤ √(x : ℝ) := by
      rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt h2
    have hss := Real.sq_sqrt (show (0 : ℝ) ≤ x by linarith)
    nlinarith
  have hg := eventually_hg
  filter_upwards [tendsto_L3.eventually (eventually_ge_atTop (1 : ℝ)),
    tendsto_L2.eventually (eventually_ge_atTop (5 : ℝ)), hratio, hc, he, hf, hg]
    with x h1 h2 h3 h4 h5 h6 h7
  intro y hy
  apply split_core u₀ (fun x u h1 h2 h3 h4 => hu₀ x u h1 h2 h3 h4) x h1 h2 h3 h4 h5 h6 h7 y
  calc (y : ℝ) ≤ 1 / 800 * x * (Real.log (Real.log (Real.log x)) / Real.log (Real.log x)) := hy
    _ = x * Real.log (Real.log (Real.log x)) / (800 * Real.log (Real.log x)) := by ring

/-- **Smooth split** (`smooth-split.md`, Theorem), conditional only on the smooth-number
estimate: there is an absolute `c > 0` such that for all sufficiently large `x` the primes up to
`x` cover every `[1,y]` with `y ≤ c x log₃ x / log₂ x` in both colours. -/
theorem smooth_split (hΨ : SmoothNumberBound) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℕ in atTop, ∀ y : ℕ,
      (y : ℝ) ≤ c * x * (Real.log (Real.log (Real.log x)) / Real.log (Real.log x)) →
        CoverableBoth x y :=
  ⟨1 / 800, by norm_num, smooth_split_explicit hΨ⟩

/-- The same statement for `H`: `H(x) ≥ c x log₃ x / log₂ x` for all large `x`. -/
theorem smooth_split_H (hΨ : SmoothNumberBound) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℕ in atTop,
      c * x * (Real.log (Real.log (Real.log x)) / Real.log (Real.log x)) ≤ H x := by
  refine ⟨1 / 1600, by norm_num, ?_⟩
  filter_upwards [smooth_split_explicit hΨ, eventually_hg,
    tendsto_L2.eventually (eventually_gt_atTop (0 : ℝ))] with x hx hg h2
  set t := 1 / 800 * x * (Real.log (Real.log (Real.log x)) / Real.log (Real.log x)) with ht
  have ht1 : 1 ≤ t := by
    have : t = x * Real.log (Real.log (Real.log x)) / (800 * Real.log (Real.log x)) := by
      rw [ht]; field_simp
    rw [this]; exact hg
  have h1 := hx ⌊t⌋₊ (Nat.floor_le (by linarith))
  have h3 : ((⌊t⌋₊ : ℕ) : ℝ) ≤ H x := by exact_mod_cast le_H_iff.2 h1
  have h4 : t - 1 < ⌊t⌋₊ := Nat.sub_one_lt_floor t
  have h5 : (1 : ℝ) ≤ ⌊t⌋₊ := by exact_mod_cast Nat.le_floor (by exact_mod_cast ht1)
  have e : 1 / 1600 * (x : ℝ) * (Real.log (Real.log (Real.log x)) / Real.log (Real.log x)) =
      t / 2 := by rw [ht]; ring
  rw [e]
  linarith

end Erdos467TwoPrimeCovers
