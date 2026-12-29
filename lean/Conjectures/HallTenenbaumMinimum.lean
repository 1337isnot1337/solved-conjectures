import Conjectures.HallTenenbaumMinimum.Conjecture
import Conjectures.HallTenenbaumMinimum.SieveEstimate

/-!
# The mean minimum of shifted divisor functions

Lean formalization of `results/hall-tenenbaum-minimum` (`PROOF.md` and `SIEVE.md`).

* `HallTenenbaumMinimum.hall_tenenbaum_conjecture`: (1) of `PROOF.md`, for every fixed `k ≥ 1`
  `∑_{n ≤ x} min_{0 ≤ j < k} τ(n + j) ≍ x (log x) ^ (k (2 ^ (1 / k) - 1)) (log log x) ^ (-(k - 1) / 2)`,
  with `hall_tenenbaum_lower`, `hall_tenenbaum_upper`, `two_consecutive` and `blockMin_upper`.
* `HallTenenbaumMinimum.minimum_theorem`: Theorem (3) of `PROOF.md` for distinct integer
  shifts, multiplicative functions with `f_i(p) = b_i > 1` and `1 ≤ f_i(p ^ ν) ≤ B (ν + 1) ^ B`,
  and intervals `x < n ≤ x + y` with `x ^ δ ≤ y ≤ x`; `tau_powers_theorem` and
  `all_tau_theorem` for powers of `τ`, `exists_unique_tilt` for equation (2).
* `HallTenenbaumMinimum.comparison_theorem`: the comparison theorem (1) of `SIEVE.md`, uniform in
  the test function, with `growth_bound` (2), `sieve_estimate` (3), `crude_bound`,
  `lower_comparison` and `upper_comparison`.
* `tilt_identity`, `mean_exp_min_bounds`: the evaluation (5) of `E exp (min a_i P_i)`.
-/

namespace HallTenenbaumMinimum

open Finset Filter

/-- The sieve estimate for intervals of length at least `x ^ δ / 2`. -/
theorem sieve_estimate_half (k : ℕ) (hk : 1 ≤ k) {δ : ℝ} (hδ : 0 < δ) :
    ∃ U c C x₀ : ℝ, 1 ≤ U ∧ 0 < c ∧ 0 < C ∧ ∀ x : ℝ, x₀ ≤ x → ∀ z : ℕ, 2 ≤ z →
      (z : ℝ) ^ U ≤ x → ∀ u v : ℕ, x ^ δ / 2 ≤ (v : ℝ) - u → ∀ d a : ℕ, 0 < d →
      (d : ℝ) ≤ x ^ (δ / 4) → ∀ 𝒬 : Finset ℕ, 𝒬 ⊆ Nat.primesLE z →
      (∀ p ∈ 𝒬, 2 * k < p ∧ d.Coprime p) → ∀ A : ℕ → Finset ℕ,
      (∀ p ∈ 𝒬, A p ⊆ range p ∧ 1 ≤ (A p).card ∧ (A p).card ≤ k) →
      c * (((v : ℝ) - u) / d * ∏ p ∈ 𝒬, (1 - ((A p).card : ℝ) / p)) ≤
        (((Ioc u v).filter (fun n => n % d = a % d ∧ ∀ p ∈ 𝒬, n % p ∉ A p)).card : ℝ) ∧
      (((Ioc u v).filter (fun n => n % d = a % d ∧ ∀ p ∈ 𝒬, n % p ∉ A p)).card : ℝ) ≤
        C * (((v : ℝ) - u) / d * ∏ p ∈ 𝒬, (1 - ((A p).card : ℝ) / p)) := by
  obtain ⟨E, hE⟩ := sieve_two_sided k
  obtain ⟨c₁, hc₁, hmert⟩ := sum_inv_pool_bounds (2 * k)
  set U := 4 * E / δ + 1 with hU
  have hE0 : 0 ≤ 4 * (E : ℝ) / δ := by positivity
  have hU1 : 1 ≤ U := by linarith
  have hEU : (E : ℝ) / U ≤ δ / 4 := by
    rw [div_le_iff₀ (by linarith)]
    have h1 : 4 * (E : ℝ) / δ ≤ U := by linarith
    rw [div_le_iff₀ hδ] at h1
    linarith
  set κ := (k : ℝ) * c₁ + (k : ℝ) ^ 2 + Real.log 8 with hκ
  have hev : ∀ᶠ t : ℝ in atTop, (κ + k * Real.log t ≤ δ / 2 * t) ∧ Real.log 4 ≤ t :=
    (eventually_log_le κ k (by positivity)).and (eventually_ge_atTop _)
  obtain ⟨x₀, hx₀, hx₀'⟩ := exists_log_ge hev
  refine ⟨U, 1 / 4, 3, x₀, hU1, by norm_num, by norm_num, fun x hx z hz hzx u v hxv d a hd hdx 𝒬
    h𝒬 h𝒬' A hA => ?_⟩
  obtain ⟨hl1, hl4⟩ := hx₀' x hx
  have hx0 : 0 < x := by linarith
  set t := Real.log x with ht
  have hx4 : 4 ≤ x := by
    have := Real.exp_le_exp.2 hl4
    rwa [Real.exp_log (by norm_num), Real.exp_log hx0] at this
  have hz1 : (1 : ℝ) < z := by exact_mod_cast hz
  have hzx' : (z : ℝ) ≤ x :=
    le_trans (by simpa using Real.rpow_le_rpow_of_exponent_le hz1.le hU1) hzx
  -- the sieve inequality
  have hcl : ∀ p ∈ 𝒬, Classes (fun n => n % p ∈ A p) p (A p).card ∧ (A p).card ≤ k :=
    fun p hp => ⟨classes_forbidden (Nat.mem_primesLE.1 (h𝒬 hp)).2.pos (hA p hp).1, (hA p hp).2.2⟩
  have huv : u ≤ v := by
    have : (0 : ℝ) < (v : ℝ) - u := lt_of_lt_of_le (by positivity) hxv
    have : (u : ℝ) < v := by linarith
    exact_mod_cast this.le
  obtain ⟨hlo, hhi⟩ := hE z hz 𝒬 h𝒬 (fun p hp => (h𝒬' p hp).1) (fun p n => n % p ∈ A p)
    (fun p => (A p).card) hcl (fun n => n % d = a % d) d 1 (classes_residue d a hd)
    (fun p hp => (h𝒬' p hp).2) u v huv
  simp only [Nat.cast_one, one_mul] at hlo hhi
  set M := ((v : ℝ) - u) / d * ∏ p ∈ 𝒬, (1 - ((A p).card : ℝ) / p) with hM
  set N := (((Ioc u v).filter (fun n => n % d = a % d ∧ ∀ p ∈ 𝒬, n % p ∉ A p)).card : ℝ)
  -- the error is a quarter of the main term
  have herr : (z : ℝ) ^ E ≤ M / 4 := by
    have hk0 : (0 : ℝ) ≤ k := by positivity
    have hpos : ∀ p ∈ 𝒬, (2 * k : ℝ) < p := fun p hp => by exact_mod_cast (h𝒬' p hp).1
    -- the product
    have hprod : ∏ p ∈ 𝒬, (1 - (k : ℝ) / p) ≤ ∏ p ∈ 𝒬, (1 - ((A p).card : ℝ) / p) := by
      refine prod_le_prod₀ (fun p hp => ?_) (fun p hp => ?_)
      · have h1 := hpos p hp
        have hp0 : (0 : ℝ) < p := by linarith
        rw [sub_nonneg, div_le_one hp0]; linarith
      · have h1 := hpos p hp
        have hp0 : (0 : ℝ) < p := by linarith
        have : ((A p).card : ℝ) ≤ k := by exact_mod_cast (hA p hp).2.2
        have : ((A p).card : ℝ) / p ≤ k / p := div_le_div_of_nonneg_right this hp0.le
        linarith
    have hav := (avoid_bounds (k := k) (P := 2 * k) (by omega) le_rfl 𝒬
      (fun p hp => (h𝒬' p hp).1)).1
    set z' := max (z : ℝ) 4 with hz'
    have hz'4 : 4 ≤ z' := le_max_right _ _
    have hz'x : z' ≤ x := max_le hzx' hx4
    have hsub : 𝒬 ⊆ pool (2 * k) z' := fun p hp => by
      have h1 := Nat.mem_primesLE.1 (h𝒬 hp)
      refine (mem_pool (by linarith)).2 ⟨h1.2, (h𝒬' p hp).1, ?_⟩
      exact le_trans (by exact_mod_cast h1.1) (le_max_left _ _)
    have hsum : ∑ p ∈ 𝒬, 1 / (p : ℝ) ≤ Real.log t + c₁ := by
      have h1 := sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => by positivity : ∀ p ∈ pool (2 * k) z',
        p ∉ 𝒬 → (0 : ℝ) ≤ 1 / (p : ℝ))
      have h2 := (hmert z' hz'4).2
      have h3 : Real.log (Real.log z') ≤ Real.log t :=
        Real.log_le_log (Real.log_pos (by linarith)) (Real.log_le_log (by linarith) hz'x)
      linarith
    have hP : Real.exp (-(k * (Real.log t + c₁)) - k ^ 2) ≤ ∏ p ∈ 𝒬, (1 - ((A p).card : ℝ) / p) := by
      refine le_trans (Real.exp_le_exp.2 ?_) (hav.trans hprod)
      have := mul_le_mul_of_nonneg_left hsum hk0
      linarith
    -- the length over the modulus
    have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
    have hlen : x ^ (3 * δ / 4) / 2 ≤ ((v : ℝ) - u) / d := by
      rw [le_div_iff₀ hd0]
      calc x ^ (3 * δ / 4) / 2 * d ≤ x ^ (3 * δ / 4) / 2 * x ^ (δ / 4) :=
            mul_le_mul_of_nonneg_left hdx (by positivity)
        _ = x ^ δ / 2 := by rw [div_mul_eq_mul_div, ← Real.rpow_add hx0]; ring_nf
        _ ≤ _ := hxv
    -- the error
    have hzE : (z : ℝ) ^ E ≤ x ^ (δ / 4) := by
      have h1 : (z : ℝ) ^ E = ((z : ℝ) ^ U) ^ ((E : ℝ) / U) := by
        rw [← Real.rpow_mul (by positivity), mul_div_cancel₀ _ (by linarith), Real.rpow_natCast]
      rw [h1]
      calc ((z : ℝ) ^ U) ^ ((E : ℝ) / U) ≤ x ^ ((E : ℝ) / U) :=
            Real.rpow_le_rpow (by positivity) hzx (by positivity)
        _ ≤ x ^ (δ / 4) := Real.rpow_le_rpow_of_exponent_le (by linarith) hEU
    have hfin : 8 * x ^ (δ / 4) ≤ x ^ (3 * δ / 4) * Real.exp (-(k * (Real.log t + c₁)) - k ^ 2) := by
      rw [Real.rpow_def_of_pos hx0, Real.rpow_def_of_pos hx0, ← Real.exp_add, ← ht]
      have h4 : (8 : ℝ) * Real.exp (t * (δ / 4)) = Real.exp (Real.log 8 + t * (δ / 4)) := by
        rw [Real.exp_add, Real.exp_log (by norm_num)]
      rw [h4]
      apply Real.exp_le_exp.2
      rw [hκ] at hl1
      nlinarith
    have hP0 : 0 ≤ Real.exp (-(k * (Real.log t + c₁)) - k ^ 2) := (Real.exp_pos _).le
    calc (z : ℝ) ^ E ≤ x ^ (δ / 4) := hzE
      _ ≤ x ^ (3 * δ / 4) / 2 * Real.exp (-(k * (Real.log t + c₁)) - k ^ 2) / 4 := by linarith
      _ ≤ (((v : ℝ) - u) / d * ∏ p ∈ 𝒬, (1 - ((A p).card : ℝ) / p)) / 4 :=
          div_le_div_of_nonneg_right (mul_le_mul hlen hP hP0
            (le_trans (by positivity) hlen)) (by norm_num)
  have hz0 : 0 ≤ (z : ℝ) ^ E := by positivity
  have hlo' : M / 2 - (z : ℝ) ^ E ≤ N := by convert hlo using 3; ext n; simp only [mem_filter]
  have hhi' : N ≤ 2 * M + (z : ℝ) ^ E := by convert hhi using 3; ext n; simp only [mem_filter]
  constructor
  · linarith
  · linarith

/-- **Sieve estimate** (3) of `SIEVE.md` for the integers `x < n ≤ x + y` with real `x`, `z` and
`y ≥ x ^ δ`, with the main term `y / d ∏ (1 - ρ_p / p)`. -/
theorem sieve_estimate_real (k : ℕ) (hk : 1 ≤ k) {δ : ℝ} (hδ : 0 < δ) :
    ∃ U c C x₀ : ℝ, 1 ≤ U ∧ 0 < c ∧ 0 < C ∧ ∀ x : ℝ, x₀ ≤ x → ∀ y : ℝ, x ^ δ ≤ y →
      ∀ z : ℝ, 2 ≤ z → z ≤ x ^ (1 / U) → ∀ d a : ℕ, 0 < d →
      (d : ℝ) ≤ x ^ (δ / 4) → ∀ 𝒬 : Finset ℕ,
      (∀ p ∈ 𝒬, p.Prime ∧ 2 * k < p ∧ (p : ℝ) ≤ z ∧ d.Coprime p) → ∀ A : ℕ → Finset ℕ,
      (∀ p ∈ 𝒬, A p ⊆ range p ∧ 1 ≤ (A p).card ∧ (A p).card ≤ k) →
      c * (y / d * ∏ p ∈ 𝒬, (1 - ((A p).card : ℝ) / p)) ≤
        (((Ioc ⌊x⌋₊ ⌊x + y⌋₊).filter
          (fun n => n % d = a % d ∧ ∀ p ∈ 𝒬, n % p ∉ A p)).card : ℝ) ∧
      (((Ioc ⌊x⌋₊ ⌊x + y⌋₊).filter
          (fun n => n % d = a % d ∧ ∀ p ∈ 𝒬, n % p ∉ A p)).card : ℝ) ≤
        C * (y / d * ∏ p ∈ 𝒬, (1 - ((A p).card : ℝ) / p)) := by
  obtain ⟨U, c, C, x₁, hU, hc, hC, h⟩ := sieve_estimate_half k hk hδ
  refine ⟨U, c / 2, 2 * C, max x₁ (max 1 ((2 : ℝ) ^ (1 / δ))), hU, by positivity, by positivity,
    fun x hx y hy z hz hzx d a hd hdx 𝒬 h𝒬 A hA => ?_⟩
  have hx1 : x₁ ≤ x := le_trans (le_max_left _ _) hx
  have hx2 : 1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hx3 : (2 : ℝ) ^ (1 / δ) ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have hx0 : 0 < x := by linarith
  have hy2 : 2 ≤ y := by
    refine le_trans ?_ hy
    calc (2 : ℝ) = ((2 : ℝ) ^ (1 / δ)) ^ δ := by
          rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hδ.ne', Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hx3 hδ.le
  have a1 := Nat.floor_le hx0.le
  have a2 := Nat.lt_floor_add_one x
  have a3 := Nat.floor_le (show 0 ≤ x + y by linarith)
  have a4 := Nat.lt_floor_add_one (x + y)
  have hlo : y / 2 ≤ (⌊x + y⌋₊ : ℝ) - ⌊x⌋₊ := by linarith
  have hhi : (⌊x + y⌋₊ : ℝ) - ⌊x⌋₊ ≤ 2 * y := by linarith
  have hz0 : 0 ≤ z := by linarith
  have hzU : ((⌊z⌋₊ : ℕ) : ℝ) ^ U ≤ x := by
    calc ((⌊z⌋₊ : ℕ) : ℝ) ^ U ≤ (x ^ (1 / U)) ^ U :=
          Real.rpow_le_rpow (by positivity) ((Nat.floor_le hz0).trans hzx) (by linarith)
      _ = x := by rw [← Real.rpow_mul hx0.le, one_div_mul_cancel (by linarith), Real.rpow_one]
  obtain ⟨h1, h2⟩ := h x hx1 ⌊z⌋₊ (Nat.le_floor (by exact_mod_cast hz)) hzU ⌊x⌋₊ ⌊x + y⌋₊
    (by linarith) d a hd hdx 𝒬
    (fun p hp => Nat.mem_primesLE.2 ⟨Nat.le_floor (h𝒬 p hp).2.2.1, (h𝒬 p hp).1⟩)
    (fun p hp => ⟨(h𝒬 p hp).2.1, (h𝒬 p hp).2.2.2⟩) A hA
  have hP : 0 ≤ ∏ p ∈ 𝒬, (1 - ((A p).card : ℝ) / p) := prod_nonneg fun p hp => by
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (h𝒬 p hp).1.pos
    have h3 : (A p).card ≤ p := by have := (hA p hp).2.2; have := (h𝒬 p hp).2.1; omega
    rw [sub_nonneg, div_le_one hp0]; exact_mod_cast h3
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  constructor
  · refine le_trans ?_ h1
    calc _ = c * (y / 2 / d * ∏ p ∈ 𝒬, (1 - ((A p).card : ℝ) / p)) := by ring
      _ ≤ _ := by gcongr
  · refine h2.trans ?_
    calc _ ≤ C * (2 * y / d * ∏ p ∈ 𝒬, (1 - ((A p).card : ℝ) / p)) := by gcongr
      _ = _ := by ring

/-- Equation (5) of `PROOF.md` for the expectations. The weights `theta a u i` vanish outside
`active a u`. -/
theorem tilt_identity_mean {ι : Type*} [Fintype ι] [Nonempty ι] {a : ι → ℝ} {u : ℝ}
    (ha : ∀ i, 0 < a i) (hu : 0 < u) (L : ℝ) :
    poissonMean (fun _ => L) (expMin a) = Real.exp (gammaExp a u * L) *
      poissonMean (fun i => tiltMean a u i * L) (fun m =>
        Real.exp (univ.inf' univ_nonempty (fun i => a i * (m i : ℝ)) -
          ∑ i, theta a u i * (a i * (m i : ℝ)))) := by
  unfold poissonMean
  rw [← tsum_mul_left]
  exact tsum_congr fun m => tilt_identity ha hu L m

/-- The series defining the expectation `E F (b ^ Z)` in the comparison theorem converges. -/
theorem summable_powFn {ι : Type*} [Fintype ι] {b : ι → ℝ} (hb : ∀ i, 1 < b i)
    {F : (ι → ℝ) → ℝ} {D : ℝ} (hF : TestFunction F D) {L : ℝ} (hL : 0 ≤ L) :
    Summable (fun m : ι → ℕ => (∏ i, pmass L (m i)) * powFn F b m) := by
  classical
  obtain ⟨ℓ, hℓ⟩ := pow_unbounded_of_one_lt D (one_lt_two : (1 : ℝ) < 2)
  obtain ⟨C, hC⟩ := growth_powFn hb ℓ
  exact (hC F D hF hℓ.le).summable_mean hL

end HallTenenbaumMinimum
