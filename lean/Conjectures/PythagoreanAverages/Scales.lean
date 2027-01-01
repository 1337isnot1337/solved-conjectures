import Conjectures.PythagoreanAverages.Ratios
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Pythagorean averages: exceptional points

The scales `⌊N^θ⌋`, and the four exceptional sets of the arithmetic argument: a prime in the
sieving range that divides with multiplicity, a large product of labelled primes, a large
valuation at a small prime, and a divisor in a prescribed sparse set of primes.
-/

noncomputable section

namespace PythagoreanAverages

open Finset Filter Topology

theorem cnt_le_sum {ι : Type*} {s : Finset (ℕ × ℕ)} {P : ℕ × ℕ → Prop} [DecidablePred P]
    {I : Finset ι} {Q : ι → ℕ × ℕ → Prop} [∀ i, DecidablePred (Q i)]
    (h : ∀ x ∈ s, P x → ∃ i ∈ I, Q i x) : cnt s P ≤ ∑ i ∈ I, cnt s (Q i) := by
  classical
  exact (cnt_mono subset_rfl h).trans (cnt_exists_le s I Q)

/-- Some prime of the sieving range divides both coordinates, or divides a form twice. -/
def SieveBad (q : Fin 3 → Quad) (M Y : ℕ) (x : ℕ × ℕ) : Prop := ∃ p ∈ primesIn M Y, BadAt q p x

/-- Some form has valuation at least `2 k` at a prime `p ≤ M`. -/
def SmallBad (q : Fin 3 → Quad) (M k : ℕ) (x : ℕ × ℕ) : Prop :=
  ∃ y ∈ Nat.primesLE M ×ˢ (univ : Finset (Fin 3)),
    2 * k ≤ ((q y.2).val x.1 x.2).factorization y.1

/-- Some form is divisible by a prime of `E`. -/
def SparseBad (q : Fin 3 → Quad) (E : Finset ℕ) (x : ℕ × ℕ) : Prop :=
  ∃ y ∈ E ×ˢ (univ : Finset (Fin 3)), y.1 ∣ (q y.2).val x.1 x.2

instance (q : Fin 3 → Quad) (M Y : ℕ) : DecidablePred (SieveBad q M Y) := Classical.decPred _
instance (q : Fin 3 → Quad) (M k : ℕ) : DecidablePred (SmallBad q M k) := Classical.decPred _
instance (q : Fin 3 → Quad) (E : Finset ℕ) : DecidablePred (SparseBad q E) := Classical.decPred _

/-- The scale `⌊N^θ⌋`. -/
def scale (θ : ℝ) (N : ℕ) : ℕ := ⌊(N : ℝ) ^ θ⌋₊

theorem scale_le (θ : ℝ) (N : ℕ) : (scale θ N : ℝ) ≤ (N : ℝ) ^ θ :=
  Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg N) θ)

theorem tendsto_natCast_rpow {θ : ℝ} (hθ : 0 < θ) :
    Tendsto (fun N : ℕ => (N : ℝ) ^ θ) atTop atTop :=
  (tendsto_rpow_atTop hθ).comp tendsto_natCast_atTop_atTop

theorem tendsto_scale {θ : ℝ} (hθ : 0 < θ) : Tendsto (scale θ) atTop atTop :=
  tendsto_nat_floor_atTop.comp (tendsto_natCast_rpow hθ)

theorem log_scale_le {θ : ℝ} (hθ : 0 < θ) (N : ℕ) :
    Real.log (scale θ N) ≤ θ * Real.log N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [scale, Real.zero_rpow hθ.ne']
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rcases Nat.eq_zero_or_pos (scale θ N) with h | h
  · rw [h, Nat.cast_zero, Real.log_zero]
    exact mul_nonneg hθ.le (Real.log_natCast_nonneg N)
  · rw [← Real.log_rpow hN']
    exact Real.log_le_log (by exact_mod_cast h) (scale_le θ N)

theorem le_log_scale {θ : ℝ} (hθ : 0 < θ) :
    ∀ᶠ N : ℕ in atTop, θ / 2 * Real.log N ≤ Real.log (scale θ N) := by
  have h1 := (tendsto_natCast_rpow (half_pos hθ)).eventually_ge_atTop 2
  filter_upwards [h1, eventually_ge_atTop 1] with N h2 hN
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [← Real.log_rpow hN']
  refine Real.log_le_log (by positivity) ?_
  have h3 : (N : ℝ) ^ θ = (N : ℝ) ^ (θ / 2) * (N : ℝ) ^ (θ / 2) := by
    rw [← Real.rpow_add hN']; ring_nf
  have h4 := Nat.lt_floor_add_one ((N : ℝ) ^ θ)
  unfold scale
  nlinarith

/-- A scale with a small exponent is eventually below a given power. -/
theorem scale_pow_le {θ : ℝ} (k : ℕ) (hθ : θ * k ≤ 1) {N : ℕ} (hN : 1 ≤ N) :
    (scale θ N) ^ k ≤ N := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h : ((scale θ N : ℝ)) ^ k ≤ N := by
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) (scale_le θ N) k).trans ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    exact (Real.rpow_le_rpow_of_exponent_le hN' hθ).trans_eq (Real.rpow_one _)
  exact_mod_cast h

/-- The sieving range and the bound on the labelled product. -/
theorem exists_scale {q : Fin 3 → Quad} (hq : Function.Injective q) {M : ℕ} (hM : 7 ≤ M)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 / 10 ∧ ∀ᶠ N : ℕ in atTop, ∃ R : ℕ, 2 ≤ R ∧ 3 * R ^ 5 ≤ N ∧
      ∑ p ∈ primesIn M (scale θ N), nz q p * Real.log p ≤ Real.log R / 2 ∧
      cnt (box N) (fun x => R < labelled q (primesIn M (scale θ N)) x) ≤ ε * (N : ℝ) ^ 2 := by
  refine ⟨min (1 / 960) (ε / 480), by positivity, (min_le_left _ _).trans (by norm_num), ?_⟩
  set θ := min (1 / 960) (ε / 480) with hθ
  have hθ0 : 0 < θ := by positivity
  have h1 : θ ≤ 1 / 960 := min_le_left _ _
  have h2 : θ ≤ ε / 480 := min_le_right _ _
  filter_upwards [le_log_scale (show (0 : ℝ) < 1 / 10 by norm_num),
    (tendsto_scale (show (0 : ℝ) < 1 / 10 by norm_num)).eventually_ge_atTop 3,
    eventually_ge_atTop 2] with N h3 h4 hN
  have hlN : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
  have h5 : Real.log (scale θ N) ≤ θ * Real.log N := log_scale_le hθ0 N
  have h10 := scale_pow_le (θ := 1 / 10) 10 (by norm_num) (show 1 ≤ N by omega)
  refine ⟨scale (1 / 10) N, by omega, ?_, ?_, ?_⟩
  · have h243 : 3 ≤ scale (1 / 10) N ^ 5 := h4.trans (Nat.le_self_pow (by norm_num) _)
    calc 3 * scale (1 / 10) N ^ 5 ≤ scale (1 / 10) N ^ 5 * scale (1 / 10) N ^ 5 :=
          Nat.mul_le_mul_right _ h243
      _ = scale (1 / 10) N ^ 10 := by ring
      _ ≤ N := h10
  · refine (sum_nz_log_le hq hM).trans ?_
    nlinarith
  · have hYN : scale θ N ≤ N := by
      have := scale_pow_le (θ := θ) 1 (by push_cast; linarith) (show 1 ≤ N by omega)
      simpa using this
    have h6 := cnt_labelled_gt q hq (M := M) (Y := scale θ N) (R := scale (1 / 10) N) (N := N)
      hM hYN (by omega)
    have h7 : 24 * (N : ℝ) ^ 2 * Real.log (scale θ N) ≤
        Real.log (scale (1 / 10) N) * (ε * (N : ℝ) ^ 2) := by
      have h8 : 24 * Real.log (scale θ N) ≤ Real.log (scale (1 / 10) N) * ε := by
        have : θ * Real.log N ≤ ε / 480 * Real.log N := by gcongr
        nlinarith
      nlinarith [sq_nonneg (N : ℝ)]
    have h9 : 0 < Real.log (scale (1 / 10) N) := by nlinarith
    exact le_of_mul_le_mul_left (h6.trans h7) h9

theorem sum_inv_sq_le {M : ℕ} (hM : 1 ≤ M) (Y : ℕ) :
    ∑ p ∈ primesIn M Y, 1 / (p : ℝ) ^ 2 ≤ 1 / (M : ℝ) := by
  have h : ∀ K : ℕ, ∑ n ∈ Ioc M (M + K), 1 / (n : ℝ) ^ 2 ≤ 1 / (M : ℝ) - 1 / ((M + K : ℕ) : ℝ) := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      rw [← add_assoc, sum_Ioc_succ_top (by omega)]
      have hpos : (0 : ℝ) < ((M + K : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < M + K)
      have h1 : 1 / (((M + K + 1 : ℕ) : ℝ)) ^ 2 ≤
          1 / ((M + K : ℕ) : ℝ) - 1 / ((M + K + 1 : ℕ) : ℝ) := by
        rw [Nat.cast_succ]
        set a := ((M + K : ℕ) : ℝ)
        rw [div_sub_div _ _ hpos.ne' (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith
  refine (sum_le_sum_of_subset_of_nonneg (t := Ioc M (M + Y)) (fun p hp => ?_)
    fun p _ _ => by positivity).trans ((h Y).trans ?_)
  · have := mem_primesIn.mp hp
    exact mem_Ioc.mpr ⟨this.2.1, by omega⟩
  · have : 0 ≤ 1 / ((M + Y : ℕ) : ℝ) := by positivity
    linarith

/-- Multiple divisibility in the sieving range is rare. -/
theorem cnt_bad_le (q : Fin 3 → Quad) {M Y N : ℕ} (hM : 7 ≤ M) (hY : Y ^ 2 ≤ N) :
    cnt (box N) (SieveBad q M Y) ≤ 13 * (N : ℝ) ^ 2 / M := by
  have h0 := cnt_le_sum (s := box N) (P := SieveBad q M Y) (I := primesIn M Y) (Q := BadAt q)
    fun _ _ h => h
  refine h0.trans ?_
  calc ∑ p ∈ primesIn M Y, cnt (box N) (BadAt q p)
      ≤ ∑ p ∈ primesIn M Y, 13 * (N : ℝ) ^ 2 * (1 / (p : ℝ) ^ 2) := sum_le_sum fun p hp => by
        have h := mem_primesIn.mp hp
        refine (cnt_badAt_le q h.1 (by omega) ((Nat.pow_le_pow_left h.2.2 2).trans hY)).trans ?_
        rw [mul_one_div]
    _ = 13 * (N : ℝ) ^ 2 * ∑ p ∈ primesIn M Y, 1 / (p : ℝ) ^ 2 := by rw [mul_sum]
    _ ≤ 13 * (N : ℝ) ^ 2 * (1 / M) :=
        mul_le_mul_of_nonneg_left (sum_inv_sq_le (by omega) Y) (by positivity)
    _ = _ := by ring

/-- Large valuations at small primes are rare. -/
theorem exists_valuation_bound (q : Fin 3 → Quad) {c : ℕ} (hc : ∀ j, (q j).slope ≤ c) (M : ℕ)
    {ε : ℝ} (hε : 0 < ε) : ∃ k : ℕ, ∀ᶠ N : ℕ in atTop,
      cnt (tri c N) (SmallBad q M k) ≤ ε * (N : ℝ) ^ 2 := by
  set K : ℝ := 4 * (Nat.primesLE M ×ˢ (univ : Finset (Fin 3))).card with hK
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show 0 < ε / (K + 1) by positivity)
    (show (1 / 2 : ℝ) < 1 by norm_num)
  refine ⟨k, ?_⟩
  filter_upwards [eventually_ge_atTop (M ^ k)] with N hN
  have h0 := cnt_le_sum (s := tri c N) (P := SmallBad q M k) (I := Nat.primesLE M ×ˢ (univ : Finset (Fin 3)))
    (Q := fun (y : ℕ × Fin 3) (x : ℕ × ℕ) =>
      2 * k ≤ ((q y.2).val x.1 x.2).factorization y.1) fun _ _ h => h
  refine h0.trans ?_
  have h1 : ∀ y ∈ Nat.primesLE M ×ˢ (univ : Finset (Fin 3)),
      cnt (tri c N) (fun x => 2 * k ≤ ((q y.2).val x.1 x.2).factorization y.1) ≤
        4 * (N : ℝ) ^ 2 * (1 / 2) ^ k := by
    intro y hy
    have hy' := Nat.mem_primesLE.mp (mem_product.mp hy).1
    have hp2 : (2 : ℝ) ≤ y.1 := by exact_mod_cast hy'.2.two_le
    refine (cnt_mono (tri_subset_box c N) (Q := fun x =>
      ((y.1 : ℤ) ^ (2 * k)) ∣ (q y.2).eval x.1 x.2) fun x hx hv => ?_).trans
      ((cnt_pow_dvd_le (q y.2) hy'.2 ((Nat.pow_le_pow_left hy'.1 k).trans hN)).trans ?_)
    · have hx' := mem_tri.mp hx
      rw [← (q y.2).cast_val (hc y.2) hx'.2]
      have := (Nat.Prime.pow_dvd_iff_le_factorization hy'.2
        ((q y.2).val_pos (hc y.2) hx'.2 hx'.1.2.1).ne').mpr hv
      exact_mod_cast this
    · rw [one_div, inv_pow, ← div_eq_mul_inv]
      gcongr
  refine (sum_le_sum h1).trans ?_
  rw [sum_const, nsmul_eq_mul]
  have h2 : (K + 1) * (1 / 2 : ℝ) ^ k ≤ ε := by
    rw [lt_div_iff₀ (by positivity)] at hk; linarith
  have h3 : 0 ≤ (1 / 2 : ℝ) ^ k := by positivity
  calc _ = (N : ℝ) ^ 2 * (K * (1 / 2) ^ k) := by rw [hK]; ring
    _ ≤ (N : ℝ) ^ 2 * ε := by gcongr; linarith
    _ = _ := by ring

/-- A divisor from a sparse set of primes is rare. -/
theorem cnt_sparse_le (q : Fin 3 → Quad) {c : ℕ} (hc : ∀ j, (q j).slope ≤ c) {E : Finset ℕ}
    (hE : ∀ p ∈ E, p.Prime) (N : ℕ) :
    cnt (tri c N) (SparseBad q E) ≤
      240 * (N : ℝ) ^ 2 * ∑ p ∈ E, 1 / (p : ℝ) := by
  have h0 := cnt_le_sum (s := tri c N) (P := SparseBad q E) (I := E ×ˢ (univ : Finset (Fin 3)))
    (Q := fun (y : ℕ × Fin 3) (x : ℕ × ℕ) => y.1 ∣ (q y.2).val x.1 x.2) fun _ _ h => h
  refine h0.trans ?_
  rw [sum_product, mul_sum]
  refine sum_le_sum fun p hp => ?_
  refine (sum_le_sum fun j _ => cnt_dvd_tri_le (q j) (hc j) (hE p hp)).trans (le_of_eq ?_)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring

/-- The number of prime factors above the scale is bounded. -/
theorem large_factors_le {θ : ℝ} (hθ : 0 < θ) : ∀ᶠ N : ℕ in atTop, ∀ a X : ℕ, 0 < a →
    a ≤ 2 * N ^ 2 → ∑ p ∈ primesIn (scale θ N) X, (a.factorization p : ℝ) ≤ 6 / θ := by
  filter_upwards [le_log_scale hθ, eventually_ge_atTop 2] with N h1 hN a X ha haN
  have hlN : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
  have hl : 0 < θ / 2 * Real.log N := by positivity
  have h2 := sum_factorization_le ha (scale θ N) X (l := θ / 2 * Real.log N) fun p hp => by
    have h3 := mem_primesIn.mp hp
    have h0 : 0 < scale θ N := by
      by_contra h0
      have : scale θ N = 0 := by omega
      rw [this, Nat.cast_zero, Real.log_zero] at h1; linarith
    exact h1.trans (Real.log_le_log (by exact_mod_cast h0) (by exact_mod_cast h3.2.1.le))
  have h4 : Real.log a ≤ 3 * Real.log N := by
    rw [← Real.log_rpow (by positivity)]
    refine Real.log_le_log (by exact_mod_cast ha) ?_
    have h5 : a ≤ N ^ 3 := haN.trans (by rw [pow_succ N 2, mul_comm]; gcongr)
    have : ((N : ℝ)) ^ (3 : ℝ) = (N : ℝ) ^ (3 : ℕ) := by norm_cast
    rw [this]; exact_mod_cast h5
  rw [le_div_iff₀ hθ]
  have h6 := h2.trans h4
  nlinarith

end PythagoreanAverages

end
