import Conjectures.HallTenenbaumMinimum.Upper
import Conjectures.HallTenenbaumMinimum.Lower

/-!
# Hall–Tenenbaum minimum: the comparison theorem

`comparison_theorem` is the comparison theorem (1) of `SIEVE.md` for distinct integer shifts and
real intervals `x < n ≤ x + y` with `x ^ δ ≤ y ≤ x`. `growth_bound` is equation (2) there.
-/

namespace HallTenenbaumMinimum

open Finset

variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
/-- `F (2 ^ n v) ≤ D ^ n F v`. -/
theorem TestFunction.pow_two {F : (ι → ℝ) → ℝ} {D : ℝ} (hF : TestFunction F D) (hD : 0 ≤ D)
    (n : ℕ) {v : ι → ℝ} (hv : ∀ i, 1 ≤ v i) : F (fun i => 2 ^ n * v i) ≤ D ^ n * F v := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : ∀ i, 1 ≤ 2 ^ n * v i := fun i =>
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (hv i)
    calc F (fun i => 2 ^ (n + 1) * v i) = F (fun i => 2 * (2 ^ n * v i)) := by
          congr 1; funext i; ring
      _ ≤ D * F (fun i => 2 ^ n * v i) := hF.double _ h1
      _ ≤ D * (D ^ n * F v) := mul_le_mul_of_nonneg_left ih hD
      _ = _ := by ring

omit [Fintype ι] in
/-- **Equation (2) of `SIEVE.md`.** With `ℓ = log D / log 2`, `F (t v) ≤ D t ^ ℓ F v` for
`t ≥ 1`. -/
theorem growth_bound {F : (ι → ℝ) → ℝ} {D : ℝ} (hF : TestFunction F D) (hD : 1 ≤ D) {t : ℝ}
    (ht : 1 ≤ t) {v : ι → ℝ} (hv : ∀ i, 1 ≤ v i) :
    F (fun i => t * v i) ≤ D * t ^ (Real.log D / Real.log 2) * F v := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set n := ⌊Real.log t / Real.log 2⌋₊ with hn
  have hlb : 0 ≤ Real.log t / Real.log 2 := div_nonneg (Real.log_nonneg ht) hl2.le
  have hexp2 : ∀ m : ℕ, (2 : ℝ) ^ m = Real.exp (m * Real.log 2) := fun m => by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  have ht' : t = Real.exp (Real.log t) := (Real.exp_log (by linarith)).symm
  have h1 : t ≤ 2 ^ (n + 1) := by
    have := Nat.lt_floor_add_one (Real.log t / Real.log 2)
    rw [← hn, div_lt_iff₀ hl2] at this
    rw [hexp2, ht']
    exact Real.exp_le_exp.2 (by push_cast; linarith)
  have h2 : (2 : ℝ) ^ n ≤ t := by
    have := Nat.floor_le hlb
    rw [← hn, le_div_iff₀ hl2] at this
    rw [hexp2, ht']
    exact Real.exp_le_exp.2 this
  have hFv : 0 ≤ F v := hF.nonneg v hv
  have hmono : F (fun i => t * v i) ≤ F (fun i => 2 ^ (n + 1) * v i) :=
    hF.mono _ _ (fun i => one_le_mul_of_one_le_of_one_le ht (hv i))
      (fun i => mul_le_mul_of_nonneg_right h1 (by linarith [hv i]))
  have hpow := hF.pow_two (by linarith) (n + 1) hv
  have hl0 : 0 ≤ Real.log D / Real.log 2 :=
    div_nonneg (Real.log_nonneg hD) (Real.log_nonneg (by norm_num))
  have hDn : D ^ n = ((2 : ℝ) ^ n) ^ (Real.log D / Real.log 2) := by
    have hD0 : 0 < D := by linarith
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      Real.rpow_def_of_pos hD0, Real.rpow_def_of_pos (by norm_num)]
    congr 1
    field_simp
  have h3 : D ^ n ≤ t ^ (Real.log D / Real.log 2) := by
    rw [hDn]; exact Real.rpow_le_rpow (by positivity) h2 hl0
  calc F (fun i => t * v i) ≤ D ^ (n + 1) * F v := hmono.trans hpow
    _ = D * D ^ n * F v := by ring
    _ ≤ D * t ^ (Real.log D / Real.log 2) * F v := by
        have : 0 ≤ D := by linarith
        gcongr

/-- If `F (1, …, 1) = 0` then `F` vanishes identically (Section 1 of `SIEVE.md`). -/
theorem TestFunction.eq_zero_of_one {F : (ι → ℝ) → ℝ} {D : ℝ} (hF : TestFunction F D)
    (hD : 0 ≤ D) (h1 : F (fun _ => 1) = 0) {v : ι → ℝ} (hv : ∀ i, 1 ≤ v i) : F v = 0 := by
  set n := ⌈∑ i, v i⌉₊
  have hle : ∀ i, v i ≤ 2 ^ n * 1 := fun i => by
    have h2 : v i ≤ ∑ j, v j :=
      single_le_sum (f := v) (fun j _ => by linarith [hv j]) (mem_univ i)
    have h3 : ((n : ℕ) : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by exact_mod_cast (Nat.lt_two_pow_self).le
    push_cast at h3
    linarith [Nat.le_ceil (∑ j, v j)]
  have h2 := hF.mono v (fun _ => 2 ^ n * 1) hv hle
  have h3 := hF.pow_two hD n (v := fun _ => 1) (fun _ => le_rfl)
  rw [h1, mul_zero] at h3
  exact le_antisymm (h2.trans h3) (hF.nonneg v hv)

theorem two_add_le_sq {x m : ℝ} (hm : 0 ≤ m) (hx : 2 * m + 2 ≤ x) : 2 * x + 2 * m ≤ x ^ 2 := by
  nlinarith

omit [Fintype ι] in
/-- Translating integer shifts to nonnegative ones. -/
theorem sum_shift_eq (F : (ι → ℝ) → ℝ) (f : ι → ArithmeticFunction ℝ) (h : ι → ℤ) {m : ℕ}
    (hm : ∀ i, 0 ≤ h i + m) (u v : ℕ) :
    ∑ n ∈ Ioc (u + m) (v + m), F (fun i => f i ((n : ℤ) + h i).toNat) =
      ∑ n ∈ Ioc u v, F (fun i => f i (n + (h i + m).toNat)) := by
  rw [← map_add_right_Ioc, sum_map]
  refine sum_congr rfl fun n _ => ?_
  congr 1
  funext i
  congr 1
  simp only [addRightEmbedding_apply]
  have h1 : ((n + m : ℕ) : ℤ) + h i = ((n + (h i + m).toNat : ℕ) : ℤ) := by
    push_cast
    rw [Int.toNat_of_nonneg (hm i)]
    ring
  rw [h1, Int.toNat_natCast]

/-- **Comparison theorem** (1) of `SIEVE.md`. For distinct integer shifts and `x ^ δ ≤ y ≤ x`,
the mean of `F (f₁ (n + h₁), …, f_k (n + h_k))` over the integers `x < n ≤ x + y` is bounded
above and below by constant multiples of `E F (b ^ Z)`, where `Z` has independent Poisson
coordinates of mean `log log x`. The constants are uniform in the test function `F`. -/
theorem comparison_theorem [Nonempty ι] {f : ι → ArithmeticFunction ℝ} {b : ι → ℝ} {B : ℝ}
    (hf : MultData f b B) {h : ι → ℤ} (hh : Function.Injective h) {δ : ℝ} (hδ : 0 < δ)
    (D : ℝ) : ∃ c C x₀ : ℝ, 0 < c ∧ 0 < C ∧ ∀ F : (ι → ℝ) → ℝ, TestFunction F D →
      ∀ x : ℝ, x₀ ≤ x → ∀ y : ℝ, x ^ δ ≤ y → y ≤ x →
      c * y * poissonMean (fun _ => Real.log (Real.log x)) (powFn F b) ≤
        ∑ n ∈ Ioc ⌊x⌋₊ ⌊x + y⌋₊, F (fun i => f i ((n : ℤ) + h i).toNat) ∧
      ∑ n ∈ Ioc ⌊x⌋₊ ⌊x + y⌋₊, F (fun i => f i ((n : ℤ) + h i).toNat) ≤
        C * y * poissonMean (fun _ => Real.log (Real.log x)) (powFn F b) := by
  classical
  obtain ⟨ℓ, hℓ⟩ := pow_unbounded_of_one_lt D (one_lt_two : (1 : ℝ) < 2)
  set m := univ.sup (fun i => (h i).natAbs) with hmdef
  have habs : ∀ i, |h i| ≤ m := fun i => by
    have := le_sup (f := fun i => (h i).natAbs) (mem_univ i)
    rw [Int.abs_eq_natAbs]; exact_mod_cast this
  have hm : ∀ i, 0 ≤ h i + m := fun i => by linarith [neg_abs_le (h i), habs i]
  set h' : ι → ℕ := fun i => (h i + m).toNat with hh'def
  have hh'c : ∀ i, (h' i : ℤ) = h i + m := fun i => Int.toNat_of_nonneg (hm i)
  have hh' : Function.Injective h' := fun i j hij => by
    have := congrArg (fun t : ℕ => (t : ℤ)) hij
    simp only [hh'c] at this
    exact hh (by linarith)
  have hh'le : ∀ i, h' i ≤ 2 * m := fun i => by
    have h1 := hh'c i
    have h2 := habs i
    have h3 : h i ≤ m := le_trans (le_abs_self _) h2
    omega
  obtain ⟨c₁, x₁, hc₁, hx₁, hlow⟩ := lower_comparison hf hh' (half_pos hδ) ℓ
  obtain ⟨C₁, x₂, hC₁, hx₂, hup⟩ := upper_comparison hf hh' (half_pos hδ) ℓ
  set X := (2 : ℝ) ^ (2 / δ) with hX
  refine ⟨c₁ / 2, 2 * C₁, max (max x₁ x₂) (max (2 * m + 2) (max X (Real.exp 1))), by positivity, by positivity,
    fun F hF x hx y hxy hyx => ?_⟩
  have hx1 : x₁ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx2 : x₂ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxm : 2 * (m : ℝ) + 2 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hxX : X ≤ x := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_max_right _ _)) hx
  have hxe : Real.exp 1 ≤ x := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_max_right _ _)) hx
  have hX1 : 1 ≤ X := Real.one_le_rpow (by norm_num) (by positivity)
  have hxpos : 0 < x := by linarith
  have hxδ2 : 2 ≤ x ^ (δ / 2) := by
    calc (2 : ℝ) = X ^ (δ / 2) := by
          rw [hX, ← Real.rpow_mul (by norm_num), show 2 / δ * (δ / 2) = 1 by field_simp,
            Real.rpow_one]
      _ ≤ x ^ (δ / 2) := Real.rpow_le_rpow (by linarith) hxX (by positivity)
  have hxδ : x ^ δ = x ^ (δ / 2) * x ^ (δ / 2) := by
    rw [← Real.rpow_add hxpos]; ring_nf
  have hy2 : 2 * x ^ (δ / 2) ≤ y := by rw [hxδ] at hxy; nlinarith
  have hy4 : 4 ≤ y := by linarith
  -- the integer interval
  set a := ⌊x⌋₊ with ha
  set e := ⌊x + y⌋₊ with he
  have ha1 : (a : ℝ) ≤ x := Nat.floor_le hxpos.le
  have ha2 : x < a + 1 := Nat.lt_floor_add_one x
  have he1 : (e : ℝ) ≤ x + y := Nat.floor_le (by linarith)
  have he2 : x + y < e + 1 := Nat.lt_floor_add_one _
  have ham : m ≤ a := by
    have : (m : ℝ) < a + 1 := by linarith
    exact_mod_cast Nat.lt_succ_iff.1 (by exact_mod_cast this)
  have hae : a ≤ e := Nat.floor_le_floor (by linarith)
  set u := a - m with hu
  set v := e - m with hv
  have hua : a = u + m := by omega
  have hve : e = v + m := by omega
  have huv : u ≤ v := by omega
  have hvu : (v : ℝ) - u = (e : ℝ) - a := by
    rw [hua, hve]; push_cast; ring
  have hvu1 : y / 2 ≤ (v : ℝ) - u := by rw [hvu]; linarith
  have hvu2 : (v : ℝ) - u ≤ 2 * y := by rw [hvu]; linarith
  have hsum := sum_shift_eq F f h hm u v
  rw [← hua, ← hve] at hsum
  rw [hsum]
  obtain ⟨CG, hCG⟩ := growth_powFn hf.one_lt ℓ
  set M := poissonMean (fun _ => Real.log (Real.log x)) (powFn F b) with hMdef
  have hM0 : 0 ≤ M := by
    have hll : 0 ≤ Real.log (Real.log x) := by
      apply Real.log_nonneg
      have := Real.log_le_log (Real.exp_pos 1) hxe
      rwa [Real.log_exp] at this
    exact (hCG F D hF hℓ.le).zero_nonneg.trans ((hCG F D hF hℓ.le).zero_le_mean hll)
  have hxδ' : x ^ (δ / 2) ≤ (v : ℝ) - u := by linarith
  refine ⟨?_, ?_⟩
  · refine le_trans ?_ (hlow F D hF hℓ.le x hx1 u v huv hxδ')
    calc c₁ / 2 * y * M = c₁ * (y / 2) * M := by ring
      _ ≤ c₁ * ((v : ℝ) - u) * M := by gcongr
  · have hve' : (v : ℝ) ≤ e := Nat.cast_le.2 (Nat.sub_le e m)
    have hvx : ∀ i, ((v + h' i : ℕ) : ℝ) ≤ x ^ 2 := by
      intro i
      have h2 : (h' i : ℝ) ≤ 2 * m := Nat.cast_le.2 (hh'le i) |>.trans (by push_cast; rfl)
      rw [Nat.cast_add]
      have h3 := two_add_le_sq (Nat.cast_nonneg m) hxm
      linarith
    refine (hup F D hF hℓ.le x hx2 u v huv hxδ' hvx).trans ?_
    calc C₁ * ((v : ℝ) - u) * M ≤ C₁ * (2 * y) * M := by gcongr
      _ = 2 * C₁ * y * M := by ring

end HallTenenbaumMinimum
