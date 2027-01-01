import Conjectures.PythagoreanAverages.Progression

/-!
# Pythagorean averages: pretentious phases along `Q n + 1`

A pretentious phase is nearly `z n^{it}` in mean square on windows of the progressions `Q n + 1`
whenever `Q` is divisible by all small primes and by the conductor.
-/

noncomputable section

namespace PythagoreanAverages

open Finset Filter Topology
open scoped ComplexConjugate

theorem exists_tail_le {a : ℕ → ℝ} (ha : ∀ p, 0 ≤ a p) (h : Summable fun p : Nat.Primes => a p)
    {η : ℝ} (hη : 0 < η) : ∃ M, ∀ M', M ≤ M' → ∀ X, ∑ p ∈ primesIn M' X, a p ≤ η := by
  classical
  obtain ⟨s, hs⟩ := summable_iff_vanishing_norm.mp h η hη
  refine ⟨s.sup fun p => (p : ℕ), fun M' hM' X => ?_⟩
  set t : Finset Nat.Primes := (primesIn M' X).subtype Nat.Prime
  have ht : Disjoint t s := disjoint_left.mpr fun p hp hps => by
    have h1 := (mem_primesIn.mp (mem_subtype.mp hp)).2.1
    have h2 : (p : ℕ) ≤ s.sup fun p => (p : ℕ) :=
      le_sup (f := fun p : Nat.Primes => (p : ℕ)) hps
    omega
  have h1 := hs t ht
  rw [Real.norm_of_nonneg (sum_nonneg fun p _ => ha _)] at h1
  refine le_trans (le_of_eq ?_) h1.le
  exact (sum_subtype_of_mem a fun p hp => (mem_primesIn.mp hp).1).symm

/-- The largest value of `Q n + 1` on the window. -/
def topVal (Q k j : ℕ) : ℕ := Q * (k * j + j) + 1

theorem eventually_window {u : ℕ → ℝ} (hu : ∀ p, |u p| ≤ 4)
    (hs : Summable fun p : Nat.Primes => u p ^ 2 / (p : ℕ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ M₀, ∀ M, M₀ ≤ M → ∀ Q, 0 < Q → ∀ k, ∀ᶠ j in atTop, ∃ z : ℂ, ‖z‖ = 1 ∧
      ∑ n ∈ window k j, ‖Complex.exp (((∑ p ∈ primesIn M (topVal Q k j),
        u p * expo Q p n : ℝ) : ℂ) * Complex.I) - z‖ ^ 2 ≤ ε * j := by
  have hpos : ∀ p : ℕ, 0 ≤ u p ^ 2 / (p : ℝ) := fun p => by positivity
  obtain ⟨M₁, hM₁⟩ := exists_tail_le (a := fun p => u p ^ 2 / (p : ℝ)) hpos hs
    (show 0 < ε / 16 by positivity)
  obtain ⟨M₂, hM₂⟩ := exists_nat_ge (16 / ε)
  refine ⟨max 1 (max M₁ M₂), fun M hM Q hQ k => ?_⟩
  have hM1 : 1 ≤ M := (le_max_left _ _).trans hM
  have hMM₁ : M₁ ≤ M := (le_max_left _ _).trans ((le_max_right _ _).trans hM)
  have hMM₂ : M₂ ≤ M := (le_max_right _ _).trans ((le_max_right _ _).trans hM)
  set L : ℝ := Q * (k + 1) + 2 with hL
  have hL0 : 0 < L := by positivity
  obtain ⟨M₃, hM₃⟩ := exists_tail_le (a := fun p => u p ^ 2 / (p : ℝ)) hpos hs
    (show 0 < ε / (4 * 1152 * L) by positivity)
  have hθ : (0 : ℝ) < 1 / 4 := by norm_num
  have hY := tendsto_scale hθ
  filter_upwards [large_factors_le hθ, hY.eventually_ge_atTop (max M M₃),
    eventually_ge_atTop (Q * (k + 1) + 1),
    hY.eventually_ge_atTop (⌈400 / ε⌉₊ + 1)] with j h1 h2 h3 h4
  have hj1 : 1 ≤ j := by omega
  have hYj := scale_pow_le (θ := 1 / 4) 4 (by norm_num) hj1
  set Y := scale (1 / 4) j
  have hY1 : 1 ≤ Y := by omega
  have hYle : Y ≤ topVal Q k j := by
    have h5 : Y ≤ Y ^ 4 := Nat.le_self_pow (by norm_num) Y
    have h6 : 1 * j ≤ Q * (k * j + j) := Nat.mul_le_mul hQ (by omega)
    unfold topVal; omega
  have hX : topVal Q k j ≤ 2 * j ^ 2 := by
    have h5 : topVal Q k j = (Q * (k + 1)) * j + 1 := by unfold topVal; ring
    have h6 : (Q * (k + 1) + 1) * j ≤ j * j := Nat.mul_le_mul_right j h3
    rw [h5]; nlinarith
  obtain ⟨z, hz, hb⟩ := window_concentration (Q := Q) (X := topVal Q k j) (k := k) (j := j) hu hM1
    ((le_max_left _ _).trans h2) hYle (l := 6 / (1 / 4)) (by norm_num) fun n hn => by
      refine h1 _ _ (Nat.succ_pos _) (le_trans ?_ hX)
      have := (mem_Ioc.mp hn).2
      unfold topVal; gcongr
  refine ⟨z, hz, hb.trans ?_⟩
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj1
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM1
  have e1 : 4 * ((j : ℝ) / M) ≤ ε / 4 * j := by
    have h5 : 16 / ε ≤ M := hM₂.trans (by exact_mod_cast hMM₂)
    rw [div_le_iff₀ hε] at h5
    rw [← mul_div_assoc, div_le_iff₀ hM0]
    nlinarith
  have e2 : 4 * (Y : ℝ) + 96 * (Y : ℝ) ^ 2 ≤ ε / 4 * j := by
    have h5 : (400 / ε : ℝ) ≤ Y :=
      (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈400 / ε⌉₊ ≤ Y by omega))
    rw [div_le_iff₀ hε] at h5
    have h6 : (Y : ℝ) ^ 4 ≤ j := by exact_mod_cast hYj
    have h7 : (1 : ℝ) ≤ Y := by exact_mod_cast hY1
    have h8 : 4 * (Y : ℝ) + 96 * (Y : ℝ) ^ 2 ≤ 100 * (Y : ℝ) ^ 2 := by nlinarith
    have h9 : 100 * (Y : ℝ) ^ 2 ≤ ε / 4 * (Y : ℝ) ^ 3 := by nlinarith [sq_nonneg (Y : ℝ)]
    have h10 : (Y : ℝ) ^ 3 ≤ (Y : ℝ) ^ 4 := pow_le_pow_right₀ h7 (by norm_num)
    have h11 : ε / 4 * (Y : ℝ) ^ 3 ≤ ε / 4 * j := by gcongr; linarith
    linarith
  have e3 : 4 * (j : ℝ) * ∑ p ∈ primesIn M (topVal Q k j), u p ^ 2 / p ≤ ε / 4 * j := by
    have h5 := hM₁ M hMM₁ (topVal Q k j)
    calc _ ≤ 4 * (j : ℝ) * (ε / 16) := by gcongr
      _ = _ := by ring
  have e4 : 2 * (6 / (1 / 4) : ℝ) ^ 2 * (j + topVal Q k j) *
      ∑ p ∈ primesIn Y (topVal Q k j), u p ^ 2 / p ≤ ε / 4 * j := by
    have h5 := hM₃ Y ((le_max_right _ _).trans h2) (topVal Q k j)
    have h6 : (j : ℝ) + topVal Q k j ≤ L * j := by
      have : (1 : ℝ) ≤ j := by exact_mod_cast hj1
      unfold topVal; push_cast; rw [hL]; nlinarith
    calc _ ≤ 2 * (6 / (1 / 4) : ℝ) ^ 2 * (L * j) * (ε / (4 * 1152 * L)) := by gcongr
      _ = _ := by field_simp; norm_num
  linarith

/-! ### Application to pretentious phases -/

theorem twist_mul {k : ℕ} (χ : DirichletCharacter ℂ k) (t : ℝ) (a b : ℕ) :
    twist χ t (a * b) = twist χ t a * twist χ t b := by
  unfold twist
  rw [Nat.cast_mul, map_mul, Nat.cast_mul, Complex.natCast_mul_natCast_cpow]; ring

theorem twist_one {k : ℕ} (χ : DirichletCharacter ℂ k) (t : ℝ) : twist χ t 1 = 1 := by
  simp [twist]

theorem twist_pow {k : ℕ} (χ : DirichletCharacter ℂ k) (t : ℝ) (a n : ℕ) :
    twist χ t (a ^ n) = twist χ t a ^ n := by
  induction n with
  | zero => simp [twist_one]
  | succ n ih => rw [pow_succ, twist_mul, ih, pow_succ]

theorem twist_prod {k : ℕ} (χ : DirichletCharacter ℂ k) (t : ℝ) (T : Finset ℕ) (f : ℕ → ℕ) :
    twist χ t (∏ p ∈ T, f p) = ∏ p ∈ T, twist χ t (f p) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [twist_one]
  | insert p T hp ih => rw [prod_insert hp, prod_insert hp, twist_mul, ih]

/-- The angle between a phase and a twisted character at a prime. -/
def twistAng (ξ : Phase) {k : ℕ} (χ : DirichletCharacter ℂ k) (t : ℝ) (p : ℕ) : ℝ :=
  Complex.arg (phaseFun ξ p * conj (twist χ t p))

theorem norm_twist_of_coprime {k : ℕ} (χ : DirichletCharacter ℂ k) (t : ℝ) {n : ℕ} (hn : 0 < n)
    (h : n.Coprime k) : ‖twist χ t n‖ = 1 := by
  rw [twist, norm_mul, norm_natCast_cpow_I hn, mul_one]
  have := χ.unit_norm_eq_one (ZMod.unitOfCoprime n h)
  rwa [ZMod.coe_unitOfCoprime] at this

theorem phaseFun_eq (ξ : Phase) {k : ℕ} (χ : DirichletCharacter ℂ k) (t : ℝ) {p : ℕ} (hp : 0 < p)
    (h : p.Coprime k) :
    phaseFun ξ p = twist χ t p * Complex.exp (twistAng ξ χ t p * Complex.I) := by
  have h1 := norm_twist_of_coprime χ t hp h
  have h2 : ‖phaseFun ξ p * conj (twist χ t p)‖ = 1 := by
    rw [norm_mul, norm_phaseFun, RCLike.norm_conj, h1, one_mul]
  have h3 := Complex.norm_mul_exp_arg_mul_I (phaseFun ξ p * conj (twist χ t p))
  rw [h2, Complex.ofReal_one, one_mul] at h3
  rw [twistAng, h3]
  have h4 : twist χ t p * conj (twist χ t p) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h1]; norm_num
  linear_combination -(phaseFun ξ p) * h4

theorem abs_twistAng_le (ξ : Phase) {k : ℕ} (χ : DirichletCharacter ℂ k) (t : ℝ) (p : ℕ) :
    |twistAng ξ χ t p| ≤ 4 := (Complex.abs_arg_le_pi _).trans Real.pi_le_four

theorem sq_arg_le {w : ℂ} (hw : ‖w‖ = 1 ∨ w = 0) : Complex.arg w ^ 2 ≤ 8 * (1 - w.re) := by
  rcases hw with hw | rfl
  · have h3 := Complex.norm_mul_exp_arg_mul_I w
    rw [hw, Complex.ofReal_one, one_mul] at h3
    have h4 : w.re = Real.cos (Complex.arg w) := by
      rw [← Complex.exp_ofReal_mul_I_re, h3]
    have h1 := Complex.abs_arg_le_pi w
    set a := Complex.arg w
    have h6 : Real.cos a = 1 - 2 * Real.sin (a / 2) ^ 2 := by
      have := Real.cos_sq' (a / 2)
      have h7 := Real.cos_two_mul (a / 2)
      rw [mul_div_cancel₀ a two_ne_zero] at h7
      linarith
    have h3 : 2 / Real.pi * |a / 2| ≤ |Real.sin (a / 2)| :=
      Real.mul_abs_le_abs_sin (by rw [abs_div, abs_two]; linarith)
    have h7 : |a / 2| = |a| / 2 := by rw [abs_div, abs_two]
    have h8 : |a| / 4 ≤ |Real.sin (a / 2)| := by
      refine le_trans ?_ h3
      rw [h7]
      have h6 : 1 / 2 ≤ 2 / Real.pi := by
        rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]; linarith [Real.pi_le_four]
      nlinarith [abs_nonneg a]
    have h9 := pow_le_pow_left₀ (by positivity) h8 2
    rw [sq_abs, div_pow, sq_abs] at h9
    rw [h4, h6]; linarith
  · simp

theorem summable_twistAng {ξ : Phase} {k : ℕ} {χ : DirichletCharacter ℂ k} {t : ℝ}
    (h : Summable (distTerm (phaseFun ξ) (twist χ t))) :
    Summable fun p : Nat.Primes => twistAng ξ χ t p ^ 2 / (p : ℕ) := by
  refine Summable.of_nonneg_of_le (fun p => by positivity) (fun p => ?_) (h.mul_left 8)
  rw [distTerm, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right (sq_arg_le ?_) (Nat.cast_nonneg _)
  rcases norm_twist_cases χ t p.2.pos with h1 | h1
  · right; rw [h1]; simp
  · left; rw [norm_mul, norm_phaseFun, RCLike.norm_conj, h1, one_mul]

theorem phaseFun_progression (ξ : Phase) {k₀ : ℕ} (hk₀ : 0 < k₀) (χ : DirichletCharacter ℂ k₀)
    (t : ℝ) {M Q k j n : ℕ} (hkM : k₀ ≤ M) (hQ : M.factorial ∣ Q) (hn : n ∈ window k j) :
    phaseFun ξ (Q * n + 1) = ((Q * n + 1 : ℕ) : ℂ) ^ ((t : ℂ) * Complex.I) *
      Complex.exp (((∑ p ∈ primesIn M (topVal Q k j),
        twistAng ξ χ t p * expo Q p n : ℝ) : ℂ) * Complex.I) := by
  set r := Q * n + 1 with hr
  have hr0 : 0 < r := Nat.succ_pos _
  have hkQ : k₀ ∣ Q := (Nat.dvd_factorial hk₀ hkM).trans hQ
  have hrX : r ≤ topVal Q k j := by
    have := (mem_Ioc.mp hn).2
    rw [hr]; unfold topVal; gcongr
  have hsmall : ∀ p : ℕ, p.Prime → p ≤ M → r.factorization p = 0 := by
    intro p hp hpM
    refine Nat.factorization_eq_zero_of_not_dvd fun h => hp.one_lt.ne' ?_
    have h1 : p ∣ Q := (Nat.dvd_factorial hp.pos hpM).trans hQ
    exact Nat.dvd_one.mp ((Nat.dvd_add_right (h1.mul_right n)).mp h)
  set T := primesIn M (topVal Q k j) with hT
  have hsub : ∀ p ∈ r.primeFactors, p ∈ T := by
    intro p hp
    have hp' := Nat.mem_primeFactors.mp hp
    refine mem_primesIn.mpr ⟨hp'.1, ?_, (Nat.le_of_dvd hr0 hp'.2.1).trans hrX⟩
    by_contra h
    have h1 := hsmall p hp'.1 (by omega)
    have h2 := (hp'.1.dvd_iff_one_le_factorization hr0.ne').mp hp'.2.1
    omega
  have hprod : r = ∏ p ∈ T, p ^ r.factorization p := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hr0.ne']
    exact Finsupp.prod_of_support_subset _ (fun p hp => hsub p (by
      rwa [Nat.support_factorization] at hp)) _ fun p _ => pow_zero p
  have hcop : ∀ p ∈ T, p.Coprime k₀ := by
    intro p hp
    have hp' := mem_primesIn.mp hp
    refine (Nat.Prime.coprime_iff_not_dvd hp'.1).mpr fun h => ?_
    have := Nat.le_of_dvd hk₀ h
    omega
  have h1 : phaseFun ξ r = ∏ p ∈ T, phaseFun ξ p ^ r.factorization p := by
    unfold phaseFun
    conv_lhs => rw [hprod]
    rw [pr_prod _ _ fun p hp => pow_pos (mem_primesIn.mp hp).1.pos _, map_prod, coe_circle_prod]
    refine prod_congr rfl fun p hp => ?_
    rw [pr_pow (mem_primesIn.mp hp).1.pos, map_pow, Circle.coe_pow]
  have h2 : twist χ t r = ((r : ℕ) : ℂ) ^ ((t : ℂ) * Complex.I) := by
    have h3 : ((r : ℕ) : ZMod k₀) = 1 := by
      rw [hr]; push_cast
      rw [(ZMod.natCast_eq_zero_iff Q k₀).mpr hkQ, zero_mul, zero_add]
    rw [twist, h3, map_one, one_mul]
  have h3 : twist χ t r = ∏ p ∈ T, twist χ t p ^ r.factorization p := by
    conv_lhs => rw [hprod]
    rw [twist_prod]; exact prod_congr rfl fun p _ => twist_pow _ _ _ _
  rw [h1, ← h2, h3, Complex.ofReal_sum, sum_mul, Complex.exp_sum, ← prod_mul_distrib]
  refine prod_congr rfl fun p hp => ?_
  rw [phaseFun_eq ξ χ t (mem_primesIn.mp hp).1.pos (hcop p hp), mul_pow, ← Complex.exp_nat_mul]
  congr 2
  rw [expo]; push_cast; ring

end PythagoreanAverages

end
