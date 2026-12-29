import Conjectures.CantorMahlerKoksma.Heights
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.FieldTheory.Finite.Basic

/-!
# The radical `(q + a)^(1/k)`

For `k² ∣ a` the binomial series of `(1 + a z)^(1/k)` has integer coefficients. We only need its
truncations, which are built by successive approximation. A suitable choice of `a` makes
`T^k - (b^(yk) + a)` an Eisenstein polynomial.
-/

namespace CantorMahlerKoksma

open Polynomial Filter Topology

noncomputable section

/-- An integer polynomial `S` with `S^k ≡ 1 + a z` modulo `z^(n+1)`. -/
theorem exists_root_series {k : ℕ} (hk : 0 < k) {a : ℤ} (ha : (k : ℤ) ^ 2 ∣ a) (n : ℕ) :
    ∃ S : ℤ[X], S.coeff 0 = 1 ∧ X ^ (n + 1) ∣ S ^ k - (1 + C a * X) ∧ C (k : ℤ) ∣ S - 1 := by
  induction n with
  | zero =>
    refine ⟨1, by simp, ?_, by simp⟩
    exact ⟨-C a, by ring⟩
  | succ n ih =>
    obtain ⟨S, h0, ⟨T, hT⟩, ⟨U, hU⟩⟩ := ih
    have hkZ : (k : ℤ) ≠ 0 := by exact_mod_cast hk.ne'
    have hdvd : C ((k : ℤ) ^ 2) ∣ X ^ (n + 1) * T := by
      rw [← hT]
      have hS : S = 1 + C (k : ℤ) * U := by rw [← hU]; ring
      obtain ⟨W, hW⟩ := Polynomial.powAddExpansion (1 : ℤ[X]) (C (k : ℤ) * U) k
      obtain ⟨a', rfl⟩ := ha
      refine ⟨U + W * U ^ 2 - C a' * X, ?_⟩
      rw [hS, hW]
      have : (k : ℤ[X]) = C (k : ℤ) := by simp
      rw [this]
      simp only [one_pow, C_mul, C_pow]
      ring
    obtain ⟨t, ht⟩ : (k : ℤ) ^ 2 ∣ T.coeff 0 := by
      have := (C_dvd_iff_dvd_coeff _ _).1 hdvd (0 + (n + 1))
      rwa [mul_comm, coeff_mul_X_pow] at this
    refine ⟨S + C (-(k * t)) * X ^ (n + 1), ?_, ?_, ?_⟩
    · simp [h0]
    · obtain ⟨W, hW⟩ := Polynomial.powAddExpansion S (C (-(k * t)) * X ^ (n + 1)) k
      have h1 : X ∣ T + C (k : ℤ) * C (-(k * t)) * S ^ (k - 1) := by
        have h2 : (S ^ (k - 1)).coeff 0 = 1 := by
          rw [coeff_zero_eq_eval_zero, eval_pow, ← coeff_zero_eq_eval_zero, h0, one_pow]
        rw [X_dvd_iff, coeff_add, mul_assoc, coeff_C_mul, coeff_C_mul, h2, ht]
        ring
      obtain ⟨Z, hZ⟩ := h1
      refine ⟨Z + W * C (-(k * t)) ^ 2 * X ^ n, ?_⟩
      have h2 : (S + C (-(k * t)) * X ^ (n + 1)) ^ k - (1 + C a * X) =
          X ^ (n + 1) * (T + C (k : ℤ) * C (-(k * t)) * S ^ (k - 1)) +
            W * (C (-(k * t)) * X ^ (n + 1)) ^ 2 := by
        rw [hW, mul_add, ← hT]
        have : (k : ℤ[X]) = C (k : ℤ) := by simp
        rw [this]; ring
      rw [h2, hZ]; ring
    · refine ⟨U + C (-t) * X ^ (n + 1), ?_⟩
      rw [mul_add, ← hU]
      simp only [C_neg, C_mul]
      ring

/-- The `k`-th root is not expanding on `[1, ∞)`. -/
theorem abs_sub_le_abs_pow_sub {k : ℕ} (hk : 0 < k) {s θ : ℝ} (hs : 0 ≤ s) (hθ : 1 ≤ θ) :
    |s - θ| ≤ |s ^ k - θ ^ k| := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [← (Commute.all s θ).geom_sum₂_mul, abs_mul]
  refine le_mul_of_one_le_left (abs_nonneg _) ?_
  refine le_trans ?_ (le_abs_self _)
  rw [Finset.sum_range_succ']
  have h1 : (1 : ℝ) ≤ θ ^ (n + 1 - 1 - 0) := one_le_pow₀ hθ
  have h2 : 0 ≤ ∑ i ∈ Finset.range n, s ^ (i + 1) * θ ^ (n + 1 - 1 - (i + 1)) :=
    Finset.sum_nonneg fun i _ => by positivity
  simp only [Nat.succ_eq_add_one, pow_zero, one_mul]
  linarith

/-- The real number `(1 + a/q)^(1/k)`. -/
def radical (k a : ℕ) (q : ℝ) : ℝ := (1 + a / q) ^ ((k : ℝ)⁻¹)

theorem radical_pow {k : ℕ} (hk : 0 < k) (a : ℕ) {q : ℝ} (hq : 0 < q) :
    radical k a q ^ k = 1 + a / q := by
  rw [radical, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
    inv_mul_cancel₀ (by exact_mod_cast hk.ne'), Real.rpow_one]

theorem one_le_radical {k : ℕ} (a : ℕ) {q : ℝ} (hq : 0 < q) : 1 ≤ radical k a q := by
  refine Real.one_le_rpow ?_ (by positivity)
  have : 0 ≤ a / q := by positivity
  linarith

theorem radical_le {k : ℕ} (hk : 0 < k) (a : ℕ) {q : ℝ} (hq : 1 ≤ q) :
    radical k a q ≤ 1 + a := by
  have h1 := one_le_radical (k := k) a (zero_lt_one.trans_le hq)
  have h2 := radical_pow hk a (zero_lt_one.trans_le hq)
  have h3 : radical k a q ≤ radical k a q ^ k := le_self_pow₀ h1 hk.ne'
  rw [h2] at h3
  have : a / q ≤ a := div_le_self (by positivity) hq
  linarith

/-- An integer polynomial is bounded on `[0,1]`. -/
theorem exists_bound_unit (P : ℤ[X]) : ∃ B : ℝ, 0 < B ∧ ∀ v : ℝ, 0 ≤ v → v ≤ 1 → |aeval v P| ≤ B := by
  refine ⟨(P.natDegree + 1) * 1 ^ P.natDegree * height P + 1, by positivity, fun v h0 h1 => ?_⟩
  have h := norm_aeval_le P le_rfl (z := (v : ℂ)) le_rfl
    (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]; exact h1)
  have h2 : aeval (v : ℂ) P = ((aeval v P : ℝ) : ℂ) := by
    simpa using (Polynomial.aeval_algebraMap_apply ℂ v P)
  rw [h2, Complex.norm_real, Real.norm_eq_abs] at h
  linarith

/-- The truncated series approximates the radical. -/
theorem series_approx {k : ℕ} (hk : 0 < k) {a : ℕ} {S : ℤ[X]} {n : ℕ} (h0 : S.coeff 0 = 1)
    (h : X ^ n ∣ S ^ k - (1 + C (a : ℤ) * X)) :
    ∃ B : ℝ, 0 < B ∧ ∀ q : ℝ, B ≤ q → |aeval q⁻¹ S - radical k a q| ≤ B * (q⁻¹) ^ n := by
  obtain ⟨T, hT⟩ := h
  obtain ⟨B1, hB1, h1⟩ := exists_bound_unit T
  obtain ⟨U, hU⟩ : X ∣ S - 1 := by rw [X_dvd_iff]; simp [h0]
  obtain ⟨B2, hB2, h2⟩ := exists_bound_unit U
  refine ⟨B1 + B2 + 1, by positivity, fun q hq => ?_⟩
  have hq1 : 1 ≤ q := by linarith
  have hq0 : 0 < q := by linarith
  have hv0 : 0 ≤ q⁻¹ := by positivity
  have hv1 : q⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hq1
  have hs : 0 ≤ aeval q⁻¹ S := by
    have e1 : aeval q⁻¹ S = 1 + q⁻¹ * aeval q⁻¹ U := by
      have := congrArg (aeval q⁻¹) hU
      simp only [map_sub, map_one, map_mul, aeval_X] at this
      linarith
    have e2 := (abs_le.1 (h2 _ hv0 hv1)).1
    have e3 : q⁻¹ * B2 ≤ 1 := by rw [inv_mul_le_iff₀ hq0]; linarith
    rw [e1]; nlinarith
  have e4 := congrArg (aeval q⁻¹) hT
  simp only [map_sub, map_one, map_mul, map_add, map_pow, aeval_X, map_natCast] at e4
  refine (abs_sub_le_abs_pow_sub hk hs (one_le_radical a hq0)).trans ?_
  rw [radical_pow hk a hq0, div_eq_mul_inv, e4, abs_mul, abs_of_nonneg (by positivity), mul_comm]
  refine mul_le_mul_of_nonneg_right ((h1 _ hv0 hv1).trans (by linarith)) (by positivity)

/-! ### Irreducibility -/

theorem irreducible_pow_sub {k n p : ℕ} (hk : 0 < k) (hp : p.Prime) (h1 : p ∣ n)
    (h2 : ¬ p ^ 2 ∣ n) : Irreducible (X ^ k - C (n : ℚ)) := by
  have hmon : (X ^ k - C (n : ℤ)).Monic := monic_X_pow_sub_C _ hk.ne'
  have hdeg : (X ^ k - C (n : ℤ)).natDegree = k := natDegree_X_pow_sub_C
  have hirr : Irreducible (X ^ k - C (n : ℤ)) := by
    have hP : (Ideal.span {(p : ℤ)}).IsPrime :=
      (Ideal.span_singleton_prime (by exact_mod_cast hp.ne_zero)).2 (Nat.prime_iff_prime_int.1 hp)
    suffices hE : IsEisensteinAt (X ^ k - C (n : ℤ)) (Ideal.span {(p : ℤ)}) from
      hE.irreducible hP hmon.isPrimitive (by rw [hdeg]; exact hk)
    refine ⟨?_, ?_, ?_⟩
    · rw [hmon.leadingCoeff, Ideal.mem_span_singleton]
      exact fun h => hp.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) h)
    · intro i hi
      rw [hdeg] at hi
      rw [Ideal.mem_span_singleton, coeff_sub, coeff_X_pow, ite_eq_right hi.ne, coeff_C, zero_sub, dvd_neg]
      split_ifs
      · exact_mod_cast h1
      · exact dvd_zero _
    · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, coeff_sub, coeff_X_pow,
        ite_eq_right hk.ne, coeff_C, ite_eq_left rfl, zero_sub, dvd_neg]
      exact_mod_cast h2
  have := (hmon.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).1 hirr
  have h3 : (X ^ k - C (n : ℤ)).map (algebraMap ℤ ℚ) = X ^ k - C (n : ℚ) := by
    rw [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C]; norm_cast
  rwa [h3] at this

/-- The choice of the integer `a`, and of the period `e` for the exponents `y`. -/
theorem exists_shift {b k : ℕ} (hb : 2 ≤ b) (hk : 0 < k) :
    ∃ a e : ℕ, 0 < a ∧ 0 < e ∧ k ^ 2 ∣ a ∧
      ∀ y, e ∣ y → ∃ p : ℕ, p.Prime ∧ p ∣ (b ^ y) ^ k + a ∧ ¬ p ^ 2 ∣ (b ^ y) ^ k + a := by
  obtain ⟨p, hpk, hp⟩ := Nat.exists_infinite_primes (b * k + 1)
  have hbk : 0 < b * k := by positivity
  have hpb : ¬ p ∣ b * k := fun h => by have := Nat.le_of_dvd hbk h; omega
  have cop : (k ^ 2).Coprime (p ^ 2) := by
    refine Nat.Coprime.pow _ _ (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).2 ?_))
    exact fun h => hpb (h.mul_left b)
  have copb : b.Coprime (p ^ 2) := by
    refine Nat.Coprime.pow_right _ (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).2 ?_))
    exact fun h => hpb (h.mul_right k)
  obtain ⟨a0, h1, h2⟩ := Nat.chineseRemainder cop 0 (p - 1)
  have hp2 := hp.two_le
  refine ⟨a0 + k ^ 2 * p ^ 2, (p ^ 2).totient, by positivity, Nat.totient_pos.2 (by positivity),
    ?_, fun y hy => ⟨p, hp, ?_⟩⟩
  · exact (Nat.dvd_add_right ((Nat.modEq_zero_iff_dvd).1 h1)).2 (dvd_mul_right _ _)
  have h3 : (b ^ y) ^ k ≡ 1 [MOD p ^ 2] := by
    obtain ⟨r, rfl⟩ := hy
    rw [← pow_mul, mul_assoc, pow_mul]
    simpa using (Nat.ModEq.pow_totient copb).pow (r * k)
  have h4 : (b ^ y) ^ k + (a0 + k ^ 2 * p ^ 2) ≡ p [MOD p ^ 2] := by
    have h5 : a0 + k ^ 2 * p ^ 2 ≡ p - 1 [MOD p ^ 2] := by
      have : a0 + k ^ 2 * p ^ 2 ≡ a0 + 0 [MOD p ^ 2] :=
        Nat.ModEq.add_left _ ((Nat.modEq_zero_iff_dvd).2 (dvd_mul_left _ _))
      exact this.trans h2
    have := h3.add h5
    rwa [show 1 + (p - 1) = p by omega] at this
  refine ⟨?_, fun h => ?_⟩
  · exact (h4.dvd_iff (dvd_pow_self p two_ne_zero)).2 dvd_rfl
  · have := (h4.dvd_iff dvd_rfl).1 h
    have h6 := Nat.le_of_dvd hp.pos this
    nlinarith

end

end CantorMahlerKoksma
