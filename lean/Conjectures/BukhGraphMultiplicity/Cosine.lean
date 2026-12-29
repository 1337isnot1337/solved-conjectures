import Conjectures.BukhGraphMultiplicity.CyclicSmall
import Conjectures.BukhGraphMultiplicity.Exceptional
import Mathlib.FieldTheory.Extension
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The numbers `2 cos (2π / n)`

These are totally real algebraic integers. If `n` has two distinct odd prime factors, one of them at
least `7`, there are no probability weights with integral moments on the conjugates.
-/

namespace BukhGraphMultiplicity

open Finset Polynomial

/-- The number `2 cos (2π / Q)`. -/
noncomputable def cosNum (Q : ℕ) : ℝ := 2 * Real.cos (2 * Real.pi / Q)

theorem ofReal_two_cos (θ : ℝ) : ((2 * Real.cos θ : ℝ) : ℂ) =
    Complex.exp (θ * Complex.I) + (Complex.exp (θ * Complex.I))⁻¹ := by
  rw [← Complex.exp_neg, Complex.ofReal_mul, Complex.ofReal_cos, Complex.ofReal_ofNat,
    Complex.two_cos]
  congr 2; ring

theorem cosNum_cast (Q : ℕ) : ((cosNum Q : ℝ) : ℂ) =
    Complex.exp (2 * Real.pi * Complex.I / Q) + (Complex.exp (2 * Real.pi * Complex.I / Q))⁻¹ := by
  have h : ((2 * Real.pi / Q : ℝ) : ℂ) * Complex.I = 2 * Real.pi * Complex.I / Q := by
    push_cast; ring
  rw [cosNum, ofReal_two_cos, h]

theorem isIntegral_cosNum {Q : ℕ} (hQ : 0 < Q) : IsIntegral ℤ (cosNum Q) := by
  have hζ := Complex.isPrimitiveRoot_exp Q hQ.ne'
  have h1 : IsIntegral ℤ ((cosNum Q : ℝ) : ℂ) := by
    rw [cosNum_cast]
    exact (hζ.isIntegral hQ).add (hζ.inv.isIntegral hQ)
  exact (isIntegral_algebraMap_iff (R := ℤ) (A := ℝ) (B := ℂ)).1 h1

/-- The conjugates of `2 cos (2π / Q)`. -/
theorem exists_of_conj {Q : ℕ} (hQ : 0 < Q) {z : ℂ} (hz : aeval z (minpoly ℚ (cosNum Q)) = 0) :
    ∃ a : ℕ, a.Coprime Q ∧ z = ((2 * Real.cos (2 * Real.pi * a / Q) : ℝ) : ℂ) := by
  set ζ := Complex.exp (2 * Real.pi * Complex.I / Q) with hζdef
  have hζ : IsPrimitiveRoot ζ Q := Complex.isPrimitiveRoot_exp Q hQ.ne'
  have hmin : minpoly ℚ ((cosNum Q : ℝ) : ℂ) = minpoly ℚ (cosNum Q) :=
    minpoly.algebraMap_eq (A := ℚ) (B := ℝ) (B' := ℂ) Complex.ofReal_injective _
  have hmem : ((cosNum Q : ℝ) : ℂ) ∈ IntermediateField.adjoin ℚ {ζ} := by
    rw [cosNum_cast]
    have := IntermediateField.mem_adjoin_simple_self ℚ ζ
    exact add_mem this (inv_mem this)
  obtain ⟨φ, hφ⟩ := IntermediateField.exists_algHom_adjoin_of_splits_of_aeval (F := ℚ) (E := ℂ)
    (K := ℂ) (S := {ζ}) (fun s hs => by
      rw [Set.mem_singleton_iff.1 hs]
      exact ⟨(hζ.isIntegral hQ).tower_top, IsAlgClosed.splits _⟩) hmem (y := z) (by rwa [hmin])
  set ζ' : IntermediateField.adjoin ℚ {ζ} := ⟨ζ, IntermediateField.mem_adjoin_simple_self ℚ ζ⟩
  have h1 : (⟨((cosNum Q : ℝ) : ℂ), hmem⟩ : IntermediateField.adjoin ℚ {ζ}) = ζ' + ζ'⁻¹ :=
    Subtype.ext (cosNum_cast Q)
  have hζ' : IsPrimitiveRoot ζ' Q :=
    IsPrimitiveRoot.of_map_of_injective (f := (IntermediateField.adjoin ℚ {ζ}).val) hζ
      Subtype.val_injective
  have h2 := hζ'.map_of_injective (f := φ) φ.injective
  obtain ⟨a, -, ha, ha2⟩ := (Complex.isPrimitiveRoot_iff _ _ hQ.ne').1 h2
  refine ⟨a, ha, ?_⟩
  have h3 : ((2 * Real.pi * a / Q : ℝ) : ℂ) * Complex.I = 2 * Real.pi * Complex.I * (a / Q) := by
    push_cast; ring
  rw [← hφ, h1, map_add, map_inv₀, ← ha2, ofReal_two_cos, h3]

theorem totallyRealInt_cosNum {Q : ℕ} (hQ : 0 < Q) : TotallyRealInt (cosNum Q) := by
  refine ⟨isIntegral_cosNum hQ, fun z hz => ?_⟩
  obtain ⟨a, -, rfl⟩ := exists_of_conj hQ hz
  exact Complex.ofReal_im _

theorem Conj.exists_cos {Q e : ℕ} {r : Fin (e + 1) → ℝ} (hQ : 0 < Q) (h : Conj (cosNum Q) e r)
    (j) : ∃ a : ℕ, a.Coprime Q ∧ r j = 2 * Real.cos (2 * Real.pi * a / Q) := by
  have h1 : aeval ((r j : ℝ) : ℂ) (minpoly ℚ (cosNum Q)) = 0 := by
    have h2 := (h.iff (r j)).2 ⟨j, rfl⟩
    have h3 : ((r j : ℝ) : ℂ) = algebraMap ℝ ℂ (r j) := rfl
    rw [h3, aeval_algebraMap_apply, h2, map_zero]
  obtain ⟨a, ha, ha2⟩ := exists_of_conj hQ h1
  exact ⟨a, ha, Complex.ofReal_injective ha2⟩

/-- All moments of integral weights are integers. -/
theorem Conj.moment {μ : ℝ} {e : ℕ} {r : Fin (e + 1) → ℝ} (h : Conj μ e r) {w : Fin (e + 1) → ℝ}
    (hw : w ∈ Weights r) (P : ℤ[X]) : ∃ z : ℤ, ∑ j, w j * aeval (r j) P = z := by
  set f := minpoly ℤ μ
  have hdeg : (P %ₘ f).natDegree < e + 1 := by
    rw [← h.roots.natDegree]
    refine natDegree_modByMonic_lt _ h.roots.monic fun h1 => ?_
    have := h.roots.natDegree
    simp only [f] at h1
    rw [h1, natDegree_one] at this
    omega
  have h1 : ∀ j, aeval (r j) P = ∑ k ∈ range (e + 1), ((P %ₘ f).coeff k : ℝ) * r j ^ k := fun j => by
    rw [← aeval_modByMonic_eq_self_of_root (h.roots.root j), aeval_eq_sum_range' hdeg]
    simp only [zsmul_eq_mul]
  have h2 := hw.2.2
  choose! M hM using h2
  refine ⟨∑ k ∈ range (e + 1), (P %ₘ f).coeff k * M k, ?_⟩
  simp only [h1, Finset.mul_sum]
  rw [Finset.sum_comm]
  push_cast
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [← hM k (by have := mem_range.1 hk; omega), Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem exists_cheb (k : ℕ) :
    ∃ P : ℤ[X], ∀ θ : ℝ, aeval (2 * Real.cos θ) P = 2 * Real.cos (k * θ) := by
  induction k using Nat.twoStepInduction with
  | zero => exact ⟨1 + 1, fun θ => by simp; norm_num⟩
  | one => exact ⟨X, fun θ => by simp⟩
  | more k h1 h2 =>
    obtain ⟨P, hP⟩ := h1
    obtain ⟨R, hR⟩ := h2
    refine ⟨X * R - P, fun θ => ?_⟩
    rw [map_sub, map_mul, aeval_X, hP, hR]
    have h3 := Real.cos_add (((k + 1 : ℕ) : ℝ) * θ) θ
    have h4 := Real.cos_sub (((k + 1 : ℕ) : ℝ) * θ) θ
    rw [show ((k + 1 : ℕ) : ℝ) * θ + θ = ((k + 2 : ℕ) : ℝ) * θ by push_cast; ring] at h3
    rw [show ((k + 1 : ℕ) : ℝ) * θ - θ = (k : ℝ) * θ by push_cast; ring] at h4
    linear_combination (-2 : ℝ) * h3 - 2 * h4

theorem ec_natCast {q : ℕ} [NeZero q] (m : ℕ) :
    ec (m : ZMod q) = Complex.exp (((2 * Real.pi * m / q : ℝ) : ℂ) * Complex.I) := by
  have h1 := ZMod.stdAddChar_coe (N := q) (m : ℤ)
  rw [Int.cast_natCast] at h1
  rw [ec, h1]
  congr 1
  push_cast; ring

/-- There are no integral weights for `2 cos (2π / Q)` if `Q` has two distinct odd prime factors,
one of them at least `7`. -/
theorem weights_eq_empty {Q p q e : ℕ} {r : Fin (e + 1) → ℝ} (hQ : 0 < Q) (hp : p.Prime)
    (hq : q.Prime) (hp2 : p ≠ 2) (hq7 : 7 ≤ q) (hpq : p ≠ q) (hpQ : p ∣ Q) (hqQ : q ∣ Q)
    (h : Conj (cosNum Q) e r) : Weights r = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro w hw
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have hppos : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hcop : p.Coprime q := (Nat.coprime_primes hp hq).2 hpq
  obtain ⟨N, hN⟩ := hcop.mul_dvd_of_dvd_of_dvd hpQ hqQ
  have hNpos : 0 < N := Nat.pos_of_ne_zero fun h' => by rw [h', mul_zero] at hN; omega
  have hNR : (0 : ℝ) < N := by exact_mod_cast hNpos
  choose a ha har using h.exists_cos hQ
  have hap : ∀ j, (a j : ZMod p) ≠ 0 := fun j h' => by
    have h1 := (ZMod.natCast_eq_zero_iff _ _).1 h'
    exact hp.one_lt.ne' (Nat.dvd_one.1 (by rw [← ha j]; exact Nat.dvd_gcd h1 hpQ))
  have haq : ∀ j, (a j : ZMod q) ≠ 0 := fun j h' => by
    have h1 := (ZMod.natCast_eq_zero_iff _ _).1 h'
    exact hq.one_lt.ne' (Nat.dvd_one.1 (by rw [← ha j]; exact Nat.dvd_gcd h1 hqQ))
  -- the integer valued function
  let u : Fin (e + 1) → ZMod p → ZMod q → ℂ := fun j x y => ec ((a j : ZMod p) * x) * ec ((a j : ZMod q) * y)
  have hint : ∀ x y, ∃ z : ℤ, ∑ j, w j * (2 * (u j x y).re) = z := fun x y => by
    obtain ⟨P, hP⟩ := exists_cheb (x.val * (N * q) + y.val * (N * p))
    obtain ⟨z, hz⟩ := h.moment hw P
    refine ⟨z, ?_⟩
    rw [← hz]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [har j, hP]
    congr 2
    have hx : (a j : ZMod p) * x = ((a j * x.val : ℕ) : ZMod p) := by
      rw [Nat.cast_mul, ZMod.natCast_val, ZMod.cast_id]
    have hy : (a j : ZMod q) * y = ((a j * y.val : ℕ) : ZMod q) := by
      rw [Nat.cast_mul, ZMod.natCast_val, ZMod.cast_id]
    simp only [u]
    rw [hx, hy, ec_natCast, ec_natCast, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add,
      Complex.exp_ofReal_mul_I_re]
    congr 1
    rw [hN]
    push_cast
    field_simp
  choose f hf using hint
  have hu0 : ∀ j, u j 0 0 = 1 := fun j => by simp [u, ec_zero]
  have hf0 : f 0 0 = 2 := by
    have h1 := hf 0 0
    simp only [hu0, Complex.one_re, mul_one, ← Finset.sum_mul, hw.2.1, one_mul] at h1
    exact_mod_cast h1.symm
  -- its partial Fourier transform
  have hft : ∀ x b, ft (f x) b = ∑ j, (w j : ℂ) * ((if (a j : ZMod q) + b = 0 then (q : ℂ) else 0) *
      ec ((a j : ZMod p) * x) + (if b - a j = 0 then (q : ℂ) else 0) * ec (-((a j : ZMod p) * x))) := by
    intro x b
    have h1 : ∀ y, (f x y : ℂ) = ∑ j, (w j : ℂ) * (u j x y + (starRingEnd ℂ) (u j x y)) := fun y => by
      have h2 := congrArg (fun t : ℝ => (t : ℂ)) (hf x y)
      simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_intCast] at h2
      rw [← h2]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Complex.add_conj]; push_cast; rfl
    unfold ft
    simp only [h1, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← sum_ec, ← sum_ec, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [u]
    rw [map_mul, conj_ec, conj_ec, add_mul, ec_add, sub_mul, sub_eq_add_neg, ec_add]
    ring
  let T : ZMod q → ℝ := fun b => ∑ j, w j * ((if (a j : ZMod q) + b = 0 then (q : ℝ) else 0) +
    if b - a j = 0 then (q : ℝ) else 0)
  have hT : ∀ b, ft (f 0) b = (T b : ℂ) := fun b => by
    rw [hft, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_zero, neg_zero, ec_zero, mul_one, mul_one, Complex.ofReal_mul, Complex.ofReal_add]
    congr 2 <;> split_ifs <;> simp
  have hF : Pos (f 0) := by
    refine ⟨hf0, fun y => ?_, ?_, fun b => ?_⟩
    · have h1 := hf 0 (-y)
      have h2 := hf 0 y
      have h3 : ∀ j, (u j 0 (-y)).re = (u j 0 y).re := fun j => by
        simp only [u, mul_zero, ec_zero, one_mul, mul_neg]
        exact cc_neg _
      simp only [h3] at h1
      exact_mod_cast h1.symm.trans h2
    · have h1 := hft 0 0
      rw [ft_zero] at h1
      have h2 : ∀ j, (0 : ZMod q) - a j ≠ 0 := fun j => by rw [zero_sub, neg_ne_zero]; exact haq j
      simp only [add_zero, haq, h2, ite_false, zero_mul, mul_zero, Finset.sum_const_zero] at h1
      exact_mod_cast h1
    · refine ⟨T b, Finset.sum_nonneg fun j _ => mul_nonneg (hw.1 j) ?_, hT b⟩
      split_ifs <;> positivity
  have hbound : ∀ x b, ‖ft (f x) b‖ ≤ T b := fun x b => by
    rw [hft]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw.1 j)]
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (hw.1 j)
    rw [norm_mul, norm_mul, norm_ec, norm_ec, mul_one, mul_one]
    refine add_le_add (le_of_eq ?_) (le_of_eq ?_) <;> split_ifs <;> simp
  obtain ⟨c', hc'0, hcc, hc'⟩ := hF.pair_of_ne_one (by omega) (hF.ne_one (by omega))
  -- a nonzero row
  obtain ⟨c, hc0, hc⟩ : ∃ c : ZMod p, c ≠ 0 ∧ f c 0 ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have h1 : ∑ x, (f x 0 : ℝ) = 0 := by
      simp only [← hf]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      have h2 : ∀ x, w j * (2 * (u j x 0).re) = w j * 2 * cc ((a j : ZMod p) * x) := fun x => by
        simp only [u, mul_zero, ec_zero, mul_one]; rw [mul_assoc]; rfl
      simp only [h2]
      rw [← Finset.mul_sum, sum_cc, ite_eq_right (hap j), mul_zero]
    rw [Finset.sum_eq_single_of_mem 0 (mem_univ _) fun x _ hx => by rw [hcon x hx, Int.cast_zero],
      hf0] at h1
    norm_num at h1
  have hle : ∀ y, |f c y| ≤ 1 := fun y => by
    have h1 : ∀ j, -1 < (u j c y).re ∧ (u j c y).re < 1 := fun j => by
      have hn : (u j c y).re ^ 2 + (u j c y).im ^ 2 = 1 := by
        have h2 := Complex.sq_norm (u j c y)
        rw [show ‖u j c y‖ = 1 by simp only [u]; rw [norm_mul, norm_ec, norm_ec, one_mul],
          Complex.normSq_apply] at h2
        linarith
      have hsq : u j c y ^ 2 ≠ 1 := fun h2 => by
        have h3 : (u j c y ^ 2) ^ q = 1 := by rw [h2, one_pow]
        have hpow : ∀ {m : ℕ} [NeZero m] (t : ZMod m) (k : ℕ), ec t ^ k = ec ((k : ZMod m) * t) :=
          fun {m} _ t k => by
            induction k with
            | zero => simp [ec_zero]
            | succ k ih => rw [pow_succ, ih, ← ec_add]; congr 1; push_cast; ring
        simp only [u] at h3
        rw [mul_pow, mul_pow, hpow, hpow, hpow, hpow, ZMod.natCast_self q, zero_mul, ec_zero, mul_one,
          ← ec_zero (q := p), ec_inj] at h3
        have h4 : (q : ZMod p) ≠ 0 := fun h' => hpq
          ((Nat.prime_dvd_prime_iff_eq hp hq).1 ((ZMod.natCast_eq_zero_iff _ _).1 h'))
        have h5 : ((2 : ℕ) : ZMod p) ≠ 0 := fun h' => hp2
          ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 ((ZMod.natCast_eq_zero_iff _ _).1 h'))
        exact mul_ne_zero h4 (mul_ne_zero h5 (mul_ne_zero (hap j) hc0)) h3
      have hre : (u j c y).re ^ 2 ≠ 1 := fun h2 => hsq (by
        have h3 : (u j c y).im = 0 := by nlinarith
        have h4 : u j c y = ((u j c y).re : ℂ) := Complex.ext rfl (by rw [h3, Complex.ofReal_im])
        rw [h4]; exact_mod_cast h2)
      have h5 : (u j c y).re ^ 2 < 1 := lt_of_le_of_ne (by nlinarith [sq_nonneg (u j c y).im]) hre
      constructor <;> nlinarith
    obtain ⟨j₀, hj₀⟩ : ∃ j, 0 < w j := by
      by_contra hcon
      push Not at hcon
      have := Finset.sum_nonpos fun j (_ : j ∈ univ) => hcon j
      rw [hw.2.1] at this
      norm_num at this
    have hup : ∑ j, w j * (2 * (u j c y).re) < ∑ j, w j * 2 := Finset.sum_lt_sum
      (fun j _ => mul_le_mul_of_nonneg_left (by linarith [(h1 j).2]) (hw.1 j))
      ⟨j₀, mem_univ _, mul_lt_mul_of_pos_left (by linarith [(h1 j₀).2]) hj₀⟩
    have hlo : ∑ j, w j * (-2) < ∑ j, w j * (2 * (u j c y).re) := Finset.sum_lt_sum
      (fun j _ => mul_le_mul_of_nonneg_left (by linarith [(h1 j).1]) (hw.1 j))
      ⟨j₀, mem_univ _, mul_lt_mul_of_pos_left (by linarith [(h1 j₀).1]) hj₀⟩
    rw [hf, ← Finset.sum_mul, hw.2.1] at hup hlo
    have h2 : f c y < 2 := by
      have : (f c y : ℝ) < 2 := by linarith
      exact_mod_cast this
    have h3 : -2 < f c y := by
      have : (-2 : ℝ) < f c y := by linarith
      exact_mod_cast this
    rw [abs_le]; omega
  -- rescale the second coordinate
  refine no_small hq7 (fun y => f c (c' * y)) (fun y => hle _) ⟨0, by simpa using hc⟩ fun b => ?_
  have h1 : ft (fun y => f c (c' * y)) b = ft (f c) (b * c'⁻¹) := by
    unfold ft
    rw [← Equiv.sum_comp (Equiv.mulLeft₀ c' hc'0) fun y => (f c y : ℂ) * ec (b * c'⁻¹ * y)]
    refine Finset.sum_congr rfl fun y _ => ?_
    change _ = (f c (c' * y) : ℂ) * ec (b * c'⁻¹ * (c' * y))
    rw [mul_assoc b, inv_mul_cancel_left₀ hc'0]
  have h2 : ft (f 0) (b * c'⁻¹) = ((2 - 2 * cc b : ℝ) : ℂ) := by
    have h4 : ∀ y, (f 0 y : ℂ) * ec (b * c'⁻¹ * y) = (if y = 0 then 2 else 0) -
        if y ∈ ({c', -c'} : Finset (ZMod q)) then ec (b * c'⁻¹ * y) else 0 := fun y => by
      rw [hc']
      by_cases hy : y = 0
      · subst hy
        have : (0 : ZMod q) ∉ ({c', -c'} : Finset (ZMod q)) := by
          simp [hc'0, eq_comm]
        simp [this, ec_zero]
      · by_cases hy2 : y ∈ ({c', -c'} : Finset (ZMod q)) <;> simp only [hy, hy2, ite_true, ite_false] <;>
          push_cast <;> ring
    unfold ft
    simp only [h4]
    rw [Finset.sum_sub_distrib, Finset.sum_ite_mem, univ_inter, Finset.sum_pair hcc]
    have h5 : b * c'⁻¹ * c' = b := inv_mul_cancel_right₀ hc'0 b
    have h6 : ec b + ec (-b) = ((2 * cc b : ℝ) : ℂ) := by rw [← conj_ec, Complex.add_conj, cc]
    rw [mul_neg, h5, h6]
    simp
  have h3 := hbound c (b * c'⁻¹)
  rw [hT, Complex.ofReal_inj] at h2
  rw [h2] at h3
  rw [h1]
  exact h3

end BukhGraphMultiplicity
