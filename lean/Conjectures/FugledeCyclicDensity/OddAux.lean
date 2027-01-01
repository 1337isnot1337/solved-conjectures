import Conjectures.FugledeCyclicDensity.Support
import Mathlib.RingTheory.Filtration
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-!
# Auxiliary analysis for odd primes

A bound for the partial Fourier matrix with repeated labels, the rigidity of families of Gram
matrices sharing their off-diagonal part, and the vanishing of an algebraic integer divisible
by every power of `p`.
-/

set_option linter.unusedSectionVars false

namespace FugledeCyclicDensity

open Finset

variable {p n h : ℕ} [hp : Fact p.Prime] [NeZero h]

lemma ofReal_norm_sq (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = star z * z := by
  rw [Complex.ofReal_pow]; exact (Complex.conj_mul' z).symm

lemma parseval (f : ZMod h → ℂ) :
    ∑ y : ZMod h, ‖∑ x, f x * ZMod.stdAddChar (x * y)‖ ^ 2 = h * ∑ x, ‖f x‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_sum]
  simp only [ofReal_norm_sq, star_sum, sum_mul_sum]
  rw [sum_comm]
  rw [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  have : ∀ x', ∑ y : ZMod h, star (f x * ZMod.stdAddChar (x * y)) *
      (f x' * ZMod.stdAddChar (x' * y)) = star (f x) * f x' * if x' - x = 0 then (h : ℂ) else 0 := by
    intro x'
    rw [← sum_char, mul_sum]
    refine sum_congr rfl fun y _ => ?_
    have h1 : star (ZMod.stdAddChar (x * y) : ℂ) = ZMod.stdAddChar (-(x * y)) :=
      (AddChar.map_neg_eq_conj _ _).symm
    rw [star_mul', h1, mul_mul_mul_comm, ← AddChar.map_add_eq_mul]
    congr 2; ring
  simp only [this, sub_eq_zero, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]
  simp; ring

/-- The bound for the Fourier matrix with repeated rows and columns. -/
lemma bessel (R C : Finset (G p n h)) {MR MC : ℕ}
    (hR : ∀ x, (R.filter fun a => a.2 = x).card ≤ MR)
    (hC : ∀ y, (C.filter fun c => c.2 = y).card ≤ MC) (f : G p n h → ℂ) :
    ∑ c ∈ C, ‖∑ a ∈ R, f a * E (0, a.2) c‖ ^ 2 ≤ MC * h * MR * ∑ a ∈ R, ‖f a‖ ^ 2 := by
  have h1 : ∀ c : G p n h, ∑ a ∈ R, f a * E (0, a.2) c =
      ∑ x, (∑ a ∈ R with a.2 = x, f a) * ZMod.stdAddChar (x * c.2) := by
    intro c
    rw [← sum_fiberwise R (fun a => a.2)]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun a ha => ?_
    rw [← (mem_filter.1 ha).2]; simp [E]
  simp only [h1]
  rw [← sum_fiberwise C (fun c => c.2)]
  calc _ ≤ ∑ y : ZMod h, (MC : ℝ) *
        ‖∑ x, (∑ a ∈ R with a.2 = x, f a) * ZMod.stdAddChar (x * y)‖ ^ 2 := by
        refine sum_le_sum fun y _ => ?_
        rw [sum_congr rfl (g := fun _ =>
          ‖∑ x, (∑ a ∈ R with a.2 = x, f a) * ZMod.stdAddChar (x * y)‖ ^ 2)
          fun c hc => by rw [(mem_filter.1 hc).2], sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hC y) (by positivity)
    _ = MC * h * ∑ x, ‖∑ a ∈ R with a.2 = x, f a‖ ^ 2 := by
        rw [← mul_sum, parseval, mul_assoc]
    _ ≤ MC * h * ∑ x, (MR * ∑ a ∈ R with a.2 = x, ‖f a‖ ^ 2) := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => ?_) (by positivity)
        calc _ ≤ (∑ a ∈ R with a.2 = x, ‖f a‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
          _ ≤ (R.filter fun a => a.2 = x).card * ∑ a ∈ R with a.2 = x, ‖f a‖ ^ 2 :=
              sq_sum_le_card_mul_sum_sq
          _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hR x)
              (sum_nonneg fun _ _ => by positivity)
    _ = _ := by rw [← mul_sum, sum_fiberwise]; ring

open Matrix in
lemma trace_gram {ι κ : Type*} [Fintype ι] [Fintype κ] (Y : Matrix κ ι ℂ) :
    (Yᴴ * Y).trace = ((∑ i, ∑ j, ‖Y j i‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.ofReal_sum, trace]
  refine sum_congr rfl fun i _ => ?_
  rw [Complex.ofReal_sum, diag_apply, mul_apply]
  exact sum_congr rfl fun j _ => (ofReal_norm_sq _).symm

open Matrix in
lemma trace_gram_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ] (Y : Matrix κ ι ℂ) :
    0 ≤ (Yᴴ * Y).trace.re := by
  rw [trace_gram, Complex.ofReal_re]; positivity

open Matrix in
lemma eq_zero_of_trace_gram {ι κ : Type*} [Fintype ι] [Fintype κ] {Y : Matrix κ ι ℂ}
    (H : (Yᴴ * Y).trace = 0) : Y = 0 := by
  rw [trace_gram, Complex.ofReal_eq_zero,
    sum_eq_zero_iff_of_nonneg fun _ _ => by positivity] at H
  ext j i
  have h1 := (sum_eq_zero_iff_of_nonneg fun _ _ => by positivity).1 (H i (mem_univ _)) j
    (mem_univ _)
  simpa using h1

open Matrix in
/-- Gram matrices `D t` with a common value of `m D t - D t ^ 2`, whose sum is `m` times a
projection and for which `m - D t` is injective, all coincide as soon as there are three. -/
lemma rigid {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : ℕ → Type*} [∀ t, Fintype (κ t)]
    {q : ℕ} (hq : 3 ≤ q) {m : ℝ} (hm : 0 < m) (M : ∀ t, Matrix ι (κ t) ℂ)
    (D : ℕ → Matrix ι ι ℂ) (hD : ∀ t, D t = M t * (M t)ᴴ)
    (hS : (∑ t ∈ range q, D t) * (∑ t ∈ range q, D t) = (m : ℂ) • ∑ t ∈ range q, D t)
    (hZ : ∀ t < q, ∀ t' < q, (m : ℂ) • D t - D t * D t = (m : ℂ) • D t' - D t' * D t')
    (hstr : ∀ t < q, ∀ V : Matrix ι ι ℂ, D t * V = (m : ℂ) • V → V = 0)
    {t t' : ℕ} (ht : t < q) (ht' : t' < q) : D t = D t' := by
  classical
  by_cases htt : t = t'
  · rw [htt]
  obtain ⟨u, hu, hut, hut'⟩ : ∃ u < q, u ≠ t ∧ u ≠ t' := by
    by_contra h1
    push Not at h1
    have a0 := h1 0 (by omega)
    have a1 := h1 1 (by omega)
    have a2 := h1 2 (by omega)
    omega
  have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hH : ∀ t, (D t)ᴴ = D t := fun t => by
    rw [hD, conjTranspose_mul, conjTranspose_conjTranspose]
  set S := ∑ t ∈ range q, D t with hSd
  have hSH : Sᴴ = S := by rw [hSd, conjTranspose_sum]; exact sum_congr rfl fun t _ => hH t
  set X := D t - D t' with hX
  have hXH : Xᴴ = X := by rw [hX, conjTranspose_sub, hH, hH]
  clear_value X
  -- the trace identity
  have hDt : ∀ t, (X * D t * X).trace = (((M t)ᴴ * X)ᴴ * ((M t)ᴴ * X)).trace := by
    intro t
    rw [conjTranspose_mul, conjTranspose_conjTranspose, hXH, hD]
    simp only [Matrix.mul_assoc]
  have hDpos : ∀ t, 0 ≤ (X * D t * X).trace.re := fun t => by rw [hDt]; exact trace_gram_nonneg _
  set L := (m : ℂ) • (1 : Matrix ι ι ℂ) - S with hL
  have hLL : Lᴴ * L = (m : ℂ) • L := by
    have h1 : Lᴴ = L := by
      rw [hL, conjTranspose_sub, hSH, conjTranspose_smul, conjTranspose_one]
      congr 2
      exact Complex.conj_ofReal m
    rw [h1, hL, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hS]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_sub]
    abel
  have hLpos : 0 ≤ (X * L * X).trace.re := by
    have h1 : ((L * X)ᴴ * (L * X)).trace = m * (X * L * X).trace := by
      rw [conjTranspose_mul, hXH, Matrix.mul_assoc, ← Matrix.mul_assoc Lᴴ, hLL, Matrix.smul_mul, Matrix.mul_smul,
        trace_smul, smul_eq_mul, Matrix.mul_assoc]
    have h2 := trace_gram_nonneg (L * X)
    rw [h1, Complex.re_ofReal_mul] at h2
    exact nonneg_of_mul_nonneg_right h2 hm
  have hmX : (m : ℂ) • X = D t * D t - D t' * D t' := by
    have := hZ t ht t' ht'
    rw [hX, smul_sub]
    rw [sub_eq_sub_iff_add_eq_add] at this ⊢
    rw [add_comm (D t * D t), this]
  have htr : (X * (D t + D t') * X).trace = m * (X * X).trace := by
    have h1 : m * (X * X).trace = (X * (D t * D t - D t' * D t')).trace := by
      rw [← hmX, Matrix.mul_smul, trace_smul, smul_eq_mul]
    have h2 : (X * (D t + D t') * X).trace = (X * (X * (D t + D t'))).trace := by
      rw [Matrix.trace_mul_comm]
    have h3 : (X * (D t + D t') * X).trace = (X * ((D t + D t') * X)).trace := by
      rw [Matrix.mul_assoc]
    have h4 : (X * (X * (D t + D t'))).trace + (X * ((D t + D t') * X)).trace =
        (X * (D t * D t - D t' * D t')).trace + (X * (D t * D t - D t' * D t')).trace := by
      rw [← trace_add, ← trace_add, ← Matrix.mul_add, ← Matrix.mul_add]
      congr 2
      rw [hX]; simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub]; abel
    rw [← h2, ← h3] at h4
    rw [h1]
    linear_combination h4 / 2
  have hsum : (X * L * X).trace + ∑ u ∈ ((range q).erase t).erase t', (X * D u * X).trace = 0 := by
    have h1 : S = D t + (D t' + ∑ u ∈ ((range q).erase t).erase t', D u) := by
      rw [hSd, ← add_sum_erase _ _ (mem_range.2 ht), ← add_sum_erase ((range q).erase t) _
        (mem_erase.2 ⟨fun h => htt h.symm, mem_range.2 ht'⟩)]
    have h2 : ∑ u ∈ ((range q).erase t).erase t', (X * D u * X).trace =
        (X * (S - (D t + D t')) * X).trace := by
      rw [h1, show D t + (D t' + ∑ u ∈ ((range q).erase t).erase t', D u) - (D t + D t') =
        ∑ u ∈ ((range q).erase t).erase t', D u by abel, Finset.mul_sum, Finset.sum_mul, trace_sum]
    rw [h2, ← trace_add, ← Matrix.add_mul, ← Matrix.mul_add, hL,
      show (m : ℂ) • (1 : Matrix ι ι ℂ) - S + (S - (D t + D t')) =
        (m : ℂ) • (1 : Matrix ι ι ℂ) - (D t + D t') by abel, Matrix.mul_sub, Matrix.sub_mul, trace_sub, htr,
      Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, trace_smul, smul_eq_mul, sub_self]
  have hu0 : (X * D u * X).trace = 0 := by
    have hmem : u ∈ ((range q).erase t).erase t' :=
      mem_erase.2 ⟨hut', mem_erase.2 ⟨hut, mem_range.2 hu⟩⟩
    have h1 := congrArg Complex.re hsum
    rw [Complex.add_re, Complex.re_sum, Complex.zero_re, ← add_sum_erase _ _ hmem] at h1
    have h2 : 0 ≤ ∑ u ∈ (((range q).erase t).erase t').erase u, (X * D u * X).trace.re :=
      sum_nonneg fun u _ => hDpos u
    have h3 : (X * D u * X).trace.re = 0 := by
      have := hDpos u; linarith
    rw [hDt, trace_gram, Complex.ofReal_re] at h3
    rw [hDt, trace_gram, h3, Complex.ofReal_zero]
  have hMu : (M u)ᴴ * X = 0 := by
    rw [hDt] at hu0
    exact eq_zero_of_trace_gram hu0
  have hDu : D u * X = 0 := by rw [hD, Matrix.mul_assoc, hMu, Matrix.mul_zero]
  have hkill : ∀ w < q, D w * X = 0 := by
    intro w hw
    refine hstr w hw _ ?_
    have h1 : ((m : ℂ) • D w - D w * D w) * X = 0 := by
      rw [hZ w hw u hu, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_assoc, hDu, smul_zero, Matrix.mul_zero,
        sub_zero]
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_assoc, sub_eq_zero] at h1
    exact h1.symm
  have hXX : Xᴴ * X = 0 := by
    rw [hXH]
    nth_rw 1 [hX]
    rw [Matrix.sub_mul, hkill t ht, hkill t' ht', sub_zero]
  have hX0 := eq_zero_of_trace_gram (Y := X) (by rw [hXX, trace_zero])
  exact sub_eq_zero.1 (hX.symm.trans hX0)

/-- An algebraic integer divisible by every power of `p` is zero. -/
lemma eq_zero_of_dvd_pow {z : ℂ} (H : ∀ l : ℕ, ∃ w : ℂ, IsIntegral ℤ w ∧ z = (p : ℂ) ^ l * w) :
    z = 0 := by
  obtain ⟨w0, hw0, h0⟩ := H 0
  rw [pow_zero, one_mul] at h0
  subst h0
  have hzQ : IsIntegral ℚ z := hw0.tower_top
  let K := IntermediateField.adjoin ℚ {z}
  have : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional hzQ
  have : NumberField K := { }
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hzK : z ∈ K := IntermediateField.mem_adjoin_simple_self ℚ z
  have hint : ∀ {y : ℂ} (hy : y ∈ K), IsIntegral ℤ y → IsIntegral ℤ (⟨y, hy⟩ : K) := by
    intro y hy h1
    exact (isIntegral_algebraMap_iff (A := K) (B := ℂ) (x := ⟨y, hy⟩)).1 h1
  let ζ : NumberField.RingOfIntegers K := ⟨⟨z, hzK⟩, hint hzK hw0⟩
  let φ : NumberField.RingOfIntegers K →+* ℂ :=
    (algebraMap K ℂ).comp (algebraMap (NumberField.RingOfIntegers K) K)
  have hφz : φ ζ = z := rfl
  have hφi : Function.Injective φ :=
    (algebraMap K ℂ).injective.comp NumberField.RingOfIntegers.coe_injective
  have h1 : ζ ∈ (⨅ l : ℕ, Ideal.span {(p : NumberField.RingOfIntegers K)} ^ l : Ideal _) := by
    rw [Submodule.mem_iInf]
    intro l
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    obtain ⟨w, hw, h2⟩ := H l
    have hwK : w ∈ K := by
      have : w = z * ((p : ℂ) ^ l)⁻¹ := by
        rw [h2]; field_simp
      rw [this]
      exact K.mul_mem hzK (K.inv_mem (K.pow_mem (natCast_mem K p) l))
    obtain ⟨y, hy⟩ : ∃ y, φ y = w := ⟨⟨⟨w, hwK⟩, hint hwK hw⟩, rfl⟩
    refine ⟨y, hφi ?_⟩
    rw [hφz, map_mul, map_pow, map_natCast, hy]
    exact h2
  rw [Ideal.iInf_pow_eq_bot_of_isDomain] at h1
  · rw [← hφz, (Submodule.mem_bot _).1 h1, map_zero]
  · rw [Ne, Ideal.span_singleton_eq_top]
    intro hu
    have h3 : IsIntegral ℤ ((p : ℂ)⁻¹) := by
      obtain ⟨y, hy⟩ := hu.exists_right_inv
      have h5 : (p : ℂ) * φ y = 1 := by rw [← map_natCast φ, ← map_mul, hy, map_one]
      rw [inv_eq_of_mul_eq_one_right h5]
      exact (NumberField.RingOfIntegers.isIntegral_coe y).map (algebraMap K ℂ).toIntAlgHom
    have h6 : Dv p ((1 : ℤ) : ℂ) := ⟨_, h3, by rw [Int.cast_one, mul_inv_cancel₀ hp0]⟩
    have h7 := Int.le_of_dvd one_pos (Dv.int_iff.1 h6)
    have := hp.out.one_lt
    omega

end FugledeCyclicDensity
