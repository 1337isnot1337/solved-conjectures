import Mathlib.NumberTheory.Harmonic.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Multiplicative gaps in the indices with a full harmonic denominator

Formalization of `results/shiu-harmonic-denominators/PROOF.md`.

Write `H_n = harmonic n` and `L_n = lcmUpTo n = lcm(1, …, n)`.

* `den_lt_lcmUpTo_of_witness`: the prime-witness lemma.
* `kronecker`: Kronecker's simultaneous approximation theorem (continuous form), proved here
  by Bohr's mean-value argument.
* `fresh_of_emsalem`: the fresh-frequency lemma, derived from Emsalem's hyperplane bound
  `EmsalemHyperplaneBound` (a published transcendence theorem, taken as an explicit hypothesis).
* `gap_theorem`, `harmonic_den_gap`: the gap theorem and the main result.
* `not_shiuConjecture`, `not_shiuConjectureEventually`: Shiu's two bounds cannot both hold.

The only hypothesis of the main theorems is `EmsalemHyperplaneBound`.
-/

namespace ShiuHarmonicDenominators

open Finset

/-- `lcmUpTo n = lcm(1, …, n)`. -/
def lcmUpTo (n : ℕ) : ℕ := (Finset.Icc 1 n).lcm id

/-- `PDiv p q`: the rational `q` lies in `p ℤ_(p)`. -/
def PDiv (p : ℕ) (q : ℚ) : Prop := ∃ a b : ℤ, ¬ (p : ℤ) ∣ b ∧ q = (p : ℚ) * a / b

lemma ne_zero_of_not_dvd {p : ℕ} {b : ℤ} (h : ¬ (p : ℤ) ∣ b) : (b : ℚ) ≠ 0 := by
  intro hb; apply h; rw [Int.cast_eq_zero.mp hb]; exact dvd_zero _

lemma PDiv.zero {p : ℕ} (hp : p.Prime) : PDiv p 0 :=
  ⟨0, 1, fun h => hp.not_dvd_one (by exact_mod_cast h), by simp⟩

lemma PDiv.add {p : ℕ} (hp : p.Prime) {q r : ℚ} (hq : PDiv p q) (hr : PDiv p r) :
    PDiv p (q + r) := by
  obtain ⟨a, b, hb, rfl⟩ := hq
  obtain ⟨c, d, hd, rfl⟩ := hr
  have hpi : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  refine ⟨a * d + c * b, b * d, fun h => (hpi.dvd_or_dvd h).elim hb hd, ?_⟩
  have := ne_zero_of_not_dvd hb
  have := ne_zero_of_not_dvd hd
  push_cast
  field_simp

lemma PDiv.sum {p : ℕ} (hp : p.Prime) {ι : Type*} (s : Finset ι) (f : ι → ℚ)
    (h : ∀ i ∈ s, PDiv p (f i)) : PDiv p (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using PDiv.zero hp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (mem_insert_self a s)).add hp (ih fun i hi => h i (mem_insert_of_mem hi))

lemma PDiv.of_two_mul {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {q : ℚ} (h : PDiv p (2 * q)) :
    PDiv p q := by
  obtain ⟨a, b, hb, hq⟩ := h
  have hpi : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  refine ⟨a, 2 * b, fun h => (hpi.dvd_or_dvd h).elim ?_ hb, ?_⟩
  · intro h2
    have : p ∣ 2 := by exact_mod_cast h2
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this)
  · have := ne_zero_of_not_dvd hb
    push_cast
    rw [eq_div_iff (by positivity)] at hq ⊢
    linear_combination hq

/-- Splitting `q * H_n` into the multiples of `q` and the rest. -/
lemma mul_harmonic (q : ℕ) (hq : 0 < q) (n : ℕ) :
    (q : ℚ) * harmonic n = harmonic (n / q) +
      ∑ i ∈ range n, (if q ∣ (i + 1) then 0 else (q : ℚ) / (i + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [harmonic_succ, mul_add, ih, Finset.sum_range_succ, Nat.succ_div]
    by_cases hd : q ∣ n + 1
    · obtain ⟨c, hc⟩ := hd
      have hd' : q ∣ n + 1 := ⟨c, hc⟩
      have hn : n / q + 1 = c := by
        have h1 := Nat.succ_div (a := n) (b := q)
        simp only [hd', ↓reduceIte] at h1
        have : (n + 1) / q = c := by rw [hc]; exact Nat.mul_div_cancel_left c hq
        omega
      simp only [hd', ↓reduceIte, add_zero]
      rw [hn, ← hn, harmonic_succ, hn]
      have hcq : ((n : ℚ) + 1) = (q : ℚ) * c := by exact_mod_cast hc
      have hc0 : (c : ℚ) ≠ 0 := by
        rintro h0; rw [h0, mul_zero] at hcq; linarith [(n.cast_nonneg : (0:ℚ) ≤ n)]
      have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne'
      push_cast
      rw [hcq]; field_simp; ring
    · simp only [hd, ↓reduceIte, add_zero]
      push_cast; ring

lemma pdiv_term {p : ℕ} (hp : p.Prime) {m : ℕ} {i : ℕ} (hi : i ≠ 0) (h : ¬ p ^ m ∣ i) :
    PDiv p (((p ^ m : ℕ) : ℚ) / (i : ℚ)) := by
  obtain ⟨e, c, hc, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hi p hp.one_lt.ne'
  have hem : e < m := by
    by_contra hle
    exact h (Dvd.dvd.mul_right (pow_dvd_pow p (not_lt.mp hle)) c)
  refine ⟨(p : ℤ) ^ (m - 1 - e), c, fun h' => hc (by exact_mod_cast h'), ?_⟩
  have hc0 : (c : ℚ) ≠ 0 := by
    intro h0; apply hc; rw [Nat.cast_eq_zero.mp h0]; exact dvd_zero _
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hm : m = 1 + (m - 1 - e) + e := by omega
  push_cast
  rw [hm, pow_add, pow_add]
  have h3 : 1 + (m - 1 - e) + e - 1 - e = m - 1 - e := by omega
  rw [div_eq_div_iff (by positivity) hc0]
  have : (1 + (1 + (m - 1 - e) + e - 1 - e)) = 1 + (m - 1 - e) := by omega
  simp only [h3, pow_one]
  ring

lemma pdiv_pow_mul_harmonic {p : ℕ} (hp : p.Prime) (m n : ℕ)
    (h : PDiv p (harmonic (n / p ^ m))) : PDiv p (((p ^ m : ℕ) : ℚ) * harmonic n) := by
  rw [mul_harmonic (p ^ m) (pow_pos hp.pos m) n]
  refine h.add hp (PDiv.sum hp _ _ fun i _ => ?_)
  split_ifs with hd
  · exact PDiv.zero hp
  · have := pdiv_term hp (Nat.succ_ne_zero i) hd
    push_cast at this ⊢
    exact this

lemma not_dvd_den_of_pdiv {p : ℕ} (hp : p.Prime) {m : ℕ} (hm : 1 ≤ m) {x : ℚ}
    (h : PDiv p (((p ^ m : ℕ) : ℚ) * x)) : ¬ p ^ m ∣ x.den := by
  obtain ⟨a, b, hb, hx⟩ := h
  have hb0 := ne_zero_of_not_dvd hb
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hx' : x = (a : ℚ) / ((((p : ℤ) ^ (m - 1) * b : ℤ)) : ℚ) := by
    have hm' : m = (m - 1) + 1 := by omega
    push_cast at hx ⊢
    rw [hm', pow_succ] at hx
    field_simp
    field_simp at hx
    linear_combination hx
  have hden : ((x.den : ℕ) : ℤ) ∣ (p : ℤ) ^ (m - 1) * b := by
    have := Rat.den_dvd a ((p : ℤ) ^ (m - 1) * b)
    rwa [Rat.divInt_eq_div, ← hx'] at this
  intro hdvd
  have h1 : ((p : ℤ) ^ (m - 1)) * p ∣ (p : ℤ) ^ (m - 1) * b := by
    have : ((p ^ m : ℕ) : ℤ) ∣ ((x.den : ℕ) : ℤ) := by exact_mod_cast hdvd
    refine dvd_trans ?_ (dvd_trans this hden)
    push_cast
    rw [← pow_succ]
    have : m - 1 + 1 = m := by omega
    rw [this]
  have hpm : ((p : ℤ) ^ (m - 1)) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
  exact hb ((mul_dvd_mul_iff_left hpm).mp h1)

lemma lcmUpTo_ne_zero (n : ℕ) : lcmUpTo n ≠ 0 := by
  unfold lcmUpTo
  rw [Ne, Finset.lcm_eq_zero_iff]
  simp

lemma dvd_lcmUpTo {n d : ℕ} (h1 : 1 ≤ d) (h2 : d ≤ n) : d ∣ lcmUpTo n :=
  Finset.dvd_lcm (s := Finset.Icc 1 n) (f := id) (Finset.mem_Icc.mpr ⟨h1, h2⟩)

lemma harmonic_eq_range (n : ℕ) : harmonic n = ∑ i ∈ range n, 1 / ((i : ℚ) + 1) := by
  unfold harmonic; push_cast; simp [one_div]

lemma den_dvd_lcmUpTo (n : ℕ) : (harmonic n).den ∣ lcmUpTo n := by
  set L := lcmUpTo n
  set N : ℕ := ∑ i ∈ range n, L / (i + 1) with hN
  have hL : (L : ℚ) ≠ 0 := by exact_mod_cast lcmUpTo_ne_zero n
  have key : harmonic n = (N : ℚ) / (L : ℚ) := by
    rw [eq_div_iff hL, harmonic_eq_range, Finset.sum_mul, hN, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hd : (i + 1) ∣ L := dvd_lcmUpTo (by omega) (by simp at hi; omega)
    rw [Nat.cast_div hd (by positivity)]
    push_cast
    field_simp
  have := Rat.den_dvd (N : ℤ) (L : ℤ)
  rw [Rat.divInt_eq_div] at this
  simp only [Int.cast_natCast] at this
  rw [← key] at this
  exact_mod_cast this

/-- The prime-witness lemma: a prime divisor of the numerator of `H_k` cancels from the
denominator of `H_n` throughout the cell `[k p^m, (k+1) p^m)`. -/
theorem den_lt_lcmUpTo_of_witness {n p m k : ℕ} (hp : p.Prime) (hm : 1 ≤ m) (hk : 1 ≤ k)
    (hpk : PDiv p (harmonic k)) (h1 : k * p ^ m ≤ n) (h2 : n < (k + 1) * p ^ m) :
    (harmonic n).den < lcmUpTo n := by
  have hdiv : n / p ^ m = k := Nat.div_eq_of_lt_le h1 h2
  have hpd : PDiv p (((p ^ m : ℕ) : ℚ) * harmonic n) :=
    pdiv_pow_mul_harmonic hp m n (by rw [hdiv]; exact hpk)
  have hnd := not_dvd_den_of_pdiv hp hm hpd
  have hpL : p ^ m ∣ lcmUpTo n :=
    dvd_lcmUpTo (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hp.ne_zero))
      (le_trans (Nat.le_mul_of_pos_left _ hk) h1)
  have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero (lcmUpTo_ne_zero n)) (den_dvd_lcmUpTo n)
  refine lt_of_le_of_ne hle fun heq => hnd ?_
  rw [heq]; exact hpL

lemma pdiv_harmonic_pred {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : PDiv p (harmonic (p - 1)) := by
  apply PDiv.of_two_mul hp hp2
  have hrefl : ∑ i ∈ range (p - 1), 1 / ((i : ℚ) + 1) =
      ∑ i ∈ range (p - 1), 1 / (((p - 1 - i : ℕ) : ℚ)) := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp at hi
    congr 1
    have : p - 1 - 1 - i + 1 = p - 1 - i := by omega
    exact_mod_cast this
  have h2 : 2 * harmonic (p - 1) =
      ∑ i ∈ range (p - 1), (p : ℚ) * 1 / (((i + 1) * (p - 1 - i) : ℕ) : ℚ) := by
    have e1 := harmonic_eq_range (p - 1)
    have e2 := e1.trans hrefl
    rw [two_mul]
    nth_rewrite 1 [e1]
    rw [e2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp at hi
    have hpi : ((p - 1 - i : ℕ) : ℚ) = (p : ℚ) - 1 - i := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
    have h0 : (p : ℚ) - 1 - i ≠ 0 := by
      rw [← hpi]; exact_mod_cast (show p - 1 - i ≠ 0 by omega)
    push_cast
    rw [hpi]
    field_simp
    ring
  rw [h2]
  refine PDiv.sum hp _ _ fun i hi => ?_
  simp at hi
  have hpi : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  refine ⟨1, ((i + 1) * (p - 1 - i) : ℕ), ?_, by push_cast; ring⟩
  push_cast
  intro hd
  rcases hpi.dvd_or_dvd hd with h | h
  · have : p ∣ i + 1 := by exact_mod_cast h
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) this
  · have : p ∣ p - 1 - i := by exact_mod_cast h
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) this

lemma one_lt_harmonic {k : ℕ} (hk : 2 ≤ k) : 1 < harmonic k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num [harmonic_succ]
  | succ k _ ih =>
    rw [harmonic_succ]
    have : (0 : ℚ) < (↑(k + 1))⁻¹ := by positivity
    linarith

lemma exists_pdiv_harmonic {k : ℕ} (hk : 2 ≤ k) : ∃ p, p.Prime ∧ PDiv p (harmonic k) := by
  set q := harmonic k
  have hq : 1 < q := one_lt_harmonic hk
  have hden : (0 : ℚ) < q.den := by exact_mod_cast q.den_pos
  have hnum : (q.den : ℤ) < q.num := by
    have h := Rat.num_div_den q
    rw [← h, lt_div_iff₀ hden, one_mul] at hq
    exact_mod_cast hq
  have hne : q.num.natAbs ≠ 1 := by
    have := q.den_pos; omega
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
  have hpz : (p : ℤ) ∣ q.num := Int.natCast_dvd.mpr hpd
  obtain ⟨a, ha⟩ := hpz
  refine ⟨p, hp, a, q.den, ?_, ?_⟩
  · intro h
    have h' : p ∣ q.den := by exact_mod_cast h
    exact hp.one_lt.ne' (Nat.Coprime.eq_one_of_dvd (Nat.Coprime.coprime_dvd_left hpd q.reduced) h')
  · nth_rewrite 1 [← Rat.num_div_den q]
    rw [ha]; push_cast; ring

/-! ## Kronecker's theorem (continuous form), proved via Bohr's mean-value argument -/

/-- Kronecker's simultaneous approximation theorem, continuous form. -/
def KroneckerContinuous : Prop :=
  ∀ (ι : Type) [Fintype ι] (ω θ : ι → ℝ), LinearIndependent ℚ ω →
    ∀ ε : ℝ, 0 < ε → ∀ T : ℝ, ∃ t : ℝ, T ≤ t ∧ ∀ i, ∃ z : ℤ, |t * ω i - θ i - z| < ε

section Kronecker

open Complex in
/-- `ex x = exp(2 π i x)`. -/
noncomputable def ex (x : ℝ) : ℂ := Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)

lemma ex_add (x y : ℝ) : ex (x + y) = ex x * ex y := by
  unfold ex; rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma ex_zero : ex 0 = 1 := by simp [ex]

lemma norm_ex (x : ℝ) : ‖ex x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma ex_re (x : ℝ) : (ex x).re = Real.cos (2 * Real.pi * x) := Complex.exp_ofReal_mul_I_re _

lemma ex_im (x : ℝ) : (ex x).im = Real.sin (2 * Real.pi * x) := Complex.exp_ofReal_mul_I_im _

lemma conj_ex (x : ℝ) : (starRingEnd ℂ) (ex x) = ex (-x) := by
  unfold ex
  rw [← Complex.exp_conj]
  congr 1
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast; ring

lemma ex_nat_mul (l : ℕ) (x : ℝ) : ex (l * x) = ex x ^ l := by
  induction l with
  | zero => simp [ex_zero]
  | succ l ih => rw [pow_succ, ← ih, ← ex_add]; congr 1; push_cast; ring

lemma ex_sum {α : Type*} (s : Finset α) (g : α → ℝ) : ex (∑ a ∈ s, g a) = ∏ a ∈ s, ex (g a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ex_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, ex_add, ih]

lemma ex_ne_one {x : ℝ} (h0 : x ≠ 0) (h1 : |x| < 1) : ex x ≠ 1 := by
  intro h
  have hre := congrArg Complex.re h
  rw [ex_re, Complex.one_re] at hre
  obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).mp hre
  have hx : x = n := by
    have := Real.pi_pos
    nlinarith
  rw [hx] at h1 h0
  have : n = 0 := by
    have : |n| < 1 := by exact_mod_cast h1
    exact Int.abs_lt_one_iff.mp this
  exact h0 (by simp [this])

lemma norm_one_add_ex_sq (x : ℝ) : ‖1 + ex x‖ ^ 2 = 2 + 2 * Real.cos (2 * Real.pi * x) := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, ex_re, ex_im]
  nlinarith [Real.sin_sq_add_cos_sq (2 * Real.pi * x)]

lemma cos_le_of_far {ε x : ℝ} (hε : 0 ≤ ε) (h : ∀ z : ℤ, ε ≤ |x - z|) :
    Real.cos (2 * Real.pi * x) ≤ Real.cos (2 * Real.pi * ε) := by
  set y := x - round x
  have hy1 : |y| ≤ 1 / 2 := abs_sub_round x
  have hy2 : ε ≤ |y| := h (round x)
  have hpi := Real.pi_pos
  have e1 : Real.cos (2 * Real.pi * x) = Real.cos (2 * Real.pi * |y|) := by
    have : 2 * Real.pi * x = 2 * Real.pi * y + (round x : ℤ) * (2 * Real.pi) := by
      simp only [y]; ring
    rw [this, Real.cos_add_int_mul_two_pi, ← Real.cos_abs (2 * Real.pi * y), abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
  rw [e1]
  apply Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith) (by nlinarith)

/-- Cauchy–Schwarz for fibres of a map between finite types. -/
lemma card_sq_le_card_mul_coincidences {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (g : α → β) :
    ((Fintype.card α : ℝ)) ^ 2 ≤
      (Fintype.card β : ℝ) * ∑ a, ∑ a', (if g a = g a' then (1 : ℝ) else 0) := by
  classical
  set N : β → ℝ := fun b => ((Finset.univ.filter (fun a => g a = b)).card : ℝ) with hN
  have h1 : (Fintype.card α : ℝ) = ∑ b, N b := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := g) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    push_cast; rfl
  have h2 : ∑ a, ∑ a', (if g a = g a' then (1 : ℝ) else 0) = ∑ b, N b ^ 2 := by
    have h3 : ∀ a, ∑ a', (if g a = g a' then (1 : ℝ) else 0) = N (g a) := by
      intro a
      rw [Finset.sum_boole]
      simp only [hN]
      congr 2
      ext a'; simp [eq_comm]
    simp_rw [h3]
    rw [← Finset.sum_fiberwise Finset.univ g (fun a => N (g a))]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_congr rfl (g := fun _ => N b) (fun a ha => by
      rw [(Finset.mem_filter.mp ha).2])]
    rw [Finset.sum_const, nsmul_eq_mul, sq]
  rw [h1, h2]
  have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset β)) (f := N)
  simpa [Finset.card_univ] using this

section Bohr

variable {ι : Type} [Fintype ι] (ω θ : ι → ℝ)

/-- Frequencies extended by a zero frequency at `none`. -/
def ωo (o : Option ι) : ℝ := o.elim 0 ω

lemma ωo_eq [DecidableEq ι] (o : Option ι) :
    ωo ω o = ∑ j, (if o = some j then ω j else 0) := by
  cases o with
  | none => simp [ωo]
  | some i => simp [ωo]

/-- `Λ w = ∑ₗ ω_{w l}` for a word `w`. -/
def Lam {k : ℕ} (w : Fin k → Option ι) : ℝ := ∑ l, ωo ω (w l)

/-- Letter counts of a word. -/
def cnt [DecidableEq ι] {k : ℕ} (w : Fin k → Option ι) (j : ι) : Fin (k + 1) :=
  ⟨(Finset.univ.filter (fun l => w l = some j)).card,
    Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (by simp))⟩

lemma Lam_eq [DecidableEq ι] {k : ℕ} (w : Fin k → Option ι) :
    Lam ω w = ∑ j, ((cnt w j : ℕ) : ℝ) * ω j := by
  unfold Lam
  simp_rw [ωo_eq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_filter]
  simp [cnt]

lemma Lam_ne_of_cnt_ne [DecidableEq ι] (hind : LinearIndependent ℚ ω) {k : ℕ}
    {w w' : Fin k → Option ι} (h : cnt w ≠ cnt w') : Lam ω w ≠ Lam ω w' := by
  intro hL
  apply h
  have key := Fintype.linearIndependent_iff.mp hind
    (fun j => ((cnt w j : ℕ) : ℚ) - ((cnt w' j : ℕ) : ℚ)) (by
      rw [Lam_eq, Lam_eq] at hL
      simp only [Rat.smul_def]
      push_cast
      simp only [sub_mul, Finset.sum_sub_distrib]
      linarith)
  funext j
  have := key j
  apply Fin.ext
  exact_mod_cast sub_eq_zero.mp this

end Bohr

/-- Bohr's mean-value argument: the bad event cannot persist for all large `t`. -/
theorem kronecker_aux {ι : Type} [Fintype ι] (ω θ : ι → ℝ) (hind : LinearIndependent ℚ ω)
    {ε : ℝ} (hε : 0 < ε) (hε4 : ε ≤ 1 / 4) (T : ℝ)
    (hbad : ∀ t, T ≤ t → ∃ i, ∀ z : ℤ, ε ≤ |t * ω i - θ i - z|) : False := by
  classical
  obtain ⟨i0, -⟩ := hbad T le_rfl
  set n := Fintype.card ι with hn
  have hn1 : 1 ≤ n := Fintype.card_pos_iff.mpr ⟨i0⟩
  have hpi := Real.pi_pos
  set c := Real.cos (2 * Real.pi * ε) with hc
  have hc1 : c < 1 := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) (by nlinarith)
      (by positivity : (0 : ℝ) < 2 * Real.pi * ε)
    simpa using this
  set β := Real.sqrt (2 + 2 * c) with hβ
  have hβ2 : β < 2 := by
    rw [hβ, Real.sqrt_lt' (by norm_num)]; linarith
  set M : ℝ := max ((n : ℝ) - 1 + β) 1 with hM
  have hMlt : M < n + 1 := by
    rw [hM, max_lt_iff]; constructor
    · linarith
    · have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
      linarith
  have hM1 : 1 ≤ M := le_max_right _ _
  -- the function f
  let z : ℝ → Option ι → ℂ := fun t o => ex (t * ωo ω o - ωo θ o)
  let f : ℝ → ℂ := fun t => ∑ o, z t o
  have hF1 : ∀ t, T ≤ t → ‖f t‖ ≤ M := by
    intro t ht
    obtain ⟨i, hi⟩ := hbad t ht
    have hz0 : z t none = 1 := by simp [z, ωo, ex_zero]
    have hfi : f t = (1 + z t (some i)) + ∑ j ∈ Finset.univ.erase i, z t (some j) := by
      simp only [f]
      rw [Fintype.sum_option, hz0, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), add_assoc]
    have hb : ‖1 + z t (some i)‖ ≤ β := by
      have hsq : ‖1 + z t (some i)‖ ^ 2 ≤ 2 + 2 * c := by
        have := norm_one_add_ex_sq (t * ω i - θ i)
        simp only [z, ωo, Option.elim] at this ⊢
        rw [this]
        have := cos_le_of_far hε.le hi
        linarith
      rw [← Real.sqrt_sq (norm_nonneg (1 + z t (some i)))]
      exact Real.sqrt_le_sqrt hsq
    have hrest : ‖∑ j ∈ Finset.univ.erase i, z t (some j)‖ ≤ (n : ℝ) - 1 := by
      refine (norm_sum_le _ _).trans ?_
      simp only [z, norm_ex, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, nsmul_eq_mul, mul_one]
      rw [← hn, Nat.cast_sub hn1]; simp
    rw [hfi]
    refine (norm_add_le _ _).trans ?_
    calc ‖1 + z t (some i)‖ + ‖∑ j ∈ Finset.univ.erase i, z t (some j)‖
        ≤ β + ((n : ℝ) - 1) := add_le_add hb hrest
      _ ≤ M := by rw [hM]; exact le_trans (by linarith) (le_max_left _ _)
  -- choose k
  set r : ℝ := (((n : ℝ) + 1) / M) ^ 2 with hr
  have hr1 : 1 < r := by
    rw [hr]
    have : 1 < ((n : ℝ) + 1) / M := by rw [one_lt_div (by linarith)]; exact hMlt
    nlinarith
  obtain ⟨k, hk⟩ : ∃ k : ℕ, ((k : ℝ) + 1) ^ n < r ^ k := by
    have ht := tendsto_pow_const_div_const_pow_of_one_lt n hr1
    have hev := (ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / r by positivity)))
    obtain ⟨K0, hK0⟩ := Filter.eventually_atTop.mp hev
    refine ⟨K0, ?_⟩
    have h := hK0 (K0 + 1) (by omega)
    have hrpos : 0 < r := by linarith
    rw [div_lt_div_iff₀ (by positivity) hrpos, one_mul] at h
    push_cast at h
    rw [pow_succ] at h
    nlinarith [pow_pos hrpos K0]
  -- words
  let Λ : (Fin k → Option ι) → ℝ := fun w => Lam ω w
  let Φ : (Fin k → Option ι) → ℝ := fun w => Lam θ w
  let u : (Fin k → Option ι) → ℝ → ℂ := fun w t => ex (t * Λ w - Φ w)
  have hF2 : ∀ t, f t ^ k = ∑ w, u w t := by
    intro t
    simp only [f]
    rw [Finset.sum_pow', Fintype.piFinset_univ]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [u, z, Λ, Φ, Lam]
    rw [← ex_sum]
    congr 1
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hcntEq : ∀ w w' : Fin k → Option ι, cnt w = cnt w' → Λ w = Λ w' ∧ Φ w = Φ w' := by
    intro w w' h
    constructor <;> simp only [Λ, Φ, Lam_eq, h]
  set S0 : ℝ := ∑ w : Fin k → Option ι, ∑ w' : Fin k → Option ι, |Λ w - Λ w'| with hS0
  have hS0nn : 0 ≤ S0 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  set h : ℝ := 1 / (1 + S0) with hh
  have hhpos : 0 < h := by positivity
  have hsmall : ∀ w w', |h * (Λ w - Λ w')| < 1 := by
    intro w w'
    have hle : |Λ w - Λ w'| ≤ S0 := by
      have h1 : |Λ w - Λ w'| ≤ ∑ w'', |Λ w - Λ w''| :=
        Finset.single_le_sum (f := fun w'' => |Λ w - Λ w''|) (fun _ _ => abs_nonneg _)
          (Finset.mem_univ w')
      have h2 : ∑ w'', |Λ w - Λ w''| ≤ S0 :=
        Finset.single_le_sum (f := fun w => ∑ w'', |Λ w - Λ w''|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ w)
      linarith
    rw [abs_mul, abs_of_pos hhpos, hh, one_div, inv_mul_lt_iff₀ (by positivity)]
    linarith
  let rr : (Fin k → Option ι) → (Fin k → Option ι) → ℂ := fun w w' => ex (h * (Λ w - Λ w'))
  have hrr : ∀ w w', cnt w ≠ cnt w' → rr w w' ≠ 1 := by
    intro w w' hne
    apply ex_ne_one _ (hsmall w w')
    exact mul_ne_zero hhpos.ne' (sub_ne_zero.mpr (Lam_ne_of_cnt_ne ω hind hne))
  set B : ℝ := ∑ w, ∑ w', (if cnt w = cnt w' then 0 else 2 / ‖rr w w' - 1‖) with hB
  set E : ℝ := ∑ w : Fin k → Option ι, ∑ w' : Fin k → Option ι,
    (if cnt w = cnt w' then (1 : ℝ) else 0) with hE
  have hF6 : (((n : ℝ) + 1) ^ k) ^ 2 ≤ ((k : ℝ) + 1) ^ n * E := by
    have := card_sq_le_card_mul_coincidences (α := Fin k → Option ι) (β := ι → Fin (k + 1))
      (fun w => cnt w)
    simp only [Fintype.card_fun, Fintype.card_option, Fintype.card_fin] at this
    push_cast at this
    convert this using 2
  have hsqre : ∀ P : ℂ, ‖P‖ ^ 2 = (P * (starRingEnd ℂ) P).re := fun P => by
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]
  have hexp : ∀ t, ‖f t‖ ^ (2 * k) = ∑ w, ∑ w', (u w t * (starRingEnd ℂ) (u w' t)).re := by
    intro t
    rw [pow_mul', ← norm_pow, hF2 t, hsqre, map_sum, Finset.sum_mul_sum, Complex.re_sum]
    simp_rw [Complex.re_sum]
  have hpair : ∀ S : ℕ, ∀ w w', (S : ℝ) * (if cnt w = cnt w' then 1 else 0) -
      (if cnt w = cnt w' then 0 else 2 / ‖rr w w' - 1‖) ≤
      ∑ l ∈ Finset.range S, (u w (T + l * h) * (starRingEnd ℂ) (u w' (T + l * h))).re := by
    intro S w w'
    have hprod : ∀ t, u w t * (starRingEnd ℂ) (u w' t) =
        ex (t * (Λ w - Λ w') - (Φ w - Φ w')) := by
      intro t; simp only [u]; rw [conj_ex, ← ex_add]; congr 1; ring
    by_cases heq : cnt w = cnt w'
    · obtain ⟨h1, h2⟩ := hcntEq w w' heq
      simp only [heq, ↓reduceIte, mul_one, sub_zero, hprod, h1, h2, sub_self, mul_zero,
        ex_zero, Complex.one_re, Finset.sum_const, Finset.card_range, nsmul_eq_mul, le_refl]
    · simp only [heq, ↓reduceIte, mul_zero, zero_sub]
      have hgeo : ∑ l ∈ Finset.range S, (u w (T + l * h) * (starRingEnd ℂ) (u w' (T + l * h))) =
          ex (T * (Λ w - Λ w') - (Φ w - Φ w')) * ∑ l ∈ Finset.range S, rr w w' ^ l := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => ?_
        rw [hprod]
        show _ = _ * (ex (h * (Λ w - Λ w'))) ^ l
        rw [← ex_nat_mul, ← ex_add]; congr 1; ring
      rw [← Complex.re_sum, hgeo]
      have hnorm : ‖ex (T * (Λ w - Λ w') - (Φ w - Φ w')) * ∑ l ∈ Finset.range S, rr w w' ^ l‖
          ≤ 2 / ‖rr w w' - 1‖ := by
        rw [norm_mul, norm_ex, one_mul, geom_sum_eq (hrr w w' heq), norm_div]
        gcongr
        calc ‖rr w w' ^ S - 1‖ ≤ ‖rr w w' ^ S‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
          _ = 2 := by rw [norm_pow]; simp only [rr, norm_ex, one_pow, norm_one]; norm_num
      have := Complex.abs_re_le_norm
        (ex (T * (Λ w - Λ w') - (Φ w - Φ w')) * ∑ l ∈ Finset.range S, rr w w' ^ l)
      have := neg_abs_le
        (ex (T * (Λ w - Λ w') - (Φ w - Φ w')) * ∑ l ∈ Finset.range S, rr w w' ^ l).re
      linarith
  have hF7 : ∀ S : ℕ, (S : ℝ) * E - B ≤ ∑ l ∈ Finset.range S, ‖f (T + l * h)‖ ^ (2 * k) := by
    intro S
    calc (S : ℝ) * E - B = ∑ w, ∑ w', ((S : ℝ) * (if cnt w = cnt w' then 1 else 0) -
          (if cnt w = cnt w' then 0 else 2 / ‖rr w w' - 1‖)) := by
          rw [hE, hB, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      _ ≤ ∑ w, ∑ w', ∑ l ∈ Finset.range S,
          (u w (T + l * h) * (starRingEnd ℂ) (u w' (T + l * h))).re :=
          Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun w' _ => hpair S w w'
      _ = ∑ w, ∑ l ∈ Finset.range S, ∑ w',
          (u w (T + l * h) * (starRingEnd ℂ) (u w' (T + l * h))).re :=
          Finset.sum_congr rfl fun w _ => Finset.sum_comm
      _ = ∑ l ∈ Finset.range S, ∑ w, ∑ w',
          (u w (T + l * h) * (starRingEnd ℂ) (u w' (T + l * h))).re := Finset.sum_comm
      _ = ∑ l ∈ Finset.range S, ‖f (T + l * h)‖ ^ (2 * k) :=
          Finset.sum_congr rfl fun l _ => (hexp _).symm
  have hF8 : ∀ S : ℕ, ∑ l ∈ Finset.range S, ‖f (T + l * h)‖ ^ (2 * k) ≤ (S : ℝ) * M ^ (2 * k) := by
    intro S
    calc _ ≤ ∑ l ∈ Finset.range S, M ^ (2 * k) := Finset.sum_le_sum fun l _ =>
            pow_le_pow_left₀ (norm_nonneg _)
              (hF1 _ (by have : (0 : ℝ) ≤ l * h := by positivity
                         linarith)) _
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hM0 : (0 : ℝ) < M := by linarith
  have hEM : M ^ (2 * k) < E := by
    have hkpos : (0 : ℝ) < ((k : ℝ) + 1) ^ n := by positivity
    have hrk : r ^ k * M ^ (2 * k) = (((n : ℝ) + 1) ^ k) ^ 2 := by
      rw [hr, ← pow_mul, div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hM0.ne')]
      ring
    have h1 : ((k : ℝ) + 1) ^ n * M ^ (2 * k) < ((k : ℝ) + 1) ^ n * E := by
      calc ((k : ℝ) + 1) ^ n * M ^ (2 * k) < r ^ k * M ^ (2 * k) :=
            mul_lt_mul_of_pos_right hk (pow_pos hM0 _)
        _ ≤ _ := by rw [hrk]; exact hF6
    exact lt_of_mul_lt_mul_left h1 hkpos.le
  obtain ⟨S, hS⟩ := exists_nat_gt (B / (E - M ^ (2 * k)))
  have h1 := (hF7 S).trans (hF8 S)
  have hpos : 0 < E - M ^ (2 * k) := by linarith
  rw [div_lt_iff₀ hpos] at hS
  nlinarith

/-- **Kronecker's theorem** (continuous form), proved here. -/
theorem kronecker : KroneckerContinuous := by
  intro ι _ ω θ hind ε hε T
  by_contra hcon
  push Not at hcon
  exact kronecker_aux ω θ hind (ε := min ε (1 / 4)) (lt_min hε (by norm_num)) (min_le_right _ _) T
    (fun t ht => by
      obtain ⟨i, hi⟩ := hcon t ht
      exact ⟨i, fun z => le_trans (min_le_left _ _) (hi z)⟩)


end Kronecker

/-! ## The transcendence input -/

/-- The `ℚ`-span of the logarithms of the primes; these are logarithms of algebraic numbers. -/
noncomputable def logSpan : Submodule ℚ ℝ := Submodule.span ℚ (Set.range fun p : Nat.Primes => Real.log p)

/-- **Emsalem's hyperplane bound**, specialised (Waldschmidt, *Linear independence of logarithms
of algebraic numbers*, Chapter 13, p. 13-2, the case `d₀ = 0`, `W = 0` of Theorem 13.1): if the
complex hyperplane `V = {z : ∑ αᵢ zᵢ = 0}` of `ℂ^d` meets `ℚ^d` only in `0`, then any
`ℚ`-linearly independent family of vectors of `V` whose coordinates are logarithms of algebraic
numbers has at most `d (d - 1)` members.  We only use real vectors whose coordinates lie in the
`ℚ`-span of the logarithms of primes, so this is a direct special case.  This published theorem
is not in Mathlib and enters only as an explicit hypothesis. -/
def EmsalemHyperplaneBound : Prop :=
  ∀ (d : ℕ) (α : Fin d → ℝ), (∀ q : Fin d → ℚ, ∑ i, α i * (q i : ℝ) = 0 → q = 0) →
    ∀ (ι : Type) [Fintype ι] (v : ι → Fin d → ℝ), (∀ k i, v k i ∈ logSpan) →
      (∀ k, ∑ i, α i * v k i = 0) → LinearIndependent ℚ v → Fintype.card ι ≤ d * (d - 1)

/-- Fresh frequencies: every finite-dimensional `ℚ`-subspace of `ℝ` contains `1 / log p` for only
finitely many primes `p`. -/
def FreshPrimes : Prop :=
  ∀ (n : ℕ) (v : Fin n → ℝ),
    {p : ℕ | p.Prime ∧ 1 / Real.log p ∈ Submodule.span ℚ (Set.range v)}.Finite

/-- Logarithms of distinct primes are `ℚ`-linearly independent (unique factorisation). -/
lemma log_primes_indep (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) (c : ℕ → ℚ)
    (h : ∑ p ∈ T, (c p : ℝ) * Real.log p = 0) : ∀ p ∈ T, c p = 0 := by
  set D : ℕ := ∏ p ∈ T, (c p).den with hD
  have hD0 : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ => (c p).den_nz
  have hdvd : ∀ p ∈ T, (c p).den ∣ D := fun p hp => Finset.dvd_prod_of_mem _ hp
  set zc : ℕ → ℤ := fun p => (c p).num * ((D / (c p).den : ℕ) : ℤ) with hzc
  have hzcq : ∀ p ∈ T, (zc p : ℚ) = c p * D := by
    intro p hp
    simp only [hzc]
    rw [Int.cast_mul, Int.cast_natCast, Nat.cast_div (hdvd p hp) (by exact_mod_cast (c p).den_nz)]
    have : ((c p).den : ℚ) ≠ 0 := by exact_mod_cast (c p).den_nz
    rw [← Rat.mul_den_eq_num]
    field_simp
  have hsum : ∑ p ∈ T, (zc p : ℝ) * Real.log p = 0 := by
    have : ∀ p ∈ T, (zc p : ℝ) * Real.log p = (D : ℝ) * ((c p : ℝ) * Real.log p) := by
      intro p hp
      have h1 : ((zc p : ℚ) : ℝ) = ((c p * D : ℚ) : ℝ) := by rw [hzcq p hp]
      push_cast at h1
      rw [h1]; ring
    rw [Finset.sum_congr rfl this, ← Finset.mul_sum, h, mul_zero]
  set A : ℕ := ∏ p ∈ T, p ^ (zc p).toNat with hA
  set B : ℕ := ∏ p ∈ T, p ^ (-zc p).toNat with hB
  have hpos : ∀ p ∈ T, (0 : ℝ) < p := fun p hp => by exact_mod_cast (hT p hp).pos
  have hAB : A = B := by
    have hA0 : (0 : ℝ) < A := by
      rw [hA]; push_cast; exact Finset.prod_pos fun p hp => pow_pos (hpos p hp) _
    have hB0 : (0 : ℝ) < B := by
      rw [hB]; push_cast; exact Finset.prod_pos fun p hp => pow_pos (hpos p hp) _
    have hlog : Real.log A = Real.log B := by
      rw [hA, hB]; push_cast
      rw [Real.log_prod (fun p hp => (pow_pos (hpos p hp) _).ne'),
        Real.log_prod (fun p hp => (pow_pos (hpos p hp) _).ne')]
      simp only [Real.log_pow]
      rw [← sub_eq_zero, ← Finset.sum_sub_distrib, ← hsum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← sub_mul]
      congr 1
      have := Int.toNat_sub_toNat_neg (zc p)
      exact_mod_cast this
    have := Real.log_injOn_pos (Set.mem_Ioi.mpr hA0) (Set.mem_Ioi.mpr hB0) hlog
    exact_mod_cast this
  have hfac : ∀ (e : ℕ → ℕ) (q : ℕ), q ∈ T → (∏ p ∈ T, p ^ e p).factorization q = e q := by
    intro e q hq
    rw [Nat.factorization_prod (fun p hp => pow_ne_zero _ (hT p hp).ne_zero)]
    rw [Finset.sum_apply']
    simp only [Nat.factorization_pow]
    rw [Finset.sum_eq_single q]
    · simp [(hT q hq).factorization_self]
    · intro p hp hpq
      simp [(hT p hp).factorization, hpq]
    · intro h; exact absurd hq h
  intro q hq
  have h1 := hfac (fun p => (zc p).toNat) q hq
  have h2 := hfac (fun p => (-zc p).toNat) q hq
  rw [← hA] at h1; rw [← hB] at h2
  rw [hAB, h2] at h1
  have hz : zc q = 0 := by
    have := Int.toNat_sub_toNat_neg (zc q)
    omega
  have := hzcq q hq
  rw [hz] at this
  have hD' : (D : ℚ) ≠ 0 := by exact_mod_cast hD0
  push_cast at this
  rcases mul_eq_zero.mp this.symm with h | h
  · exact h
  · exact absurd h hD'

lemma log_prime_pos {p : ℕ} (hp : p.Prime) : 0 < Real.log p :=
  Real.log_pos (by exact_mod_cast hp.one_lt)

/-- The paper's "fresh independent frequencies" lemma, derived from Emsalem's bound. -/
theorem fresh_of_emsalem (hE : EmsalemHyperplaneBound) : FreshPrimes := by
  classical
  intro n v
  set U := Submodule.span ℚ (Set.range v) with hU
  have : Module.Finite ℚ U := Module.Finite.span_of_finite ℚ (Set.finite_range v)
  set r := Module.finrank ℚ U with hr
  let Bs : Module.Basis (Fin r) ℚ U := Module.finBasis ℚ U
  set α : Fin r → ℝ := fun i => (Bs i : ℝ) with hα
  have hαli : LinearIndependent ℚ α :=
    Bs.linearIndependent.map' U.subtype (Submodule.ker_subtype U)
  by_contra hinf
  obtain ⟨S, hSsub, hScard⟩ := Set.Infinite.exists_subset_card_eq hinf (r * (r - 1) + 2)
  have hSprime : ∀ p ∈ S, p.Prime := fun p hp => (hSsub hp).1
  have hSU : ∀ p ∈ S, 1 / Real.log p ∈ U := fun p hp => (hSsub hp).2
  obtain ⟨p0, hp0⟩ : S.Nonempty := Finset.card_pos.mp (by omega)
  -- coordinates
  let a : ℕ → Fin r → ℚ := fun p =>
    if h : 1 / Real.log p ∈ U then Bs.repr ⟨1 / Real.log p, h⟩ else 0
  have ha : ∀ p ∈ S, ∑ i, (a p i : ℝ) * α i = 1 / Real.log p := by
    intro p hp
    have h1 := Bs.sum_repr ⟨1 / Real.log p, hSU p hp⟩
    have h2 := congrArg (fun x : U => (x : ℝ)) h1
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h2
    simp only [a, hSU p hp, ↓reduceDIte, hα]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h2
    rw [Rat.smul_def]
  have hane : ∀ p ∈ S, ∃ i, a p i ≠ 0 := by
    intro p hp
    by_contra hall
    push Not at hall
    have := ha p hp
    simp only [hall, Rat.cast_zero, zero_mul, Finset.sum_const_zero] at this
    have hl := log_prime_pos (hSprime p hp)
    have : (0 : ℝ) < 1 / Real.log p := by positivity
    linarith
  let x : ℕ → Fin r → ℝ := fun p i => (a p i : ℝ) * Real.log p
  set s := S.erase p0 with hs
  let vv : s → Fin r → ℝ := fun q => x q - x p0
  have hcard : Fintype.card s = r * (r - 1) + 1 := by
    rw [Fintype.card_coe, hs, Finset.card_erase_of_mem hp0, hScard]; omega
  have hmain := hE r α (fun q hq => by
      have := Fintype.linearIndependent_iff.mp hαli q (by
        rw [← hq]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [Rat.smul_def, mul_comm])
      funext i; exact this i)
    s vv
    (fun q i => by
      simp only [vv, x, Pi.sub_apply]
      have hmem : ∀ p, p.Prime → (a p i : ℝ) * Real.log p ∈ logSpan := by
        intro p hp
        rw [← Rat.smul_def]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨p, hp⟩, rfl⟩)
      exact Submodule.sub_mem _ (hmem q (hSprime q (Finset.mem_of_mem_erase q.2)))
        (hmem p0 (hSprime p0 hp0)))
    (fun q => by
      simp only [vv, x, Pi.sub_apply, mul_sub]
      rw [Finset.sum_sub_distrib]
      have hq : (q : ℕ) ∈ S := Finset.mem_of_mem_erase q.2
      have e : ∀ p ∈ S, ∑ i, α i * ((a p i : ℝ) * Real.log p) = 1 := by
        intro p hp
        have := ha p hp
        have hl := (log_prime_pos (hSprime p hp)).ne'
        calc ∑ i, α i * ((a p i : ℝ) * Real.log p)
            = (∑ i, (a p i : ℝ) * α i) * Real.log p := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_; ring
          _ = 1 := by rw [this]; field_simp
      rw [e q hq, e p0 hp0, sub_self])
    (by
      rw [Fintype.linearIndependent_iff]
      intro g hg q
      have hq : (q : ℕ) ∈ S := Finset.mem_of_mem_erase q.2
      have hqne : (q : ℕ) ≠ p0 := Finset.ne_of_mem_erase q.2
      obtain ⟨i, hi⟩ := hane q hq
      let G : ℕ → ℚ := fun p => if h : p ∈ s then g ⟨p, h⟩ else 0
      have hG : ∀ q' : s, G q' = g q' := fun q' => by simp [G, q'.2]
      -- coordinate `i` of the relation
      have hcoord := congrFun hg i
      simp only [Finset.sum_apply, Pi.smul_apply, vv, x, Pi.sub_apply, Pi.zero_apply,
        Rat.smul_def] at hcoord
      have hcoord' : ∑ p ∈ s, (G p : ℝ) * ((a p i : ℝ) * Real.log p - (a p0 i : ℝ) *
          Real.log p0) = 0 := by
        rw [← hcoord, ← Finset.sum_coe_sort s]
        refine Finset.sum_congr rfl fun q' _ => ?_
        rw [hG q']
      let c : ℕ → ℚ := fun p => if p = p0 then -(∑ p' ∈ s, G p') * a p0 i else G p * a p i
      have hc : ∑ p ∈ S, (c p : ℝ) * Real.log p = 0 := by
        rw [← Finset.insert_erase hp0, Finset.sum_insert (Finset.notMem_erase p0 S), ← hs]
        rw [← hcoord']
        simp only [c, ↓reduceIte]
        rw [Finset.sum_congr rfl (g := fun p => ((G p * a p i : ℚ) : ℝ) * Real.log p)
          (fun p hp => by simp only [Finset.ne_of_mem_erase hp, ↓reduceIte])]
        push_cast
        simp only [mul_sub, Finset.sum_sub_distrib]
        rw [← Finset.sum_mul]
        simp only [mul_assoc]
        ring
      have := log_primes_indep S hSprime c hc q hq
      simp only [c, hqne, ↓reduceIte] at this
      rw [hG q] at this
      exact (mul_eq_zero.mp this).resolve_right hi)
  omega


/-! ## Covering `[2R, KR]` by prime cells -/

lemma cast_lt_imp_le {a b : ℕ} (h : (a : ℝ) < b) : a ≤ b := by
  exact_mod_cast h.le

/-- The covering step of the proof: given the approximations, every integer in `[2R, KR]` has a
non-full harmonic denominator. -/
theorem cover {K : ℕ} (hK : 3 ≤ K) {R η : ℝ} (hR : 0 < R) (hη : 0 < η) (hη2 : η < 1 / 2)
    (pk : ℕ → ℕ) (hpk : ∀ k, 2 ≤ k → k < K → (pk k).Prime ∧ PDiv (pk k) (harmonic k))
    (mk : ℕ → ℕ)
    (hmk : ∀ k, 2 ≤ k → k < K → 1 ≤ mk k ∧ |((pk k : ℝ)) ^ (mk k) - R| ≤ η / K * R)
    (sj : ℕ → ℕ) (hsj : ∀ j, 2 ≤ j → j ≤ K → (sj j).Prime ∧ 3 ≤ sj j)
    (hj : ℕ → ℕ)
    (hhj : ∀ j, 2 ≤ j → j ≤ K → 1 ≤ hj j ∧
      ((sj j : ℝ) - 1) * (sj j : ℝ) ^ (hj j) < (j - η) * R ∧
      (j + η) * R < (sj j : ℝ) ^ (hj j + 1))
    (n : ℕ) (hn1 : 2 * R ≤ n) (hn2 : (n : ℝ) ≤ K * R) : (harmonic n).den < lcmUpTo n := by
  by_cases hb : ∃ j, 2 ≤ j ∧ j ≤ K ∧ |(n : ℝ) - j * R| ≤ η * R
  · obtain ⟨j, hj2, hjK, hjn⟩ := hb
    obtain ⟨hsp, hs3⟩ := hsj j hj2 hjK
    obtain ⟨hh1, hlo, hhi⟩ := hhj j hj2 hjK
    set s := sj j
    set h := hj j
    rw [abs_le] at hjn
    have hlo' : ((s - 1) * s ^ h : ℕ) < (n : ℝ) := by
      push_cast [Nat.cast_sub (by omega : 1 ≤ s)]
      nlinarith
    have hhi' : (n : ℝ) < ((s - 1 + 1) * s ^ h : ℕ) := by
      rw [Nat.sub_add_cancel (by omega : 1 ≤ s), ← pow_succ']
      push_cast
      nlinarith
    exact den_lt_lcmUpTo_of_witness hsp hh1 (by omega) (pdiv_harmonic_pred hsp (by omega))
      (cast_lt_imp_le hlo') (by exact_mod_cast hhi')
  · push Not at hb
    set k := ⌊(n : ℝ) / R⌋₊ with hk
    have hnR : 0 ≤ (n : ℝ) / R := by positivity
    have hk1 : (k : ℝ) * R ≤ n := by
      have := Nat.floor_le hnR
      rwa [le_div_iff₀ hR] at this
    have hk2 : (n : ℝ) < (k + 1) * R := by
      have := Nat.lt_floor_add_one ((n : ℝ) / R)
      rwa [div_lt_iff₀ hR] at this
    have hk2' : 2 ≤ k := by
      apply Nat.le_floor
      rw [le_div_iff₀ hR]; push_cast; linarith
    have hkK : k ≤ K := by
      have : (k : ℝ) ≤ K := by
        by_contra hc; push Not at hc
        have : (K : ℝ) + 1 ≤ k := by exact_mod_cast (show K + 1 ≤ k by exact_mod_cast hc)
        nlinarith
      exact_mod_cast this
    have hkK' : k < K := by
      rcases lt_or_eq_of_le hkK with h | h
      · exact h
      · exfalso
        have h1 := hb k hk2' hkK
        have hkr : (k : ℝ) = K := by exact_mod_cast h
        have : (n : ℝ) = k * R := by rw [hkr] at hk1 ⊢; linarith
        rw [this, sub_self, abs_zero] at h1
        nlinarith [mul_pos hη hR]
    have hlow : η * R < (n : ℝ) - k * R := by
      have := hb k hk2' hkK
      rwa [abs_of_nonneg (by linarith)] at this
    have hup : η * R < (k + 1) * R - n := by
      have := hb (k + 1) (by omega) (by omega)
      push_cast at this
      rwa [abs_of_neg (by linarith), neg_sub] at this
    obtain ⟨hpp, hpd⟩ := hpk k hk2' hkK'
    obtain ⟨hm1, hmq⟩ := hmk k hk2' hkK'
    set q := (pk k) ^ (mk k)
    have hq : |(q : ℝ) - R| ≤ η / K * R := by simpa [q] using hmq
    rw [abs_le] at hq
    have hK0 : (0 : ℝ) < K := by positivity
    have hkKr : (k : ℝ) < K := by exact_mod_cast hkK'
    have hk1K : (k : ℝ) + 1 ≤ K := by exact_mod_cast hkK'
    have e1 : (k : ℝ) * (η / K * R) ≤ η * R := by
      rw [show (k : ℝ) * (η / K * R) = (k / K) * (η * R) by ring]
      have : (k : ℝ) / K ≤ 1 := by rw [div_le_one hK0]; linarith
      nlinarith [mul_pos hη hR]
    have e2 : ((k : ℝ) + 1) * (η / K * R) ≤ η * R := by
      rw [show ((k : ℝ) + 1) * (η / K * R) = ((k + 1) / K) * (η * R) by ring]
      have : ((k : ℝ) + 1) / K ≤ 1 := by rw [div_le_one hK0]; linarith
      nlinarith [mul_pos hη hR]
    have hlo' : ((k * q : ℕ) : ℝ) < n := by
      push_cast; nlinarith
    have hhi' : (n : ℝ) < ((k + 1) * q : ℕ) := by
      push_cast; nlinarith
    exact den_lt_lcmUpTo_of_witness hpp hm1 (by omega) hpd (cast_lt_imp_le hlo')
      (by exact_mod_cast hhi')


/-! ## Choosing frequencies and approximations -/

lemma int_mul_den {q : ℚ} {D : ℕ} (h : q.den ∣ D) :
    (((q.num * ((D / q.den : ℕ) : ℤ)) : ℤ) : ℚ) = q * D := by
  rw [Int.cast_mul, Int.cast_natCast, Nat.cast_div h (by exact_mod_cast q.den_nz)]
  have : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
  rw [← Rat.mul_den_eq_num]
  field_simp

/-- A finite family of reals lies in the `ℤ`-span of a `ℚ`-linearly independent family. -/
lemma int_basis {m : ℕ} (y : Fin m → ℝ) : ∃ (r : ℕ) (b : Fin r → ℝ), LinearIndependent ℚ b ∧
    ∀ k, ∃ A : Fin r → ℤ, y k = ∑ i, (A i : ℝ) * b i := by
  classical
  set U := Submodule.span ℚ (Set.range y) with hU
  have : Module.Finite ℚ U := Module.Finite.span_of_finite ℚ (Set.finite_range y)
  set r := Module.finrank ℚ U with hr
  let Bs : Module.Basis (Fin r) ℚ U := Module.finBasis ℚ U
  have hy : ∀ k, y k ∈ U := fun k => Submodule.subset_span ⟨k, rfl⟩
  let c : Fin m → Fin r → ℚ := fun k => Bs.repr ⟨y k, hy k⟩
  set D : ℕ := ∏ k, ∏ i, (c k i).den with hD
  have hD0 : (D : ℝ) ≠ 0 := by
    have : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ =>
      Finset.prod_ne_zero_iff.mpr fun i _ => (c k i).den_nz
    exact_mod_cast this
  have hdvd : ∀ k i, (c k i).den ∣ D := fun k i =>
    dvd_trans (Finset.dvd_prod_of_mem (fun i => (c k i).den) (Finset.mem_univ i))
      (Finset.dvd_prod_of_mem (fun k => ∏ i, (c k i).den) (Finset.mem_univ k))
  refine ⟨r, fun i => (Bs i : ℝ) / D, ?_, fun k =>
    ⟨fun i => (c k i).num * ((D / (c k i).den : ℕ) : ℤ), ?_⟩⟩
  · have h1 : LinearIndependent ℚ (fun i => (Bs i : ℝ)) :=
      Bs.linearIndependent.map' U.subtype (Submodule.ker_subtype U)
    rw [Fintype.linearIndependent_iff] at h1 ⊢
    intro g hg
    apply h1 g
    have : ∑ i, g i • (Bs i : ℝ) = D * ∑ i, g i • ((Bs i : ℝ) / D) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Rat.smul_def]
      field_simp
    rw [this, hg, mul_zero]
  · have h1 := Bs.sum_repr ⟨y k, hy k⟩
    have h2 := congrArg (fun x : U => (x : ℝ)) h1
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h2
    refine h2.symm.trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [Rat.smul_def, ← Rat.cast_intCast, int_mul_den (hdvd k i), Rat.cast_mul,
      Rat.cast_natCast]
    simp only [c]
    field_simp

/-- Inductive choice of fresh boundary primes whose reciprocal logarithms extend a linearly
independent family. -/
lemma fresh_extend (hF : FreshPrimes) {r : ℕ} (b : Fin r → ℝ) (hb : LinearIndependent ℚ b) :
    ∀ M : ℕ, ∃ (s : Fin M → ℕ) (V : Fin (r + M) → ℝ), (∀ j, (s j).Prime ∧ 3 ≤ s j) ∧
      LinearIndependent ℚ V ∧ (∀ i : Fin r, V (Fin.castAdd M i) = b i) ∧
      (∀ j : Fin M, V (Fin.natAdd r j) = 1 / Real.log (s j))
  | 0 => ⟨Fin.elim0, b, fun j => j.elim0, hb, fun _ => rfl, fun j => j.elim0⟩
  | M + 1 => by
    obtain ⟨s, V, hs, hV, hVb, hVs⟩ := fresh_extend hF b hb M
    obtain ⟨B, hB⟩ := (hF (r + M) V).bddAbove
    obtain ⟨p, hpge, hp⟩ := Nat.exists_infinite_primes (max (B + 1) 3)
    have hpnot : 1 / Real.log p ∉ Submodule.span ℚ (Set.range V) := by
      intro hmem
      have : p ≤ B := hB ⟨hp, hmem⟩
      omega
    refine ⟨Fin.snoc s p, Fin.snoc V (1 / Real.log p), ?_, ?_, ?_, ?_⟩
    · intro j
      refine Fin.lastCases ?_ (fun j => ?_) j
      · simp only [Fin.snoc_last]; exact ⟨hp, by omega⟩
      · simp only [Fin.snoc_castSucc]; exact hs j
    · exact linearIndependent_finSnoc.mpr ⟨hV, hpnot⟩
    · intro i
      have : (Fin.castAdd (M + 1) i : Fin (r + (M + 1))) = Fin.castSucc (Fin.castAdd M i) :=
        Fin.ext rfl
      rw [this, Fin.snoc_castSucc, hVb]
    · intro j
      refine Fin.lastCases ?_ (fun j => ?_) j
      · have : (Fin.natAdd r (Fin.last M) : Fin (r + (M + 1))) = Fin.last (r + M) := Fin.ext rfl
        rw [this]; simp only [Fin.snoc_last]; exact Fin.snoc_last (α := fun _ => ℝ) _ _
      · have : (Fin.natAdd r (Fin.castSucc j) : Fin (r + (M + 1))) =
            Fin.castSucc (Fin.natAdd r j) := Fin.ext rfl
        rw [this, Fin.snoc_castSucc, Fin.snoc_castSucc, hVs]

lemma exp_mul_log_nat {p : ℕ} (hp : 0 < p) (m : ℕ) :
    Real.exp (m * Real.log p) = (p : ℝ) ^ m := by
  rw [Real.exp_nat_mul, Real.exp_log (by exact_mod_cast hp)]

lemma exp_err_bounds {x δ : ℝ} (hδ : δ ≤ 1) (hx : |x| ≤ δ) :
    1 - 2 * δ ≤ Real.exp x ∧ Real.exp x ≤ 1 + 2 * δ := by
  have h := Real.abs_exp_sub_one_le (hx.trans hδ)
  rw [abs_le] at h
  constructor <;> nlinarith [abs_nonneg x]

/-- Interior approximation: `R = e^t` is close to a positive power of `p`. -/
lemma interior_approx {p : ℕ} (hp : p.Prime) {t δ : ℝ} {Z : ℤ} (hδ : δ ≤ 1) (ht : 1 < t)
    (h : |t - Z * Real.log p| ≤ δ) :
    1 ≤ Z.toNat ∧ |(p : ℝ) ^ (Z.toNat) - Real.exp t| ≤ 2 * δ * Real.exp t := by
  have hlp := log_prime_pos hp
  rw [abs_le] at h
  have hZpos : 0 < Z := by
    have : (0 : ℝ) < Z * Real.log p := by linarith
    have : (0 : ℝ) < Z := pos_of_mul_pos_left this hlp.le
    exact_mod_cast this
  have hZ : ((Z.toNat : ℕ) : ℝ) = Z := by
    have := Int.toNat_of_nonneg hZpos.le
    exact_mod_cast this
  refine ⟨by omega, ?_⟩
  rw [← exp_mul_log_nat hp.pos, hZ]
  have hx : |Z * Real.log p - t| ≤ δ := by rw [abs_le]; constructor <;> linarith
  obtain ⟨h1, h2⟩ := exp_err_bounds hδ hx
  have he : Real.exp (Z * Real.log p) = Real.exp t * Real.exp (Z * Real.log p - t) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [he, abs_le]
  have := Real.exp_pos t
  constructor <;> nlinarith

/-- Boundary approximation: `j R` is close to `(s - 1/2) s^h`. -/
lemma boundary_approx {s j : ℕ} (hs : 3 ≤ s) (hj : 2 ≤ j) {t η δ Smax : ℝ} {Z : ℤ}
    (hη : 0 < η) (hηS : η * Smax ≤ 1 / 8) (hsS : (s : ℝ) ≤ Smax) (hδ0 : 0 ≤ δ)
    (hδη : 2 * δ ≤ η / 3) (hη1 : η ≤ 1) (ht : Real.log Smax + 2 ≤ t)
    (h : |t + Real.log j - Real.log ((s : ℝ) - 1 / 2) - Z * Real.log s| < δ) :
    1 ≤ Z.toNat ∧ ((s : ℝ) - 1) * (s : ℝ) ^ (Z.toNat) < (j - η) * Real.exp t ∧
      (j + η) * Real.exp t < (s : ℝ) ^ (Z.toNat + 1) := by
  have hs3 : (3 : ℝ) ≤ s := by exact_mod_cast hs
  have hj2 : (2 : ℝ) ≤ j := by exact_mod_cast hj
  have hlogs : 0 < Real.log s := Real.log_pos (by linarith)
  set w : ℝ := (s : ℝ) - 1 / 2 with hw
  have hw0 : 0 < w := by linarith
  have hlogw : Real.log w ≤ Real.log Smax := Real.log_le_log hw0 (by linarith)
  have hlogj : 0 ≤ Real.log j := Real.log_nonneg (by linarith)
  have hδ1 : δ ≤ 1 := by linarith
  rw [abs_lt] at h
  have hZpos : 0 < Z := by
    have : (0 : ℝ) < Z * Real.log s := by linarith
    have : (0 : ℝ) < Z := pos_of_mul_pos_left this hlogs.le
    exact_mod_cast this
  have hZ : ((Z.toNat : ℕ) : ℝ) = Z := by
    have := Int.toNat_of_nonneg hZpos.le
    exact_mod_cast this
  refine ⟨by omega, ?_⟩
  set P : ℝ := (s : ℝ) ^ (Z.toNat) with hP
  have hP0 : 0 < P := by positivity
  have hPe : P = Real.exp (Z * Real.log s) := by
    rw [hP, ← exp_mul_log_nat (by omega : 0 < s), hZ]
  set err := t + Real.log j - Real.log w - Z * Real.log s with herr
  have herr' : |err| ≤ δ := by rw [abs_le]; constructor <;> linarith
  obtain ⟨hE1, hE2⟩ := exp_err_bounds hδ1 herr'
  have hJ : (j : ℝ) * Real.exp t = w * P * Real.exp err := by
    rw [hPe]
    have : Real.exp t = Real.exp (Real.log w + Z * Real.log s + err - Real.log j) := by
      congr 1; rw [herr]; ring
    rw [this, Real.exp_sub, Real.exp_add, Real.exp_add, Real.exp_log hw0,
      Real.exp_log (by linarith)]
    field_simp
  set R := Real.exp t
  have hR0 : 0 < R := Real.exp_pos t
  have hηw : η * w < 1 / 8 := by
    have h1 : η * (s : ℝ) ≤ η * Smax := mul_le_mul_of_nonneg_left hsS hη.le
    have h2 : η * w = η * s - η / 2 := by rw [hw]; ring
    linarith
  have hjR : 0 ≤ η * R * ((j : ℝ) / 2 - 1) := mul_nonneg (by positivity) (by linarith)
  have hw1 : (s : ℝ) - 1 < w * (1 - η) := by
    have e : w * (1 - η) = w - η * w := by ring
    rw [e]; linarith
  have hw2 : w * (1 + η) < (s : ℝ) := by
    have e : w * (1 + η) = w + η * w := by ring
    rw [e]; linarith
  have h3 : 1 - η ≤ (1 - 2 * δ) * (1 - η / 2) := by
    have e : (1 - 2 * δ) * (1 - η / 2) = 1 - η / 2 - 2 * δ + δ * η := by ring
    have : 0 ≤ δ * η := mul_nonneg hδ0 hη.le
    rw [e]; linarith
  have h3' : (1 + 2 * δ) * (1 + η / 2) ≤ 1 + η := by
    have e : (1 + 2 * δ) * (1 + η / 2) = 1 + η / 2 + 2 * δ + δ * η := by ring
    have : δ * η ≤ δ := mul_le_of_le_one_right hδ0 hη1
    rw [e]; linarith
  have hnn : 0 ≤ w * P * (1 - η / 2) := by
    have : 0 ≤ 1 - η / 2 := by linarith
    positivity
  have hnn' : 0 ≤ w * P * (1 + η / 2) := by positivity
  constructor
  · calc ((s : ℝ) - 1) * P < w * (1 - η) * P := mul_lt_mul_of_pos_right hw1 hP0
      _ ≤ w * ((1 - 2 * δ) * (1 - η / 2)) * P :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hw0.le) hP0.le
      _ = (w * P * (1 - η / 2)) * (1 - 2 * δ) := by ring
      _ ≤ (w * P * (1 - η / 2)) * Real.exp err := mul_le_mul_of_nonneg_left hE1 hnn
      _ = ((j : ℝ) * R) * (1 - η / 2) := by rw [hJ]; ring
      _ = (j - η) * R - η * R * ((j : ℝ) / 2 - 1) := by ring
      _ ≤ (j - η) * R := by linarith
  · calc (j + η) * R = (j : ℝ) * R * (1 + η / 2) - η * R * ((j : ℝ) / 2 - 1) := by ring
      _ ≤ (j : ℝ) * R * (1 + η / 2) := by linarith
      _ = (w * P * (1 + η / 2)) * Real.exp err := by rw [hJ]; ring
      _ ≤ (w * P * (1 + η / 2)) * (1 + 2 * δ) := mul_le_mul_of_nonneg_left hE2 hnn'
      _ = w * ((1 + 2 * δ) * (1 + η / 2)) * P := by ring
      _ ≤ w * (1 + η) * P :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3' hw0.le) hP0.le
      _ < (s : ℝ) * P := mul_lt_mul_of_pos_right hw2 hP0
      _ = (s : ℝ) ^ (Z.toNat + 1) := by rw [pow_succ, hP]; ring


/-! ## The gap theorem -/

/-- **Gap theorem**, from Kronecker's theorem and the fresh-frequency lemma: for every integer
`K ≥ 3` there are arbitrarily large `R` such that every integer `n ∈ [2R, KR]` has
`d_n < L_n`. -/
theorem gap_of_kronecker_fresh (hKr : KroneckerContinuous) (hF : FreshPrimes) (K : ℕ)
    (hK3 : 3 ≤ K) (X : ℝ) : ∃ R : ℝ, X ≤ R ∧ 0 < R ∧ ∀ n : ℕ, 2 * R ≤ n → (n : ℝ) ≤ K * R →
      (harmonic n).den < lcmUpTo n := by
  classical
  have hex : ∀ k : ℕ, ∃ p, p.Prime ∧ (2 ≤ k → PDiv p (harmonic k)) := by
    intro k
    by_cases hk : 2 ≤ k
    · obtain ⟨p, hp, hpd⟩ := exists_pdiv_harmonic hk; exact ⟨p, hp, fun _ => hpd⟩
    · exact ⟨2, Nat.prime_two, fun h => absurd h hk⟩
  choose pk hpk using hex
  obtain ⟨r, b, hb, hA⟩ := int_basis (fun k : Fin K => 1 / Real.log (pk k))
  choose A hA using hA
  obtain ⟨s, V, hs, hV, hVb, hVs⟩ := fresh_extend hF b hb (K + 1)
  -- constants
  set Smax : ℝ := ∑ j, (s j : ℝ) with hSmax
  have hsS : ∀ j, (s j : ℝ) ≤ Smax := fun j =>
    Finset.single_le_sum (f := fun j => (s j : ℝ)) (fun _ _ => by positivity) (Finset.mem_univ j)
  have hS3 : (3 : ℝ) ≤ Smax := le_trans (by exact_mod_cast (hs 0).2) (hsS 0)
  set η : ℝ := 1 / (8 * Smax) with hη
  have hη0 : 0 < η := by positivity
  have hηS : η * Smax ≤ 1 / 8 := le_of_eq (by rw [hη]; field_simp)
  have hη1 : η ≤ 1 := by
    rw [hη, div_le_one (by positivity)]; linarith
  have hη2 : η < 1 / 2 := by
    rw [hη, div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hK0 : (0 : ℝ) < K := by positivity
  have hK3r : (3 : ℝ) ≤ K := by exact_mod_cast hK3
  set δ : ℝ := η / (2 * K) with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have h2δ : 2 * δ = η / K := by rw [hδ]; field_simp
  have hδη : 2 * δ ≤ η / 3 := by
    rw [h2δ]; exact div_le_div_of_nonneg_left hη0.le (by norm_num) hK3r
  have hδ1 : δ ≤ 1 := by
    have : η / 3 ≤ 1 / 3 := by linarith
    linarith
  set Cp : ℝ := ∑ k : Fin K, (∑ i, |(A k i : ℝ)| + 1) * Real.log (pk k) with hCp
  have hCp0 : 0 ≤ Cp := Finset.sum_nonneg fun k _ =>
    mul_nonneg (by positivity) (log_prime_pos (hpk k).1).le
  set Cs : ℝ := ∑ j, Real.log (s j) with hCs
  have hCs0 : 0 ≤ Cs := Finset.sum_nonneg fun j _ => (log_prime_pos (hs j).1).le
  set ε : ℝ := δ / (1 + Cp + Cs) with hε
  have hδpos : 0 < δ := by positivity
  have hεpos : 0 < ε := by positivity
  have hεCp : ε * Cp ≤ δ := by
    rw [hε, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
  have hεCs : ε * Cs ≤ δ := by
    rw [hε, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
  let θ : Fin (r + (K + 1)) → ℝ := Fin.addCases (fun _ => 0)
    (fun j => (Real.log ((s j : ℝ) - 1 / 2) - Real.log ((j : ℕ) : ℝ)) / Real.log (s j))
  obtain ⟨t, ht, hz⟩ := hKr (Fin (r + (K + 1))) V θ hV ε hεpos (max X (Real.log Smax + 2))
  choose z hz using hz
  have htX : X ≤ t := le_trans (le_max_left _ _) ht
  have htS : Real.log Smax + 2 ≤ t := le_trans (le_max_right _ _) ht
  have hlogS : 0 < Real.log Smax := Real.log_pos (by linarith)
  have ht1 : 1 < t := by linarith
  -- interior exponents
  let Zk : Fin K → ℤ := fun k => ∑ i, A k i * z (Fin.castAdd (K + 1) i)
  have hZk : ∀ k : Fin K, |t - Zk k * Real.log (pk k)| ≤ δ := by
    intro k
    have hlp := log_prime_pos (hpk k).1
    have h1 : |t * (1 / Real.log (pk k)) - Zk k| ≤ ε * ∑ i, |(A k i : ℝ)| := by
      rw [hA k]
      have : t * ∑ i, (A k i : ℝ) * b i - (Zk k : ℝ) =
          ∑ i, (A k i : ℝ) * (t * b i - z (Fin.castAdd (K + 1) i)) := by
        simp only [Zk]; push_cast
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [this, Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [abs_mul]
      have hzi := hz (Fin.castAdd (K + 1) i)
      rw [hVb i] at hzi
      simp only [θ, Fin.addCases_left, sub_zero] at hzi
      rw [mul_comm ε]
      exact mul_le_mul_of_nonneg_left hzi.le (abs_nonneg _)
    have e : t - Zk k * Real.log (pk k) =
        Real.log (pk k) * (t * (1 / Real.log (pk k)) - Zk k) := by
      field_simp
    have hterm : (∑ i, |(A k i : ℝ)|) * Real.log (pk k) ≤ Cp := by
      calc _ ≤ (∑ i, |(A k i : ℝ)| + 1) * Real.log (pk k) := by nlinarith
        _ ≤ Cp := Finset.single_le_sum
            (f := fun k : Fin K => (∑ i, |(A k i : ℝ)| + 1) * Real.log (pk k))
            (fun k _ => mul_nonneg (by positivity) (log_prime_pos (hpk k).1).le)
            (Finset.mem_univ k)
    rw [e, abs_mul, abs_of_pos hlp]
    calc Real.log (pk k) * |t * (1 / Real.log (pk k)) - Zk k|
        ≤ Real.log (pk k) * (ε * ∑ i, |(A k i : ℝ)|) := mul_le_mul_of_nonneg_left h1 hlp.le
      _ = ε * ((∑ i, |(A k i : ℝ)|) * Real.log (pk k)) := by ring
      _ ≤ ε * Cp := mul_le_mul_of_nonneg_left hterm hεpos.le
      _ ≤ δ := hεCp
  -- boundary exponents
  have hZj : ∀ j : Fin (K + 1), |t + Real.log ((j : ℕ) : ℝ) - Real.log ((s j : ℝ) - 1 / 2) -
      z (Fin.natAdd r j) * Real.log (s j)| < δ := by
    intro j
    have hls := log_prime_pos (hs j).1
    have hzj := hz (Fin.natAdd r j)
    rw [hVs j] at hzj
    simp only [θ, Fin.addCases_right] at hzj
    have e : t + Real.log ((j : ℕ) : ℝ) - Real.log ((s j : ℝ) - 1 / 2) -
        z (Fin.natAdd r j) * Real.log (s j) = Real.log (s j) * (t * (1 / Real.log (s j)) -
        (Real.log ((s j : ℝ) - 1 / 2) - Real.log ((j : ℕ) : ℝ)) / Real.log (s j) -
        z (Fin.natAdd r j)) := by
      field_simp; ring
    have hterm : Real.log (s j) ≤ Cs :=
      Finset.single_le_sum (f := fun j => Real.log (s j))
        (fun j _ => (log_prime_pos (hs j).1).le) (Finset.mem_univ j)
    rw [e, abs_mul, abs_of_pos hls]
    calc _ < Real.log (s j) * ε := mul_lt_mul_of_pos_left hzj hls
      _ ≤ Cs * ε := mul_le_mul_of_nonneg_right hterm hεpos.le
      _ ≤ δ := by rw [mul_comm]; exact hεCs
  -- assemble
  refine ⟨Real.exp t, le_trans htX (by linarith [Real.add_one_le_exp t]), Real.exp_pos t, ?_⟩
  intro n hn1 hn2
  refine cover hK3 (Real.exp_pos t) hη0 hη2 pk (fun k hk _ => ⟨(hpk k).1, (hpk k).2 hk⟩)
    (fun k => if h : k < K then (Zk ⟨k, h⟩).toNat else 0) ?_
    (fun j => if h : j < K + 1 then s ⟨j, h⟩ else 3) ?_
    (fun j => if h : j < K + 1 then (z (Fin.natAdd r ⟨j, h⟩)).toNat else 0) ?_ n hn1 hn2
  · intro k hk2 hkK
    simp only [hkK, ↓reduceDIte]
    obtain ⟨h1, h2⟩ := interior_approx (hpk k).1 hδ1 ht1 (hZk ⟨k, hkK⟩)
    refine ⟨h1, h2.trans (le_of_eq ?_)⟩
    rw [h2δ]
  · intro j hj2 hjK
    have hj : j < K + 1 := by omega
    simp only [hj, ↓reduceDIte]
    exact hs ⟨j, hj⟩
  · intro j hj2 hjK
    have hj : j < K + 1 := by omega
    simp only [hj, ↓reduceDIte]
    exact boundary_approx (hs ⟨j, hj⟩).2 hj2 hη0 hηS (hsS _) hδ0 hδη hη1 htS (hZj ⟨j, hj⟩)


/-! ## Main results -/

/-- **Gap theorem** (conditional only on Emsalem's published hyperplane bound): for every integer
`K ≥ 3` there are arbitrarily large real `R` such that every integer `n ∈ [2R, KR]` satisfies
`d_n < L_n`. -/
theorem gap_theorem (hE : EmsalemHyperplaneBound) (K : ℕ) (hK3 : 3 ≤ K) (X : ℝ) :
    ∃ R : ℝ, X ≤ R ∧ 0 < R ∧ ∀ n : ℕ, 2 * R ≤ n → (n : ℝ) ≤ K * R →
      (harmonic n).den < lcmUpTo n :=
  gap_of_kronecker_fresh kronecker (fresh_of_emsalem hE) K hK3 X

/-- **Main result.** For every real `A` (the case of interest is `A > 1`) there are arbitrarily large `x` such that every
integer `n ∈ [x, A x]` has reduced harmonic denominator `den (H_n) < lcm(1, …, n)`. -/
theorem harmonic_den_gap (hE : EmsalemHyperplaneBound) (A : ℝ) (X : ℝ) :
    ∃ x : ℝ, X ≤ x ∧ ∀ n : ℕ, x ≤ n → (n : ℝ) ≤ A * x → (harmonic n).den < lcmUpTo n := by
  set K : ℕ := max 3 ⌈2 * A⌉₊ with hK
  obtain ⟨R, hXR, hR, hgap⟩ := gap_theorem hE K (le_max_left _ _) (max X 0)
  refine ⟨2 * R, by linarith [le_max_left X 0, le_max_right X 0], fun n hn1 hn2 => hgap n hn1 ?_⟩
  have hKA : 2 * A ≤ K := by
    have h1 : 2 * A ≤ (⌈2 * A⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈2 * A⌉₊ : ℝ) ≤ K := by exact_mod_cast le_max_right _ _
    linarith
  calc (n : ℝ) ≤ A * (2 * R) := hn2
    _ = (2 * A) * R := by ring
    _ ≤ K * R := mul_le_mul_of_nonneg_right hKA hR.le

/-- `fullDenCount x = G(x) = #{1 ≤ n ≤ x : d_n = L_n}`. -/
noncomputable def fullDenCount (x : ℝ) : ℕ :=
  ((Finset.Icc 1 ⌊x⌋₊).filter (fun n => (harmonic n).den = lcmUpTo n)).card

/-- **Shiu's conjecture** (P. Shiu, *The denominators of harmonic numbers*, arXiv:1607.02863,
p. 2): there are positive constants `c, C` with `c x / log x < G(x) < C x / log x` for all
`x > 1`. We use the non-strict bounds `≤`, which give a weaker conjecture and hence a
stronger refutation; the strict version is implied. -/
def ShiuConjecture : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ x : ℝ, 1 < x →
    c * x / Real.log x ≤ fullDenCount x ∧ (fullDenCount x : ℝ) ≤ C * x / Real.log x

/-- The weaker, eventual form of Shiu's two bounds. -/
def ShiuConjectureEventually : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x →
    c * x / Real.log x ≤ fullDenCount x ∧ (fullDenCount x : ℝ) ≤ C * x / Real.log x

lemma fullDenCount_eq_of_gap {R : ℝ} {K : ℕ} (hR : 0 < R) (hK : 2 ≤ K)
    (hgap : ∀ n : ℕ, 2 * R ≤ n → (n : ℝ) ≤ K * R → (harmonic n).den < lcmUpTo n) :
    fullDenCount (K * R) = fullDenCount (2 * R) := by
  unfold fullDenCount
  congr 1
  have hmono : ⌊2 * R⌋₊ ≤ ⌊(K : ℝ) * R⌋₊ := Nat.floor_le_floor (by
    have : (2 : ℝ) ≤ K := by exact_mod_cast hK
    nlinarith)
  ext n
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨⟨h1, ?_⟩, h3⟩
    by_contra hlt
    push Not at hlt
    have hgt : 2 * R < n := Nat.lt_of_floor_lt hlt
    have hle : (n : ℝ) ≤ K * R := by
      have := Nat.floor_le (show (0 : ℝ) ≤ K * R by positivity)
      have h2' : (n : ℝ) ≤ ⌊(K : ℝ) * R⌋₊ := by exact_mod_cast h2
      linarith
    have := hgap n hgt.le hle
    omega
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨h1, h2.trans hmono⟩, h3⟩

/-- **Shiu's two bounds fail**, even in their eventual form. -/
theorem not_shiuConjectureEventually (hE : EmsalemHyperplaneBound) :
    ¬ ShiuConjectureEventually := by
  rintro ⟨c, C, hc, hC, X₀, hX⟩
  set K : ℕ := max 3 (⌈4 * C / c⌉₊ + 1) with hK
  have hK3 : 3 ≤ K := le_max_left _ _
  have hKr : 4 * C / c < K := by
    have h1 : 4 * C / c ≤ (⌈4 * C / c⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ((⌈4 * C / c⌉₊ + 1 : ℕ) : ℝ) ≤ K := by exact_mod_cast le_max_right _ _
    push_cast at h2
    linarith
  have hcK : 4 * C < c * K := by
    rw [div_lt_iff₀ hc] at hKr; linarith
  obtain ⟨R, hXR, hR, hgap⟩ := gap_theorem hE K hK3 (max X₀ ((K : ℝ) + 1))
  have hRK : (K : ℝ) + 1 ≤ R := le_trans (le_max_right _ _) hXR
  have hRX : X₀ ≤ R := le_trans (le_max_left _ _) hXR
  have hK0 : (3 : ℝ) ≤ K := by exact_mod_cast hK3
  have hcount := fullDenCount_eq_of_gap hR (by omega) hgap
  obtain ⟨h1, -⟩ := hX (K * R) (by nlinarith)
  obtain ⟨-, h2⟩ := hX (2 * R) (by linarith)
  rw [hcount] at h1
  have hlt := h1.trans h2
  set a := Real.log (K * R) with ha
  set b := Real.log (2 * R) with hb
  have hb0 : 0 < b := Real.log_pos (by linarith)
  have ha0 : 0 < a := Real.log_pos (by nlinarith)
  have hab : a < 2 * b := by
    have : (K : ℝ) * R < (2 * R) ^ 2 := by nlinarith
    have h := Real.log_lt_log (by positivity) this
    rw [Real.log_pow] at h
    push_cast at h
    rw [ha, hb]; linarith
  rw [div_le_div_iff₀ ha0 hb0] at hlt
  -- c K R b < 2 C R a < 4 C R b
  have h3 : C * (2 * R) * a < C * (2 * R) * (2 * b) :=
    mul_lt_mul_of_pos_left hab (by positivity)
  have h4 : c * K * (R * b) < 4 * C * (R * b) := by nlinarith
  have h5 : c * K < 4 * C := lt_of_mul_lt_mul_right h4 (by positivity)
  linarith

/-- **Shiu's conjecture is false** (conditional only on Emsalem's published hyperplane bound). -/
theorem not_shiuConjecture (hE : EmsalemHyperplaneBound) : ¬ ShiuConjecture := by
  rintro ⟨c, C, hc, hC, hX⟩
  exact not_shiuConjectureEventually hE ⟨c, C, hc, hC, 2, fun x hx => hX x (by linarith)⟩


end ShiuHarmonicDenominators

