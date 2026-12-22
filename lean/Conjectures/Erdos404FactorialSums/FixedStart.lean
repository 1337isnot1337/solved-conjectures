import Conjectures.Erdos404FactorialSums.Transfer
import Mathlib.Data.ENat.Lattice

/-!
# Erdős #404, fixed start: the main theorem

`fixed-start.md`, Theorem: there is an absolute `c > 0` such that for all sufficiently large
primes `p` and all `1 ≤ a ≤ p/2`,
`f(a,p) ≥ exp(c (log p)^2 / log log p)`, where `f(a,p)` is the supremum (in `ℕ∞`) of
`v_p(∑_{k ∈ A} k!)` over finite sets `A` of positive integers with least element `a`.
-/

namespace Erdos404FactorialSums

open Finset

/-- `f(a,p)`: the supremum, in `ℕ∞`, of `v_p(∑_{k ∈ A} k!)` over finite sets `A` of natural
numbers whose least element is `a` (for `a ≥ 1` these are finite sets of distinct positive
integers with least element `a`). -/
noncomputable def f (a p : ℕ) : ℕ∞ :=
  ⨆ (A : Finset ℕ) (_ : a ∈ A ∧ ∀ k ∈ A, a ≤ k), ((padicValNat p (∑ k ∈ A, k.factorial) : ℕ) : ℕ∞)

theorem le_f {a p : ℕ} (A : Finset ℕ) (haA : a ∈ A) (hmin : ∀ k ∈ A, a ≤ k) :
    ((padicValNat p (∑ k ∈ A, k.factorial) : ℕ) : ℕ∞) ≤ f a p :=
  le_iSup₂_of_le (f := fun (A : Finset ℕ) (_ : a ∈ A ∧ ∀ k ∈ A, a ≤ k) =>
    ((padicValNat p (∑ k ∈ A, k.factorial) : ℕ) : ℕ∞)) A ⟨haA, hmin⟩ le_rfl

theorem coverProp_mono {C C' : ℝ} (h : CoverProp C) (hCC : C ≤ C') : CoverProp C' := by
  intro q hq a N u hu hrec hN b
  refine h q hq a N u hu hrec (le_trans ?_ hN) b
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hCC (Real.sqrt_nonneg _))

theorem log_le_two_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx)
  rw [Real.log_sqrt hx.le] at h1
  linarith

theorem log_le_div_of_large {K L : ℝ} (hK : 0 < K) (hL : 4 * K ^ 2 ≤ L) :
    Real.log L ≤ L / K := by
  have hL0 : 0 < L := lt_of_lt_of_le (by positivity) hL
  have hs : 2 * K ≤ Real.sqrt L := (Real.le_sqrt (by positivity) hL0.le).mpr (by nlinarith)
  have hsq := Real.sq_sqrt hL0.le
  rw [le_div_iff₀ hK]
  have := log_le_two_sqrt hL0
  nlinarith [Real.sqrt_nonneg L]

/-- Quantitative core: explicit constants in terms of a covering constant `C ≥ 1`. -/
theorem fixed_start_of_cover {C : ℝ} (hC1 : 1 ≤ C) (hcov : CoverProp C) (p : ℕ) (hp : p.Prime)
    (hp16 : 16 ≤ p) (hlog : max (Real.exp 1) (4 * (8 * C ^ 2) ^ 2) ≤ Real.log p)
    (a : ℕ) (ha : 1 ≤ a) (hap : 2 * a ≤ p) :
    ∃ A : Finset ℕ, a ∈ A ∧ (∀ k ∈ A, a ≤ k) ∧
      Real.exp (1 / (8 * C ^ 2) * Real.log p ^ 2 / Real.log (Real.log p)) ≤
        padicValNat p (∑ k ∈ A, k.factorial) := by
  have : Fact p.Prime := ⟨hp⟩
  set L := Real.log p with hLdef
  set M := Real.log L with hMdef
  have hC0 : 0 < C := by linarith
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hL1 : Real.exp 1 ≤ L := le_trans (le_max_left _ _) hlog
  have hLK : 4 * (8 * C ^ 2) ^ 2 ≤ L := le_trans (le_max_right _ _) hlog
  have hL0 : 0 < L := lt_of_lt_of_le (Real.exp_pos 1) hL1
  have hM1 : 1 ≤ M := by
    have := Real.log_le_log (Real.exp_pos 1) hL1
    rwa [Real.log_exp] at this
  have hM0 : 0 < M := by linarith
  have hMK : M ≤ L / (8 * C ^ 2) := log_le_div_of_large (by positivity) hLK
  have hMK' : M * (8 * C ^ 2) ≤ L := by rwa [le_div_iff₀ (by positivity)] at hMK
  set c0 : ℝ := 1 / (4 * C ^ 2) with hc0
  have hc0pos : 0 < c0 := by positivity
  have hc0le : c0 ≤ 1 / 4 := by
    rw [hc0, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  set r : ℝ := c0 * L / M with hr
  have hrM : r * M = c0 * L := by rw [hr]; field_simp
  have hr2 : 2 ≤ r := by
    rw [hr, le_div_iff₀ hM0, hc0]
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
    nlinarith
  set H := ⌊r⌋₊ with hH
  have hH1 : 1 ≤ H := Nat.le_floor (by norm_num; linarith)
  have hHle : (H : ℝ) ≤ r := Nat.floor_le (by linarith)
  have hHge : r - 1 < H := by have := Nat.lt_floor_add_one r; linarith
  -- the row covering
  have hq3 : 3 ≤ p ^ (2 * H) := by
    have : p ^ 1 ≤ p ^ (2 * H) := Nat.pow_le_pow_right hp.pos (by omega)
    rw [pow_one] at this; omega
  have hrowN : Real.exp (C * Real.sqrt (Real.log ((p ^ (2 * H) : ℕ) : ℝ) *
      Real.log (Real.log ((p ^ (2 * H) : ℕ) : ℝ)))) ≤ (p : ℝ) := by
    have hX : Real.log ((p ^ (2 * H) : ℕ) : ℝ) = (2 * H : ℝ) * L := by
      rw [Nat.cast_pow, Real.log_pow]; push_cast; ring
    rw [hX]
    set X : ℝ := 2 * H * L with hXdef
    have hX0 : 0 < X := by
      have : (1 : ℝ) ≤ H := by exact_mod_cast hH1
      positivity
    have hXr : X ≤ 2 * r * L := by
      rw [hXdef]; nlinarith
    have hXL : X ≤ L ^ 2 := by
      have : 2 * r ≤ L := by
        have : 2 * r * M ≤ L * M := by
          rw [mul_assoc, hrM]; nlinarith
        nlinarith
      nlinarith
    have hlogX : Real.log X ≤ 2 * M := by
      have := Real.log_le_log hX0 hXL
      rw [Real.log_pow] at this; push_cast at this; exact this
    have hprod : X * Real.log X ≤ (L / C) ^ 2 := by
      have h1 : X * Real.log X ≤ X * (2 * M) := mul_le_mul_of_nonneg_left hlogX hX0.le
      have h2 : X * (2 * M) ≤ 2 * r * L * (2 * M) := mul_le_mul_of_nonneg_right hXr (by linarith)
      have h3 : 2 * r * L * (2 * M) = (L / C) ^ 2 := by
        have : 2 * r * L * (2 * M) = 4 * (r * M) * L := by ring
        rw [this, hrM, hc0]; field_simp
      linarith
    have hsq : Real.sqrt (X * Real.log X) ≤ L / C := by
      calc Real.sqrt (X * Real.log X) ≤ Real.sqrt ((L / C) ^ 2) := Real.sqrt_le_sqrt hprod
        _ = L / C := Real.sqrt_sq (by positivity)
    calc Real.exp (C * Real.sqrt (X * Real.log X)) ≤ Real.exp (C * (L / C)) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsq hC0.le)
      _ = p := by rw [mul_div_cancel₀ _ hC0.ne', hLdef, Real.exp_log hp0]
  have hrow : ∀ m : ℕ, ∀ b : ZMod (p ^ (2 * H)), ∃ S ⊆ range p,
      ∑ i ∈ S, (((p * m + 1).ascFactorial (i + 0) : ℕ) : ZMod (p ^ (2 * H))) = b := by
    intro m
    refine asc_cover hcov hp (2 * H) hq3 (p * m + 1) 0 p ?_ hrowN
    intro j hj hdvd
    have h1 : p ∣ 1 + j := by
      have : p * m + 1 + j = p * m + (1 + j) := by ring
      rw [this] at hdvd
      exact (Nat.dvd_add_right (dvd_mul_right p m)).mp hdvd
    have := Nat.le_of_dvd (by omega) h1
    omega
  -- the base step
  have hbaseN : Real.exp (C * Real.sqrt (Real.log ((p ^ 1 : ℕ) : ℝ) *
      Real.log (Real.log ((p ^ 1 : ℕ) : ℝ)))) ≤ ((p - 1 - a : ℕ) : ℝ) := by
    rw [pow_one]
    have hLM : L * M ≤ (L / (2 * C)) ^ 2 := by
      have : L * M * (8 * C ^ 2) ≤ L * L := by nlinarith
      rw [div_pow, le_div_iff₀ (by positivity)]
      nlinarith
    have hsq : Real.sqrt (L * M) ≤ L / (2 * C) := by
      calc Real.sqrt (L * M) ≤ Real.sqrt ((L / (2 * C)) ^ 2) := Real.sqrt_le_sqrt hLM
        _ = L / (2 * C) := Real.sqrt_sq (by positivity)
    have h1 : Real.exp (C * Real.sqrt (L * M)) ≤ Real.exp (L / 2) := by
      apply Real.exp_le_exp.mpr
      calc C * Real.sqrt (L * M) ≤ C * (L / (2 * C)) := mul_le_mul_of_nonneg_left hsq hC0.le
        _ = L / 2 := by field_simp
    set y := Real.exp (L / 2) with hy
    have hy0 : 0 < y := Real.exp_pos _
    have hy2 : y * y = p := by
      rw [hy, ← Real.exp_add, add_halves, hLdef, Real.exp_log hp0]
    have hp16' : (16 : ℝ) ≤ p := by exact_mod_cast hp16
    have hcast : ((p - 1 - a : ℕ) : ℝ) = p - 1 - a := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    have hap' : 2 * (a : ℝ) ≤ p := by exact_mod_cast hap
    rw [hcast]
    have hy4 : 4 ≤ y := by
      by_contra hc
      push Not at hc
      have := mul_lt_mul'' hc hc hy0.le hy0.le
      linarith
    have hyy : y ≤ y * y / 2 - 1 := by
      have := mul_nonneg (sub_nonneg.mpr hy4) hy0.le
      linarith
    linarith
  have hbase : ∀ b : ZMod (p ^ 1), ∃ S ⊆ range (p - 1 - a),
      ∑ j ∈ S, (((a + 1).ascFactorial (j + 1) : ℕ) : ZMod (p ^ 1)) = b := by
    refine asc_cover hcov hp 1 (by rw [pow_one]; omega) (a + 1) 1 (p - 1 - a) ?_ hbaseN
    intro j hj hdvd
    have := Nat.le_of_dvd (by omega) hdvd
    omega
  obtain ⟨A, haA, hmin, hval⟩ := fixed_start_core p H a hH1 ha hap hrow hbase
  refine ⟨A, haA, hmin, ?_⟩
  -- the numerical bound
  have hpH : p ^ H ≤ p ^ (2 * H) - 1 := by
    have h2 : 2 ≤ p ^ H := le_trans (by omega) (Nat.le_self_pow (by omega) p)
    have : p ^ (2 * H) = p ^ H * p ^ H := by rw [two_mul, pow_add]
    rw [this]
    have : 2 * p ^ H ≤ p ^ H * p ^ H := Nat.mul_le_mul_right _ h2
    omega
  have hnat : p ^ H ≤ padicValNat p (∑ k ∈ A, k.factorial) := le_trans hpH hval
  have hreal : ((p : ℝ)) ^ H ≤ (padicValNat p (∑ k ∈ A, k.factorial) : ℝ) := by
    exact_mod_cast hnat
  refine le_trans ?_ hreal
  rw [← Real.exp_log hp0, ← Real.exp_nat_mul, ← hLdef]
  apply Real.exp_le_exp.mpr
  have hc : 1 / (8 * C ^ 2) * L ^ 2 / M = r / 2 * L := by
    rw [hr, hc0]; field_simp; ring
  rw [hc]
  have : r / 2 ≤ H := by linarith
  nlinarith

/-- **Erdős #404, fixed start (main theorem, witness form).** There is an absolute `c > 0` such
that for all sufficiently large primes `p` and all `1 ≤ a ≤ p/2` there is a finite set `A` of
positive integers with least element `a` and
`v_p(∑_{k ∈ A} k!) ≥ exp(c (log p)^2 / log log p)`. -/
theorem fixed_start_witness : ∃ c : ℝ, 0 < c ∧ ∃ P₀ : ℕ, ∀ p : ℕ, p.Prime → P₀ ≤ p →
    ∀ a : ℕ, 1 ≤ a → 2 * a ≤ p →
      ∃ A : Finset ℕ, a ∈ A ∧ (∀ k ∈ A, a ≤ k) ∧
        Real.exp (c * Real.log p ^ 2 / Real.log (Real.log p)) ≤
          padicValNat p (∑ k ∈ A, k.factorial) := by
  obtain ⟨C₀, -, hcov₀⟩ := coverProp_exists
  set C := max C₀ 1 with hC
  have hC1 : 1 ≤ C := le_max_right _ _
  have hcov : CoverProp C := coverProp_mono hcov₀ (le_max_left _ _)
  set T := max (Real.exp 1) (4 * (8 * C ^ 2) ^ 2)
  refine ⟨1 / (8 * C ^ 2), by positivity, max 16 ⌈Real.exp T⌉₊, ?_⟩
  intro p hp hP a ha hap
  have hp16 : 16 ≤ p := le_trans (le_max_left _ _) hP
  have hpT : Real.exp T ≤ p := Nat.ceil_le.mp (le_trans (le_max_right _ _) hP)
  have hlog : T ≤ Real.log p := by
    rw [Real.le_log_iff_exp_le (by exact_mod_cast hp.pos)]; exact hpT
  exact fixed_start_of_cover hC1 hcov p hp hp16 hlog a ha hap

/-- **Erdős #404, fixed start (main theorem, `ℕ∞` form).** There is an absolute `c > 0` such
that for all sufficiently large primes `p` and all `1 ≤ a ≤ p/2`,
`f(a,p) ≥ exp(c (log p)^2 / log log p)` (the real bound is rounded up to a natural number,
which is equivalent because `f(a,p)` takes values in `ℕ∞`). -/
theorem fixed_start : ∃ c : ℝ, 0 < c ∧ ∃ P₀ : ℕ, ∀ p : ℕ, p.Prime → P₀ ≤ p →
    ∀ a : ℕ, 1 ≤ a → 2 * a ≤ p →
      ((⌈Real.exp (c * Real.log p ^ 2 / Real.log (Real.log p))⌉₊ : ℕ) : ℕ∞) ≤ f a p := by
  obtain ⟨c, hc, P₀, h⟩ := fixed_start_witness
  refine ⟨c, hc, P₀, fun p hp hP a ha hap => ?_⟩
  obtain ⟨A, haA, hmin, hv⟩ := h p hp hP a ha hap
  refine le_trans ?_ (le_f A haA hmin)
  exact_mod_cast Nat.ceil_le.mpr hv

/-- **Consequence.** `f(1,p)` exceeds every fixed power of `p` for all sufficiently large
primes `p`. -/
theorem f_one_gt_pow (k : ℕ) : ∃ P₀ : ℕ, ∀ p : ℕ, p.Prime → P₀ ≤ p →
    ((p ^ k : ℕ) : ℕ∞) < f 1 p := by
  obtain ⟨c, hc, P₀, h⟩ := fixed_start_witness
  set T := max (Real.exp 1) ((2 * k / c) ^ 2 + 1)
  refine ⟨max (max P₀ 2) ⌈Real.exp T⌉₊, fun p hp hP => ?_⟩
  have hp2 : 2 ≤ p := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hP
  obtain ⟨A, haA, hmin, hv⟩ :=
    h p hp (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hP) 1 le_rfl (by omega)
  refine lt_of_lt_of_le ?_ (le_f A haA hmin)
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hpT : Real.exp T ≤ p := Nat.ceil_le.mp (le_trans (le_max_right _ _) hP)
  have hlog : T ≤ Real.log p := by
    rw [Real.le_log_iff_exp_le hp0]; exact hpT
  set L := Real.log p with hLdef
  set M := Real.log L
  have hL1 : Real.exp 1 ≤ L := le_trans (le_max_left _ _) hlog
  have hL2 : (2 * k / c) ^ 2 + 1 ≤ L := le_trans (le_max_right _ _) hlog
  have hL0 : 0 < L := lt_of_lt_of_le (Real.exp_pos 1) hL1
  have hM1 : 1 ≤ M := by
    have := Real.log_le_log (Real.exp_pos 1) hL1
    rwa [Real.log_exp] at this
  have hM2 : M ≤ 2 * Real.sqrt L := log_le_two_sqrt hL0
  have hsL : 2 * k / c < Real.sqrt L := by
    rw [Real.lt_sqrt (by positivity)]; linarith
  have hsq := Real.sq_sqrt hL0.le
  -- k * M < c * L
  have hkM : (k : ℝ) * M < c * L := by
    have h1 : (k : ℝ) * M ≤ k * (2 * Real.sqrt L) :=
      mul_le_mul_of_nonneg_left hM2 (Nat.cast_nonneg k)
    have h2 : 2 * (k : ℝ) < c * Real.sqrt L := by
      rw [div_lt_iff₀ hc] at hsL; linarith
    have h3 : (k : ℝ) * (2 * Real.sqrt L) < c * Real.sqrt L * Real.sqrt L := by
      have hs0 : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL0
      nlinarith
    rw [mul_assoc, Real.mul_self_sqrt hL0.le] at h3
    linarith
  have hlt : ((p ^ k : ℕ) : ℝ) < Real.exp (c * L ^ 2 / M) := by
    rw [Nat.cast_pow, ← Real.exp_log hp0, ← Real.exp_nat_mul, ← hLdef]
    apply Real.exp_lt_exp.mpr
    rw [lt_div_iff₀ (by linarith)]
    nlinarith
  have := lt_of_lt_of_le hlt hv
  exact_mod_cast this

end Erdos404FactorialSums
