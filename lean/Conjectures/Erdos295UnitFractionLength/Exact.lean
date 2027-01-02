import Conjectures.Erdos295UnitFractionLength.Statements
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Order.Filter.Basic

/-!
# Exact ingredients of the proof

* `reciprocal_loss` and `reciprocal_loss_nonneg`: the exact identity (7) and the sign of its
  terms.
* `two_mul_sum_dist_below`, `two_mul_sum_dist_above`: `t` distinct omissions (insertions) have
  distances from `M` summing to at least `t(t-1)/2` (`t(t+1)/2`).
* `dvd_choose_mul_lcm`, `lcm_Ioc_dvd`: the lcm of `m` consecutive integers ending at `b`
  divides `C(b, m) · lcm(1, …, m)` (Section 2, proof of (10)).
* `prime_dvd_den_residue`: the residue `1/u` or `1/u ± 1/v` of a prime `p > u + v` cannot
  cancel (Section 3).
* `sum_log_le_logDen`: distinct primes dividing the denominator contribute their logarithms.
* `eq_zero_of_logDen_le`: a nonzero rational cannot be smaller than the reciprocal of its
  denominator (Section 4).
* `logDen_one_sub`: `H(1 - u) = H(u)` (display (9)).
* `exists_sieve_parameters`: for `θ₀ < θ < 1/2` the parameters `ρ, β` of (4) exist.
-/

namespace Erdos295UnitFractionLength

open Finset Real Filter Topology

/-! ### The exact reciprocal loss (7) -/

/-- **Display (7), exact form.** If `|D| = |J|` for `J = [N, M]`, then
`s(J) - s(D) = ∑_{b ∈ J \ D} (1/b - 1/M) + ∑_{b ∈ D \ J} (1/M - 1/b)`. -/
theorem reciprocal_loss {N M : ℕ} {D : Finset ℕ} (hcard : D.card = (Icc N M).card) :
    recip (Icc N M) - recip D =
      ∑ b ∈ Icc N M \ D, (1 / (b : ℚ) - 1 / M) + ∑ b ∈ D \ Icc N M, (1 / (M : ℚ) - 1 / b) := by
  have h1 := sum_sdiff_sub_sum_sdiff (s₁ := D) (s₂ := Icc N M) (f := fun b : ℕ => 1 / (b : ℚ))
  have hc1 := card_sdiff_add_card_inter (Icc N M) D
  have hc2 := card_sdiff_add_card_inter D (Icc N M)
  rw [inter_comm] at hc2
  have hc : (Icc N M \ D).card = (D \ Icc N M).card := by omega
  simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, hc]
  unfold recip
  rw [← h1]; ring

/-- The terms of (7) are nonnegative when `D ⊆ [N, ∞)` and `N ≥ 1`. -/
theorem reciprocal_loss_nonneg {N M : ℕ} (hN : 1 ≤ N) (hNM : N ≤ M) {D : Finset ℕ}
    (hD : ∀ b ∈ D, N ≤ b) :
    (∀ b ∈ Icc N M \ D, 0 ≤ 1 / (b : ℚ) - 1 / M) ∧ (∀ b ∈ D \ Icc N M, 0 ≤ 1 / (M : ℚ) - 1 / b) := by
  constructor
  · intro b hb
    have hb' := mem_Icc.1 (mem_sdiff.1 hb).1
    have : (1 : ℚ) / M ≤ 1 / b := one_div_le_one_div_of_le (by exact_mod_cast (by omega : 0 < b))
      (by exact_mod_cast hb'.2)
    linarith
  · intro b hb
    have hbD := (mem_sdiff.1 hb)
    have hNb := hD b hbD.1
    have hMb : M < b := by
      by_contra hc; exact hbD.2 (mem_Icc.2 ⟨hNb, by omega⟩)
    have : (1 : ℚ) / b ≤ 1 / M := one_div_le_one_div_of_le (by exact_mod_cast (by omega : 0 < M))
      (by exact_mod_cast hMb.le)
    linarith

/-! ### Distances of omissions and insertions -/

/-- `t` distinct integers at most `M` have distances from `M` with sum at least `t(t-1)/2`. -/
theorem two_mul_sum_dist_below (M : ℕ) :
    ∀ t (T : Finset ℕ), T.card = t → (∀ b ∈ T, b ≤ M) → t * (t - 1) ≤ 2 * ∑ b ∈ T, (M - b) := by
  intro t
  induction t with
  | zero => intros; simp
  | succ t ih =>
    intro T hT hTM
    have hne : T.Nonempty := card_pos.1 (by omega)
    set x := T.min' hne
    have hx : x ∈ T := T.min'_mem hne
    have hsub : T ⊆ Icc x M := fun b hb => mem_Icc.2 ⟨T.min'_le b hb, hTM b hb⟩
    have hc := card_le_card hsub
    rw [Nat.card_Icc, hT] at hc
    have := ih (T.erase x) (by rw [card_erase_of_mem hx, hT]; rfl)
      (fun b hb => hTM b (mem_of_mem_erase hb))
    rw [← sum_erase_add _ _ hx]
    have : (t + 1) * (t + 1 - 1) = t * (t - 1) + 2 * t := by
      rcases t with _ | t
      · simp
      · simp; ring
    omega

/-- `t` distinct integers greater than `M` have distances from `M` with sum at least
`t(t+1)/2`. -/
theorem two_mul_sum_dist_above (M : ℕ) :
    ∀ t (T : Finset ℕ), T.card = t → (∀ b ∈ T, M < b) → t * (t + 1) ≤ 2 * ∑ b ∈ T, (b - M) := by
  intro t
  induction t with
  | zero => intros; simp
  | succ t ih =>
    intro T hT hTM
    have hne : T.Nonempty := card_pos.1 (by omega)
    set x := T.max' hne
    have hx : x ∈ T := T.max'_mem hne
    have hsub : T ⊆ Ioc M x := fun b hb => mem_Ioc.2 ⟨hTM b hb, T.le_max' b hb⟩
    have hc := card_le_card hsub
    rw [Nat.card_Ioc, hT] at hc
    have := ih (T.erase x) (by rw [card_erase_of_mem hx, hT]; rfl)
      (fun b hb => hTM b (mem_of_mem_erase hb))
    rw [← sum_erase_add _ _ hx]
    have : (t + 1) * (t + 1 + 1) = t * (t + 1) + 2 * (t + 1) := by ring
    omega

/-! ### The lcm of consecutive integers -/

/-- Each of the `m` consecutive integers ending at `b` divides `C(b, m) · lcm(1, …, m)`. -/
theorem dvd_choose_mul_lcm {m b x : ℕ} (hmb : m ≤ b) (hx1 : b - m < x) (hx2 : x ≤ b) :
    x ∣ b.choose m * (Icc 1 m).lcm id := by
  have hx0 : 0 < x := by omega
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p j hp hpj
  have : Fact p.Prime := ⟨hp⟩
  have hp1 : 1 < p := hp.one_lt
  set a := Nat.log p m with ha
  by_cases hja : j ≤ a
  · -- `p^j ≤ p^a ≤ m` divides the lcm
    rcases Nat.eq_zero_or_pos m with hm0 | hm0
    · subst hm0
      have : j = 0 := by simp [ha] at hja; omega
      subst this; simp
    have hpa : p ^ a ≤ m := Nat.pow_log_le_self p hm0.ne'
    have hpa1 : 1 ≤ p ^ a := Nat.one_le_pow _ _ (by omega)
    have h1 : p ^ a ∣ (Icc 1 m).lcm id := dvd_lcm (s := Icc 1 m) (f := id)
      (mem_Icc.2 ⟨hpa1, hpa⟩)
    exact (pow_dvd_pow p hja).trans (h1.trans (dvd_mul_left _ _))
  · replace hja := not_le.1 hja
    -- Kummer: the carries at the indices `a < i ≤ j`
    have hlt : Nat.log p b < Nat.log p b + 1 := by omega
    have hK := padicValNat_choose (p := p) (n := b) (k := m) hmb hlt
    have hjb : j ≤ Nat.log p b := by
      have : p ^ j ≤ b := (Nat.le_of_dvd hx0 hpj).trans hx2
      exact Nat.le_log_of_pow_le hp1 this
    have hsub : Ioc a j ⊆ {i ∈ Ico 1 (Nat.log p b + 1) | p ^ i ≤ m % p ^ i + (b - m) % p ^ i} := by
      intro i hi
      have hi' := mem_Ioc.1 hi
      rw [mem_filter, mem_Ico]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      have hpi : p ^ i ∣ x := (pow_dvd_pow p hi'.2).trans hpj
      have hmi : m < p ^ i := by
        have := Nat.lt_pow_succ_log_self hp1 m
        exact this.trans_le (Nat.pow_le_pow_right (by omega) (by omega))
      rw [Nat.mod_eq_of_lt hmi]
      obtain ⟨c, hc⟩ := hpi
      -- `b - m = p^i c - r` with `1 ≤ r ≤ m`
      set r := x - (b - m) with hr
      have hr1 : 1 ≤ r := by omega
      have hrm : r ≤ m := by omega
      have hbm : b - m + r = p ^ i * c := by omega
      have hc1 : 1 ≤ c := by
        rcases Nat.eq_zero_or_pos c with h | h
        · rw [h] at hc; omega
        · exact h
      have hmod : (b - m) % p ^ i = p ^ i - r := by
        have e : b - m = (p ^ i - r) + p ^ i * (c - 1) := by
          have : p ^ i * c = p ^ i * (c - 1) + p ^ i := by
            rcases c with _ | c
            · omega
            · simp [Nat.mul_succ]
          omega
        rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      rw [hmod]; omega
    have hcard := card_le_card hsub
    rw [Nat.card_Ioc, ← hK] at hcard
    have h1 : p ^ (j - a) ∣ b.choose m :=
      (pow_dvd_pow p hcard).trans pow_padicValNat_dvd
    rcases Nat.eq_zero_or_pos m with hm0 | hm0
    · subst hm0
      simp only [Nat.choose_zero_right, one_mul] at h1 ⊢
      have : a = 0 := by simp [ha]
      rw [this, Nat.sub_zero] at h1
      exact h1.trans (by simp)
    have hpa : p ^ a ≤ m := Nat.pow_log_le_self p hm0.ne'
    have hpa1 : 1 ≤ p ^ a := Nat.one_le_pow _ _ (by omega)
    have h2 : p ^ a ∣ (Icc 1 m).lcm id := dvd_lcm (s := Icc 1 m) (f := id)
      (mem_Icc.2 ⟨hpa1, hpa⟩)
    have : p ^ j = p ^ (j - a) * p ^ a := by rw [← pow_add]; congr 1; omega
    rw [this]
    exact mul_dvd_mul h1 h2

/-- **The lcm bound of Section 2.** The lcm of the `m` consecutive integers ending at `b`
divides `C(b, m) · lcm(1, …, m)`. -/
theorem lcm_Ioc_dvd {m b : ℕ} (hmb : m ≤ b) :
    (Ioc (b - m) b).lcm id ∣ b.choose m * (Icc 1 m).lcm id :=
  Finset.lcm_dvd fun x hx => by
    have := mem_Ioc.1 hx
    exact dvd_choose_mul_lcm hmb this.1 this.2

/-! ### Residues modulo a large prime -/

/-- **The residue at a large prime (Section 3).** Let `p` be prime and let `w` be a rational
whose denominator is prime to `p`. If `ε ∈ {0, 1, -1}`, `u, v ≥ 1`, `u ≠ v` when `ε ≠ 0`, and
`u + v < p`, then `p` divides the denominator of `1/(pu) + ε/(pv) + w`. -/
theorem prime_dvd_den_residue {p : ℕ} (hp : p.Prime) {w : ℚ} (hw : ¬ p ∣ w.den) {u v : ℕ}
    {ε : ℤ} (hu : 0 < u) (hv : 0 < v) (hε : ε = 0 ∨ ε = 1 ∨ ε = -1) (huv : ε ≠ 0 → u ≠ v)
    (hlt : u + v < p) :
    p ∣ (1 / ((p * u : ℕ) : ℚ) + ε / ((p * v : ℕ) : ℚ) + w).den := by
  by_contra hc
  set t := 1 / ((p * u : ℕ) : ℚ) + ε / ((p * v : ℕ) : ℚ) + w with ht
  set y := t - w with hy
  have hyden : ¬ p ∣ y.den := by
    intro hd
    have := hd.trans (Rat.sub_den_dvd t w)
    rcases (Nat.Prime.dvd_mul hp).1 this with h | h
    · exact hc h
    · exact hw h
  have hp0 : (0 : ℚ) < p := by exact_mod_cast hp.pos
  have hu0 : (0 : ℚ) < u := by exact_mod_cast hu
  have hv0 : (0 : ℚ) < v := by exact_mod_cast hv
  set n : ℤ := v + ε * u with hn
  have hyn : y * (p * u * v) = n := by
    rw [hy, ht, hn]; push_cast; field_simp; ring
  have key : (n : ℚ) * y.den = y.num * (p * u * v) := by
    rw [← hyn, ← Rat.mul_den_eq_num]; ring
  have keyZ : n * (y.den : ℤ) = y.num * (p * u * v) := by exact_mod_cast key
  have hdvd : (p : ℤ) ∣ n * (y.den : ℤ) := ⟨y.num * u * v, by rw [keyZ]; ring⟩
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
  rcases hpZ.dvd_or_dvd hdvd with h | h
  · -- `0 < |n| < p`
    have hn0 : n ≠ 0 := by
      rcases hε with h0 | h1 | h1
      · rw [hn, h0]; omega
      · rw [hn, h1]; omega
      · have := huv (by rw [h1]; omega)
        rw [hn, h1]; omega
    have hnabs : n.natAbs < p := by
      rcases hε with h0 | h1 | h1 <;> rw [hn] <;> [rw [h0]; rw [h1]; rw [h1]] <;> omega
    exact hn0 (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h (by simpa using hnabs))
  · exact hyden (by exact_mod_cast h)

/-- Distinct primes dividing the denominator contribute the sum of their logarithms to `H`. -/
theorem sum_log_le_logDen {q : ℚ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ∣ q.den) :
    ∑ p ∈ P, Real.log p ≤ logDen q := by
  have hdvd : ∏ p ∈ P, p ∣ q.den :=
    Finset.prod_primes_dvd q.den (fun p hp => (hP p hp).1.prime) (fun p hp => (hP p hp).2)
  have hle : ∏ p ∈ P, p ≤ q.den := Nat.le_of_dvd q.den_pos hdvd
  have hpos : ∀ p ∈ P, (p : ℝ) ≠ 0 := fun p hp => by exact_mod_cast (hP p hp).1.ne_zero
  rw [← Real.log_prod hpos, logDen]
  apply Real.log_le_log
  · exact Finset.prod_pos fun p hp => by exact_mod_cast (hP p hp).1.pos
  · rw [← Nat.cast_prod]; exact_mod_cast hle

/-! ### Small rationals -/

/-- A nonzero rational is at least the reciprocal of its denominator in absolute value. -/
theorem inv_den_le_abs {q : ℚ} (hq : q ≠ 0) : 1 / (q.den : ℝ) ≤ |(q : ℝ)| := by
  have hnum : (1 : ℝ) ≤ |(q.num : ℝ)| := by
    have : q.num ≠ 0 := Rat.num_ne_zero.2 hq
    have : (1 : ℤ) ≤ |q.num| := Int.one_le_abs this
    exact_mod_cast this
  have hd : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  have e : (q : ℝ) = q.num / q.den := by exact_mod_cast (Rat.num_div_den q).symm
  rw [e, abs_div, abs_of_pos hd]
  exact div_le_div_of_nonneg_right hnum hd.le

/-- **Section 4.** A rational with `H(q) ≤ H` and `|q| < e^{-H}` is zero. -/
theorem eq_zero_of_logDen_le {q : ℚ} {H : ℝ} (hH : logDen q ≤ H)
    (hs : |(q : ℝ)| < Real.exp (-H)) : q = 0 := by
  by_contra hq
  have h1 := inv_den_le_abs hq
  have hd : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  have h2 : Real.exp (-H) ≤ 1 / (q.den : ℝ) := by
    rw [Real.exp_neg, one_div]
    apply inv_anti₀ hd
    calc (q.den : ℝ) = Real.exp (logDen q) := by rw [logDen, Real.exp_log hd]
      _ ≤ Real.exp H := Real.exp_le_exp.2 hH
  linarith

/-- `H(1 - u) = H(u)`. -/
theorem logDen_one_sub (u : ℚ) : logDen (1 - u) = logDen u := by
  have : (1 - u).den = u.den := by
    rw [sub_eq_add_neg, add_comm, show (1 : ℚ) = ((1 : ℤ) : ℚ) by simp, Rat.add_intCast_den,
      Rat.den_neg_eq_den]
  simp [logDen, this]

/-! ### The sieve parameters (4) -/

lemma theta0_gt : (2 : ℝ) / 5 < theta0 := by
  have h7 : Real.sqrt 7 < 2.8 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  unfold theta0; linarith

/-- For `θ₀ < θ < 1/2`, `3θ² - 8θ + 3 < 0`. -/
lemma quad_neg {θ : ℝ} (h1 : theta0 < θ) (h2 : θ < 1 / 2) : 3 * θ ^ 2 - 8 * θ + 3 < 0 := by
  have hs : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 7 := Real.sqrt_nonneg 7
  have hs3 : Real.sqrt 7 < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  unfold theta0 at h1
  -- `3θ² - 8θ + 3 = 3 (θ - θ₀)(θ - θ₁)` with `θ₁ = (4 + √7)/3 > 1/2`
  have e : 3 * θ ^ 2 - 8 * θ + 3 =
      3 * (θ - (4 - Real.sqrt 7) / 3) * (θ - (4 + Real.sqrt 7) / 3) := by nlinarith
  rw [e]
  have a : 0 < θ - (4 - Real.sqrt 7) / 3 := by linarith
  have b : θ - (4 + Real.sqrt 7) / 3 < 0 := by linarith
  nlinarith

/-- **The parameters of (4).** For `θ₀ < θ < 1/2` there are `ρ, β` with `0 < ρ < (3θ-1)/2`,
`β > 1 - θ`, `(3β-1)/2 < θ` and `θ + (β² - θ²)/ρ < 1`. -/
theorem exists_sieve_parameters {θ : ℝ} (h1 : theta0 < θ) (h2 : θ < 1 / 2) :
    ∃ ρ β : ℝ, 0 < ρ ∧ ρ < (3 * θ - 1) / 2 ∧ 1 - θ < β ∧ (3 * β - 1) / 2 < θ ∧
      θ + (β ^ 2 - θ ^ 2) / ρ < 1 := by
  have hθ := theta0_gt
  have hq := quad_neg h1 h2
  set ρ0 := (3 * θ - 1) / 2 with hρ0
  have hρ0pos : 0 < ρ0 := by rw [hρ0]; linarith
  let f : ℝ → ℝ := fun ε => θ + ((1 - θ + ε) ^ 2 - θ ^ 2) / (ρ0 - ε)
  have hf0 : f 0 < 1 := by
    simp only [f, sub_zero, add_zero]
    have : ((1 - θ) ^ 2 - θ ^ 2) / ρ0 < 1 - θ := by
      rw [div_lt_iff₀ hρ0pos, hρ0]; nlinarith [hq]
    linarith
  have hcont : ContinuousAt f 0 := by
    apply ContinuousAt.add continuousAt_const
    apply ContinuousAt.div (by fun_prop) (by fun_prop)
    simp; exact hρ0pos.ne'
  have ev1 : ∀ᶠ ε in 𝓝 (0 : ℝ), f ε < 1 := hcont.eventually (gt_mem_nhds hf0)
  have ev2 : ∀ᶠ ε in 𝓝 (0 : ℝ), ε < ρ0 := gt_mem_nhds hρ0pos
  have ev3 : ∀ᶠ ε in 𝓝 (0 : ℝ), (3 * (1 - θ + ε) - 1) / 2 < θ := by
    have hc : ContinuousAt (fun ε : ℝ => (3 * (1 - θ + ε) - 1) / 2) 0 := by fun_prop
    exact hc.eventually (gt_mem_nhds (by simp; linarith))
  have ev := (ev1.and (ev2.and ev3)).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))
  obtain ⟨ε, ⟨hf, hρ, hb⟩, hε⟩ := (ev.and self_mem_nhdsWithin).exists
  have hε' : 0 < ε := hε
  refine ⟨ρ0 - ε, 1 - θ + ε, by linarith, by linarith, by linarith, hb, hf⟩

end Erdos295UnitFractionLength
