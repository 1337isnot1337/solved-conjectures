import Mathlib.Tactic
import Conjectures.Erdos301Density.Sieve
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Erdős 301 density: the rough-number kernel estimate

For a prime `p ≤ t`, `k_p(N,t) = #{b ≤ N : b has no prime factor ≤ p, ⌊N/b⌋ = t}` and
`∑_{N ≥ 2} (k_p(N,t)/N - d_p/(t(t+1)))₊ / (N log N) ≤ K d_p/(t(t+1))`
with an absolute constant `K`.
-/

namespace Erdos301Density

open Finset

/-! ## Telescoping sums -/

theorem tele_log (M : ℕ) (hM : 3 ≤ M) (n : ℕ) (hn : M ≤ n) :
    ∑ N ∈ Finset.Ioc M n, 1 / ((N : ℝ) * Real.log N ^ 2) ≤
      1 / Real.log M - 1 / Real.log n := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hMn ih =>
    rw [Finset.sum_Ioc_succ_top hMn]
    have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hM.trans hMn
    have hl0 : 0 < Real.log n := Real.log_pos (by linarith)
    have hl1 : Real.log n ≤ Real.log ((n : ℝ) + 1) := Real.log_le_log (by linarith) (by linarith)
    have hdiff : 1 / ((n : ℝ) + 1) ≤ Real.log ((n : ℝ) + 1) - Real.log n := by
      rw [← Real.log_div (by linarith) (by linarith)]
      have := Real.one_sub_inv_le_log_of_pos (x := ((n : ℝ) + 1) / n) (by positivity)
      have e : 1 - (((n : ℝ) + 1) / n)⁻¹ = 1 / ((n : ℝ) + 1) := by field_simp; ring
      linarith
    have key : 1 / (((n : ℝ) + 1) * Real.log ((n : ℝ) + 1) ^ 2) ≤
        1 / Real.log n - 1 / Real.log ((n : ℝ) + 1) := by
      have hl2 : 0 < Real.log ((n : ℝ) + 1) := by linarith
      rw [div_sub_div _ _ hl0.ne' hl2.ne', one_mul, mul_one]
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      have h1 : Real.log n * Real.log ((n : ℝ) + 1) ≤ Real.log ((n : ℝ) + 1) ^ 2 := by
        rw [sq]; exact mul_le_mul_of_nonneg_right hl1 hl2.le
      have h2 : 1 ≤ ((n : ℝ) + 1) * (Real.log ((n : ℝ) + 1) - Real.log n) := by
        rw [div_le_iff₀ (by positivity)] at hdiff; linarith
      nlinarith
    push_cast
    linarith

theorem tele_sq (M : ℕ) (hM : 1 ≤ M) (n : ℕ) (hn : M ≤ n) :
    ∑ N ∈ Finset.Ioc M n, 1 / (N : ℝ) ^ 2 ≤ 1 / (M : ℝ) - 1 / (n : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hMn ih =>
    rw [Finset.sum_Ioc_succ_top hMn]
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hM.trans hMn
    have key : 1 / ((n : ℝ) + 1) ^ 2 ≤ 1 / n - 1 / ((n : ℝ) + 1) := by
      rw [div_sub_div _ _ (by positivity) (by positivity)]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    push_cast
    linarith

theorem tele_sqrt (M : ℕ) (hM : 1 ≤ M) (n : ℕ) (hn : M ≤ n) :
    ∑ N ∈ Finset.Ioc M n, 1 / ((N : ℝ) * Real.sqrt N) ≤
      2 / Real.sqrt M - 2 / Real.sqrt n := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hMn ih =>
    rw [Finset.sum_Ioc_succ_top hMn]
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hM.trans hMn
    set a := Real.sqrt n
    set b := Real.sqrt ((n : ℝ) + 1)
    have ha : 0 < a := Real.sqrt_pos.2 (by linarith)
    have hab : a ≤ b := Real.sqrt_le_sqrt (by linarith)
    have hb : 0 < b := by linarith
    have ha2 : a ^ 2 = n := Real.sq_sqrt (by linarith)
    have hb2 : b ^ 2 = (n : ℝ) + 1 := Real.sq_sqrt (by linarith)
    have key : 1 / (((n : ℝ) + 1) * b) ≤ 2 / a - 2 / b := by
      rw [← hb2]
      have hba : (b - a) * (b + a) = 1 := by nlinarith
      have hba' : 1 / (2 * b) ≤ b - a := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      rw [div_sub_div _ _ ha.ne' hb.ne', div_le_div_iff₀ (by positivity) (by positivity)]
      rw [div_le_iff₀ (by positivity)] at hba'
      nlinarith [mul_pos ha hb, mul_pos (mul_pos ha hb) hb]
    push_cast
    linarith

/-! ## Facts about `d_p` -/

theorem dprod_nonneg (p : ℕ) : 0 ≤ dprod p := by
  unfold dprod
  apply Finset.prod_nonneg
  intro q hq
  have : (1 : ℝ) ≤ q := by exact_mod_cast (Nat.prime_of_mem_primesLE hq).one_lt.le
  rw [sub_nonneg, div_le_one (by linarith)]; exact this

theorem dprod_le_one (p : ℕ) : dprod p ≤ 1 := by
  unfold dprod
  apply Finset.prod_le_one₀
  · intro q hq
    have : (1 : ℝ) ≤ q := by exact_mod_cast (Nat.prime_of_mem_primesLE hq).one_lt.le
    rw [sub_nonneg, div_le_one (by linarith)]; exact this
  · intro q _
    have : (0 : ℝ) ≤ 1 / q := by positivity
    linarith

theorem inv_le_dprod (p : ℕ) (hp : 2 ≤ p) : 1 / (p : ℝ) ≤ Real.exp 4 * dprod p := by
  have h := prod_ge p hp
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hl : 0 ≤ Real.log p := Real.log_nonneg (by linarith)
  have hl2 : Real.log p ≤ p - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have h1 : Real.exp 4 * (Real.exp (-4) / (1 + Real.log p)) = 1 / (1 + Real.log p) := by
    rw [mul_div_assoc', ← Real.exp_add]; norm_num
  have h2 : 1 / (p : ℝ) ≤ 1 / (1 + Real.log p) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  calc 1 / (p : ℝ) ≤ 1 / (1 + Real.log p) := h2
    _ = Real.exp 4 * (Real.exp (-4) / (1 + Real.log p)) := h1.symm
    _ ≤ Real.exp 4 * dprod p := by
        unfold dprod; exact mul_le_mul_of_nonneg_left h (Real.exp_pos _).le

theorem exp_le_one_add {x X : ℝ} (hx : 0 ≤ x) (hxX : x ≤ X) :
    Real.exp x ≤ 1 + x * Real.exp X := by
  have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have h2 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  have h3 : Real.exp x ≤ Real.exp X := Real.exp_le_exp.2 hxX
  have h4 : Real.exp x * (1 - x) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left h1 (Real.exp_pos x).le
    linarith
  nlinarith [mul_le_mul_of_nonneg_left h3 hx]

/-! ## The counting function -/

/-- `k_p(N,t) = #{1 ≤ b ≤ N : b has no prime factor ≤ p and ⌊N/b⌋ = t}`. -/
noncomputable def kcnt (p N t : ℕ) : ℕ := ((Finset.Icc 1 N).filter (fun b => rough p b ∧ N / b = t)).card

/-- The positive part `(k_p(N,t)/N - d_p/(t(t+1)))₊`. -/
noncomputable def phi (p N t : ℕ) : ℝ :=
  max 0 ((kcnt p N t : ℝ) / N - dprod p / ((t : ℝ) * (t + 1)))

theorem phi_nonneg (p N t : ℕ) : 0 ≤ phi p N t := le_max_left _ _

theorem div_eq_iff_bounds {N b t : ℕ} (hb : 0 < b) :
    N / b = t ↔ b * t ≤ N ∧ N < b * (t + 1) := by
  constructor
  · rintro rfl
    refine ⟨?_, ?_⟩
    · rw [mul_comm]; exact Nat.div_mul_le_self N b
    · have := Nat.lt_div_mul_add (a := N) hb
      calc N < N / b * b + b := this
        _ = b * (N / b + 1) := by ring
  · rintro ⟨h1, h2⟩
    apply le_antisymm
    · have : N / b < t + 1 := by
        rw [Nat.div_lt_iff_lt_mul hb]; rw [mul_comm]; exact h2
      omega
    · rw [Nat.le_div_iff_mul_le hb, mul_comm]; exact h1

theorem kcnt_eq (p N t : ℕ) (ht : 1 ≤ t) :
    kcnt p N t = ((Finset.Ioc (N / (t + 1)) (N / t)).filter (rough p)).card := by
  unfold kcnt
  congr 1
  ext b
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
  rw [Nat.div_lt_iff_lt_mul (by omega), Nat.le_div_iff_mul_le (by omega)]
  constructor
  · rintro ⟨⟨hb1, _⟩, hr, hd⟩
    rw [div_eq_iff_bounds (by omega)] at hd
    refine ⟨⟨?_, ?_⟩, hr⟩
    · linarith [hd.2]
    · linarith [hd.1]
  · rintro ⟨⟨h1, h2⟩, hr⟩
    have hb : 0 < b := by
      rcases Nat.eq_zero_or_pos b with h | h
      · subst h; simp at h1
      · exact h
    have hbN : b ≤ N := le_trans (Nat.le_mul_of_pos_right b ht) h2
    refine ⟨⟨hb, hbN⟩, hr, ?_⟩
    rw [div_eq_iff_bounds hb]
    exact ⟨by linarith, by linarith⟩

theorem phi_le (p N t : ℕ) : phi p N t ≤ (kcnt p N t : ℝ) / N := by
  unfold phi
  apply max_le (by positivity)
  have : 0 ≤ dprod p / ((t : ℝ) * (t + 1)) := div_nonneg (dprod_nonneg p) (by positivity)
  linarith

/-- The product over primes in `(p, Y]`. -/
theorem prod_rough_inv_le (p Y : ℕ) (hpY : p ≤ Y) (hY : 2 ≤ Y) :
    ∏ q ∈ (Nat.primesLE Y).filter (fun q => p < q), (1 - 1 / (q : ℝ))⁻¹ ≤
      Real.exp 4 * (1 + Real.log Y) * dprod p := by
  have hsplit := Finset.prod_filter_mul_prod_filter_not (Nat.primesLE Y) (fun q => p < q)
    (fun q => (1 - 1 / (q : ℝ))⁻¹)
  have hfil : (Nat.primesLE Y).filter (fun q => ¬ p < q) = Nat.primesLE p := by
    ext q
    simp only [Finset.mem_filter, Nat.mem_primesLE, not_lt]
    constructor
    · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨h3, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1.trans hpY, h2⟩, h1⟩
  rw [hfil] at hsplit
  have hd : ∏ q ∈ Nat.primesLE p, (1 - 1 / (q : ℝ))⁻¹ = (dprod p)⁻¹ := by
    rw [Finset.prod_inv_distrib]; rfl
  rw [hd] at hsplit
  have hdpos : 0 < dprod p := by
    unfold dprod
    apply Finset.prod_pos
    intro q hq
    have : (2 : ℝ) ≤ q := by exact_mod_cast (Nat.prime_of_mem_primesLE hq).two_le
    rw [sub_pos, div_lt_one (by linarith)]; linarith
  have hmain := prod_inv_le Y hY
  rw [← hsplit] at hmain
  have : ∏ q ∈ (Nat.primesLE Y).filter (fun q => p < q), (1 - 1 / (q : ℝ))⁻¹ =
      ((∏ q ∈ (Nat.primesLE Y).filter (fun q => p < q), (1 - 1 / (q : ℝ))⁻¹) * (dprod p)⁻¹) *
        dprod p := by
    rw [mul_assoc, inv_mul_cancel₀ hdpos.ne', mul_one]
  rw [this]
  exact mul_le_mul_of_nonneg_right hmain hdpos.le

theorem short_range (p t N₀ : ℕ) (hp : p.Prime) (hpt : p ≤ t) :
    ∑ N ∈ (Finset.Icc 2 N₀).filter (· ≤ (p ^ 5 * t ^ 2) ^ 2), phi p N t / (N * Real.log N) ≤
      30 * Real.exp 5 * (dprod p / ((t : ℝ) * (t + 1))) := by
  classical
  set T₀ := (p ^ 5 * t ^ 2) ^ 2 with hT₀
  set Y := p ^ 10 * t ^ 3 with hY
  have hTY : T₀ = Y * t := by rw [hT₀, hY]; ring
  have hp2 := hp.two_le
  have ht2 : 2 ≤ t := hp2.trans hpt
  have ht2' : (2 : ℝ) ≤ t := by exact_mod_cast ht2
  have hlog2 : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlt : Real.log 2 ≤ Real.log t := Real.log_le_log (by norm_num) ht2'
  have hlt0 : 0 < Real.log t := by linarith
  set R := (Finset.Icc 1 Y).filter (rough p) with hR
  -- step A
  have hA : ∀ N ∈ (Finset.Icc 2 N₀).filter (· ≤ T₀), phi p N t / (N * Real.log N) ≤
      ∑ b ∈ R, (if N / b = t then 1 / ((N : ℝ) ^ 2 * Real.log N) else 0) := by
    intro N hN
    simp only [Finset.mem_filter, Finset.mem_Icc] at hN
    have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN.1.1
    have hlN : 0 < Real.log N := Real.log_pos (by linarith)
    have hk : kcnt p N t ≤ (R.filter (fun b => N / b = t)).card := by
      unfold kcnt
      apply Finset.card_le_card
      intro b hb
      simp only [Finset.mem_filter, Finset.mem_Icc, hR] at hb ⊢
      refine ⟨⟨⟨hb.1.1, ?_⟩, hb.2.1⟩, hb.2.2⟩
      have h1 : b * t ≤ N := by
        have := Nat.div_mul_le_self N b
        rw [hb.2.2] at this; linarith
      have : b * t ≤ Y * t := by rw [← hTY]; exact h1.trans hN.2
      exact Nat.le_of_mul_le_mul_right this (by omega)
    have hk' : (kcnt p N t : ℝ) ≤ ∑ b ∈ R, (if N / b = t then (1 : ℝ) else 0) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast hk
    calc phi p N t / (N * Real.log N) ≤ (kcnt p N t : ℝ) / N / (N * Real.log N) :=
          div_le_div_of_nonneg_right (phi_le p N t) (by positivity)
      _ = (kcnt p N t : ℝ) * (1 / ((N : ℝ) ^ 2 * Real.log N)) := by field_simp
      _ ≤ (∑ b ∈ R, (if N / b = t then (1 : ℝ) else 0)) * (1 / ((N : ℝ) ^ 2 * Real.log N)) :=
          mul_le_mul_of_nonneg_right hk' (by positivity)
      _ = _ := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro b _
          split_ifs <;> simp
  -- step C
  have hC : ∀ b ∈ R, ∑ N ∈ Finset.Icc 2 T₀,
      (if N / b = t then 1 / ((N : ℝ) ^ 2 * Real.log N) else 0) ≤
        1 / ((b : ℝ) * t ^ 2 * Real.log t) := by
    intro b hb
    simp only [hR, Finset.mem_filter, Finset.mem_Icc] at hb
    have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb.1.1
    rw [← Finset.sum_filter]
    have hterm : ∀ N ∈ (Finset.Icc 2 T₀).filter (fun N => N / b = t),
        1 / ((N : ℝ) ^ 2 * Real.log N) ≤ 1 / (((b : ℝ) * t) ^ 2 * Real.log t) := by
      intro N hN
      simp only [Finset.mem_filter, Finset.mem_Icc] at hN
      have h1 : b * t ≤ N := by
        have := Nat.div_mul_le_self N b
        rw [hN.2] at this; linarith
      have h1' : (b : ℝ) * t ≤ N := by exact_mod_cast h1
      have htN : (t : ℝ) ≤ N := le_trans (by nlinarith) h1'
      have hlN : Real.log t ≤ Real.log N := Real.log_le_log (by linarith) htN
      apply one_div_le_one_div_of_le (by positivity)
      have : ((b : ℝ) * t) ^ 2 ≤ (N : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h1' 2
      exact mul_le_mul this hlN hlt0.le (by positivity)
    have hcard : ((Finset.Icc 2 T₀).filter (fun N => N / b = t)).card ≤ b := by
      calc ((Finset.Icc 2 T₀).filter (fun N => N / b = t)).card
          ≤ (Finset.Ico (b * t) (b * t + b)).card := by
            apply Finset.card_le_card
            intro N hN
            simp only [Finset.mem_filter, Finset.mem_Icc] at hN
            simp only [Finset.mem_Ico]
            have hb0 : 0 < b := by omega
            have := (div_eq_iff_bounds hb0).1 hN.2
            constructor
            · exact this.1
            · linarith [this.2]
        _ = b := by simp
    calc ∑ N ∈ (Finset.Icc 2 T₀).filter (fun N => N / b = t), 1 / ((N : ℝ) ^ 2 * Real.log N)
        ≤ ∑ N ∈ (Finset.Icc 2 T₀).filter (fun N => N / b = t),
            1 / (((b : ℝ) * t) ^ 2 * Real.log t) := Finset.sum_le_sum hterm
      _ = ((Finset.Icc 2 T₀).filter (fun N => N / b = t)).card *
            (1 / (((b : ℝ) * t) ^ 2 * Real.log t)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (b : ℝ) * (1 / (((b : ℝ) * t) ^ 2 * Real.log t)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast hcard
      _ = 1 / ((b : ℝ) * t ^ 2 * Real.log t) := by
          field_simp
  -- step D: Rankin
  have hY2 : 2 ≤ Y := by
    have : 1 ≤ p ^ 10 := Nat.one_le_pow _ _ (by omega)
    have : 2 ≤ t ^ 3 := le_trans ht2 (Nat.le_self_pow (by norm_num) t)
    nlinarith
  have hpY : p ≤ Y := by
    have : p ≤ p ^ 10 := Nat.le_self_pow (by norm_num) p
    have : 1 ≤ t ^ 3 := Nat.one_le_pow _ _ (by omega)
    nlinarith
  have hD : ∑ b ∈ R, 1 / (b : ℝ) ≤ Real.exp 1 * (Real.exp 4 * (1 + Real.log Y) * dprod p) := by
    have := rankin_sum_le ((Nat.primesLE Y).filter (fun q => p < q))
      (fun q hq => Nat.prime_of_mem_primesLE (Finset.mem_filter.1 hq).1) R Y hY2 (by
        intro b hb
        simp only [hR, Finset.mem_filter, Finset.mem_Icc] at hb
        refine ⟨?_, hb.1.2⟩
        rw [Nat.mem_factoredNumbers]
        refine ⟨by omega, ?_⟩
        intro q hq
        have hqp := Nat.prime_of_mem_primeFactorsList hq
        have hqd := Nat.dvd_of_mem_primeFactorsList hq
        simp only [Finset.mem_filter, Nat.mem_primesLE]
        exact ⟨⟨(Nat.le_of_dvd (by omega) hqd).trans hb.1.2, hqp⟩, hb.2 q hqp hqd⟩)
    exact this.trans (mul_le_mul_of_nonneg_left (prod_rough_inv_le p Y hpY hY2)
      (Real.exp_pos 1).le)
  -- step F: arithmetic
  have hlogY : Real.log Y ≤ 13 * Real.log t := by
    have hY' : (Y : ℝ) = (p : ℝ) ^ 10 * (t : ℝ) ^ 3 := by rw [hY]; push_cast; ring
    have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp2
    have hpt' : (p : ℝ) ≤ t := by exact_mod_cast hpt
    rw [hY', Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    have : Real.log p ≤ Real.log t := Real.log_le_log (by linarith) hpt'
    push_cast
    linarith
  have hsum : ∑ N ∈ (Finset.Icc 2 N₀).filter (· ≤ T₀), phi p N t / (N * Real.log N) ≤
      ∑ b ∈ R, 1 / ((b : ℝ) * t ^ 2 * Real.log t) := by
    calc ∑ N ∈ (Finset.Icc 2 N₀).filter (· ≤ T₀), phi p N t / (N * Real.log N)
        ≤ ∑ N ∈ (Finset.Icc 2 N₀).filter (· ≤ T₀),
            ∑ b ∈ R, (if N / b = t then 1 / ((N : ℝ) ^ 2 * Real.log N) else 0) :=
          Finset.sum_le_sum hA
      _ ≤ ∑ N ∈ Finset.Icc 2 T₀,
            ∑ b ∈ R, (if N / b = t then 1 / ((N : ℝ) ^ 2 * Real.log N) else 0) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro N hN
            simp only [Finset.mem_filter, Finset.mem_Icc] at hN ⊢
            exact ⟨hN.1.1, hN.2⟩
          · intro N hN _
            simp only [Finset.mem_Icc] at hN
            have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN.1
            have hlN : 0 < Real.log N := Real.log_pos (by linarith)
            apply Finset.sum_nonneg
            intro b _
            split_ifs <;> positivity
      _ = ∑ b ∈ R, ∑ N ∈ Finset.Icc 2 T₀,
            (if N / b = t then 1 / ((N : ℝ) ^ 2 * Real.log N) else 0) := Finset.sum_comm
      _ ≤ _ := Finset.sum_le_sum hC
  have hR2 : ∑ b ∈ R, 1 / ((b : ℝ) * t ^ 2 * Real.log t) =
      (1 / ((t : ℝ) ^ 2 * Real.log t)) * ∑ b ∈ R, 1 / (b : ℝ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    field_simp
  rw [hR2] at hsum
  have hd0 := dprod_nonneg p
  have hfin : (1 / ((t : ℝ) ^ 2 * Real.log t)) *
      (Real.exp 1 * (Real.exp 4 * (1 + Real.log Y) * dprod p)) ≤
      30 * Real.exp 5 * (dprod p / ((t : ℝ) * (t + 1))) := by
    have he : Real.exp 1 * Real.exp 4 = Real.exp 5 := by rw [← Real.exp_add]; norm_num
    have h15 : (1 + Real.log Y) ≤ 15 * Real.log t := by
      have : 1 ≤ 2 * Real.log t := by linarith
      linarith
    have ht1 : (t : ℝ) * (t + 1) ≤ 2 * t ^ 2 := by nlinarith
    have e1 : (1 / ((t : ℝ) ^ 2 * Real.log t)) *
        (Real.exp 1 * (Real.exp 4 * (1 + Real.log Y) * dprod p)) =
        Real.exp 5 * dprod p * ((1 + Real.log Y) / ((t : ℝ) ^ 2 * Real.log t)) := by
      rw [← he]; field_simp
    rw [e1]
    have e2 : 30 * Real.exp 5 * (dprod p / ((t : ℝ) * (t + 1))) =
        Real.exp 5 * dprod p * (30 / ((t : ℝ) * (t + 1))) := by ring
    rw [e2]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h0 : 0 ≤ (1 + Real.log Y) := by
      have : 0 ≤ Real.log Y := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Y))
      linarith
    calc (1 + Real.log Y) * ((t : ℝ) * (t + 1)) ≤ (15 * Real.log t) * (2 * t ^ 2) :=
          mul_le_mul h15 ht1 (by positivity) (by positivity)
      _ = 30 * ((t : ℝ) ^ 2 * Real.log t) := by ring
  calc _ ≤ (1 / ((t : ℝ) ^ 2 * Real.log t)) * ∑ b ∈ R, 1 / (b : ℝ) := hsum
    _ ≤ (1 / ((t : ℝ) ^ 2 * Real.log t)) *
        (Real.exp 1 * (Real.exp 4 * (1 + Real.log Y) * dprod p)) :=
        mul_le_mul_of_nonneg_left hD (by positivity)
    _ ≤ _ := hfin

/-- The constant `e^16 · exp(e^16)` from the sieve. -/
noncomputable def Zc : ℝ := Real.exp 16 * Real.exp (Real.exp 16)

theorem Zc_nonneg : 0 ≤ Zc := by unfold Zc; positivity

theorem long_pt (p t N : ℕ) (hp : p.Prime) (hpt : p ≤ t) (hN : (p ^ 5 * t ^ 2) ^ 2 < N) :
    phi p N t / (N * Real.log N) ≤
      dprod p * Zc * (8 * Real.log p) / ((t : ℝ) * (t + 1)) * (1 / ((N : ℝ) * Real.log N ^ 2)) +
      (1 + Zc) * (1 / (N : ℝ) ^ 2) + (p : ℝ) ^ 4 * (1 / ((N : ℝ) * Real.sqrt N)) := by
  classical
  have hp2 := hp.two_le
  have ht2 : 2 ≤ t := hp2.trans hpt
  have hN3 : 3 ≤ N := by
    have : 1 ≤ p ^ 5 * t ^ 2 := Nat.one_le_iff_ne_zero.2 (by positivity)
    have : 2 ≤ p ^ 5 * t ^ 2 := by
      have h1 : 2 ≤ p ^ 5 := le_trans hp2 (Nat.le_self_pow (by norm_num) p)
      have h2 : 1 ≤ t ^ 2 := Nat.one_le_pow _ _ (by omega)
      nlinarith
    nlinarith
  have hN' : (3 : ℝ) ≤ N := by exact_mod_cast hN3
  have hlN1 : 1 ≤ Real.log N := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have hNpos : (0 : ℝ) < N := by linarith
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp2
  have hlp : 0 < Real.log p := Real.log_pos (by linarith)
  have ht' : (2 : ℝ) ≤ t := by exact_mod_cast ht2
  -- the parameter A
  set A := Nat.findGreatest (fun a => p ^ (8 * a) ≤ N) N with hAdef
  have hA1 : p ^ (8 * A) ≤ N := by
    rw [hAdef]
    exact Nat.findGreatest_spec (P := fun a => p ^ (8 * a) ≤ N) (Nat.zero_le N)
      (by simp; omega)
  have hA2 : N < p ^ (8 * (A + 1)) := by
    by_contra hcon
    push Not at hcon
    have hle : A + 1 ≤ N := by
      have h1 : A + 1 < 2 ^ (A + 1) := Nat.lt_two_pow_self
      have h2 : 2 ^ (A + 1) ≤ p ^ (8 * (A + 1)) :=
        le_trans (Nat.pow_le_pow_left hp2 _) (Nat.pow_le_pow_right (by omega) (by omega))
      omega
    have := Nat.le_findGreatest (P := fun a => p ^ (8 * a) ≤ N) hle hcon
    rw [← hAdef] at this
    omega
  -- the sieve
  have ht1 : 1 ≤ t := by omega
  have huv : N / (t + 1) ≤ N / t := Nat.div_le_div_left (by omega) (by omega)
  have hsv := sieve_upper p A (N / (t + 1)) (N / t) (by omega) huv
  rw [← kcnt_eq p N t ht1] at hsv
  set E := Real.exp (Real.exp 16 / (A + 1)) with hE
  set d := dprod p with hd
  have hd0 : 0 ≤ d := dprod_nonneg p
  have hd1 : d ≤ 1 := dprod_le_one p
  have hvu : ((N / t : ℕ) : ℝ) - ((N / (t + 1) : ℕ) : ℝ) ≤ (N : ℝ) / ((t : ℝ) * (t + 1)) + 1 := by
    have a1 : ((N / t : ℕ) : ℝ) ≤ (N : ℝ) / t := Nat.cast_div_le
    have b2 : (N : ℝ) / ((t : ℝ) + 1) - 1 < ((N / (t + 1) : ℕ) : ℝ) := by
      have := Nat.lt_div_mul_add (a := N) (b := t + 1) (by omega)
      rw [div_sub_one (by positivity), div_lt_iff₀ (by positivity)]
      have : (N : ℝ) < ((N / (t + 1) : ℕ) : ℝ) * ((t : ℝ) + 1) + ((t : ℝ) + 1) := by
        exact_mod_cast this
      linarith
    have e : (N : ℝ) / t - (N : ℝ) / ((t : ℝ) + 1) = (N : ℝ) / ((t : ℝ) * (t + 1)) := by
      field_simp; ring
    linarith
  have hA0 : (1 : ℝ) ≤ (A : ℝ) + 1 := by have : (0 : ℝ) ≤ A := Nat.cast_nonneg A; linarith
  have hx : Real.exp 16 / ((A : ℝ) + 1) ≤ Real.exp 16 :=
    div_le_self (Real.exp_pos _).le hA0
  have hE1 : E ≤ 1 + Real.exp 16 / ((A : ℝ) + 1) * Real.exp (Real.exp 16) :=
    exp_le_one_add (by positivity) hx
  have hAlog : 1 / ((A : ℝ) + 1) ≤ 8 * Real.log p / Real.log N := by
    have h1 : Real.log N < Real.log ((p : ℝ) ^ (8 * (A + 1))) :=
      Real.log_lt_log hNpos (by exact_mod_cast hA2)
    rw [Real.log_pow] at h1
    push_cast at h1
    rw [div_le_div_iff₀ (by positivity) (by linarith)]
    linarith
  set δ := Zc * (8 * Real.log p / Real.log N) with hδ
  have hδ0 : 0 ≤ δ := by have := Zc_nonneg; positivity
  have hE2 : E ≤ 1 + δ := by
    have : Real.exp 16 / ((A : ℝ) + 1) * Real.exp (Real.exp 16) = Zc * (1 / ((A : ℝ) + 1)) := by
      unfold Zc; field_simp
    rw [this] at hE1
    have := mul_le_mul_of_nonneg_left hAlog Zc_nonneg
    linarith
  have hE3 : E ≤ 1 + Zc := by
    have : Real.exp 16 / ((A : ℝ) + 1) * Real.exp (Real.exp 16) ≤ Zc := by
      unfold Zc; exact mul_le_mul_of_nonneg_right hx (Real.exp_pos _).le
    linarith
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have hpow : (p : ℝ) ^ (4 * A + 4) ≤ (p : ℝ) ^ 4 * Real.sqrt N := by
    rw [show 4 * A + 4 = 4 + 4 * A by ring, pow_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [Real.le_sqrt (by positivity) hNpos.le, ← pow_mul, show 4 * A * 2 = 8 * A by ring]
    exact_mod_cast hA1
  have hk : (kcnt p N t : ℝ) ≤ ((N : ℝ) / ((t : ℝ) * (t + 1)) + 1) * (d * E) +
      (p : ℝ) ^ 4 * Real.sqrt N := by
    have h1 : (((N / t : ℕ) : ℝ) - ((N / (t + 1) : ℕ) : ℝ)) * (d * E) ≤
        ((N : ℝ) / ((t : ℝ) * (t + 1)) + 1) * (d * E) :=
      mul_le_mul_of_nonneg_right hvu (by positivity)
    linarith
  set X := d * δ / ((t : ℝ) * (t + 1)) + (1 + Zc) / N + (p : ℝ) ^ 4 * Real.sqrt N / N with hX
  have hX0 : 0 ≤ X := by have := Zc_nonneg; positivity
  have hphi : phi p N t ≤ X := by
    unfold phi
    apply max_le hX0
    have hk' : (kcnt p N t : ℝ) / N ≤ d * E / ((t : ℝ) * (t + 1)) + d * E / N +
        (p : ℝ) ^ 4 * Real.sqrt N / N := by
      have : ((N : ℝ) / ((t : ℝ) * (t + 1)) + 1) * (d * E) / N =
          d * E / ((t : ℝ) * (t + 1)) + d * E / N := by field_simp
      calc (kcnt p N t : ℝ) / N ≤ (((N : ℝ) / ((t : ℝ) * (t + 1)) + 1) * (d * E) +
            (p : ℝ) ^ 4 * Real.sqrt N) / N := div_le_div_of_nonneg_right hk hNpos.le
        _ = _ := by rw [add_div, this]
    have h2 : d * E / ((t : ℝ) * (t + 1)) ≤ d / ((t : ℝ) * (t + 1)) + d * δ / ((t : ℝ) * (t + 1)) := by
      rw [← add_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith
    have h3 : d * E / N ≤ (1 + Zc) / N := by
      apply div_le_div_of_nonneg_right _ hNpos.le
      have := Zc_nonneg
      nlinarith
    rw [← hd]
    linarith
  have hlN0 : 0 < Real.log N := by linarith
  calc phi p N t / (N * Real.log N) ≤ X / (N * Real.log N) :=
        div_le_div_of_nonneg_right hphi (by positivity)
    _ = d * δ / ((t : ℝ) * (t + 1)) / (N * Real.log N) + (1 + Zc) / N / (N * Real.log N) +
          (p : ℝ) ^ 4 * Real.sqrt N / N / (N * Real.log N) := by
        rw [hX, add_div, add_div]
    _ ≤ _ := by
        have e1 : d * δ / ((t : ℝ) * (t + 1)) / (N * Real.log N) =
            d * Zc * (8 * Real.log p) / ((t : ℝ) * (t + 1)) * (1 / ((N : ℝ) * Real.log N ^ 2)) := by
          rw [hδ]; field_simp
        have e2 : (1 + Zc) / N / (N * Real.log N) ≤ (1 + Zc) * (1 / (N : ℝ) ^ 2) := by
          have := Zc_nonneg
          rw [div_div, mul_one_div]
          apply div_le_div_of_nonneg_left (by positivity) (by positivity)
          nlinarith
        have hsq : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hNpos.le
        have hs0 : 0 < Real.sqrt N := Real.sqrt_pos.2 hNpos
        have e3 : (p : ℝ) ^ 4 * Real.sqrt N / N / (N * Real.log N) ≤
            (p : ℝ) ^ 4 * (1 / ((N : ℝ) * Real.sqrt N)) := by
          have hq : Real.sqrt N / ((N : ℝ) * N) = 1 / ((N : ℝ) * Real.sqrt N) := by
            rw [div_eq_div_iff (by positivity) (by positivity)]
            linear_combination (N : ℝ) * hsq
          have : (p : ℝ) ^ 4 * Real.sqrt N / N / (N * Real.log N) =
              (p : ℝ) ^ 4 * (Real.sqrt N / ((N : ℝ) * N)) * (1 / Real.log N) := by
            ring
          rw [this, hq]
          have : 1 / Real.log N ≤ 1 := by rw [div_le_one hlN0]; exact hlN1
          have h0 : 0 ≤ (p : ℝ) ^ 4 * (1 / ((N : ℝ) * Real.sqrt N)) := by positivity
          exact mul_le_of_le_one_right h0 this
        rw [e1]
        linarith

/-- The constant of the kernel estimate. -/
noncomputable def Kker : ℝ := 30 * Real.exp 5 + Zc + (1 + Zc) * Real.exp 4 + 4 * Real.exp 4

/-- **Kernel estimate.** For a prime `p ≤ t`,
`∑_{2 ≤ N ≤ N₀} (k_p(N,t)/N - d_p/(t(t+1)))₊ / (N log N) ≤ K · d_p/(t(t+1))`. -/
theorem kernel (p t N₀ : ℕ) (hp : p.Prime) (hpt : p ≤ t) :
    ∑ N ∈ Finset.Icc 2 N₀, phi p N t / (N * Real.log N) ≤
      Kker * (dprod p / ((t : ℝ) * (t + 1))) := by
  classical
  set T₀ := (p ^ 5 * t ^ 2) ^ 2 with hT₀
  have hp2 := hp.two_le
  have ht2 : 2 ≤ t := hp2.trans hpt
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp2
  have ht' : (2 : ℝ) ≤ t := by exact_mod_cast ht2
  have hlp : 0 < Real.log p := Real.log_pos (by linarith)
  have hT3 : 3 ≤ T₀ := by
    have h1 : 2 ≤ p ^ 5 := le_trans hp2 (Nat.le_self_pow (by norm_num) p)
    have h2 : 1 ≤ t ^ 2 := Nat.one_le_pow _ _ (by omega)
    have : 2 ≤ p ^ 5 * t ^ 2 := by nlinarith
    rw [hT₀]; nlinarith
  rw [← Finset.sum_filter_add_sum_filter_not _ (· ≤ T₀)]
  have hS := short_range p t N₀ hp hpt
  set x := dprod p / ((t : ℝ) * (t + 1)) with hx
  set a := dprod p * Zc * (8 * Real.log p) / ((t : ℝ) * (t + 1)) with ha
  have hZ := Zc_nonneg
  have hd0 := dprod_nonneg p
  have ha0 : 0 ≤ a := by positivity
  set n := max N₀ T₀ with hn
  have hTn : T₀ ≤ n := le_max_right _ _
  have hsub : (Finset.Icc 2 N₀).filter (fun N => ¬ N ≤ T₀) ⊆ Finset.Ioc T₀ n := by
    intro N hN
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, not_le] at hN ⊢
    exact ⟨hN.2, hN.1.2.trans (le_max_left _ _)⟩
  have hL : ∑ N ∈ (Finset.Icc 2 N₀).filter (fun N => ¬ N ≤ T₀), phi p N t / (N * Real.log N) ≤
      a * (1 / Real.log T₀) + (1 + Zc) * (1 / (T₀ : ℝ)) + (p : ℝ) ^ 4 * (2 / Real.sqrt T₀) := by
    have hpt' : ∀ N ∈ Finset.Ioc T₀ n, 0 ≤ a * (1 / ((N : ℝ) * Real.log N ^ 2)) +
        (1 + Zc) * (1 / (N : ℝ) ^ 2) + (p : ℝ) ^ 4 * (1 / ((N : ℝ) * Real.sqrt N)) := by
      intro N hN
      simp only [Finset.mem_Ioc] at hN
      have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      positivity
    calc _ ≤ ∑ N ∈ (Finset.Icc 2 N₀).filter (fun N => ¬ N ≤ T₀),
          (a * (1 / ((N : ℝ) * Real.log N ^ 2)) +
            (1 + Zc) * (1 / (N : ℝ) ^ 2) + (p : ℝ) ^ 4 * (1 / ((N : ℝ) * Real.sqrt N))) := by
          apply Finset.sum_le_sum
          intro N hN
          simp only [Finset.mem_filter, not_le] at hN
          exact long_pt p t N hp hpt hN.2
      _ ≤ ∑ N ∈ Finset.Ioc T₀ n,
          (a * (1 / ((N : ℝ) * Real.log N ^ 2)) +
            (1 + Zc) * (1 / (N : ℝ) ^ 2) + (p : ℝ) ^ 4 * (1 / ((N : ℝ) * Real.sqrt N))) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun N hN _ => hpt' N hN)
      _ = a * ∑ N ∈ Finset.Ioc T₀ n, 1 / ((N : ℝ) * Real.log N ^ 2) +
          (1 + Zc) * ∑ N ∈ Finset.Ioc T₀ n, 1 / (N : ℝ) ^ 2 +
          (p : ℝ) ^ 4 * ∑ N ∈ Finset.Ioc T₀ n, 1 / ((N : ℝ) * Real.sqrt N) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum,
            Finset.mul_sum]
      _ ≤ _ := by
          have h1 := tele_log T₀ hT3 n hTn
          have h2 := tele_sq T₀ (by omega) n hTn
          have h3 := tele_sqrt T₀ (by omega) n hTn
          have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hT3.trans hTn
          have l1 : 0 ≤ 1 / Real.log n := by
            have := Real.log_pos (show (1 : ℝ) < n by linarith); positivity
          have l2 : 0 ≤ 1 / (n : ℝ) := by positivity
          have l3 : 0 ≤ 2 / Real.sqrt n := by positivity
          have g1 := mul_le_mul_of_nonneg_left (show ∑ N ∈ Finset.Ioc T₀ n,
            1 / ((N : ℝ) * Real.log N ^ 2) ≤ 1 / Real.log T₀ by linarith) ha0
          have g2 := mul_le_mul_of_nonneg_left (show ∑ N ∈ Finset.Ioc T₀ n,
            1 / (N : ℝ) ^ 2 ≤ 1 / (T₀ : ℝ) by linarith) (by linarith : (0 : ℝ) ≤ 1 + Zc)
          have g3 := mul_le_mul_of_nonneg_left (show ∑ N ∈ Finset.Ioc T₀ n,
            1 / ((N : ℝ) * Real.sqrt N) ≤ 2 / Real.sqrt T₀ by linarith)
            (by positivity : (0 : ℝ) ≤ (p : ℝ) ^ 4)
          linarith
  -- the three tail bounds
  have hT0 : (T₀ : ℝ) = ((p : ℝ) ^ 5 * t ^ 2) ^ 2 := by rw [hT₀]; push_cast; ring
  have hlogT : 8 * Real.log p ≤ Real.log T₀ := by
    rw [hT0, Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow,
      Real.log_pow]
    have : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
    push_cast
    nlinarith
  have hb1 : a * (1 / Real.log T₀) ≤ Zc * x := by
    have hlT : 0 < Real.log T₀ := by linarith
    rw [ha, hx]
    have : dprod p * Zc * (8 * Real.log p) / ((t : ℝ) * (t + 1)) * (1 / Real.log T₀) =
        Zc * (dprod p / ((t : ℝ) * (t + 1))) * (8 * Real.log p / Real.log T₀) := by
      field_simp
    rw [this]
    have h8 : 8 * Real.log p / Real.log T₀ ≤ 1 := by rw [div_le_one hlT]; exact hlogT
    have : 0 ≤ Zc * (dprod p / ((t : ℝ) * (t + 1))) := by positivity
    nlinarith
  have hinvp := inv_le_dprod p hp2
  have hb2 : (1 + Zc) * (1 / (T₀ : ℝ)) ≤ (1 + Zc) * Real.exp 4 * x := by
    have hT : (p : ℝ) * ((t : ℝ) * (t + 1)) ≤ T₀ := by
      rw [hT0]
      have h1 : (p : ℝ) ≤ (p : ℝ) ^ 10 := by
        have : (1 : ℝ) ≤ p := by linarith
        calc (p : ℝ) = (p : ℝ) ^ 1 := (pow_one _).symm
          _ ≤ (p : ℝ) ^ 10 := pow_le_pow_right₀ this (by norm_num)
      have h2 : (t : ℝ) * (t + 1) ≤ (t : ℝ) ^ 4 := by
        have h4 : (4 : ℝ) ≤ t * t := by nlinarith
        have h5 : (t : ℝ) + 1 ≤ t * t * t := by nlinarith
        calc (t : ℝ) * (t + 1) ≤ t * (t * t * t) := mul_le_mul_of_nonneg_left h5 (by positivity)
          _ = (t : ℝ) ^ 4 := by ring
      calc (p : ℝ) * ((t : ℝ) * (t + 1)) ≤ (p : ℝ) ^ 10 * (t : ℝ) ^ 4 :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = ((p : ℝ) ^ 5 * t ^ 2) ^ 2 := by ring
    have : 1 / (T₀ : ℝ) ≤ Real.exp 4 * x := by
      calc 1 / (T₀ : ℝ) ≤ 1 / ((p : ℝ) * ((t : ℝ) * (t + 1))) :=
            one_div_le_one_div_of_le (by positivity) hT
        _ = (1 / (p : ℝ)) / ((t : ℝ) * (t + 1)) := by field_simp
        _ ≤ (Real.exp 4 * dprod p) / ((t : ℝ) * (t + 1)) :=
            div_le_div_of_nonneg_right hinvp (by positivity)
        _ = Real.exp 4 * x := by rw [hx]; ring
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left this (by linarith)
  have hb3 : (p : ℝ) ^ 4 * (2 / Real.sqrt T₀) ≤ 4 * Real.exp 4 * x := by
    have hs : Real.sqrt T₀ = (p : ℝ) ^ 5 * t ^ 2 := by
      rw [hT0]; exact Real.sqrt_sq (by positivity)
    rw [hs]
    have : (p : ℝ) ^ 4 * (2 / ((p : ℝ) ^ 5 * t ^ 2)) = 2 * (1 / (p : ℝ)) / (t : ℝ) ^ 2 := by
      field_simp
    rw [this]
    have h1 : 2 * (1 / (p : ℝ)) / (t : ℝ) ^ 2 ≤ 2 * (Real.exp 4 * dprod p) / (t : ℝ) ^ 2 := by
      apply div_le_div_of_nonneg_right _ (by positivity); linarith
    have h2 : 2 * (Real.exp 4 * dprod p) / (t : ℝ) ^ 2 ≤ 4 * Real.exp 4 * x := by
      rw [hx, div_le_iff₀ (by positivity)]
      have : 0 ≤ Real.exp 4 * dprod p := by positivity
      have e : 4 * Real.exp 4 * (dprod p / ((t : ℝ) * (t + 1))) * (t : ℝ) ^ 2 =
          (Real.exp 4 * dprod p) * (4 * t ^ 2 / ((t : ℝ) * (t + 1))) := by ring
      rw [e]
      have : 2 ≤ 4 * (t : ℝ) ^ 2 / ((t : ℝ) * (t + 1)) := by
        rw [le_div_iff₀ (by positivity)]; nlinarith
      nlinarith
    linarith
  have hK : Kker * x = 30 * Real.exp 5 * x + Zc * x + (1 + Zc) * Real.exp 4 * x +
      4 * Real.exp 4 * x := by unfold Kker; ring
  rw [hK]
  linarith

end Erdos301Density
