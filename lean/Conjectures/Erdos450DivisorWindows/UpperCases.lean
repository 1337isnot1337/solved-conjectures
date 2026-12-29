import Conjectures.Erdos450DivisorWindows.Decompose
import Conjectures.Erdos450DivisorWindows.Scale

/-!
# The two cases of the upper bound

* `caseOne_le`: summing (6) over the `P`-smooth parts `a ≤ T₁` and using the smooth-sum bound
  gives `C₆ K₁ y F(log P)`.
* `caseTwo_prime_le`: for one stopping prime `p`, inequality (4), `∑_e (e+1)/p^e ≤ 6/p`,
  `log b > log B₀` and (5) give `72 C₆ y S / (p log p log B₀)`, where `S` bounds the finite
  sums of `L(t)/t` over `p`-smooth `t`.
* `prime_sum_le`: `∑_{p ≤ P} Φ(max(p, z₀))/(p log p) ≤ z₀ Φ(z₀)/log 2 + C_B ℓ^θ/(log ℓ)^{3/2}`
  when `log P ≤ ℓ`.
* `local_conds`: the size conditions of (6) in the range used.
-/

namespace Erdos450DivisorWindows

open Finset

theorem local_conds {n y z a : ℕ} {ℓ : ℝ} (hℓ : 6 ≤ ℓ) (ha : (a : ℝ) ≤ Real.exp (3 * ℓ / 8))
    (hz : (z : ℝ) ≤ Real.exp (ℓ / 1000)) (hn : Real.exp ℓ ≤ n) (hy : (n : ℝ) * Real.exp ℓ ≤ y) :
    4 * a * z ^ 100 ≤ n ∧ 2 * a * n * z ^ 100 ≤ y := by
  have hz100 : (z : ℝ) ^ 100 ≤ Real.exp (ℓ / 10) := by
    calc (z : ℝ) ^ 100 ≤ Real.exp (ℓ / 1000) ^ 100 := by gcongr
      _ = Real.exp (ℓ / 10) := by rw [← Real.exp_nat_mul]; congr 1; ring
  have hprod : (a : ℝ) * (z : ℝ) ^ 100 ≤ Real.exp (19 * ℓ / 40) := by
    calc (a : ℝ) * (z : ℝ) ^ 100 ≤ Real.exp (3 * ℓ / 8) * Real.exp (ℓ / 10) := by gcongr
      _ = Real.exp (19 * ℓ / 40) := by rw [← Real.exp_add]; congr 1; ring
  have h4 : 4 * Real.exp (19 * ℓ / 40) ≤ Real.exp ℓ := by
    have : (4 : ℝ) ≤ Real.exp (21 * ℓ / 40) := by
      have := Real.add_one_le_exp (21 * ℓ / 40); linarith
    calc 4 * Real.exp (19 * ℓ / 40) ≤ Real.exp (21 * ℓ / 40) * Real.exp (19 * ℓ / 40) := by
          gcongr
      _ = Real.exp ℓ := by rw [← Real.exp_add]; congr 1; ring
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  constructor
  · have : ((4 * a * z ^ 100 : ℕ) : ℝ) ≤ n := by
      push_cast
      nlinarith
    exact_mod_cast this
  · have : ((2 * a * n * z ^ 100 : ℕ) : ℝ) ≤ y := by
      push_cast
      have h2 : 2 * Real.exp (19 * ℓ / 40) ≤ Real.exp ℓ := by
        have := Real.exp_pos (19 * ℓ / 40); linarith
      have : 2 * ((a : ℝ) * (z : ℝ) ^ 100) * n ≤ Real.exp ℓ * n := by
        apply mul_le_mul_of_nonneg_right _ hn0; linarith
      nlinarith
    exact_mod_cast this

theorem caseOne_le {C6 K1 : ℝ} (hC6 : 0 < C6)
    (hloc : ∀ n y u z a : ℕ, 2 ≤ z → 1 ≤ a → 4 * a * z ^ 100 ≤ n → 2 * a * n * z ^ 100 ≤ y →
      (((Finset.Ioc u (u + y)).filter (fun m => Marked n m ∧ sm z m = a)).card : ℝ) ≤
        C6 * y * divisorLogLength a / (a * Real.log z ^ 2))
    {n y u P T1 : ℕ} (hP : 2 ≤ P)
    (hsum : ∀ A : Finset ℕ, (∀ a ∈ A, 1 ≤ a ∧ IsSmooth P a) →
      ∑ a ∈ A, divisorLogLength a / a ≤ K1 * fordPhi P)
    (hcond : ∀ a ∈ caseOneSet P T1, 4 * a * P ^ 100 ≤ n ∧ 2 * a * n * P ^ 100 ≤ y) :
    ∑ a ∈ caseOneSet P T1, ((localSet n u y P a).card : ℝ) ≤
      C6 * K1 * y * Fl (Real.log P) := by
  classical
  have hlP : 0 < Real.log P := Real.log_pos (by exact_mod_cast hP)
  have hmem : ∀ a ∈ caseOneSet P T1, 1 ≤ a ∧ IsSmooth P a := by
    intro a ha
    rw [caseOneSet, Finset.mem_filter, Finset.mem_Icc] at ha
    exact ⟨ha.1.1, ha.2⟩
  calc ∑ a ∈ caseOneSet P T1, ((localSet n u y P a).card : ℝ)
      ≤ ∑ a ∈ caseOneSet P T1, (C6 * y / Real.log P ^ 2) * (divisorLogLength a / a) := by
        apply Finset.sum_le_sum
        intro a ha
        have h := hloc n y u P a hP (hmem a ha).1 (hcond a ha).1 (hcond a ha).2
        refine h.trans (le_of_eq ?_)
        have ha0 : (0 : ℝ) < a := by exact_mod_cast (hmem a ha).1
        field_simp
    _ = (C6 * y / Real.log P ^ 2) * ∑ a ∈ caseOneSet P T1, divisorLogLength a / a := by
        rw [Finset.mul_sum]
    _ ≤ (C6 * y / Real.log P ^ 2) * (K1 * fordPhi P) := by
        gcongr; exact hsum _ hmem
    _ = C6 * K1 * y * (fordPhi P / Real.log P ^ 2) := by ring
    _ = C6 * K1 * y * Fl (Real.log P) := by rw [fordPhi_div_sq hlP]

theorem caseTwo_prime_le {C6 : ℝ} (hC6 : 0 < C6)
    (hloc : ∀ n y u z a : ℕ, 2 ≤ z → 1 ≤ a → 4 * a * z ^ 100 ≤ n → 2 * a * n * z ^ 100 ≤ y →
      (((Finset.Ioc u (u + y)).filter (fun m => Marked n m ∧ sm z m = a)).card : ℝ) ≤
        C6 * y * divisorLogLength a / (a * Real.log z ^ 2))
    {n y u p T1 : ℕ} {A0 B0 S : ℝ} (hp : p.Prime) (hB0 : 1 < B0)
    (hS : ∀ T : Finset ℕ, (∀ t ∈ T, 1 ≤ t ∧ IsSmooth p t) → ∑ t ∈ T, divisorLogLength t / t ≤ S)
    (hcond : ∀ e ∈ expSet p T1 A0, ∀ b ∈ caseTwoSet p T1 B0,
      4 * (b * p ^ e) * p ^ 100 ≤ n ∧ 2 * (b * p ^ e) * n * p ^ 100 ≤ y) :
    ∑ e ∈ expSet p T1 A0, ∑ b ∈ caseTwoSet p T1 B0,
        ((localSet n u y p (b * p ^ e)).card : ℝ) ≤
      72 * C6 * y * S / (p * Real.log p * Real.log B0) := by
  classical
  have hp2 := hp.two_le
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hlp : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hlB : 0 < Real.log B0 := Real.log_pos hB0
  have hbmem : ∀ b ∈ caseTwoSet p T1 B0, 1 ≤ b ∧ IsSmooth p b ∧ B0 < (b : ℝ) := by
    intro b hb
    rw [caseTwoSet, Finset.mem_filter, Finset.mem_Icc] at hb
    exact ⟨hb.1.1, hb.2.1, hb.2.2⟩
  have hemem : ∀ e ∈ expSet p T1 A0, 1 ≤ e ∧ e ≤ T1 := by
    intro e he
    rw [expSet, Finset.mem_filter, Finset.mem_Icc] at he
    exact he.1
  set g : ℕ → ℝ := fun b => divisorLogLength b / b with hg
  have hg0 : ∀ b, 0 ≤ g b := fun b => div_nonneg (divisorLogLength_nonneg b) (Nat.cast_nonneg b)
  -- the term bound
  have hterm : ∀ e ∈ expSet p T1 A0, ∀ b ∈ caseTwoSet p T1 B0,
      ((localSet n u y p (b * p ^ e)).card : ℝ) ≤
        (C6 * y / Real.log p ^ 2) * (((e : ℝ) + 1) / (p : ℝ) ^ e) * g b := by
    intro e he b hb
    have hb1 := (hbmem b hb).1
    have hbR : (0 : ℝ) < b := by exact_mod_cast hb1
    have ha1 : 1 ≤ b * p ^ e := Nat.one_le_iff_ne_zero.2
      (mul_ne_zero (by omega) (pow_ne_zero _ (by omega)))
    have h := hloc n y u p (b * p ^ e) hp2 ha1 (hcond e he b hb).1 (hcond e he b hb).2
    have hL : divisorLogLength (b * p ^ e) ≤ ((e : ℝ) + 1) * divisorLogLength b := by
      have := divisorLogLength_mul_le (p ^ e) b
      rw [mul_comm (p ^ e) b, Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]
        at this
      push_cast at this
      exact this
    refine h.trans ?_
    simp only [hg]
    push_cast
    rw [div_le_iff₀ (by positivity)]
    calc C6 * y * divisorLogLength (b * p ^ e) ≤ C6 * y * (((e : ℝ) + 1) * divisorLogLength b) := by
          gcongr
      _ = C6 * ↑y / Real.log ↑p ^ 2 * ((↑e + 1) / ↑p ^ e) * (divisorLogLength b / ↑b) *
            (↑b * ↑p ^ e * Real.log ↑p ^ 2) := by
          field_simp
  -- the sum over `b`
  have hbsum : ∑ b ∈ caseTwoSet p T1 B0, g b ≤ 12 * Real.log p * S / Real.log B0 := by
    have h5 := sum_mul_log_le hp2 (caseTwoSet p T1 B0) (fun b hb => ⟨(hbmem b hb).1,
      (hbmem b hb).2.1⟩) hS
    rw [le_div_iff₀ hlB, Finset.sum_mul]
    refine le_trans (Finset.sum_le_sum fun b hb => ?_) h5
    have hbR : (0 : ℝ) < b := by exact_mod_cast (hbmem b hb).1
    have hlb : Real.log B0 ≤ Real.log b := Real.log_le_log (by linarith) (hbmem b hb).2.2.le
    simp only [hg]
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlb (divisorLogLength_nonneg b))
      hbR.le
  -- the sum over `e`
  have hesum : ∑ e ∈ expSet p T1 A0, ((e : ℝ) + 1) / (p : ℝ) ^ e ≤ 6 / p := by
    refine le_trans ?_ (sum_pow_le hp2 T1)
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    intro e _ _; positivity
  have hS0 : 0 ≤ S := by have := hS ∅ (by simp); simpa using this
  calc ∑ e ∈ expSet p T1 A0, ∑ b ∈ caseTwoSet p T1 B0, ((localSet n u y p (b * p ^ e)).card : ℝ)
      ≤ ∑ e ∈ expSet p T1 A0, ∑ b ∈ caseTwoSet p T1 B0,
          (C6 * y / Real.log p ^ 2) * (((e : ℝ) + 1) / (p : ℝ) ^ e) * g b :=
        Finset.sum_le_sum fun e he => Finset.sum_le_sum fun b hb => hterm e he b hb
    _ = (C6 * y / Real.log p ^ 2) * (∑ e ∈ expSet p T1 A0, ((e : ℝ) + 1) / (p : ℝ) ^ e) *
          ∑ b ∈ caseTwoSet p T1 B0, g b := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_comm
    _ ≤ (C6 * y / Real.log p ^ 2) * (6 / p) * (12 * Real.log p * S / Real.log B0) := by
        gcongr
        · exact Finset.sum_nonneg fun b _ => hg0 b
    _ = 72 * C6 * y * S / (p * Real.log p * Real.log B0) := by
        field_simp
        ring

theorem prime_sum_le {CB : ℝ}
    (hB : ∀ T : ℝ, 1 < T → ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ 16 ≤ p ∧ Real.log p ≤ T) →
      ∑ p ∈ S, Real.log p ^ theta / (p * Real.log (Real.log p) ^ ((3 : ℝ) / 2)) ≤
        CB * T ^ theta / Real.log T ^ ((3 : ℝ) / 2))
    {z0 P : ℕ} (hz0 : 16 ≤ z0) {ℓ : ℝ} (hℓ : 1 < ℓ) (hP : Real.log P ≤ ℓ) :
    ∑ p ∈ Nat.primesLE P, fordPhi (max p z0 : ℕ) / (p * Real.log p) ≤
      z0 * fordPhi z0 / Real.log 2 + CB * ℓ ^ theta / Real.log ℓ ^ ((3 : ℝ) / 2) := by
  classical
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hz0R : (16 : ℝ) ≤ z0 := by exact_mod_cast hz0
  have hΦ0 : 0 ≤ fordPhi z0 := fordPhi_nonneg (exp_one_le_sixteen.trans hz0R)
  rw [← Finset.sum_filter_add_sum_filter_not (Nat.primesLE P) (fun p => p < z0)]
  apply add_le_add
  · calc ∑ p ∈ (Nat.primesLE P).filter (fun p => p < z0), fordPhi (max p z0 : ℕ) / (p * Real.log p)
        ≤ ∑ p ∈ (Nat.primesLE P).filter (fun p => p < z0), fordPhi z0 / Real.log 2 := by
          apply Finset.sum_le_sum
          intro p hp
          rw [Finset.mem_filter] at hp
          have hpp := Nat.prime_of_mem_primesLE hp.1
          have hmax : max p z0 = z0 := max_eq_right hp.2.le
          rw [hmax]
          have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
          have hlp : Real.log 2 ≤ Real.log p := Real.log_le_log two_pos hp2
          apply div_le_div_of_nonneg_left hΦ0 hl2
          nlinarith
      _ = ((Nat.primesLE P).filter (fun p => p < z0)).card * (fordPhi z0 / Real.log 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ z0 * (fordPhi z0 / Real.log 2) := by
          gcongr
          have : ((Nat.primesLE P).filter (fun p => p < z0)).card ≤ z0 := by
            calc _ ≤ (Finset.range z0).card := by
                  apply Finset.card_le_card
                  intro p hp
                  rw [Finset.mem_filter] at hp
                  exact Finset.mem_range.2 hp.2
              _ = z0 := Finset.card_range _
          exact_mod_cast this
      _ = z0 * fordPhi z0 / Real.log 2 := by ring
  · have hmem : ∀ p ∈ (Nat.primesLE P).filter (fun p => ¬ p < z0),
        p.Prime ∧ 16 ≤ p ∧ Real.log p ≤ ℓ := by
      intro p hp
      rw [Finset.mem_filter] at hp
      have hpp := Nat.prime_of_mem_primesLE hp.1
      have hpP := Nat.le_of_mem_primesLE hp.1
      refine ⟨hpp, by omega, le_trans ?_ hP⟩
      exact Real.log_le_log (by exact_mod_cast hpp.pos) (by exact_mod_cast hpP)
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun p hp => ?_)) (hB ℓ hℓ _ hmem)
    rw [Finset.mem_filter] at hp
    have hpp := Nat.prime_of_mem_primesLE hp.1
    rw [max_eq_left (le_of_not_gt hp.2)]
    exact fordPhi_div_mul_log (by exact_mod_cast hpp.pos)
      (Real.log_pos (by exact_mod_cast hpp.one_lt))

end Erdos450DivisorWindows
