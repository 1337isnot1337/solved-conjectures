import Conjectures.Erdos789SimultaneousCongruences.Obstruction
import Conjectures.Erdos789SimultaneousCongruences.PrimeSums

/-!
# Erdős 789: size and height of the layered construction

Section 4 of `results/erdos-789-simultaneous-congruences/PROOF.md`: `|A| = F |U|`,
`|U| ≫ k²` (by the Chebyshev-based bound `recSum_le` in place of Mertens' estimate), and
`log max A ≪ k F log (2F) + F log D`.
-/

namespace Erdos789SimultaneousCongruences

open Finset Real

theorem mem_layered {k F x : ℕ} :
    x ∈ layered k F ↔ ∃ t, t < F ∧ ∃ u, u ∈ units k ∧ mult k F t * u = x := by
  simp [layered, layer]

theorem card_layered (k F : ℕ) (hk : 2 ≤ k) : (layered k F).card = F * (units k).card := by
  unfold layered
  rw [Finset.card_biUnion]
  · have : ∀ t ∈ range F, (layer k F t).card = (units k).card := by
      intro t _
      unfold layer
      exact Finset.card_image_of_injective _ fun u v h =>
        Nat.eq_of_mul_eq_mul_left (mult_pos k F t) h
    rw [Finset.sum_congr rfl this]; simp
  · intro t _ t' _ htt'
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx hx'
    unfold layer at hx hx'
    rw [Finset.mem_image] at hx hx'
    obtain ⟨u, hu, rfl⟩ := hx
    obtain ⟨u', hu', h⟩ := hx'
    exact htt' (layer_eq_of_eq hk hu hu' h.symm).1

/-- Counting the `k`-smooth integers: `|U| ≥ n (1 - ∑_{k<p≤n} 1/p)`. -/
theorem card_units_ge (k : ℕ) :
    (nU k : ℝ) - nU k * recSum k (nU k) ≤ (units k).card := by
  set n := nU k
  set P := (Ioc k n).filter Nat.Prime with hP
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := Icc 1 n) (fun u => ∀ p ∈ u.primeFactors, p ≤ k)
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hsplit
  have hsub : (Icc 1 n).filter (fun u => ¬ ∀ p ∈ u.primeFactors, p ≤ k) ⊆
      P.biUnion (fun p => (Ioc 0 n).filter (fun x => p ∣ x)) := by
    intro u hu
    rw [Finset.mem_filter, Finset.mem_Icc] at hu
    push Not at hu
    obtain ⟨⟨h1, h2⟩, p, hp, hkp⟩ := hu
    rw [Nat.mem_primeFactors] at hp
    rw [Finset.mem_biUnion]
    refine ⟨p, ?_, ?_⟩
    · rw [hP, Finset.mem_filter, Finset.mem_Ioc]
      exact ⟨⟨hkp, (Nat.le_of_dvd (by omega) hp.2.1).trans h2⟩, hp.1⟩
    · rw [Finset.mem_filter, Finset.mem_Ioc]; exact ⟨⟨by omega, h2⟩, hp.2.1⟩
  have hcard := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  simp only [Nat.Ioc_filter_dvd_card_eq_div] at hcard
  have hcardR : (((Icc 1 n).filter (fun u => ¬ ∀ p ∈ u.primeFactors, p ≤ k)).card : ℝ) ≤
      n * recSum k n := by
    calc _ ≤ ((∑ p ∈ P, n / p : ℕ) : ℝ) := by exact_mod_cast hcard
      _ = ∑ p ∈ P, ((n / p : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ ∑ p ∈ P, (n : ℝ) / p := Finset.sum_le_sum fun p _ => Nat.cast_div_le
      _ = n * recSum k n := by
          unfold recSum; rw [Finset.mul_sum, ← hP]
          exact Finset.sum_congr rfl fun p _ => by ring
  have : (units k).card = n - ((Icc 1 n).filter
      (fun u => ¬ ∀ p ∈ u.primeFactors, p ≤ k)).card := by
    have hu : (units k).card =
        ((Icc 1 n).filter (fun u => ∀ p ∈ u.primeFactors, p ≤ k)).card := rfl
    omega
  rw [this, Nat.cast_sub (by omega)]
  linarith

/-- For `k ≥ 20` with `log k ≥ 100`: `|U| ≥ k²/1000`. -/
theorem card_units_ge_sq (k : ℕ) (hk : 20 ≤ k) (hL : 100 ≤ Real.log k) :
    (k : ℝ) ^ 2 / 1000 ≤ (units k).card := by
  have h0 := card_units_ge k
  set n := nU k with hn
  have hkR : (20 : ℝ) ≤ k := by exact_mod_cast hk
  have hn16 : (k : ℝ) ^ 2 / 16 - 1 ≤ n := by
    have h1 : k ^ 2 < n * 16 + 16 := by
      have := Nat.lt_div_mul_add (a := k ^ 2) (b := 16) (by norm_num); rw [hn, nU]; omega
    have h1R : ((k : ℝ)) ^ 2 < n * 16 + 16 := by exact_mod_cast h1
    linarith
  have hnk : n ≤ k ^ 2 := by rw [hn, nU]; exact Nat.div_le_self _ _
  have hkn : k + 1 ≤ n := by
    rw [hn, nU, Nat.le_div_iff_mul_le (by norm_num)]; nlinarith
  have hrec := recSum_le k n (by omega) hkn
  have hk1 : (1 : ℝ) < (k : ℝ) + 1 := by linarith
  have hlk1 : 100 ≤ Real.log ((k : ℝ) + 1) := hL.trans (Real.log_le_log (by linarith) (by linarith))
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
  have hlogn : Real.log n ≤ 2 * Real.log ((k : ℝ) + 1) := by
    rw [← Real.log_rpow (by linarith), Real.rpow_two]
    exact Real.log_le_log (by linarith) (by
      have : (n : ℝ) ≤ (k : ℝ) ^ 2 := by exact_mod_cast hnk
      nlinarith)
  have hlogn0 : 0 < Real.log n := Real.log_pos (by linarith)
  have hll : Real.log (Real.log n) ≤ Real.log 2 + Real.log (Real.log ((k : ℝ) + 1)) := by
    rw [← Real.log_mul (by norm_num) (by linarith)]
    exact Real.log_le_log hlogn0 hlogn
  have hinv : 1 / Real.log ((k : ℝ) + 1) ≤ 1 / 100 :=
    one_div_le_one_div_of_le (by norm_num) hlk1
  have hl4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hl2 := Real.log_two_lt_d9
  have hl2' := Real.log_two_gt_d9
  have hrec2 : recSum k n ≤ 49 / 50 := by
    have : recSum k n ≤ 2 * Real.log 2 * (1 / 100 + Real.log 2) := by
      rw [hl4] at hrec
      have hpos : 0 ≤ 2 * Real.log 2 := by linarith
      calc recSum k n ≤ 2 * Real.log 2 * (1 / Real.log ((k : ℝ) + 1) + Real.log (Real.log n) -
            Real.log (Real.log ((k : ℝ) + 1))) := hrec
        _ ≤ 2 * Real.log 2 * (1 / 100 + Real.log 2) :=
            mul_le_mul_of_nonneg_left (by linarith) hpos
    nlinarith
  have hn0 : (0 : ℝ) ≤ n := by positivity
  have : (n : ℝ) / 50 ≤ (units k).card := by nlinarith
  nlinarith

/-- Height of a layered element: with `F ≥ 1`, every `x ∈ A` satisfies
`log x ≤ 4F(log 4 + 4)k + 2kF log 4 (1 + log 2F) + 2 log k`. -/
theorem log_layered_le (k F x : ℕ) (hk : 2 ≤ k) (hF : 1 ≤ F) (hx : x ∈ layered k F) :
    Real.log x ≤ 4 * F * ((Real.log 4 + 4) * k) +
      2 * k * F * (Real.log 4 * (1 + Real.log (2 * F))) + 2 * Real.log k := by
  obtain ⟨t, ht, u, hu, rfl⟩ := mem_layered.1 hx
  have hu1 := (mem_units.1 hu)
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hFR : (1 : ℝ) ≤ F := by exact_mod_cast hF
  have htR : (t : ℝ) ≤ F := by exact_mod_cast ht.le
  have hD0 : (0 : ℝ) < Nat.lcmUpto k := by exact_mod_cast Nat.lcmUpto_pos k
  have hB0 : (0 : ℝ) < bigPart k F t := by exact_mod_cast Nat.pos_of_ne_zero (bigPart_ne_zero k F t)
  have hu0 : (0 : ℝ) < u := by exact_mod_cast (show 0 < u by omega)
  have hsplit : Real.log ((mult k F t * u : ℕ) : ℝ) =
      4 * t * Real.log (Nat.lcmUpto k) + Real.log (bigPart k F t) + Real.log u := by
    unfold mult; push_cast
    rw [Real.log_mul (by positivity) hu0.ne', Real.log_mul (by positivity) hB0.ne',
      Real.log_pow]; push_cast; ring
  -- log D = ψ(k) ≤ (log 4 + 4) k
  have hD : Real.log (Nat.lcmUpto k) ≤ (Real.log 4 + 4) * k := by
    rw [← Chebyshev.psi_eq_log_lcmUpto]; exact Chebyshev.psi_le_const_mul_self (by positivity)
  have hDnn : 0 ≤ Real.log (Nat.lcmUpto k) := Real.log_nonneg (by exact_mod_cast Nat.lcmUpto_pos k)
  -- log of the big part
  have hB : Real.log (bigPart k F t) ≤ 2 * k * F * (Real.log 4 * (1 + Real.log (2 * F))) := by
    unfold bigPart
    push_cast
    rw [Real.log_prod (fun p hp => by
      have := (Finset.mem_filter.1 hp).2.pos; positivity)]
    simp only [Real.log_pow]
    have h1 : ∑ p ∈ bigPrimes k F, ((2 * k * t / p : ℕ) : ℝ) * Real.log p ≤
        ∑ p ∈ bigPrimes k F, (2 * k * F : ℝ) * (Real.log p / p) := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hpp := (Finset.mem_filter.1 hp).2
      have hpR : (0 : ℝ) < p := by exact_mod_cast hpp.pos
      have hlp : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
      have hc : ((2 * k * t / p : ℕ) : ℝ) ≤ (2 * k * F : ℝ) / p := by
        refine Nat.cast_div_le.trans ?_
        push_cast
        exact div_le_div_of_nonneg_right (by nlinarith) hpR.le
      calc ((2 * k * t / p : ℕ) : ℝ) * Real.log p ≤ (2 * k * F : ℝ) / p * Real.log p :=
            mul_le_mul_of_nonneg_right hc hlp
        _ = (2 * k * F : ℝ) * (Real.log p / p) := by ring
    rw [← Finset.mul_sum] at h1
    have h2 : ∑ p ∈ bigPrimes k F, Real.log p / p = logSum k (2 * k * F) := rfl
    rw [h2] at h1
    have h3 := logSum_le k (2 * k * F) (by omega) (by nlinarith)
    have h4 : Real.log ((2 * k * F : ℕ) : ℝ) - Real.log k = Real.log (2 * F) := by
      push_cast
      rw [← Real.log_div (by positivity) (by positivity)]
      congr 1; field_simp
    rw [h4] at h3
    have h5 : 0 ≤ (2 * k * F : ℝ) := by positivity
    calc _ ≤ (2 * k * F : ℝ) * logSum k (2 * k * F) := h1
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 h5
  -- log u ≤ 2 log k
  have hU : Real.log u ≤ 2 * Real.log k := by
    rw [← Real.log_rpow (by linarith), Real.rpow_two]
    apply Real.log_le_log hu0
    have : u ≤ k ^ 2 := hu1.2.1.trans (Nat.div_le_self _ _)
    exact_mod_cast this
  rw [hsplit]
  have h4t : 4 * t * Real.log (Nat.lcmUpto k) ≤ 4 * F * ((Real.log 4 + 4) * k) := by
    have := mul_le_mul htR hD hDnn (by linarith)
    nlinarith
  linarith

end Erdos789SimultaneousCongruences
