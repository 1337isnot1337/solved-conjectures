import Conjectures.ErdosBarrierHeights.MeanBound
import Conjectures.ErdosBarrierHeights.Exponents
import Conjectures.HallTenenbaumMinimum.Primes
import Conjectures.HallTenenbaumMinimum.Poisson
import Mathlib.NumberTheory.Chebyshev

/-!
# The one-point tail of `f` with its square-root factor

`divisor_tail` is inequality (3) of the divisor proof: the number of `m ≤ X` with `f m ≥ v` is
`O(X e^{(α - 1) L} / (√L v^r))`, uniformly for `v ≥ 1`, with `L = log log X`.
-/

namespace ErdosBarrierHeights

open Finset Filter
open HallTenenbaumMinimum (pmass pmass_le sum_inv_primes_bounds)
open Erdos301Density (esym esym_le)
open scoped Topology Classical

variable {b C : ℝ} {f : ℕ → ℝ}

/-- The `r`-th moments with the two weights used below. -/
theorem moment_bounds (hb : 1 < b) (hf : DivisorLike b C f) : ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ,
    (∑ m ∈ Icc 1 N, f m ^ tailExp b * (m : ℝ)⁻¹ ≤
      K * Real.exp (alphaRoot b * ∑ p ∈ Nat.primesLE N, 1 / (p : ℝ))) ∧
    ∑ s ∈ (Icc 1 N).filter Sqfull, f s ^ tailExp b * (s : ℝ) ^ (-(7 / 8) : ℝ) ≤ K := by
  have hr := one_lt_tailExp hb
  obtain ⟨A, hA, hAj⟩ := poly_le_geometric C (tailExp b) (hf.C_pos hb).le
  have hpj : ∀ p : ℕ, p.Prime → ∀ j : ℕ, 2 ≤ j → f (p ^ j) ^ tailExp b ≤ A * (3 / 2) ^ j :=
    fun p hp j hj => (Real.rpow_le_rpow (hf.nonneg _) (hf.pow p hp j (by omega)).2
      (by linarith)).trans (hAj j)
  refine ⟨Real.exp (14 * A * powerTail), Real.exp_pos _, fun N => ⟨?_, ?_⟩⟩
  · refine (euler_partial_sum (g := fun m => f m ^ tailExp b * (m : ℝ)⁻¹) (A := A)
      (fun n => by have := hf.nonneg n; positivity) (by simp [hf.one]) (fun {m n} hmn => ?_) hA
      (fun p hp j hj => ?_) N).trans (le_of_eq ?_)
    · rw [hf.mul hmn, Real.mul_rpow (hf.nonneg _) (hf.nonneg _), Nat.cast_mul, mul_inv]; ring
    · have hp1 : (1 : ℝ) ≤ (p ^ j : ℕ) := by exact_mod_cast Nat.one_le_pow _ _ hp.pos
      refine mul_le_mul (hpj p hp j hj) ?_ (by positivity) (by positivity)
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hp1 (by norm_num)
    · congr 2
      rw [mul_sum]
      refine sum_congr rfl fun p hp => ?_
      rw [hf.prime p (Nat.mem_primesLE.1 hp).2, rpow_tailExp hb, one_div]
  · set g : ℕ → ℝ := fun n => if Sqfull n then f n ^ tailExp b * (n : ℝ) ^ (-(7 / 8) : ℝ) else 0
      with hg
    have h := euler_partial_sum (g := g) (A := A)
      (fun n => by have := hf.nonneg n; simp only [hg]; split_ifs <;> positivity)
      (by simp [hg, sqfull_one, hf.one]) (by
        intro m n hmn
        simp only [hg, sqfull_mul_iff hmn]
        by_cases h1 : Sqfull m <;> by_cases h2 : Sqfull n <;> simp [h1, h2]
        rw [hf.mul hmn, Real.mul_rpow (hf.nonneg _) (hf.nonneg _),
          Real.mul_rpow (by positivity) (by positivity)]
        ring) hA (by
        intro p hp j hj
        simp only [hg, sqfull_prime_pow hp]
        rw [ite_eq_left (by omega)]
        exact mul_le_mul_of_nonneg_right (hpj p hp j hj) (by positivity)) N
    have h3 : ∑ p ∈ Nat.primesLE N, g p = 0 := by
      refine sum_eq_zero fun p hp => ?_
      have h4 := sqfull_prime_pow (j := 1) (Nat.mem_primesLE.1 hp).2
      simp only [pow_one] at h4
      simp [hg, h4]
    rw [h3, Real.exp_zero, mul_one] at h
    rw [sum_filter]
    exact h

/-- Reciprocals of squarefree integers with `k` prime factors. -/
theorem sum_inv_squarefree_le (Y k : ℕ) {μ : ℝ} (hμ : ∑ p ∈ Nat.primesLE Y, 1 / (p : ℝ) ≤ μ) :
    ∑ u ∈ (Icc 1 Y).filter (fun u => Squarefree u ∧ u.primeFactors.card = k), 1 / (u : ℝ) ≤
      μ ^ k / k.factorial := by
  have h0 : 0 ≤ ∑ p ∈ Nat.primesLE Y, 1 / (p : ℝ) := sum_nonneg fun _ _ => by positivity
  calc _ = ∑ K ∈ ((Icc 1 Y).filter
        (fun u => Squarefree u ∧ u.primeFactors.card = k)).image Nat.primeFactors,
          ∏ q ∈ K, 1 / (q : ℝ) := by
        rw [sum_image]
        · refine sum_congr rfl fun u hu => ?_
          have hsq := (mem_filter.1 hu).2.1
          conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hsq]
          push_cast
          rw [prod_div_distrib, prod_const_one]
        · intro u hu v hv huv
          rw [← Nat.prod_primeFactors_of_squarefree (mem_filter.1 hu).2.1,
            ← Nat.prod_primeFactors_of_squarefree (mem_filter.1 hv).2.1, huv]
    _ ≤ esym (Nat.primesLE Y) k (fun q => 1 / (q : ℝ)) := by
        unfold esym
        refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => prod_nonneg fun _ _ => by positivity
        intro K hK
        obtain ⟨u, hu, rfl⟩ := mem_image.1 hK
        simp only [mem_filter, mem_Icc] at hu
        refine mem_powersetCard.2 ⟨fun p hp => ?_, hu.2.2⟩
        have hp' := Nat.mem_primeFactors.1 hp
        exact Nat.mem_primesLE.2 ⟨(Nat.le_of_dvd hu.1.1 hp'.2.1).trans hu.1.2, hp'.1⟩
    _ ≤ (∑ p ∈ Nat.primesLE Y, 1 / (p : ℝ)) ^ k / k.factorial :=
        esym_le _ (fun _ _ => by positivity) k
    _ ≤ _ := by gcongr

/-- Logarithms of squarefree integers with `k + 1` prime factors. -/
theorem sum_log_squarefree_le (Y k : ℕ) {μ : ℝ} (hμ : ∑ p ∈ Nat.primesLE Y, 1 / (p : ℝ) ≤ μ) :
    ∑ t ∈ (Icc 1 Y).filter (fun t => Squarefree t ∧ t.primeFactors.card = k + 1), Real.log t ≤
      Real.log 4 * Y * (μ ^ k / k.factorial) := by
  set S := (Icc 1 Y).filter (fun t => Squarefree t ∧ t.primeFactors.card = k + 1) with hS
  set U := (Icc 1 Y).filter (fun u => Squarefree u ∧ u.primeFactors.card = k) with hU
  have h1 : ∀ t ∈ S, Real.log t = ∑ p ∈ t.primeFactors, Real.log p := by
    intro t ht
    have hsq := (mem_filter.1 ht).2.1
    conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hsq]
    push_cast
    exact Real.log_prod fun p hp =>
      Nat.cast_ne_zero.2 (Nat.prime_of_mem_primeFactors hp).ne_zero
  rw [sum_congr rfl h1, sum_sigma']
  have h2 : ∑ x ∈ S.sigma fun t => t.primeFactors, Real.log x.2 ≤
      ∑ x ∈ U.sigma fun u => Nat.primesLE (Y / u), Real.log x.2 := by
    refine sum_le_sum_of_injOn (fun x => (⟨x.1 / x.2, x.2⟩ : Σ _ : ℕ, ℕ)) ?_ ?_ ?_ ?_
    · rintro ⟨t, p⟩ hx ⟨t', p'⟩ hx' h
      simp only [mem_coe, mem_sigma] at hx hx'
      simp only [Sigma.mk.injEq, heq_eq_eq] at h
      obtain ⟨h1, rfl⟩ := h
      have e1 := Nat.div_mul_cancel (Nat.mem_primeFactors.1 hx.2).2.1
      have e2 := Nat.div_mul_cancel (Nat.mem_primeFactors.1 hx'.2).2.1
      have : t = t' := by rw [← e1, ← e2, h1]
      subst this; rfl
    · refine image_subset_iff.2 ?_
      rintro ⟨t, p⟩ hx
      simp only [mem_sigma, hS, hU, mem_filter, mem_Icc, Nat.mem_primesLE] at hx ⊢
      obtain ⟨⟨⟨ht1, htY⟩, hsq, hc⟩, hp⟩ := hx
      obtain ⟨hpp, hpd, -⟩ := Nat.mem_primeFactors.1 hp
      obtain ⟨u, rfl⟩ := hpd
      have hcop := (Nat.squarefree_mul_iff.1 hsq).1
      have hu0 : 0 < u := Nat.pos_of_ne_zero (by rintro rfl; simp at ht1)
      rw [Nat.mul_div_cancel_left _ hpp.pos]
      have hc' : u.primeFactors.card = k := by
        rw [hcop.primeFactors_mul, card_union_of_disjoint hcop.disjoint_primeFactors,
          hpp.primeFactors, card_singleton] at hc
        omega
      refine ⟨⟨⟨hu0, (Nat.le_mul_of_pos_left u hpp.pos).trans htY⟩,
        (Nat.squarefree_mul_iff.1 hsq).2.2, hc'⟩, (Nat.le_div_iff_mul_le hu0).2 htY, hpp⟩
    · rintro ⟨t, p⟩ -; exact le_rfl
    · rintro ⟨t, p⟩ - -; exact Real.log_natCast_nonneg p
  refine h2.trans ?_
  rw [sum_sigma]
  calc _ ≤ ∑ u ∈ U, Real.log 4 * Y * (1 / (u : ℝ)) := by
        refine sum_le_sum fun u hu => ?_
        have h3 := Chebyshev.theta_le_log4_mul_x (x := ((Y / u : ℕ) : ℝ)) (Nat.cast_nonneg _)
        have h4 := Chebyshev.theta_eq_sum_primesLE_log (Y / u)
        rw [h4] at h3
        refine h3.trans ?_
        have h5 : ((Y / u : ℕ) : ℝ) ≤ Y * (1 / (u : ℝ)) := by
          rw [mul_one_div]; exact Nat.cast_div_le
        have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
        rw [mul_assoc]
        gcongr
    _ ≤ _ := by
        rw [← mul_sum]
        have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
        have := sum_inv_squarefree_le Y k hμ
        gcongr

theorem geometric_subset_le {a q : ℝ} (ha : 1 < a) (hq : 0 ≤ q) (S : Finset ℕ)
    (hS : ∀ k ∈ S, (a⁻¹) ^ (k + 1) ≤ q) : ∑ k ∈ S, (a⁻¹) ^ k ≤ a * q * (1 - a⁻¹)⁻¹ := by
  have ha0 : 0 < a := by linarith
  have hi1 : a⁻¹ < 1 := inv_lt_one_of_one_lt₀ ha
  have hi : 0 < 1 - a⁻¹ := by linarith
  rcases S.eq_empty_or_nonempty with rfl | hne
  · rw [sum_empty]; positivity
  set k₀ := S.min' hne
  have h0 : (a⁻¹) ^ k₀ ≤ a * q := by
    have h := hS k₀ (S.min'_mem hne)
    rw [pow_succ] at h
    calc (a⁻¹) ^ k₀ = a * ((a⁻¹) ^ k₀ * a⁻¹) := by field_simp
      _ ≤ a * q := by gcongr
  have hs : Summable fun j : ℕ => (a⁻¹) ^ k₀ * (a⁻¹) ^ j :=
    (summable_geometric_of_lt_one (by positivity) hi1).mul_left _
  have h1 := hs.sum_le_tsum (S.image fun k => k - k₀) fun j _ => by positivity
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hi1, sum_image] at h1
  · refine le_trans (le_of_eq (sum_congr rfl fun k hk => ?_)) (h1.trans (by gcongr))
    rw [← pow_add, Nat.add_sub_cancel' (S.min'_le k hk)]
  · intro k hk j hj hkj
    have h2 := S.min'_le k hk
    have h3 := S.min'_le j hj
    simp only at hkj
    omega

/-- The small squarefree parts. -/
theorem small_part_le (hb : 1 < b) (hf : DivisorLike b C f) {X s : ℕ} (hs : 1 ≤ s) {v Z M : ℝ}
    (hv : 0 < v) (hZ : 0 ≤ Z) (hM : ∑ m ∈ Icc 1 X, f m ^ tailExp b * (m : ℝ)⁻¹ ≤ M) :
    (((Icc 1 (X / s)).filter fun t : ℕ => (t : ℝ) ≤ Z ∧ v ≤ f s * f t).card : ℝ) ≤
      (v ^ tailExp b)⁻¹ * (f s ^ tailExp b * (s : ℝ) ^ (-(7 / 8) : ℝ)) *
        (Z ^ (1 / 8 : ℝ) * (X : ℝ) ^ (7 / 8 : ℝ) * M) := by
  have hr := one_lt_tailExp hb
  set r := tailExp b
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have hvr : 0 < v ^ r := Real.rpow_pos_of_pos hv _
  rw [card_eq_sum_ones, Nat.cast_sum]
  set c : ℝ := (v ^ r)⁻¹ * (f s ^ r * (s : ℝ) ^ (-(7 / 8) : ℝ)) *
    (Z ^ (1 / 8 : ℝ) * (X : ℝ) ^ (7 / 8 : ℝ)) with hc
  have hfs := hf.nonneg s
  have hc0 : 0 ≤ c := by positivity
  have hsub : (Icc 1 (X / s)).filter (fun t : ℕ => (t : ℝ) ≤ Z ∧ v ≤ f s * f t) ⊆ Icc 1 X :=
    (filter_subset _ _).trans (Icc_subset_Icc_right (Nat.div_le_self _ _))
  calc _ ≤ ∑ t ∈ (Icc 1 (X / s)).filter (fun t : ℕ => (t : ℝ) ≤ Z ∧ v ≤ f s * f t),
        c * (f t ^ r * (t : ℝ)⁻¹) := by
        refine sum_le_sum fun t ht => ?_
        simp only [mem_filter, mem_Icc] at ht
        obtain ⟨⟨ht1, ht2⟩, ht3, ht4⟩ := ht
        have ht0 : (0 : ℝ) < t := by exact_mod_cast ht1
        have hft := hf.nonneg t
        have h1 : 1 ≤ (v ^ r)⁻¹ * (f s ^ r * f t ^ r) := by
          rw [← Real.mul_rpow hfs hft, inv_mul_eq_div, one_le_div hvr]
          exact Real.rpow_le_rpow hv.le ht4 (by linarith)
        have h2 : (t : ℝ) ≤ X / s :=
          (Nat.cast_le.2 ht2).trans Nat.cast_div_le
        have h3 : (t : ℝ) ≤ Z ^ (1 / 8 : ℝ) * ((X : ℝ) ^ (7 / 8 : ℝ) * (s : ℝ) ^ (-(7 / 8) : ℝ)) := by
          calc (t : ℝ) = (t : ℝ) ^ (1 / 8 : ℝ) * (t : ℝ) ^ (7 / 8 : ℝ) := by
                rw [← Real.rpow_add ht0]; norm_num
            _ ≤ Z ^ (1 / 8 : ℝ) * (X / s : ℝ) ^ (7 / 8 : ℝ) := by gcongr
            _ = _ := by
                rw [Real.div_rpow (by positivity) hs0.le, Real.rpow_neg hs0.le, ← div_eq_mul_inv (_ ^ _) (_ ^ _)]
        have h4 : 1 ≤ Z ^ (1 / 8 : ℝ) * ((X : ℝ) ^ (7 / 8 : ℝ) * (s : ℝ) ^ (-(7 / 8) : ℝ)) *
            (t : ℝ)⁻¹ := by rw [← div_eq_mul_inv, one_le_div ht0]; exact h3
        calc ((1 : ℕ) : ℝ) ≤ ((v ^ r)⁻¹ * (f s ^ r * f t ^ r)) * (Z ^ (1 / 8 : ℝ) *
              ((X : ℝ) ^ (7 / 8 : ℝ) * (s : ℝ) ^ (-(7 / 8) : ℝ)) * (t : ℝ)⁻¹) := by
              push_cast; exact one_le_mul_of_one_le_of_one_le h1 h4
          _ = _ := by rw [hc]; ring
    _ ≤ ∑ t ∈ Icc 1 X, c * (f t ^ r * (t : ℝ)⁻¹) :=
        sum_le_sum_of_subset_of_nonneg hsub fun t _ _ => by have := hf.nonneg t; positivity
    _ ≤ c * M := by rw [← mul_sum]; gcongr
    _ = _ := by rw [hc]; ring

/-- The large squarefree parts. -/
theorem large_part_le (hb : 1 < b) (hf : DivisorLike b C f) {X s : ℕ} (hs : 1 ≤ s) {v Z μ : ℝ}
    (hv : 0 < v) (hZ : 1 < Z) (hμ : ∑ p ∈ Nat.primesLE X, 1 / (p : ℝ) ≤ μ)
    (hμ1 : 1 ≤ alphaRoot b * μ) :
    (((Icc 1 (X / s)).filter fun t : ℕ => Z < t ∧ Squarefree t ∧ v ≤ f s * f t).card : ℝ) ≤
      (v ^ tailExp b)⁻¹ * (f s ^ tailExp b * (s : ℝ) ^ (-(7 / 8) : ℝ)) *
        ((Real.log Z)⁻¹ * Real.log 4 * X * (Real.exp (alphaRoot b * μ) * (2 / √(alphaRoot b * μ))) *
          (alphaRoot b * (1 - (alphaRoot b)⁻¹)⁻¹)) := by
  have hr := one_lt_tailExp hb
  have hα : 1 < alphaRoot b := hb.trans (alphaRoot_spec hb).1
  have hrp := rpow_tailExp hb
  set r := tailExp b
  set α := alphaRoot b
  have hα0 : 0 < α := by linarith
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hvr : 0 < v ^ r := Real.rpow_pos_of_pos hv _
  have hfs := hf.nonneg s
  have hb0 : 0 < b := by linarith
  have hlZ : 0 < Real.log Z := Real.log_pos hZ
  have hl4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hi : 0 < 1 - α⁻¹ := by linarith [inv_lt_one_of_one_lt₀ hα]
  set q : ℝ := (v ^ r)⁻¹ * f s ^ r with hq
  have hq0 : 0 ≤ q := by positivity
  set R := Real.exp (α * μ) * (2 / √(α * μ)) with hR
  set Y := X / s with hY
  have hμY : ∑ p ∈ Nat.primesLE Y, 1 / (p : ℝ) ≤ μ := by
    refine (sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity).trans hμ
    intro p hp
    rw [Nat.mem_primesLE] at hp ⊢
    exact ⟨hp.1.trans (Nat.div_le_self _ _), hp.2⟩
  set K : Finset ℕ := (range (X + 1)).filter fun k => v ≤ f s * b ^ (k + 1) with hK
  have hcover : (Icc 1 Y).filter (fun t : ℕ => Z < t ∧ Squarefree t ∧ v ≤ f s * f t) ⊆
      K.biUnion fun k => (Icc 1 Y).filter fun t : ℕ =>
        Z < t ∧ Squarefree t ∧ t.primeFactors.card = k + 1 := by
    intro t ht
    simp only [mem_filter, mem_Icc] at ht
    obtain ⟨⟨ht1, ht2⟩, ht3, ht4, ht5⟩ := ht
    have ht6 : 1 < t := by exact_mod_cast hZ.trans ht3
    have hc : 0 < t.primeFactors.card := card_pos.2 (Nat.nonempty_primeFactors.2 ht6)
    have hct : t.primeFactors.card ≤ t := by
      have h1 : t.primeFactors ⊆ Icc 1 t := fun p hp => by
        have := Nat.mem_primeFactors.1 hp
        exact mem_Icc.2 ⟨this.1.pos, Nat.le_of_dvd (by omega) this.2.1⟩
      simpa using card_le_card h1
    have htX : t ≤ X := ht2.trans (Nat.div_le_self _ _)
    simp only [mem_biUnion, mem_filter, mem_Icc, hK, mem_range]
    have e : t.primeFactors.card - 1 + 1 = t.primeFactors.card := by omega
    refine ⟨t.primeFactors.card - 1, ⟨by omega, ?_⟩, ⟨ht1, ht2⟩, ht3, ht4, e.symm⟩
    rw [e, ← hf.squarefree ht4]; exact ht5
  have hone : ∀ k : ℕ, (((Icc 1 Y).filter fun t : ℕ =>
      Z < t ∧ Squarefree t ∧ t.primeFactors.card = k + 1).card : ℝ) ≤
      (Real.log Z)⁻¹ * (Real.log 4 * (X / s) * (R * (α⁻¹) ^ k)) := by
    intro k
    have h1 := sum_log_squarefree_le Y k hμY
    have h2 : μ ^ k / k.factorial ≤ R * (α⁻¹) ^ k := by
      have h3 := pmass_le hμ1 k
      unfold pmass at h3
      have h4 : μ ^ k / k.factorial = Real.exp (α * μ) *
          (Real.exp (-(α * μ)) * (α * μ) ^ k / k.factorial) * (α⁻¹) ^ k := by
        rw [Real.exp_neg, mul_pow, inv_pow]; field_simp
      rw [h4, hR]
      gcongr
    have h5 : (Y : ℝ) ≤ X / s := Nat.cast_div_le
    rw [inv_mul_eq_div, le_div_iff₀ hlZ, card_eq_sum_ones, Nat.cast_sum, sum_mul]
    calc _ ≤ ∑ t ∈ (Icc 1 Y).filter (fun t : ℕ =>
          Z < t ∧ Squarefree t ∧ t.primeFactors.card = k + 1), Real.log t := by
          refine sum_le_sum fun t ht => ?_
          push_cast
          rw [one_mul]
          exact Real.log_le_log (by linarith) (mem_filter.1 ht).2.1.le
      _ ≤ ∑ t ∈ (Icc 1 Y).filter (fun t => Squarefree t ∧ t.primeFactors.card = k + 1),
          Real.log t := by
          refine sum_le_sum_of_subset_of_nonneg (fun t ht => ?_) fun t _ _ =>
            Real.log_natCast_nonneg t
          simp only [mem_filter] at ht ⊢
          exact ⟨ht.1, ht.2.2⟩
      _ ≤ _ := h1.trans (by
          have : 0 ≤ R * (α⁻¹) ^ k := by positivity
          exact mul_le_mul (by gcongr) h2 (by
            have h0 : 0 ≤ μ := by
              by_contra h; have := mul_neg_of_pos_of_neg hα0 (not_le.1 h); linarith
            positivity) (by positivity))
  have hgeo := geometric_subset_le hα hq0 K fun k hk => by
    have hk2 := (mem_filter.1 hk).2
    have h1 := Real.rpow_le_rpow hv.le hk2 (show 0 ≤ r by linarith)
    rw [Real.mul_rpow hfs (by positivity), ← Real.rpow_natCast b, ← Real.rpow_mul hb0.le, mul_comm _ r,
      Real.rpow_mul hb0.le, hrp, Real.rpow_natCast] at h1
    rw [hq, inv_pow, inv_mul_eq_div, le_div_iff₀ hvr, inv_mul_le_iff₀ (by positivity), mul_comm]
    exact h1
  have hsinv : (X : ℝ) / s ≤ X * (s : ℝ) ^ (-(7 / 8) : ℝ) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hs1 (by norm_num))
      (Nat.cast_nonneg _)
  calc _ ≤ ∑ k ∈ K, (((Icc 1 Y).filter fun t : ℕ =>
        Z < t ∧ Squarefree t ∧ t.primeFactors.card = k + 1).card : ℝ) := by
        exact_mod_cast (card_le_card hcover).trans card_biUnion_le
    _ ≤ ∑ k ∈ K, (Real.log Z)⁻¹ * (Real.log 4 * (X / s) * R) * (α⁻¹) ^ k := by
        refine sum_le_sum fun k _ => (hone k).trans (le_of_eq (by ring))
    _ ≤ (Real.log Z)⁻¹ * (Real.log 4 * (X * (s : ℝ) ^ (-(7 / 8) : ℝ)) * R) *
        (α * q * (1 - α⁻¹)⁻¹) := by
        rw [← mul_sum]
        gcongr
    _ = _ := by rw [hq]; ring

/-- **Inequality (3).** The number of `m ≤ X` with `f m ≥ v` is
`O(X e^{(α - 1) L} / (√L v^r))` with `L = log log X`, uniformly for `v ≥ 1`. -/
theorem divisor_tail (hb : 1 < b) (hf : DivisorLike b C f) : ∃ K : ℝ, 0 < K ∧
    ∀ᶠ X : ℕ in atTop, ∀ v : ℝ, 1 ≤ v → (((Icc 1 X).filter fun m => v ≤ f m).card : ℝ) ≤
      K * (X * Real.exp ((alphaRoot b - 1) * Real.log (Real.log X)) /
        (√(Real.log (Real.log X)) * v ^ tailExp b)) := by
  obtain ⟨K₁, hK₁, hm⟩ := moment_bounds hb hf
  obtain ⟨c, hc, hmert⟩ := sum_inv_primes_bounds
  have hα : 1 < alphaRoot b := hb.trans (alphaRoot_spec hb).1
  set α := alphaRoot b with hαd
  have hi : 0 < 1 - α⁻¹ := by linarith [inv_lt_one_of_one_lt₀ hα]
  have hl4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  set K₂ := 16 * Real.log 4 * (α * (1 - α⁻¹)⁻¹) with hK₂
  have hlogX : Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨K₁ * (K₁ + K₂) * Real.exp (α * c), by positivity, ?_⟩
  have hsmall := tendsto_natCast_atTop_atTop (R := ℝ) |>.eventually
    ((isLittleO_log_rpow_atTop (show (0 : ℝ) < 3 / 64 by norm_num)).bound one_pos)
  filter_upwards [(Real.tendsto_log_atTop.comp hlogX).eventually_ge_atTop (max 2 (2 * c)),
    hlogX.eventually_gt_atTop 1, eventually_ge_atTop 2, hsmall] with X hL hlX hX2 hsm v hv
  simp only [Function.comp] at hL
  set L := Real.log (Real.log X) with hLd
  have hL2 : 2 ≤ L := (le_max_left _ _).trans hL
  have hLc : 2 * c ≤ L := (le_max_right _ _).trans hL
  have hL0 : 0 < L := by linarith
  have hv0 : 0 < v := by linarith
  have hX0 : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  have hX1 : (1 : ℝ) < X := by exact_mod_cast (by omega : 1 < X)
  have hlX0 : 0 < Real.log X := by linarith
  have hexpL : Real.exp L = Real.log X := Real.exp_log hlX0
  obtain ⟨hm1, hm2⟩ := hm X
  obtain ⟨hμ1, hμ2⟩ := hmert X hX2
  set μ := ∑ p ∈ Nat.primesLE X, 1 / (p : ℝ)
  have hμL : L / 2 ≤ μ := by linarith
  have hαμ : L / 2 ≤ α * μ := by nlinarith
  set Z : ℝ := (X : ℝ) ^ (1 / 4 : ℝ) with hZ
  have hZ1 : 1 < Z := Real.one_lt_rpow hX1 (by norm_num)
  have hlZ : Real.log Z = Real.log X / 4 := by rw [hZ, Real.log_rpow hX0]; ring
  have hvr : 0 < v ^ tailExp b := Real.rpow_pos_of_pos hv0 _
  have hsL : 0 < √L := Real.sqrt_pos.2 hL0
  set W₀ := X * Real.exp ((α - 1) * L) / √L with hW₀
  have hexp : Real.exp (α * μ) ≤ Real.exp (α * c) * (Real.exp ((α - 1) * L) * Real.log X) := by
    rw [← hexpL, ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.2
    nlinarith
  -- the two contributions
  have hA : Z ^ (1 / 8 : ℝ) * (X : ℝ) ^ (7 / 8 : ℝ) * (K₁ * Real.exp (α * μ)) ≤
      K₁ * Real.exp (α * c) * W₀ := by
    have h1 : Z ^ (1 / 8 : ℝ) * (X : ℝ) ^ (7 / 8 : ℝ) * (X : ℝ) ^ (3 / 32 : ℝ) = X := by
      rw [hZ, ← Real.rpow_mul hX0.le, ← Real.rpow_add hX0, ← Real.rpow_add hX0]; norm_num
    have h2 : Real.log X * √L ≤ (X : ℝ) ^ (3 / 32 : ℝ) := by
      have h3 : Real.log X ≤ (X : ℝ) ^ (3 / 64 : ℝ) := by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hlX0, one_mul,
          abs_of_pos (by positivity)] at hsm
        exact hsm
      have h4 : √L ≤ Real.log X := by
        have h5 : √L ≤ L := Real.sqrt_le_left hL0.le |>.2 (by nlinarith)
        exact h5.trans (Real.log_le_self hlX0.le)
      calc Real.log X * √L ≤ (X : ℝ) ^ (3 / 64 : ℝ) * (X : ℝ) ^ (3 / 64 : ℝ) := by
            gcongr; exact h4.trans h3
        _ = _ := by rw [← Real.rpow_add hX0]; norm_num
    have h6 : Z ^ (1 / 8 : ℝ) * (X : ℝ) ^ (7 / 8 : ℝ) * (Real.exp ((α - 1) * L) * Real.log X) ≤
        W₀ := by
      rw [hW₀, le_div_iff₀ hsL]
      calc _ = Z ^ (1 / 8 : ℝ) * (X : ℝ) ^ (7 / 8 : ℝ) * (Real.log X * √L) *
            Real.exp ((α - 1) * L) := by ring
        _ ≤ Z ^ (1 / 8 : ℝ) * (X : ℝ) ^ (7 / 8 : ℝ) * (X : ℝ) ^ (3 / 32 : ℝ) *
            Real.exp ((α - 1) * L) := by gcongr
        _ = _ := by rw [h1]
    calc _ ≤ Z ^ (1 / 8 : ℝ) * (X : ℝ) ^ (7 / 8 : ℝ) * (K₁ * (Real.exp (α * c) *
          (Real.exp ((α - 1) * L) * Real.log X))) := by gcongr
      _ = K₁ * Real.exp (α * c) * (Z ^ (1 / 8 : ℝ) * (X : ℝ) ^ (7 / 8 : ℝ) *
          (Real.exp ((α - 1) * L) * Real.log X)) := by ring
      _ ≤ _ := by gcongr
  have hB : (Real.log Z)⁻¹ * Real.log 4 * X * (Real.exp (α * μ) * (2 / √(α * μ))) *
      (α * (1 - α⁻¹)⁻¹) ≤ K₂ * Real.exp (α * c) * W₀ := by
    have h1 : 2 / √(α * μ) ≤ 4 / √L := by
      have h2 : √L ≤ 2 * √(α * μ) := by
        rw [← Real.sqrt_le_sqrt_iff' (by nlinarith)] at hαμ
        have h3 : √L = √2 * √(L / 2) := by
          rw [← Real.sqrt_mul (by norm_num)]; congr 1; ring
        have h4 : √2 ≤ 2 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
        rw [h3]; gcongr
      have h5 : 0 < √(α * μ) := Real.sqrt_pos.2 (by linarith)
      rw [div_le_div_iff₀ h5 hsL]
      linarith
    calc _ ≤ (Real.log Z)⁻¹ * Real.log 4 * X * ((Real.exp (α * c) *
          (Real.exp ((α - 1) * L) * Real.log X)) * (4 / √L)) * (α * (1 - α⁻¹)⁻¹) := by
          have : 0 < Real.log Z := Real.log_pos hZ1
          gcongr
      _ = _ := by rw [hlZ, hK₂, hW₀]; field_simp; ring
  refine (card_le_sqfull_sum _ X).trans ?_
  calc _ ≤ ∑ s ∈ (Icc 1 X).filter Sqfull, (v ^ tailExp b)⁻¹ *
        (f s ^ tailExp b * (s : ℝ) ^ (-(7 / 8) : ℝ)) *
          ((K₁ + K₂) * Real.exp (α * c) * W₀) := by
        refine sum_le_sum fun s hs => ?_
        have hs1 := (mem_Icc.1 (mem_filter.1 hs).1).1
        have h1 := small_part_le hb hf (X := X) hs1 hv0 (show 0 ≤ Z by linarith) hm1
        have h2 := large_part_le hb hf (X := X) hs1 hv0 hZ1 le_rfl (show 1 ≤ α * μ by linarith)
        have h3 : ((Icc 1 (X / s)).filter fun t => Squarefree t ∧ s.Coprime t ∧ v ≤ f (s * t)) ⊆
            ((Icc 1 (X / s)).filter fun t : ℕ => (t : ℝ) ≤ Z ∧ v ≤ f s * f t) ∪
            ((Icc 1 (X / s)).filter fun t : ℕ => Z < t ∧ Squarefree t ∧ v ≤ f s * f t) := by
          intro t ht
          simp only [mem_filter, mem_union] at ht ⊢
          obtain ⟨h0, h4, h5, h6⟩ := ht
          rw [hf.mul h5] at h6
          rcases le_or_gt (t : ℝ) Z with h | h
          · exact Or.inl ⟨h0, h, h6⟩
          · exact Or.inr ⟨h0, h, h4, h6⟩
        have h4 : (((Icc 1 (X / s)).filter fun t =>
            Squarefree t ∧ s.Coprime t ∧ v ≤ f (s * t)).card : ℝ) ≤ _ :=
          (Nat.cast_le.2 ((card_le_card h3).trans (card_union_le _ _))).trans
            (Nat.cast_add _ _).le
        refine h4.trans ((add_le_add h1 h2).trans ?_)
        rw [← mul_add]
        have h5 : 0 ≤ (v ^ tailExp b)⁻¹ * (f s ^ tailExp b * (s : ℝ) ^ (-(7 / 8) : ℝ)) := by
          have := hf.nonneg s; positivity
        refine mul_le_mul_of_nonneg_left ?_ h5
        calc _ ≤ K₁ * Real.exp (α * c) * W₀ + K₂ * Real.exp (α * c) * W₀ := add_le_add hA hB
          _ = _ := by ring
    _ ≤ (v ^ tailExp b)⁻¹ * K₁ * ((K₁ + K₂) * Real.exp (α * c) * W₀) := by
        rw [← sum_mul, ← mul_sum]
        gcongr
    _ = _ := by rw [hW₀]; field_simp

end ErdosBarrierHeights
