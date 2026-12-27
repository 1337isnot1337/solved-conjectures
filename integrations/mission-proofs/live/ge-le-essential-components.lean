import Definitions.Def_Prove2MeIntegerComponents

open Prove2MeIntegerComponents

set_option maxHeartbeats 400000

namespace OneShiftProof

open scoped Classical

/-! ### Part 1: Elementary real, exponential, and root-of-unity bounds -/

private lemma exp_neg_half_le_one_sub_quarter {x : ℝ} (hx0 : 0 ≤ x) (hx2 : x ≤ 2) :
    Real.exp (-x / 2) ≤ 1 - x / 4 := by
  let g : ℝ → ℝ := fun t => (1 - t / 4) * Real.exp (t / 2)
  have hderiv : ∀ t : ℝ, HasDerivAt g ((2 - t) / 8 * Real.exp (t / 2)) t := fun t => by
    have h1 : HasDerivAt (fun u : ℝ => 1 - u / 4) (-(1 / 4 : ℝ)) t := by
      simpa using ((hasDerivAt_id t).div_const (4 : ℝ)).const_sub (1 : ℝ)
    have h2 : HasDerivAt (fun u : ℝ => Real.exp (u / 2)) (Real.exp (t / 2) * (1 / 2)) t := by
      simpa using ((hasDerivAt_id t).div_const (2 : ℝ)).exp
    exact (h1.mul h2).congr_deriv (by ring)
  have hmono : MonotoneOn g (Set.Icc 0 2) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 2)
    · exact fun t _ => (hderiv t).continuousAt.continuousWithinAt
    · exact fun t _ => (hderiv t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hderiv t).deriv]
      have ht2 : t ≤ 2 := (interior_subset ht).2
      positivity
  have hg : g 0 ≤ g x := hmono ⟨le_rfl, by norm_num⟩ ⟨hx0, hx2⟩ hx0
  have hg0 : g 0 = 1 := by simp [g]
  rw [hg0] at hg
  have hpos : 0 < Real.exp (-x / 2) := Real.exp_pos _
  have hmul : 1 * Real.exp (-x / 2) ≤ g x * Real.exp (-x / 2) :=
    mul_le_mul_of_nonneg_right hg (le_of_lt hpos)
  have hcancel : g x * Real.exp (-x / 2) = 1 - x / 4 := by
    dsimp only [g]
    rw [mul_assoc, ← Real.exp_add]
    have hzero : x / 2 + -x / 2 = 0 := by ring
    rw [hzero, Real.exp_zero, mul_one]
  linarith

private lemma ratio_le_exp_neg_quarter :
    (81 : ℝ) / 128 ≤ Real.exp (-(1 / 4 : ℝ)) := by
  have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hpow : Real.exp (1 / 4 : ℝ) ^ 4 < (128 / 81 : ℝ) ^ 4 := by
    have h4 : Real.exp (1 / 4 : ℝ) ^ 4 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [h4]
    calc
      Real.exp 1 < 3 := he
      _ < (128 / 81 : ℝ) ^ 4 := by norm_num
  have hle : Real.exp (1 / 4 : ℝ) ≤ 128 / 81 := by
    by_contra hlt
    push Not at hlt
    have : (128 / 81 : ℝ) ^ 4 < Real.exp (1 / 4 : ℝ) ^ 4 :=
      pow_lt_pow_left₀ hlt (by norm_num) (by norm_num)
    linarith
  have hpos : 0 < Real.exp (-(1 / 4 : ℝ)) := Real.exp_pos _
  have hprod : Real.exp (1 / 4 : ℝ) * Real.exp (-(1 / 4 : ℝ)) = 1 := by
    rw [← Real.exp_add]
    norm_num
  nlinarith

private lemma sum_exp_int_eq {q : ℕ} (hq : 0 < q) (m : ℤ) :
    (∑ t ∈ Finset.range q,
        Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ) / (q : ℂ))) =
      if (q : ℤ) ∣ m then (q : ℂ) else 0 := by
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (q : ℂ))
  have hterm : ∀ t : ℕ,
      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ) / (q : ℂ)) = ζ ^ t := fun t => by
    dsimp only [ζ]
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  simp_rw [hterm]
  split_ifs with hdvd
  · rcases hdvd with ⟨c, rfl⟩
    have hζ1 : ζ = 1 := by
      dsimp only [ζ]
      have hqne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq)
      have harg : 2 * Real.pi * Complex.I * ((q * c : ℤ) : ℂ) / (q : ℂ) =
          (c : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast
        field_simp [hqne]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    simp [hζ1]
  · have hζne : ζ ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨c, hc⟩ := h1
      have hqne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq)
      have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        apply mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      have hmul : (m : ℂ) * (2 * Real.pi * Complex.I) =
          ((q : ℂ) * (c : ℂ)) * (2 * Real.pi * Complex.I) := by
        have h' := congrArg (· * (q : ℂ)) hc
        have h'' : 2 * Real.pi * Complex.I * (m : ℂ) / (q : ℂ) * (q : ℂ) =
            (m : ℂ) * (2 * Real.pi * Complex.I) := by
          field_simp [hqne]
        rw [h''] at h'
        calc
          (m : ℂ) * (2 * Real.pi * Complex.I) = (c : ℂ) * (2 * Real.pi * Complex.I) * (q : ℂ) := h'
          _ = (q : ℂ) * (c : ℂ) * (2 * Real.pi * Complex.I) := by ring
      have hmc : (m : ℂ) = (q : ℂ) * (c : ℂ) := mul_right_cancel₀ hpi hmul
      have hmZ : m = (q : ℤ) * c := by
        have := congrArg Complex.re hmc
        norm_cast at this
      exact hdvd ⟨c, hmZ⟩
    have hζq : ζ ^ q = 1 := by
      dsimp only [ζ]
      rw [← Complex.exp_nat_mul]
      have hqne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq)
      have harg : (q : ℂ) * (2 * Real.pi * Complex.I * (m : ℂ) / (q : ℂ)) =
          (m : ℂ) * (2 * Real.pi * Complex.I) := by
        field_simp [hqne]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    rw [geom_sum_eq hζne, hζq, sub_self, zero_div]

private lemma sum_cos_eq_zero {Q k : ℕ} (hQ : 0 < Q) (hk0 : 0 < k) (hkQ : k < Q) :
    (∑ t ∈ Finset.range Q, Real.cos (2 * Real.pi * k * t / Q)) = 0 := by
  have hndvd : ¬ ((Q : ℤ) ∣ (k : ℤ)) := by
    intro h
    have hnat : Q ∣ k := Int.ofNat_dvd.mp h
    exact absurd (Nat.le_of_dvd hk0 hnat) (not_le_of_gt hkQ)
  have hC := sum_exp_int_eq hQ (k : ℤ)
  rw [if_neg hndvd] at hC
  have hre := congrArg Complex.re hC
  rw [Complex.re_sum, Complex.zero_re] at hre
  convert hre using 2 with t _
  have harg : 2 * Real.pi * Complex.I * ((k : ℤ) : ℂ) * (t : ℂ) / (Q : ℂ) =
      ((2 * Real.pi * k * t / Q : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.exp_ofReal_mul_I_re]

/-! ### Part 2: Existence of good shift list `L_d` of size `4 * d` with gap `≥ 1/8` -/

private lemma exists_good_shifts (d : ℕ) (_hd : 1 ≤ d) :
    ∃ s : Fin (4 * d) → ℕ, (∀ j, s j < 2 ^ d) ∧
      ∀ k : ℕ, 0 < k → k < 2 ^ d →
        (d : ℝ) / 2 ≤ ∑ j : Fin (4 * d), (1 - Real.cos (2 * Real.pi * k * (s j) / (2 ^ d))) := by
  classical
  let Q : ℕ := 2 ^ d
  have hQ : 0 < Q := Nat.pow_pos (by norm_num)
  let M : ℕ := 4 * d
  let w : ℕ → Fin Q → ℝ :=
    fun k t => 1 - (1 - Real.cos (2 * Real.pi * k * t.val / Q)) / 4
  have hw_nonneg : ∀ k t, 0 ≤ w k t := fun k t => by
    dsimp only [w]
    have hcos : -1 ≤ Real.cos (2 * Real.pi * k * t.val / Q) := Real.neg_one_le_cos _
    linarith
  have hw_sum : ∀ k ∈ Finset.Ioo 0 Q, (∑ t : Fin Q, w k t) = (3 / 4 : ℝ) * Q := by
    intro k hk
    rw [Finset.mem_Ioo] at hk
    rw [Fin.sum_univ_eq_sum_range (fun t : ℕ => 1 - (1 - Real.cos (2 * Real.pi * k * t / Q)) / 4)]
    have hsplit :
        (∑ t ∈ Finset.range Q, (1 - (1 - Real.cos (2 * Real.pi * k * t / Q)) / 4)) =
        (∑ _t ∈ Finset.range Q, (3 / 4 : ℝ)) +
          (1 / 4 : ℝ) * (∑ t ∈ Finset.range Q, Real.cos (2 * Real.pi * k * t / Q)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      ring
    rw [hsplit, sum_cos_eq_zero hQ hk.1 hk.2, mul_zero, add_zero, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
    ring
  have hprod_sum : ∀ k ∈ Finset.Ioo 0 Q,
      (∑ f : Fin M → Fin Q, ∏ j : Fin M, w k (f j)) = (Q : ℝ) ^ M * (3 / 4 : ℝ) ^ M := by
    intro k hk
    have hps := Fintype.prod_sum (fun (_ : Fin M) (t : Fin Q) => w k t)
    rw [← hps]
    simp_rw [hw_sum k hk]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow, mul_comm]
  have htot :
      (∑ f : Fin M → Fin Q, ∑ k ∈ Finset.Ioo 0 Q, ∏ j : Fin M, w k (f j)) =
        ((Finset.Ioo 0 Q).card : ℝ) * ((Q : ℝ) ^ M * (3 / 4 : ℝ) ^ M) := by
    rw [Finset.sum_comm]
    calc
      (∑ k ∈ Finset.Ioo 0 Q, ∑ f : Fin M → Fin Q, ∏ j : Fin M, w k (f j)) =
          ∑ _k ∈ Finset.Ioo 0 Q, (Q : ℝ) ^ M * (3 / 4 : ℝ) ^ M :=
        Finset.sum_congr rfl hprod_sum
      _ = ((Finset.Ioo 0 Q).card : ℝ) * ((Q : ℝ) ^ M * (3 / 4 : ℝ) ^ M) := by
        rw [Finset.sum_const, nsmul_eq_mul]
  have hcard_fun : (Fintype.card (Fin M → Fin Q) : ℝ) = (Q : ℝ) ^ M := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    norm_cast
  have hex_f : ∃ f : Fin M → Fin Q,
      (∑ k ∈ Finset.Ioo 0 Q, ∏ j : Fin M, w k (f j)) ≤
        ((Finset.Ioo 0 Q).card : ℝ) * (3 / 4 : ℝ) ^ M := by
    by_contra hno
    push Not at hno
    have hne : (Finset.univ : Finset (Fin M → Fin Q)).Nonempty :=
      ⟨fun _ => ⟨0, hQ⟩, Finset.mem_univ _⟩
    have hlt := Finset.sum_lt_sum_of_nonempty hne (fun f _ => hno f)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_fun, htot] at hlt
    linarith
  obtain ⟨f, hf⟩ := hex_f
  have hbound : ((Finset.Ioo 0 Q).card : ℝ) * (3 / 4 : ℝ) ^ M ≤ Real.exp (-(d : ℝ) / 4) := by
    have hcard_le : ((Finset.Ioo 0 Q).card : ℝ) ≤ (2 : ℝ) ^ d := by
      have hc : (Finset.Ioo 0 Q).card = Q - 1 := by simp
      rw [hc]
      have hle : Q - 1 ≤ Q := Nat.sub_le Q 1
      have : ((Q - 1 : ℕ) : ℝ) ≤ (Q : ℝ) := Nat.cast_le.mpr hle
      simp [Q] at this ⊢
    have h34 : (3 / 4 : ℝ) ^ M = ((81 : ℝ) / 256) ^ d := by
      dsimp only [M]
      rw [pow_mul]
      norm_num
    calc
      ((Finset.Ioo 0 Q).card : ℝ) * (3 / 4 : ℝ) ^ M
          ≤ (2 : ℝ) ^ d * ((81 : ℝ) / 256) ^ d := by
            rw [h34]
            exact mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = ((81 : ℝ) / 128) ^ d := by
            rw [← mul_pow]
            norm_num
      _ ≤ (Real.exp (-(1 / 4 : ℝ))) ^ d :=
            pow_le_pow_left₀ (by norm_num) ratio_le_exp_neg_quarter d
      _ = Real.exp (-(d : ℝ) / 4) := by
            rw [← Real.exp_nat_mul]
            congr 1
            ring
  refine ⟨fun j => (f j).val, fun j => (f j).isLt, fun k hk0 hkQ => ?_⟩
  have hk_mem : k ∈ Finset.Ioo 0 Q := Finset.mem_Ioo.mpr ⟨hk0, hkQ⟩
  have hterm_le : (∏ j : Fin M, w k (f j)) ≤ ∑ k' ∈ Finset.Ioo 0 Q, ∏ j : Fin M, w k' (f j) := by
    apply Finset.single_le_sum (f := fun k' => ∏ j : Fin M, w k' (f j))
    · intro k' _
      exact Finset.prod_nonneg fun j _ => hw_nonneg k' (f j)
    · exact hk_mem
  have hexp_le :
      Real.exp (-(∑ j : Fin M, (1 - Real.cos (2 * Real.pi * k * (f j).val / Q))) / 2) ≤
        ∏ j : Fin M, w k (f j) := by
    have hrewrite :
        Real.exp (-(∑ j : Fin M, (1 - Real.cos (2 * Real.pi * k * (f j).val / Q))) / 2) =
          ∏ j : Fin M, Real.exp (-(1 - Real.cos (2 * Real.pi * k * (f j).val / Q)) / 2) := by
      rw [← Real.exp_sum]
      congr 1
      rw [← Finset.sum_neg_distrib, Finset.sum_div]
    rw [hrewrite]
    apply Finset.prod_le_prod
    · intro j _
      exact le_of_lt (Real.exp_pos _)
    · intro j _
      apply exp_neg_half_le_one_sub_quarter
      · linarith [Real.cos_le_one (2 * Real.pi * k * (f j).val / Q)]
      · linarith [Real.neg_one_le_cos (2 * Real.pi * k * (f j).val / Q)]
  have hcomp :
      Real.exp (-(∑ j : Fin M, (1 - Real.cos (2 * Real.pi * k * (f j).val / Q))) / 2) ≤
        Real.exp (-(d : ℝ) / 4) :=
    le_trans hexp_le (le_trans hterm_le (le_trans hf hbound))
  have harg := Real.exp_le_exp.mp hcomp
  dsimp only [M, Q] at harg ⊢
  push_cast at harg ⊢
  linarith

noncomputable def goodShift (d : ℕ) (hd : 1 ≤ d) : Fin (4 * d) → ℕ :=
  Classical.choose (exists_good_shifts d hd)

private lemma goodShift_lt (d : ℕ) (hd : 1 ≤ d) (j : Fin (4 * d)) :
    goodShift d hd j < 2 ^ d :=
  (Classical.choose_spec (exists_good_shifts d hd)).1 j

private lemma goodShift_gap (d : ℕ) (hd : 1 ≤ d) (k : ℕ) (hk0 : 0 < k) (hkQ : k < 2 ^ d) :
    (d : ℝ) / 2 ≤
      ∑ j : Fin (4 * d), (1 - Real.cos (2 * Real.pi * k * (goodShift d hd j) / (2 ^ d))) :=
  (Classical.choose_spec (exists_good_shifts d hd)).2 k hk0 hkQ

private lemma goodShift_congr {d₁ d₂ : ℕ} (hd : d₁ = d₂) (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂)
    (j : Fin (4 * d₁)) :
    goodShift d₁ hd₁ j = goodShift d₂ hd₂ (j.cast (by rw [hd])) := by
  subst hd
  rfl

/-! ### Part 3: Mixed-radix tree, set `H`, covering, and counting bound -/

private def radSum (h r j : ℕ) : ℕ :=
  ∑ i ∈ Finset.range j, (h + i) / r

private lemma radSum_zero (h r : ℕ) : radSum h r 0 = 0 := by
  simp [radSum]

private lemma radSum_succ (h r j : ℕ) : radSum h r (j + 1) = radSum h r j + (h + j) / r := by
  simp [radSum, Finset.sum_range_succ]

private lemma radSum_full (h r : ℕ) (hr : 1 ≤ r) : radSum h r r = h := by
  induction h with
  | zero =>
    unfold radSum
    apply Finset.sum_eq_zero
    intro i hi
    rw [Finset.mem_range] at hi
    simp [Nat.div_eq_of_lt hi]
  | succ h ih =>
    have hshift : radSum (h + 1) r r + h / r = radSum h r r + (h + r) / r := by
      unfold radSum
      cases r with
      | zero => omega
      | succ r' =>
        have h1 : (∑ i ∈ Finset.range (r' + 1), (h + 1 + i) / (r' + 1)) =
            (∑ i ∈ Finset.range r', (h + (i + 1)) / (r' + 1)) + (h + (r' + 1)) / (r' + 1) := by
          rw [Finset.sum_range_succ]
          congr 1
          · refine Finset.sum_congr rfl fun i _ => ?_
            congr 1; omega
          · congr 1; omega
        have h2 : (∑ i ∈ Finset.range (r' + 1), (h + i) / (r' + 1)) =
            h / (r' + 1) + ∑ i ∈ Finset.range r', (h + (i + 1)) / (r' + 1) := by
          rw [Finset.sum_range_succ']
          simp only [add_zero]
          ring
        omega
    have hdiv : (h + r) / r = h / r + 1 := Nat.add_div_right h (by omega)
    omega

private lemma radSum_le (h r j : ℕ) (hr : 1 ≤ r) (hj : j ≤ r) : radSum h r j ≤ h :=
  calc
    radSum h r j ≤ radSum h r r :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hj) (fun _ _ _ => Nat.zero_le _)
    _ = h := radSum_full h r hr

private lemma exists_step_mem {p : ℕ → ℕ} {r x : ℕ} (h0 : x < p 0) (hr : p r ≤ x) :
    ∃ j < r, p (j + 1) ≤ x ∧ x < p j := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases hpr : p r ≤ x
    · obtain ⟨j, hj, h1, h2⟩ := ih hpr
      exact ⟨j, Nat.lt_succ_of_lt hj, h1, h2⟩
    · exact ⟨r, Nat.lt_succ_self r, hr, by omega⟩

private def isTreeInterval (r a b : ℕ) : Prop :=
  (∃ h : ℕ, a = 0 ∧ b = 2 ^ h) ∨
  (∃ h j u w : ℕ, j < r ∧ u < 2 ^ (h - radSum h r (j + 1)) ∧
    1 ≤ w ∧ w ≤ 2 ^ ((h + j) / r) ∧
    a = 2 ^ h + u * 2 ^ radSum h r (j + 1) ∧
    b = a + w * 2 ^ radSum h r j)

private def HSet (r : ℕ) : Set ℕ :=
  {0} ∪ {n : ℕ | ∃ k : ℕ, n = 2 ^ k} ∪
    {n : ℕ | ∃ a b : ℕ, ∃ hab : a < b, isTreeInterval r a b ∧
      ∃ j : Fin (4 * (b - a)),
        n = 2 ^ b + 2 ^ a * goodShift (b - a) (Nat.sub_pos_of_lt hab) j}

private lemma cover_intervals (r : ℕ) (hr : 1 ≤ r) (k : ℕ) (hk : 1 ≤ k) :
    ∃ I : Finset (ℕ × ℕ), I.card ≤ r + 1 ∧
      (∀ ab ∈ I, ab.1 < ab.2 ∧ ab.2 ≤ k - 1 ∧ isTreeInterval r ab.1 ab.2) ∧
      (∀ D : ℕ, 1 ≤ D → D ≤ k - 1 → ∃ ab ∈ I, ab.1 < D ∧ D ≤ ab.2) := by
  classical
  by_cases hk1 : k = 1
  · refine ⟨∅, by simp, by simp, fun D hD1 hDk => by omega⟩
  · have hkm1 : 1 ≤ k - 1 := by omega
    let h : ℕ := Nat.log 2 (k - 1)
    let M : ℕ := 2 ^ h
    have hM_pos : 1 ≤ M := Nat.one_le_pow h 2 (by norm_num)
    have hM_le : M ≤ k - 1 := Nat.pow_log_le_self 2 (by omega)
    have hlt_2M : k - 1 < 2 ^ (h + 1) := Nat.lt_pow_succ_log_self (by norm_num) (k - 1)
    let m : ℕ := (k - 1) - M
    have hm_lt : m < M := by
      have : 2 ^ (h + 1) = 2 * M := by dsimp only [M]; ring
      omega
    let p : ℕ → ℕ := fun j => M + (m / 2 ^ radSum h r j) * 2 ^ radSum h r j
    let stepPair : ℕ → ℕ × ℕ := fun j => (p (j + 1), p j)
    let J : Finset ℕ := (Finset.range r).filter (fun j => p (j + 1) < p j)
    let I : Finset (ℕ × ℕ) := insert (0, M) (J.image stepPair)
    have hI_card : I.card ≤ r + 1 := by
      calc
        I.card ≤ (J.image stepPair).card + 1 := Finset.card_insert_le _ _
        _ ≤ J.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
        _ ≤ (Finset.range r).card + 1 := Nat.add_le_add_right (Finset.card_filter_le _ _) 1
        _ = r + 1 := by simp
    have hI_prop : ∀ ab ∈ I, ab.1 < ab.2 ∧ ab.2 ≤ k - 1 ∧ isTreeInterval r ab.1 ab.2 := by
      intro ab hab
      rw [Finset.mem_insert] at hab
      rcases hab with rfl | hab
      · exact ⟨hM_pos, hM_le, Or.inl ⟨h, rfl, rfl⟩⟩
      · rw [Finset.mem_image] at hab
        obtain ⟨j, hj, rfl⟩ := hab
        rw [Finset.mem_filter, Finset.mem_range] at hj
        obtain ⟨hjr, hlt⟩ := hj
        have hle_km1 : p j ≤ k - 1 := by
          have : (m / 2 ^ radSum h r j) * 2 ^ radSum h r j ≤ m := Nat.div_mul_le_self _ _
          dsimp only [p]; omega
        refine ⟨hlt, hle_km1, Or.inr ?_⟩
        let e := (h + j) / r
        let u := m / 2 ^ radSum h r (j + 1)
        let w := (m / 2 ^ radSum h r j) % 2 ^ e
        have hpow_split : 2 ^ radSum h r (j + 1) = 2 ^ radSum h r j * 2 ^ e := by
          rw [radSum_succ, pow_add]
        have hu_eq : u = (m / 2 ^ radSum h r j) / 2 ^ e := by
          dsimp only [u]
          rw [hpow_split, Nat.div_div_eq_div_mul]
        have hdiv_mod : m / 2 ^ radSum h r j = u * 2 ^ e + w := by
          rw [hu_eq, mul_comm]
          exact (Nat.div_add_mod _ _).symm
        have hp_eq : p j = p (j + 1) + w * 2 ^ radSum h r j := by
          dsimp only [p, stepPair]
          rw [hdiv_mod, add_mul, mul_assoc, mul_comm (2 ^ e), ← hpow_split]
          dsimp only [u]
          ring
        have hw_pos : 1 ≤ w := by
          by_contra hw0
          have : w = 0 := by omega
          rw [this, zero_mul, add_zero] at hp_eq
          omega
        have hw_le : w ≤ 2 ^ e := le_of_lt (Nat.mod_lt _ (Nat.pow_pos (by norm_num)))
        have hu_lt : u < 2 ^ (h - radSum h r (j + 1)) := by
          have hle_h : radSum h r (j + 1) ≤ h := radSum_le h r (j + 1) hr (Nat.succ_le_of_lt hjr)
          have hmul_eq : 2 ^ (h - radSum h r (j + 1)) * 2 ^ radSum h r (j + 1) = M := by
            rw [← pow_add, Nat.sub_add_cancel hle_h]
          have hpos2 : 0 < 2 ^ radSum h r (j + 1) := Nat.pow_pos (by norm_num)
          rw [Nat.div_lt_iff_lt_mul hpos2, hmul_eq]
          exact hm_lt
        exact ⟨h, j, u, w, hjr, hu_lt, hw_pos, hw_le, rfl, hp_eq⟩
    refine ⟨I, hI_card, hI_prop, ?_⟩
    intro D hD1 hDk
    by_cases hDM : D ≤ M
    · exact ⟨(0, M), Finset.mem_insert_self _ _, hD1, hDM⟩
    · have hp0 : D - 1 < p 0 := by
        dsimp only [p]
        rw [radSum_zero, pow_zero, Nat.div_one, mul_one]
        omega
      have hpr : p r ≤ D - 1 := by
        dsimp only [p]
        rw [radSum_full h r hr, Nat.div_eq_of_lt hm_lt, zero_mul, add_zero]
        omega
      obtain ⟨j, hjr, h1, h2⟩ := exists_step_mem hp0 hpr
      have hj_mem : j ∈ J := by
        rw [Finset.mem_filter, Finset.mem_range]
        exact ⟨hjr, by omega⟩
      refine ⟨stepPair j, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hj_mem), ?_, ?_⟩
      · dsimp only [stepPair]; omega
      · dsimp only [stepPair]; omega

private lemma geom_sum_le_two_mul {R : ℝ} (hR : 2 ≤ R) (m : ℕ) :
    (∑ h ∈ Finset.range (m + 1), R ^ h) ≤ 2 * R ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hRm : 0 ≤ R ^ m := by positivity
    have hstep : 2 * R ^ m ≤ R ^ (m + 1) := by
      rw [pow_succ']
      nlinarith
    linarith

private lemma counting_bound (r : ℕ) (hr : 1 ≤ r) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℕ, 2 ≤ x →
      ((HSet r ∩ Set.Iic x).ncard : ℝ) ≤ C * Real.log x ^ (1 + 1 / (r : ℝ)) := by
  classical
  let α : ℝ := 1 + 1 / (r : ℝ)
  have hα_ge : 1 ≤ α := by
    dsimp only [α]
    have : (0 : ℝ) ≤ 1 / (r : ℝ) := by positivity
    linarith
  let C : ℝ := (10 + 16 * (r : ℝ)) * (2 / Real.log 2) ^ α
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC_pos : 0 < C := by
    dsimp only [C]
    positivity
  refine ⟨C, hC_pos, fun x hx => ?_⟩
  let K : ℕ := Nat.log 2 x + 1
  have hK_ge : 2 ≤ K := by
    have : 1 ≤ Nat.log 2 x := Nat.le_log_of_pow_le (by norm_num) (by omega)
    omega
  have hx_lt : x < 2 ^ K := Nat.lt_pow_succ_log_self (by norm_num) x
  -- Any element 2^b + 2^a * s ≤ x has b < K
  have hb_lt_K : ∀ b t : ℕ, 2 ^ b + t ≤ x → b < K := fun b t hle => by
    by_contra hge
    push Not at hge
    have h1 : 2 ^ K ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hge
    omega
  let H_max : ℕ := Nat.log 2 K
  have h2H_le : 2 ^ H_max ≤ K := Nat.pow_log_le_self 2 (by omega)
  have hK_lt_2H : K < 2 ^ (H_max + 1) := Nat.lt_pow_succ_log_self (by norm_num) K
  have h_le_Hmax : ∀ h : ℕ, 2 ^ h < K → h ≤ H_max := fun h hlt => by
    by_contra hgt
    push Not at hgt
    have : 2 ^ (H_max + 1) ≤ 2 ^ h := Nat.pow_le_pow_right (by norm_num) hgt
    omega
  -- Explicit finite superset of HSet r ∩ Set.Iic x
  let S0 : Finset ℕ := {0}
  let Spow : Finset ℕ := (Finset.range K).image (fun k => 2 ^ k)
  let Sbase : Finset ℕ := (Finset.range (H_max + 1)).biUnion fun h =>
    (Finset.univ : Finset (Fin (4 * 2 ^ h))).image fun j =>
      2 ^ (2 ^ h) + 2 ^ 0 * goodShift (2 ^ h) (Nat.one_le_pow h 2 (by norm_num)) j
  let StreeLevel : ℕ → ℕ → Finset ℕ := fun h j =>
    (Finset.range (2 ^ (h - radSum h r (j + 1)))).biUnion fun u =>
      (Finset.Icc 1 (2 ^ ((h + j) / r))).biUnion fun w =>
        let a := 2 ^ h + u * 2 ^ radSum h r (j + 1)
        let d := w * 2 ^ radSum h r j
        if hd : 1 ≤ d then
          (Finset.univ : Finset (Fin (4 * d))).image fun idx =>
            2 ^ (a + d) + 2 ^ a * goodShift d hd idx
        else ∅
  let Stree : Finset ℕ := (Finset.range (H_max + 1)).biUnion fun h =>
    (Finset.range r).biUnion fun j => StreeLevel h j
  let Sfin : Finset ℕ := S0 ∪ Spow ∪ Sbase ∪ Stree
  have hsub : HSet r ∩ Set.Iic x ⊆ (Sfin : Set ℕ) := by
    rintro n ⟨hnH, hnx⟩
    simp only [Set.mem_Iic] at hnx
    simp only [Sfin, Finset.coe_union, Set.mem_union, Finset.mem_coe]
    rcases hnH with (hn0 | ⟨k, rfl⟩) | ⟨a, b, hab, htree, j, rfl⟩
    · left; left; left; simpa [S0] using hn0
    · left; left; right
      have hk : k < K := hb_lt_K k 0 (by simpa using hnx)
      exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr hk)
    · have hbK : b < K := hb_lt_K b _ hnx
      rcases htree with ⟨h, rfl, rfl⟩ | ⟨h, j', u, w, hj', hu, hw1, hw2, rfl, rfl⟩
      · left; right
        have hh : h ≤ H_max := h_le_Hmax h hbK
        rw [Finset.mem_biUnion]
        refine ⟨h, Finset.mem_range.mpr (Nat.lt_succ_of_le hh), ?_⟩
        rw [Finset.mem_image]
        refine ⟨j.cast (by omega), Finset.mem_univ _, ?_⟩
        rw [goodShift_congr (Nat.sub_zero (2 ^ h))]
      · right
        have h2h_lt : 2 ^ h < K := by
          have : 2 ^ h ≤ 2 ^ h + u * 2 ^ radSum h r (j' + 1) + w * 2 ^ radSum h r j' := by omega
          omega
        have hh : h ≤ H_max := h_le_Hmax h h2h_lt
        rw [Finset.mem_biUnion]
        refine ⟨h, Finset.mem_range.mpr (Nat.lt_succ_of_le hh), ?_⟩
        rw [Finset.mem_biUnion]
        refine ⟨j', Finset.mem_range.mpr hj', ?_⟩
        dsimp only [StreeLevel]
        rw [Finset.mem_biUnion]
        refine ⟨u, Finset.mem_range.mpr hu, ?_⟩
        rw [Finset.mem_biUnion]
        refine ⟨w, Finset.mem_Icc.mpr ⟨hw1, hw2⟩, ?_⟩
        have hd_pos : 1 ≤ w * 2 ^ radSum h r j' :=
          Nat.mul_pos hw1 (Nat.pow_pos (by norm_num))
        rw [dif_pos hd_pos, Finset.mem_image]
        have hd_eq :
            2 ^ h + u * 2 ^ radSum h r (j' + 1) + w * 2 ^ radSum h r j' -
              (2 ^ h + u * 2 ^ radSum h r (j' + 1)) = w * 2 ^ radSum h r j' := by omega
        refine ⟨j.cast (by rw [hd_eq]), Finset.mem_univ _, ?_⟩
        rw [goodShift_congr hd_eq]
  -- Bound the cardinality of each piece
  have hncard_le : (HSet r ∩ Set.Iic x).ncard ≤ Sfin.card := by
    calc
      (HSet r ∩ Set.Iic x).ncard ≤ (Sfin : Set ℕ).ncard := Set.ncard_le_ncard hsub
      _ = Sfin.card := Set.ncard_coe_finset Sfin
  have hSfin_card : Sfin.card ≤ S0.card + Spow.card + Sbase.card + Stree.card := by
    calc
      Sfin.card ≤ (S0 ∪ Spow ∪ Sbase).card + Stree.card := Finset.card_union_le _ _
      _ ≤ (S0 ∪ Spow).card + Sbase.card + Stree.card :=
        Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ S0.card + Spow.card + Sbase.card + Stree.card :=
        Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _
  have hS0 : (S0.card : ℝ) = 1 := by simp [S0]
  have hSpow : (Spow.card : ℝ) ≤ (K : ℝ) := by
    have : Spow.card ≤ K := le_trans Finset.card_image_le (by simp)
    exact_mod_cast this
  have hSbase : (Sbase.card : ℝ) ≤ 8 * (K : ℝ) := by
    have h1 : Sbase.card ≤ ∑ h ∈ Finset.range (H_max + 1), 4 * 2 ^ h := by
      calc
        Sbase.card ≤ ∑ h ∈ Finset.range (H_max + 1),
            ((Finset.univ : Finset (Fin (4 * 2 ^ h))).image _).card := Finset.card_biUnion_le
        _ ≤ ∑ h ∈ Finset.range (H_max + 1), 4 * 2 ^ h := by
          refine Finset.sum_le_sum fun h _ => ?_
          exact le_trans Finset.card_image_le (by simp)
    have h1R : (Sbase.card : ℝ) ≤ 4 * ∑ h ∈ Finset.range (H_max + 1), (2 : ℝ) ^ h := by
      have : (Sbase.card : ℝ) ≤ ∑ h ∈ Finset.range (H_max + 1), (4 : ℝ) * (2 : ℝ) ^ h := by
        exact_mod_cast h1
      rwa [← Finset.mul_sum] at this
    have hgeom : (∑ h ∈ Finset.range (H_max + 1), (2 : ℝ) ^ h) ≤ 2 * (2 : ℝ) ^ H_max :=
      geom_sum_le_two_mul (by norm_num) H_max
    have h2HR : (2 : ℝ) ^ H_max ≤ (K : ℝ) := by exact_mod_cast h2H_le
    linarith
  have hStree : (Stree.card : ℝ) ≤ 16 * (r : ℝ) * (K : ℝ) ^ α := by
    have hlevel : ∀ h ∈ Finset.range (H_max + 1), ∀ j ∈ Finset.range r,
        ((StreeLevel h j).card : ℝ) ≤ 8 * ((2 : ℝ) ^ α) ^ h := by
      intro h _ j hj
      rw [Finset.mem_range] at hj
      have hcard_nat : (StreeLevel h j).card ≤
          2 ^ (h - radSum h r (j + 1)) * (4 * 2 ^ radSum h r j * (2 ^ ((h + j) / r)) ^ 2) := by
        dsimp only [StreeLevel]
        calc
          _ ≤ ∑ u ∈ Finset.range (2 ^ (h - radSum h r (j + 1))),
              ((Finset.Icc 1 (2 ^ ((h + j) / r))).biUnion fun w => _).card := Finset.card_biUnion_le
          _ ≤ ∑ _u ∈ Finset.range (2 ^ (h - radSum h r (j + 1))),
              (4 * 2 ^ radSum h r j * (2 ^ ((h + j) / r)) ^ 2) := by
            refine Finset.sum_le_sum fun u _ => ?_
            calc
              _ ≤ ∑ w ∈ Finset.Icc 1 (2 ^ ((h + j) / r)),
                  (if hd : 1 ≤ w * 2 ^ radSum h r j then
                    ((Finset.univ : Finset (Fin (4 * (w * 2 ^ radSum h r j)))).image
                      (fun idx => 2 ^ (2 ^ h + u * 2 ^ radSum h r (j + 1) + w * 2 ^ radSum h r j) +
                        2 ^ (2 ^ h + u * 2 ^ radSum h r (j + 1)) * goodShift (w * 2 ^ radSum h r j) hd idx)).card
                  else 0) := by
                refine le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun w _ => ?_)
                by_cases hd : 1 ≤ w * 2 ^ radSum h r j
                · simp [hd]
                · simp [hd]
              _ ≤ ∑ w ∈ Finset.Icc 1 (2 ^ ((h + j) / r)), (4 * (2 ^ ((h + j) / r) * 2 ^ radSum h r j)) := by
                refine Finset.sum_le_sum fun w hw => ?_
                rw [Finset.mem_Icc] at hw
                split_ifs with hd
                · refine le_trans Finset.card_image_le ?_
                  simp only [Finset.card_univ, Fintype.card_fin]
                  exact Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right _ hw.2)
                · exact Nat.zero_le _
              _ = 2 ^ ((h + j) / r) * (4 * (2 ^ ((h + j) / r) * 2 ^ radSum h r j)) := by
                rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul]
              _ = 4 * 2 ^ radSum h r j * (2 ^ ((h + j) / r)) ^ 2 := by ring
          _ = 2 ^ (h - radSum h r (j + 1)) * (4 * 2 ^ radSum h r j * (2 ^ ((h + j) / r)) ^ 2) := by
            rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      have hsimp_nat :
          2 ^ (h - radSum h r (j + 1)) * (4 * 2 ^ radSum h r j * (2 ^ ((h + j) / r)) ^ 2) =
            4 * 2 ^ h * 2 ^ ((h + j) / r) := by
        have hle_h : radSum h r (j + 1) ≤ h := radSum_le h r (j + 1) hr (Nat.succ_le_of_lt hj)
        calc
          2 ^ (h - radSum h r (j + 1)) * (4 * 2 ^ radSum h r j * (2 ^ ((h + j) / r)) ^ 2)
              = 4 * (2 ^ (h - radSum h r (j + 1)) * (2 ^ radSum h r j * 2 ^ ((h + j) / r))) *
                  2 ^ ((h + j) / r) := by ring
          _ = 4 * (2 ^ (h - radSum h r (j + 1)) * 2 ^ radSum h r (j + 1)) *
                  2 ^ ((h + j) / r) := by rw [radSum_succ, pow_add]
          _ = 4 * 2 ^ h * 2 ^ ((h + j) / r) := by rw [← pow_add, Nat.sub_add_cancel hle_h]
      rw [hsimp_nat] at hcard_nat
      have hcard_R : ((StreeLevel h j).card : ℝ) ≤ 4 * (2 : ℝ) ^ h * (2 : ℝ) ^ ((h + j) / r) := by
        exact_mod_cast hcard_nat
      have hexp_le : (((h + j) / r : ℕ) : ℝ) ≤ (h : ℝ) / (r : ℝ) + 1 := by
        have h1 : ((h + j) / r) * r ≤ h + j := Nat.div_mul_le_self (h + j) r
        have h2 : (((h + j) / r : ℕ) : ℝ) * (r : ℝ) ≤ (h : ℝ) + (j : ℝ) := by exact_mod_cast h1
        have h3 : (j : ℝ) ≤ (r : ℝ) := by exact_mod_cast le_of_lt hj
        have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
        have h4 : (((h + j) / r : ℕ) : ℝ) * (r : ℝ) ≤ ((h : ℝ) / (r : ℝ) + 1) * (r : ℝ) := by
          have hr_ne : (r : ℝ) ≠ 0 := ne_of_gt hr_pos
          field_simp [hr_ne]
          linarith
        exact le_of_mul_le_mul_right h4 hr_pos
      have h2e : (2 : ℝ) ^ ((h + j) / r) ≤ 2 * (2 : ℝ) ^ ((h : ℝ) / (r : ℝ)) := by
        calc
          (2 : ℝ) ^ ((h + j) / r) = (2 : ℝ) ^ ((((h + j) / r : ℕ) : ℝ)) := (Real.rpow_natCast 2 _).symm
          _ ≤ (2 : ℝ) ^ ((h : ℝ) / (r : ℝ) + 1) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
          _ = (2 : ℝ) ^ ((h : ℝ) / (r : ℝ)) * (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_add (by norm_num) _ _
          _ = 2 * (2 : ℝ) ^ ((h : ℝ) / (r : ℝ)) := by rw [Real.rpow_one, mul_comm]
      have h2pow : (2 : ℝ) ^ h * (2 : ℝ) ^ ((h : ℝ) / (r : ℝ)) = ((2 : ℝ) ^ α) ^ h := by
        rw [← Real.rpow_natCast (2 : ℝ) h, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
          ← Real.rpow_natCast ((2 : ℝ) ^ α) h, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1
        dsimp only [α]
        ring
      calc
        ((StreeLevel h j).card : ℝ) ≤ 4 * (2 : ℝ) ^ h * (2 : ℝ) ^ ((h + j) / r) := hcard_R
        _ ≤ 4 * (2 : ℝ) ^ h * (2 * (2 : ℝ) ^ ((h : ℝ) / (r : ℝ))) :=
          mul_le_mul_of_nonneg_left h2e (by positivity)
        _ = 8 * ((2 : ℝ) ^ h * (2 : ℝ) ^ ((h : ℝ) / (r : ℝ))) := by ring
        _ = 8 * ((2 : ℝ) ^ α) ^ h := by rw [h2pow]
    have htree_sum : (Stree.card : ℝ) ≤
        ∑ h ∈ Finset.range (H_max + 1), ∑ j ∈ Finset.range r, ((StreeLevel h j).card : ℝ) := by
      have hnat : Stree.card ≤
          ∑ h ∈ Finset.range (H_max + 1), ∑ j ∈ Finset.range r, (StreeLevel h j).card := by
        dsimp only [Stree]
        exact le_trans Finset.card_biUnion_le
          (Finset.sum_le_sum fun h _ => Finset.card_biUnion_le)
      exact_mod_cast hnat
    have hR_ge : (2 : ℝ) ≤ (2 : ℝ) ^ α := by
      calc
        (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
        _ ≤ (2 : ℝ) ^ α := Real.rpow_le_rpow_of_exponent_le (by norm_num) hα_ge
    calc
      (Stree.card : ℝ)
          ≤ ∑ h ∈ Finset.range (H_max + 1), ∑ _j ∈ Finset.range r, 8 * ((2 : ℝ) ^ α) ^ h :=
            le_trans htree_sum (Finset.sum_le_sum fun h hh => Finset.sum_le_sum fun j hj => hlevel h hh j hj)
      _ = 8 * (r : ℝ) * ∑ h ∈ Finset.range (H_max + 1), ((2 : ℝ) ^ α) ^ h := by
            simp_rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc]
            rw [← Finset.mul_sum]
            ring
      _ ≤ 8 * (r : ℝ) * (2 * ((2 : ℝ) ^ α) ^ H_max) :=
            mul_le_mul_of_nonneg_left (geom_sum_le_two_mul hR_ge H_max) (by positivity)
      _ = 16 * (r : ℝ) * ((2 : ℝ) ^ H_max) ^ α := by
            rw [← Real.rpow_natCast ((2 : ℝ) ^ α) H_max, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
              mul_comm α (H_max : ℝ), Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
            ring
      _ ≤ 16 * (r : ℝ) * (K : ℝ) ^ α := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast h2H_le) (by positivity)
  -- Compare K with Real.log x
  have hK_le_Kα : (K : ℝ) ≤ (K : ℝ) ^ α := by
    have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (show 1 ≤ K by omega)
    calc
      (K : ℝ) = (K : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (K : ℝ) ^ α := Real.rpow_le_rpow_of_exponent_le hK1 hα_ge
  have h1_le_Kα : (1 : ℝ) ≤ (K : ℝ) ^ α :=
    le_trans (by exact_mod_cast (show 1 ≤ K by omega)) hK_le_Kα
  have hK_le_log : (K : ℝ) ≤ (2 / Real.log 2) * Real.log x := by
    have hpow_x : ((2 ^ Nat.log 2 x : ℕ) : ℝ) ≤ (x : ℝ) :=
      Nat.cast_le.mpr (Nat.pow_log_le_self 2 (by omega))
    have hlog_pow : Real.log ((2 ^ Nat.log 2 x : ℕ) : ℝ) ≤ Real.log (x : ℝ) :=
      Real.log_le_log (by positivity) hpow_x
    have hlog_eq : Real.log ((2 ^ Nat.log 2 x : ℕ) : ℝ) = (Nat.log 2 x : ℝ) * Real.log 2 := by
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    rw [hlog_eq] at hlog_pow
    have hlog2_le : Real.log 2 ≤ Real.log (x : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hx)
    have hmul : (K : ℝ) * Real.log 2 ≤ 2 * Real.log (x : ℝ) := by
      dsimp only [K]
      push_cast
      linarith
    have hdiv := (le_div_iff₀ hlog2).mpr hmul
    linarith [show 2 * Real.log (x : ℝ) / Real.log 2 = (2 / Real.log 2) * Real.log (x : ℝ) by ring]
  have hKα_le : (K : ℝ) ^ α ≤ (2 / Real.log 2) ^ α * Real.log (x : ℝ) ^ α := by
    calc
      (K : ℝ) ^ α ≤ ((2 / Real.log 2) * Real.log (x : ℝ)) ^ α :=
        Real.rpow_le_rpow (by positivity) hK_le_log (by positivity)
      _ = (2 / Real.log 2) ^ α * Real.log (x : ℝ) ^ α :=
        Real.mul_rpow (by positivity) (Real.log_nonneg (by exact_mod_cast (show 1 ≤ x by omega)))
  have htot_R : ((HSet r ∩ Set.Iic x).ncard : ℝ) ≤
      (S0.card : ℝ) + (Spow.card : ℝ) + (Sbase.card : ℝ) + (Stree.card : ℝ) := by
    exact_mod_cast le_trans hncard_le hSfin_card
  calc
    ((HSet r ∩ Set.Iic x).ncard : ℝ)
        ≤ 1 + (K : ℝ) + 8 * (K : ℝ) + 16 * (r : ℝ) * (K : ℝ) ^ α := by linarith
    _ ≤ (10 + 16 * (r : ℝ)) * (K : ℝ) ^ α := by nlinarith
    _ ≤ (10 + 16 * (r : ℝ)) * ((2 / Real.log 2) ^ α * Real.log (x : ℝ) ^ α) :=
          mul_le_mul_of_nonneg_left hKα_le (by positivity)
    _ = C * Real.log (x : ℝ) ^ (1 + 1 / (r : ℝ)) := by dsimp only [C, α]; ring

/-! ### Part 4: Discrete Parseval on `Fin q` and Fourier gap -/

private lemma fourier_correlation {q : ℕ} (hq : 0 < q) (X : Finset (Fin q)) (s : ℕ) :
    (∑ m ∈ Finset.range q,
        ‖∑ x ∈ X, Complex.exp (-(2 * Real.pi * Complex.I * m * x.val / q))‖ ^ 2 *
          Real.cos (2 * Real.pi * m * s / q)) =
      (q : ℝ) * ((X.filter fun x : Fin q => (⟨(x.val + s) % q, Nat.mod_lt _ hq⟩ : Fin q) ∈ X).card : ℝ) := by
  classical
  -- Express each term as Re of a complex sum
  have hnorm_sq : ∀ m : ℕ,
      ((‖∑ x ∈ X, Complex.exp (-(2 * Real.pi * Complex.I * m * x.val / q))‖ ^ 2 : ℝ) : ℂ) =
        ∑ x ∈ X, ∑ y ∈ X,
          Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * ((y.val : ℂ) - (x.val : ℂ)) / (q : ℂ)) := by
    intro m
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    simp only [map_neg, map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_natCast,
      map_ofNat]
    ring
  have hC :
      (∑ m ∈ Finset.range q,
          ((‖∑ x ∈ X, Complex.exp (-(2 * Real.pi * Complex.I * m * x.val / q))‖ ^ 2 : ℝ) : ℂ) *
            Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (s : ℂ) / (q : ℂ)))) =
        (q : ℂ) * ((X.filter fun x : Fin q => (⟨(x.val + s) % q, Nat.mod_lt _ hq⟩ : Fin q) ∈ X).card : ℂ) := by
    simp_rw [hnorm_sq, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hinner : ∀ x ∈ X,
        (∑ m ∈ Finset.range q, ∑ y ∈ X,
            Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * ((y.val : ℂ) - (x.val : ℂ)) / (q : ℂ)) *
              Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (s : ℂ) / (q : ℂ)))) =
          if (⟨(x.val + s) % q, Nat.mod_lt _ hq⟩ : Fin q) ∈ X then (q : ℂ) else 0 := by
      intro x _
      rw [Finset.sum_comm]
      have hy_term : ∀ y ∈ X,
          (∑ m ∈ Finset.range q,
              Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * ((y.val : ℂ) - (x.val : ℂ)) / (q : ℂ)) *
                Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (s : ℂ) / (q : ℂ)))) =
            if y = ⟨(x.val + s) % q, Nat.mod_lt _ hq⟩ then (q : ℂ) else 0 := by
        intro y _
        let M : ℤ := (y.val : ℤ) - ((x.val + s : ℕ) : ℤ)
        have hcomb : ∀ m : ℕ,
            Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * ((y.val : ℂ) - (x.val : ℂ)) / (q : ℂ)) *
              Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (s : ℂ) / (q : ℂ))) =
              Complex.exp (2 * Real.pi * Complex.I * (M : ℂ) * (m : ℂ) / (q : ℂ)) := by
          intro m
          rw [← Complex.exp_add]
          congr 1
          have hcast : (M : ℂ) = (y.val : ℂ) - (x.val : ℂ) - (s : ℂ) := by
            dsimp only [M]; push_cast; ring
          rw [hcast]
          ring
        simp_rw [hcomb]
        rw [sum_exp_int_eq hq M]
        have hiff : (q : ℤ) ∣ M ↔
            y = ⟨(x.val + s) % q, Nat.mod_lt _ hq⟩ := by
          dsimp only [M]
          constructor
          · intro hdvd
            ext
            have h1 : (y.val : ℤ) % (q : ℤ) = ((x.val + s : ℕ) : ℤ) % (q : ℤ) :=
              Int.ModEq.symm (Int.modEq_iff_dvd.mpr (by simpa [sub_eq_add_neg] using hdvd))
            have h2 : y.val % q = (x.val + s) % q := by exact_mod_cast h1
            rwa [Nat.mod_eq_of_lt y.isLt] at h2
          · intro hy
            have hval : y.val = (x.val + s) % q := congrArg Fin.val hy
            rw [hval]
            refine ⟨-(((x.val + s) / q : ℕ) : ℤ), ?_⟩
            have hdm : q * ((x.val + s) / q) + (x.val + s) % q = x.val + s :=
              Nat.div_add_mod (x.val + s) q
            have hdmZ : (q : ℤ) * (((x.val + s) / q : ℕ) : ℤ) + (((x.val + s) % q : ℕ) : ℤ) =
                ((x.val + s : ℕ) : ℤ) := by exact_mod_cast hdm
            linarith
        simp only [hiff]
      rw [Finset.sum_congr rfl hy_term]
      simp [Finset.sum_ite_eq']
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero,
      add_zero, nsmul_eq_mul, mul_comm]
  have hre := congrArg Complex.re hC
  rw [Complex.re_sum] at hre
  have hre_rhs : (((q : ℂ) * ((X.filter fun x : Fin q =>
      (⟨(x.val + s) % q, Nat.mod_lt _ hq⟩ : Fin q) ∈ X).card : ℂ)).re) =
      (q : ℝ) * ((X.filter fun x : Fin q =>
        (⟨(x.val + s) % q, Nat.mod_lt _ hq⟩ : Fin q) ∈ X).card : ℝ) := by
    norm_cast
  rw [hre_rhs] at hre
  convert hre using 2 with m _
  have harg : -(2 * Real.pi * Complex.I * (m : ℂ) * (s : ℂ) / (q : ℂ)) =
      ((-(2 * Real.pi * m * s / q) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.exp_ofReal_mul_I_re, Real.cos_neg]

private lemma fourier_leave_eq {q : ℕ} (hq : 0 < q) (X : Finset (Fin q)) (s : ℕ) :
    (q : ℝ) * ((X.filter fun x : Fin q => (⟨(x.val + s) % q, Nat.mod_lt _ hq⟩ : Fin q) ∉ X).card : ℝ) =
      ∑ m ∈ Finset.Ioo 0 q,
        ‖∑ x ∈ X, Complex.exp (-(2 * Real.pi * Complex.I * m * x.val / q))‖ ^ 2 *
          (1 - Real.cos (2 * Real.pi * m * s / q)) := by
  classical
  have h0 := fourier_correlation hq X 0
  have h0_filter : (X.filter fun x : Fin q => (⟨(x.val + 0) % q, Nat.mod_lt _ hq⟩ : Fin q) ∈ X) = X := by
    ext x
    simp [Nat.mod_eq_of_lt x.isLt]
  rw [h0_filter] at h0
  simp only [Nat.cast_zero, mul_zero, zero_div, Real.cos_zero, mul_one] at h0
  have hs := fourier_correlation hq X s
  have hpart :
      (X.filter fun x : Fin q => (⟨(x.val + s) % q, Nat.mod_lt _ hq⟩ : Fin q) ∈ X).card +
      (X.filter fun x : Fin q => (⟨(x.val + s) % q, Nat.mod_lt _ hq⟩ : Fin q) ∉ X).card = X.card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1))]
    congr 1
    ext x
    by_cases h : (⟨(x.val + s) % q, Nat.mod_lt _ hq⟩ : Fin q) ∈ X <;> simp [h]
  have hpartR :
      ((X.filter fun x : Fin q => (⟨(x.val + s) % q, Nat.mod_lt _ hq⟩ : Fin q) ∉ X).card : ℝ) =
      (X.card : ℝ) -
        ((X.filter fun x : Fin q => (⟨(x.val + s) % q, Nat.mod_lt _ hq⟩ : Fin q) ∈ X).card : ℝ) := by
    have : ((X.filter fun x : Fin q => (⟨(x.val + s) % q, Nat.mod_lt _ hq⟩ : Fin q) ∈ X).card : ℝ) +
        ((X.filter fun x : Fin q => (⟨(x.val + s) % q, Nat.mod_lt _ hq⟩ : Fin q) ∉ X).card : ℝ) =
        (X.card : ℝ) := by exact_mod_cast hpart
    linarith
  have hrange : Finset.range q = insert 0 (Finset.Ioo 0 q) := by
    ext m
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioo]
    omega
  have h0_notin : (0 : ℕ) ∉ Finset.Ioo 0 q := by simp
  calc
    (q : ℝ) * ((X.filter fun x : Fin q => (⟨(x.val + s) % q, Nat.mod_lt _ hq⟩ : Fin q) ∉ X).card : ℝ)
        = (q : ℝ) * (X.card : ℝ) -
            (q : ℝ) * ((X.filter fun x : Fin q => (⟨(x.val + s) % q, Nat.mod_lt _ hq⟩ : Fin q) ∈ X).card : ℝ) := by
              rw [hpartR]; ring
    _ = (∑ m ∈ Finset.range q, ‖∑ x ∈ X, Complex.exp (-(2 * Real.pi * Complex.I * m * x.val / q))‖ ^ 2) -
        (∑ m ∈ Finset.range q, ‖∑ x ∈ X, Complex.exp (-(2 * Real.pi * Complex.I * m * x.val / q))‖ ^ 2 *
          Real.cos (2 * Real.pi * m * s / q)) := by rw [h0, hs]
    _ = ∑ m ∈ Finset.range q,
          ‖∑ x ∈ X, Complex.exp (-(2 * Real.pi * Complex.I * m * x.val / q))‖ ^ 2 *
            (1 - Real.cos (2 * Real.pi * m * s / q)) := by
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun m _ => by ring
    _ = ∑ m ∈ Finset.Ioo 0 q,
          ‖∑ x ∈ X, Complex.exp (-(2 * Real.pi * Complex.I * m * x.val / q))‖ ^ 2 *
            (1 - Real.cos (2 * Real.pi * m * s / q)) := by
              rw [hrange, Finset.sum_insert h0_notin]
              simp

private lemma fourier_energy_nonzero {q : ℕ} (hq : 0 < q) (X : Finset (Fin q)) :
    (∑ m ∈ Finset.Ioo 0 q,
        ‖∑ x ∈ X, Complex.exp (-(2 * Real.pi * Complex.I * m * x.val / q))‖ ^ 2) =
      (q : ℝ) * (X.card : ℝ) - (X.card : ℝ) ^ 2 := by
  classical
  have h0 := fourier_correlation hq X 0
  have h0_filter : (X.filter fun x : Fin q => (⟨(x.val + 0) % q, Nat.mod_lt _ hq⟩ : Fin q) ∈ X) = X := by
    ext x
    simp [Nat.mod_eq_of_lt x.isLt]
  rw [h0_filter] at h0
  simp only [Nat.cast_zero, mul_zero, zero_div, Real.cos_zero, mul_one] at h0
  have hrange : Finset.range q = insert 0 (Finset.Ioo 0 q) := by
    ext m
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioo]
    omega
  have h0_notin : (0 : ℕ) ∉ Finset.Ioo 0 q := by simp
  rw [hrange, Finset.sum_insert h0_notin] at h0
  have hm0 : ‖∑ x ∈ X, Complex.exp (-(2 * Real.pi * Complex.I * (0 : ℕ) * x.val / q))‖ ^ 2 =
      (X.card : ℝ) ^ 2 := by
    simp
  linarith

private lemma exists_good_shift_for_subset (r : ℕ) (hr : 1 ≤ r) (k : ℕ) (hk : 1 ≤ k)
    (X : Finset (Fin (2 ^ k))) :
    ∃ s ∈ HSet r, 0 < s ∧ s ≤ 2 ^ k ∧
      (1 / (8 * ((r : ℝ) + 2))) * ((2 ^ k : ℕ) : ℝ) *
        ((X.card : ℝ) / (2 ^ k : ℝ)) * (1 - (X.card : ℝ) / (2 ^ k : ℝ)) ≤
        ((X.filter fun x : Fin (2 ^ k) =>
            (⟨(x.val + s) % 2 ^ k, Nat.mod_lt _ (Nat.pow_pos (by norm_num))⟩ : Fin (2 ^ k)) ∉ X).card : ℝ) := by
  classical
  let q : ℕ := 2 ^ k
  have hq : 0 < q := Nat.pow_pos (by norm_num)
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  obtain ⟨I, hI_card, hI_prop, hI_cov⟩ := cover_intervals r hr k hk
  let E : ℕ → ℝ := fun s =>
    ((X.filter fun x : Fin q => (⟨(x.val + s) % q, Nat.mod_lt _ hq⟩ : Fin q) ∉ X).card : ℝ)
  let c : ℕ → ℝ := fun m =>
    ‖∑ x ∈ X, Complex.exp (-(2 * Real.pi * Complex.I * m * x.val / q))‖ ^ 2
  have hc_nonneg : ∀ m, 0 ≤ c m := fun m => sq_nonneg _
  -- Average of E over each marked interval ab ∈ I
  let avgI : ℕ × ℕ → ℝ := fun ab =>
    if hab : ab.1 < ab.2 then
      (1 / (4 * ((ab.2 - ab.1 : ℕ) : ℝ))) *
        ∑ j : Fin (4 * (ab.2 - ab.1)),
          E (2 ^ ab.2 + 2 ^ ab.1 * goodShift (ab.2 - ab.1) (Nat.sub_pos_of_lt hab) j)
    else 0
  let avgGapI : ℕ × ℕ → ℕ → ℝ := fun ab m =>
    if hab : ab.1 < ab.2 then
      (1 / (4 * ((ab.2 - ab.1 : ℕ) : ℝ))) *
        ∑ j : Fin (4 * (ab.2 - ab.1)),
          (1 - Real.cos (2 * Real.pi * m * (2 ^ ab.2 + 2 ^ ab.1 * goodShift (ab.2 - ab.1) (Nat.sub_pos_of_lt hab) j) / q))
    else 0
  have havgI_eq : ∀ ab ∈ I, (q : ℝ) * avgI ab = ∑ m ∈ Finset.Ioo 0 q, c m * avgGapI ab m := by
    intro ab habI
    have hab : ab.1 < ab.2 := (hI_prop ab habI).1
    dsimp only [avgI, avgGapI]
    simp_rw [dif_pos hab]
    have hpull :
        (q : ℝ) * ((1 / (4 * ((ab.2 - ab.1 : ℕ) : ℝ))) *
          ∑ j : Fin (4 * (ab.2 - ab.1)),
            E (2 ^ ab.2 + 2 ^ ab.1 * goodShift (ab.2 - ab.1) (Nat.sub_pos_of_lt hab) j)) =
        (1 / (4 * ((ab.2 - ab.1 : ℕ) : ℝ))) *
          ∑ j : Fin (4 * (ab.2 - ab.1)),
            ((q : ℝ) * E (2 ^ ab.2 + 2 ^ ab.1 * goodShift (ab.2 - ab.1) (Nat.sub_pos_of_lt hab) j)) := by
      rw [← mul_assoc, mul_comm (q : ℝ), mul_assoc, Finset.mul_sum]
    rw [hpull]
    dsimp only [E]
    simp_rw [fourier_leave_eq hq X]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Finset.mul_sum]
    dsimp only [c]
    rw [← mul_assoc, mul_comm (1 / (4 * ((ab.2 - ab.1 : ℕ) : ℝ))), mul_assoc]
    push_cast
    rfl
  have hlast_eq : (q : ℝ) * E (2 ^ (k - 1)) =
      ∑ m ∈ Finset.Ioo 0 q, c m * (1 - Real.cos (2 * Real.pi * m * (2 ^ (k - 1) : ℕ) / q)) :=
    fourier_leave_eq hq X (2 ^ (k - 1))
  -- Total spectral gap across I and 2^(k-1) for every 0 < m < q
  have hgap_ge : ∀ m ∈ Finset.Ioo 0 q,
      (1 / 8 : ℝ) ≤ (1 - Real.cos (2 * Real.pi * m * (2 ^ (k - 1) : ℕ) / q)) +
        ∑ ab ∈ I, avgGapI ab m := by
    intro m hm
    rw [Finset.mem_Ioo] at hm
    have hcos_nonneg : ∀ θ : ℝ, 0 ≤ 1 - Real.cos θ := fun θ => by linarith [Real.cos_le_one θ]
    have havgGap_nonneg : ∀ ab ∈ I, 0 ≤ avgGapI ab m := fun ab habI => by
      dsimp only [avgGapI]
      rw [dif_pos (hI_prop ab habI).1]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => hcos_nonneg _)
    -- Write m = 2^v * u with u odd, D = k - v ∈ [1, k]
    let v : ℕ := padicValNat 2 m
    have hm_ne : m ≠ 0 := Nat.ne_of_gt hm.1
    have h2v_dvd : 2 ^ v ∣ m := pow_padicValNat_dvd
    let u : ℕ := m / 2 ^ v
    have hm_eq : m = 2 ^ v * u := (Nat.mul_div_cancel' h2v_dvd).symm
    have hu_odd : ¬ 2 ∣ u := by
      intro h2u
      have hsucc : 2 ^ (v + 1) ∣ m := by
        rcases h2u with ⟨t, ht⟩
        refine ⟨t, ?_⟩
        rw [hm_eq, ht, pow_succ]
        ring
      have hle : v + 1 ≤ v := by
        have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
        exact (padicValNat_dvd_iff_le hm_ne).mp hsucc
      omega
    have hv_lt : v < k := by
      by_contra hge
      push Not at hge
      have hq_dvd : 2 ^ k ∣ m := dvd_trans (Nat.pow_dvd_pow 2 hge) h2v_dvd
      have hq_le : 2 ^ k ≤ m := Nat.le_of_dvd hm.1 hq_dvd
      exact absurd hq_le (not_le_of_gt hm.2)
    let D : ℕ := k - v
    have hD1 : 1 ≤ D := by omega
    have hDk : D ≤ k := by omega
    by_cases hD_eq : D = k
    · -- D = k means v = 0, so m = u is odd; the single shift 2^(k-1) gives gap = 2 ≥ 1/8
      have hv0 : v = 0 := by omega
      have hmu : m = u := by simpa [hv0] using hm_eq
      have harg : 2 * Real.pi * m * (2 ^ (k - 1) : ℕ) / q = (u : ℝ) * Real.pi := by
        have hq_split : (q : ℝ) = 2 * ((2 ^ (k - 1) : ℕ) : ℝ) := by
          dsimp only [q]
          have : 2 ^ k = 2 * 2 ^ (k - 1) := by
            conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
          exact_mod_cast this
        rw [hq_split, hmu]
        have hpos2 : ((2 ^ (k - 1) : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hpos2]
      have hcos_neg1 : Real.cos ((u : ℝ) * Real.pi) = -1 := by
        have hodd : Odd u := Nat.odd_iff.mpr (by omega)
        rcases hodd with ⟨t, hu_eq⟩
        rw [hu_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, add_mul, one_mul,
          mul_assoc, Real.cos_add_pi, show (2 : ℝ) * ((t : ℝ) * Real.pi) = (t : ℤ) * (2 * Real.pi) by push_cast; ring,
          Real.cos_int_mul_two_pi]
      have hsum_nn : 0 ≤ ∑ ab ∈ I, avgGapI ab m := Finset.sum_nonneg havgGap_nonneg
      rw [harg, hcos_neg1]
      linarith
    · -- 1 ≤ D ≤ k - 1: some interval ab ∈ I satisfies ab.1 < D ≤ ab.2
      obtain ⟨ab, habI, haD, hDb⟩ := hI_cov D hD1 (by omega)
      have hab : ab.1 < ab.2 := (hI_prop ab habI).1
      let d : ℕ := ab.2 - ab.1
      have hd1 : 1 ≤ d := Nat.sub_pos_of_lt hab
      let k' : ℕ := (u * 2 ^ (ab.2 - D)) % 2 ^ d
      have hk'_lt : k' < 2 ^ d := Nat.mod_lt _ (Nat.pow_pos (by norm_num))
      have hk'_pos : 0 < k' := by
        by_contra h0
        have hmod0 : (u * 2 ^ (ab.2 - D)) % 2 ^ d = 0 := by omega
        have hdvd : 2 ^ d ∣ u * 2 ^ (ab.2 - D) := Nat.dvd_of_mod_eq_zero hmod0
        have hd_split : d = (D - ab.1) + (ab.2 - D) := by omega
        rw [hd_split, pow_add] at hdvd
        have hpos_pow : 0 < 2 ^ (ab.2 - D) := Nat.pow_pos (by norm_num)
        have h2Da : 2 ^ (D - ab.1) ∣ u := (Nat.mul_dvd_mul_iff_right hpos_pow).mp hdvd
        have h2_dvd_u : 2 ∣ u := dvd_trans (dvd_pow_self 2 (by omega)) h2Da
        exact hu_odd h2_dvd_u
      have hcos_eq : ∀ j : Fin (4 * d),
          Real.cos (2 * Real.pi * m * (2 ^ ab.2 + 2 ^ ab.1 * goodShift d hd1 j) / q) =
            Real.cos (2 * Real.pi * k' * (goodShift d hd1 j) / (2 ^ d)) := by
        intro j
        let t := goodShift d hd1 j
        let quot := (u * 2 ^ (ab.2 - D)) / 2 ^ d
        have hdiv : 2 ^ d * quot + k' = u * 2 ^ (ab.2 - D) := Nat.div_add_mod _ _
        have hphase' :
            2 * Real.pi * m * (2 ^ ab.2 + 2 ^ ab.1 * t) / q =
              2 * Real.pi * k' * t / (2 ^ d) + ((u * 2 ^ (ab.2 - D) + quot * t : ℕ) : ℝ) * (2 * Real.pi) := by
          have hq_nat : q = 2 ^ v * 2 ^ D := by
            dsimp only [q]; rw [← pow_add, show v + D = k by omega]
          have hmul_nat : m * (2 ^ ab.2 + 2 ^ ab.1 * t) * 2 ^ d =
              q * (k' * t + (u * 2 ^ (ab.2 - D) + quot * t) * 2 ^ d) := by
            have h1 : 2 ^ ab.2 = 2 ^ D * 2 ^ (ab.2 - D) := by rw [← pow_add, Nat.add_sub_of_le hDb]
            have h2 : 2 ^ ab.1 * 2 ^ d = 2 ^ D * 2 ^ (ab.2 - D) := by
              rw [← pow_add, Nat.add_sub_of_le (le_of_lt hab), h1]
            rw [hm_eq, hq_nat]
            calc
              2 ^ v * u * (2 ^ ab.2 + 2 ^ ab.1 * t) * 2 ^ d
                  = 2 ^ v * (u * 2 ^ ab.2 * 2 ^ d + u * (2 ^ ab.1 * 2 ^ d) * t) := by ring
              _ = 2 ^ v * (u * (2 ^ D * 2 ^ (ab.2 - D)) * 2 ^ d +
                    u * (2 ^ D * 2 ^ (ab.2 - D)) * t) := by rw [h1, h2]
              _ = 2 ^ v * 2 ^ D * (u * 2 ^ (ab.2 - D) * 2 ^ d + (u * 2 ^ (ab.2 - D)) * t) := by ring
              _ = 2 ^ v * 2 ^ D * (u * 2 ^ (ab.2 - D) * 2 ^ d + (2 ^ d * quot + k') * t) := by rw [← hdiv]
              _ = 2 ^ v * 2 ^ D * (k' * t + (u * 2 ^ (ab.2 - D) + quot * t) * 2 ^ d) := by ring
          have hmulR : (m : ℝ) * ((2 : ℝ) ^ ab.2 + (2 : ℝ) ^ ab.1 * (t : ℝ)) * (2 : ℝ) ^ d =
              (q : ℝ) * ((k' : ℝ) * (t : ℝ) + ((u * 2 ^ (ab.2 - D) + quot * t : ℕ) : ℝ) * (2 : ℝ) ^ d) := by
            exact_mod_cast hmul_nat
          have hq_ne : (q : ℝ) ≠ 0 := ne_of_gt hqR
          have h2d_ne : (2 : ℝ) ^ d ≠ 0 := by positivity
          push_cast at hmulR ⊢
          field_simp [hq_ne, h2d_ne]
          linarith
        rw [hphase', show ((u * 2 ^ (ab.2 - D) + quot * t : ℕ) : ℝ) =
            ((u * 2 ^ (ab.2 - D) + quot * t : ℕ) : ℤ) by push_cast; rfl,
          Real.cos_add_int_mul_two_pi]
      have havg_ab : (1 / 8 : ℝ) ≤ avgGapI ab m := by
        dsimp only [avgGapI]
        rw [dif_pos hab]
        have hsum_eq :
            (∑ j : Fin (4 * d),
              (1 - Real.cos (2 * Real.pi * m * (2 ^ ab.2 + 2 ^ ab.1 * goodShift d hd1 j) / q))) =
            ∑ j : Fin (4 * d),
              (1 - Real.cos (2 * Real.pi * k' * (goodShift d hd1 j) / (2 ^ d))) :=
          Finset.sum_congr rfl fun j _ => by rw [hcos_eq j]
        have hgap := goodShift_gap d hd1 k' hk'_pos hk'_lt
        rw [← hsum_eq] at hgap
        have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
        have hmul := mul_le_mul_of_nonneg_left hgap (show (0 : ℝ) ≤ 1 / (4 * (d : ℝ)) by positivity)
        have hlhs : 1 / (4 * (d : ℝ)) * ((d : ℝ) / 2) = 1 / 8 := by
          field_simp [ne_of_gt hd_pos]
          norm_num
        rw [hlhs] at hmul
        simpa [d] using hmul
      have hle_sum : avgGapI ab m ≤ ∑ ab' ∈ I, avgGapI ab' m :=
        Finset.single_le_sum havgGap_nonneg habI
      linarith [hcos_nonneg (2 * Real.pi * m * (2 ^ (k - 1) : ℕ) / q)]
  -- Sum the identity over I plus 2^(k-1)
  have htot_ge :
      (1 / 8 : ℝ) * ((q : ℝ) * (X.card : ℝ) - (X.card : ℝ) ^ 2) ≤
        (q : ℝ) * (E (2 ^ (k - 1)) + ∑ ab ∈ I, avgI ab) := by
    calc
      (1 / 8 : ℝ) * ((q : ℝ) * (X.card : ℝ) - (X.card : ℝ) ^ 2)
          = ∑ m ∈ Finset.Ioo 0 q, c m * (1 / 8 : ℝ) := by
              rw [← Finset.sum_mul, mul_comm, fourier_energy_nonzero hq X]
      _ ≤ ∑ m ∈ Finset.Ioo 0 q, c m * ((1 - Real.cos (2 * Real.pi * m * (2 ^ (k - 1) : ℕ) / q)) +
            ∑ ab ∈ I, avgGapI ab m) :=
            Finset.sum_le_sum fun m hm => mul_le_mul_of_nonneg_left (hgap_ge m hm) (hc_nonneg m)
      _ = (∑ m ∈ Finset.Ioo 0 q, c m * (1 - Real.cos (2 * Real.pi * m * (2 ^ (k - 1) : ℕ) / q))) +
          ∑ ab ∈ I, ∑ m ∈ Finset.Ioo 0 q, c m * avgGapI ab m := by
            simp_rw [mul_add, Finset.mul_sum]
            rw [Finset.sum_add_distrib, Finset.sum_comm]
      _ = (q : ℝ) * E (2 ^ (k - 1)) + ∑ ab ∈ I, (q : ℝ) * avgI ab := by
            rw [hlast_eq]
            congr 1
            exact Finset.sum_congr rfl fun ab hab => (havgI_eq ab hab).symm
      _ = (q : ℝ) * (E (2 ^ (k - 1)) + ∑ ab ∈ I, avgI ab) := by
            rw [mul_add, ← Finset.mul_sum]
  let target : ℝ := (1 / (8 * ((r : ℝ) + 2))) * (q : ℝ) *
      ((X.card : ℝ) / (q : ℝ)) * (1 - (X.card : ℝ) / (q : ℝ))
  have htarget_eq : (q : ℝ) * (((I.card : ℝ) + 1) * target) ≤
      (1 / 8 : ℝ) * ((q : ℝ) * (X.card : ℝ) - (X.card : ℝ) ^ 2) := by
    have hI_le : (I.card : ℝ) + 1 ≤ (r : ℝ) + 2 := by
      have : I.card + 1 ≤ r + 2 := by omega
      exact_mod_cast this
    have hfact : (q : ℝ) * ((X.card : ℝ) / (q : ℝ)) * (1 - (X.card : ℝ) / (q : ℝ)) * (q : ℝ) =
        (q : ℝ) * (X.card : ℝ) - (X.card : ℝ) ^ 2 := by
      field_simp [ne_of_gt hqR]
    have hnn : 0 ≤ (q : ℝ) * (X.card : ℝ) - (X.card : ℝ) ^ 2 := by
      have hX_le : (X.card : ℝ) ≤ (q : ℝ) := by
        have : X.card ≤ Fintype.card (Fin q) := Finset.card_le_univ X
        rw [Fintype.card_fin] at this
        exact_mod_cast this
      nlinarith
    have hrewrite : (q : ℝ) * (((I.card : ℝ) + 1) * target) =
        (((I.card : ℝ) + 1) / (8 * ((r : ℝ) + 2))) * ((q : ℝ) * (X.card : ℝ) - (X.card : ℝ) ^ 2) := by
      dsimp only [target]
      rw [← hfact]
      ring
    rw [hrewrite]
    apply mul_le_mul_of_nonneg_right _ hnn
    have hden_pos : (0 : ℝ) < 8 * ((r : ℝ) + 2) := by positivity
    rw [div_le_div_iff₀ hden_pos (by norm_num)]
    linarith
  have hsum_target : ((I.card : ℝ) + 1) * target ≤ E (2 ^ (k - 1)) + ∑ ab ∈ I, avgI ab := by
    nlinarith
  -- Either E (2^(k-1)) ≥ target or some ab ∈ I has avgI ab ≥ target
  by_cases hlast : target ≤ E (2 ^ (k - 1))
  · refine ⟨2 ^ (k - 1), Or.inl (Or.inr ⟨k - 1, rfl⟩), Nat.pow_pos (by norm_num),
      Nat.pow_le_pow_right (by norm_num) (by omega), ?_⟩
    simpa only [target, E, q, Nat.cast_pow, Nat.cast_ofNat] using hlast
  · push Not at hlast
    have hex_ab : ∃ ab ∈ I, target ≤ avgI ab := by
      by_contra hno
      push Not at hno
      have hsum_lt : ∑ ab ∈ I, avgI ab ≤ (I.card : ℝ) * target := by
        calc
          ∑ ab ∈ I, avgI ab ≤ ∑ _ab ∈ I, target := Finset.sum_le_sum fun ab hab => le_of_lt (hno ab hab)
          _ = (I.card : ℝ) * target := by rw [Finset.sum_const, nsmul_eq_mul]
      linarith
    obtain ⟨ab, habI, hab_ge⟩ := hex_ab
    have hab : ab.1 < ab.2 := (hI_prop ab habI).1
    have hab_le : ab.2 ≤ k - 1 := (hI_prop ab habI).2.1
    have hab_tree : isTreeInterval r ab.1 ab.2 := (hI_prop ab habI).2.2
    let d := ab.2 - ab.1
    have hd1 : 1 ≤ d := Nat.sub_pos_of_lt hab
    have hex_j : ∃ j : Fin (4 * d),
        target ≤ E (2 ^ ab.2 + 2 ^ ab.1 * goodShift d hd1 j) := by
      by_contra hno
      push Not at hno
      have hne : (Finset.univ : Finset (Fin (4 * d))).Nonempty :=
        ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      have hlt := Finset.sum_lt_sum_of_nonempty hne (fun j _ => hno j)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
      dsimp only [avgI] at hab_ge
      rw [dif_pos hab] at hab_ge
      have hpos : (0 : ℝ) < 4 * (d : ℝ) := by positivity
      have hmul := mul_lt_mul_of_pos_left hlt (show (0 : ℝ) < 1 / (4 * (d : ℝ)) by positivity)
      have hcancel : 1 / (4 * (d : ℝ)) * (((4 * d : ℕ) : ℝ) * target) = target := by
        push_cast
        field_simp [ne_of_gt hpos]
      rw [hcancel] at hmul
      linarith
    obtain ⟨j, hj⟩ := hex_j
    let s := 2 ^ ab.2 + 2 ^ ab.1 * goodShift d hd1 j
    have hsH : s ∈ HSet r := Or.inr ⟨ab.1, ab.2, hab, hab_tree, j, rfl⟩
    have hs_pos : 0 < s := by
      have : 0 < 2 ^ ab.2 := Nat.pow_pos (by norm_num)
      dsimp only [s]; omega
    have hs_le : s ≤ 2 ^ k := by
      have hlt_shift : goodShift d hd1 j < 2 ^ d := goodShift_lt d hd1 j
      have h1 : 2 ^ ab.1 * goodShift d hd1 j < 2 ^ ab.1 * 2 ^ d :=
        Nat.mul_lt_mul_of_pos_left hlt_shift (Nat.pow_pos (by norm_num))
      have h2 : 2 ^ ab.1 * 2 ^ d = 2 ^ ab.2 := by
        rw [← pow_add, Nat.add_sub_of_le (le_of_lt hab)]
      have h3 : 2 ^ (ab.2 + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h4 : 2 ^ (ab.2 + 1) = 2 ^ ab.2 + 2 ^ ab.2 := by ring
      dsimp only [s]; omega
    refine ⟨s, hsH, hs_pos, hs_le, ?_⟩
    simpa only [target, E, q, s, Nat.cast_pow, Nat.cast_ofNat] using hj

/-! ### Part 5: From cyclic leave count to 3-shift and 1-shift density gain -/

private lemma leastFreq_le_freq (A : Set ℕ) {N m : ℕ} (hm1 : 1 ≤ m) (hmN : m ≤ N) :
    leastFreq A N ≤ freq A m := by
  unfold leastFreq
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro _ ⟨n, _, rfl⟩
    unfold freq
    positivity
  · exact ⟨m, ⟨hm1, hmN⟩, rfl⟩

private lemma leastFreq_bounds (A : Set ℕ) {N : ℕ} (hN : 1 ≤ N) :
    0 ≤ leastFreq A N ∧ leastFreq A N ≤ 1 := by
  constructor
  · unfold leastFreq
    apply le_csInf
    · exact ⟨freq A 1, ⟨1, ⟨le_rfl, hN⟩, rfl⟩⟩
    · rintro _ ⟨n, _, rfl⟩
      unfold freq
      positivity
  · calc
      leastFreq A N ≤ freq A 1 := leastFreq_le_freq A le_rfl hN
      _ ≤ 1 := by
        unfold freq
        have hle : ((Finset.Icc 1 1).filter (· ∈ A)).card ≤ (Finset.Icc 1 1).card :=
          Finset.card_filter_le _ _
        simp only [Nat.card_Icc, Nat.cast_one, div_one] at hle ⊢
        exact_mod_cast hle

private lemma freq_mono_union (A : Set ℕ) (b N : ℕ) :
    freq A N ≤ freq (A ∪ (fun a => a + b) '' A) N := by
  unfold freq
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
  have hsub : (Finset.Icc 1 N).filter (· ∈ A) ⊆
      (Finset.Icc 1 N).filter (· ∈ A ∪ (fun a => a + b) '' A) := by
    intro x hx
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, Or.inl hx.2⟩
  have hle : (((Finset.Icc 1 N).filter (· ∈ A)).card : ℝ) ≤
      (((Finset.Icc 1 N).filter (· ∈ A ∪ (fun a => a + b) '' A)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  convert hle using 2 <;> (congr 1; try (ext z; simp))

private lemma one_shift_gain (r : ℕ) (hr : 1 ≤ r) (A : Set ℕ) (N : ℕ) (hN : 1 ≤ N) :
    ∃ b ∈ HSet r, 0 < b ∧ leastFreq A N + leastFreq A N * (1 - leastFreq A N) /
      (3072 * ((r : ℝ) + 2)) ≤ freq (A ∪ (fun a => a + b) '' A) N := by
  let α : ℝ := leastFreq A N
  obtain ⟨hα0, hα1⟩ := leastFreq_bounds A hN
  have h1H : (1 : ℕ) ∈ HSet r := Or.inl (Or.inr ⟨0, by simp⟩)
  by_cases hα_edge : α = 0 ∨ α = 1
  · refine ⟨1, h1H, by norm_num, ?_⟩
    have hzero : α * (1 - α) = 0 := by rcases hα_edge with h | h <;> simp [h]
    have hle : α ≤ freq A N := leastFreq_le_freq A hN le_rfl
    have hmono := freq_mono_union A 1 N
    dsimp only [α] at hzero hle ⊢
    rw [hzero, zero_div, add_zero]
    exact le_trans hle hmono
  · push Not at hα_edge
    have hα_pos : 0 < α := lt_of_le_of_ne hα0 (Ne.symm hα_edge.1)
    have hα_lt1 : α < 1 := lt_of_le_of_ne hα1 hα_edge.2
    -- Since α > 0 and α ≤ freq A 1, we have 1 ∈ A
    have h1A : 1 ∈ A := by
      have hf1 : 0 < freq A 1 := lt_of_lt_of_le hα_pos (leastFreq_le_freq A le_rfl hN)
      unfold freq at hf1
      simp only [Nat.cast_one, div_one, Nat.cast_pos, Finset.card_pos] at hf1
      obtain ⟨x, hx⟩ := hf1
      rw [Finset.mem_filter, Finset.mem_Icc] at hx
      have hx1 : x = 1 := by omega
      exact hx1 ▸ hx.2
    by_cases hN4 : N < 4
    · -- Small N ∈ {1, 2, 3}: b = 1 adds at least one new element in [1, N]
      have hex_notA : ∃ y ∈ Finset.Icc 1 N, y ∉ A := by
        by_contra hall
        push Not at hall
        have h1_le_α : 1 ≤ α := by
          unfold α leastFreq
          apply le_csInf (show (freq A '' Set.Icc 1 N).Nonempty from ⟨freq A 1, 1, ⟨le_rfl, hN⟩, rfl⟩)
          rintro _ ⟨m, ⟨hm1, hmN⟩, rfl⟩
          unfold freq
          have hfilt : (Finset.Icc 1 m).filter (· ∈ A) = Finset.Icc 1 m := by
            rw [Finset.filter_eq_self]
            intro y hy
            rw [Finset.mem_Icc] at hy
            exact hall y (Finset.mem_Icc.mpr ⟨hy.1, le_trans hy.2 hmN⟩)
          rw [hfilt, Nat.card_Icc]
          have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
          rw [show m + 1 - 1 = m by omega, div_self (ne_of_gt hmpos)]
        linarith
      -- Find the smallest y ∈ [2, N] with y ∉ A; then y - 1 ∈ A so y ∈ A + 1
      have h2N : 2 ≤ N := by
        obtain ⟨y, hyI, hyA⟩ := hex_notA
        rw [Finset.mem_Icc] at hyI
        have hyne : y ≠ 1 := fun h => hyA (h ▸ h1A)
        omega
      have hex_step : ∃ y ∈ Finset.Icc 1 N, y ∉ A ∧ y ∈ (fun a => a + 1) '' A := by
        by_cases h2A : 2 ∉ A
        · exact ⟨2, Finset.mem_Icc.mpr ⟨by omega, h2N⟩, h2A, ⟨1, h1A, by norm_num⟩⟩
        · push Not at h2A
          obtain ⟨y, hyI, hyA⟩ := hex_notA
          rw [Finset.mem_Icc] at hyI
          have hy3 : y = 3 := by
            have hyne1 : y ≠ 1 := fun h => hyA (h ▸ h1A)
            have hyne2 : y ≠ 2 := fun h => hyA (h ▸ h2A)
            omega
          exact ⟨3, hy3 ▸ Finset.mem_Icc.mpr hyI, hy3 ▸ hyA, ⟨2, h2A, by norm_num⟩⟩
      obtain ⟨y, hyI, hyA, hyS⟩ := hex_step
      refine ⟨1, h1H, by norm_num, ?_⟩
      have hcard_ge : ((Finset.Icc 1 N).filter (· ∈ A)).card + 1 ≤
          ((Finset.Icc 1 N).filter (· ∈ A ∪ (fun a => a + 1) '' A)).card := by
        have hsub : insert y ((Finset.Icc 1 N).filter (· ∈ A)) ⊆
            (Finset.Icc 1 N).filter (· ∈ A ∪ (fun a => a + 1) '' A) := by
          intro z hz
          rw [Finset.mem_insert] at hz
          rw [Finset.mem_filter]
          rcases hz with rfl | hz
          · exact ⟨hyI, Or.inr hyS⟩
          · rw [Finset.mem_filter] at hz
            exact ⟨hz.1, Or.inl hz.2⟩
        have hnotmem : y ∉ (Finset.Icc 1 N).filter (· ∈ A) := by
          rw [Finset.mem_filter]; exact fun h => hyA h.2
        have := Finset.card_le_card hsub
        rwa [Finset.card_insert_of_notMem hnotmem] at this
      have hfreq_ge : freq A N + 1 / (N : ℝ) ≤ freq (A ∪ (fun a => a + 1) '' A) N := by
        unfold freq
        have hR : (((Finset.Icc 1 N).filter (· ∈ A)).card : ℝ) + 1 ≤
            (((Finset.Icc 1 N).filter (· ∈ A ∪ (fun a => a + 1) '' A)).card : ℝ) := by
          exact_mod_cast hcard_ge
        have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
        rw [← add_div]
        apply div_le_div_of_nonneg_right _ (le_of_lt hNpos)
        convert hR using 2 <;> (congr 1; try (ext z; simp))
      have hα_le : α ≤ freq A N := leastFreq_le_freq A hN le_rfl
      have hstep_le : α * (1 - α) / (3072 * ((r : ℝ) + 2)) ≤ 1 / (N : ℝ) := by
        have hprod : α * (1 - α) ≤ 1 := by nlinarith
        have hden : (N : ℝ) ≤ 3072 * ((r : ℝ) + 2) := by
          have : (N : ℝ) ≤ 3 := by exact_mod_cast (show N ≤ 3 by omega)
          have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
          linarith
        have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
        have hden_pos : (0 : ℝ) < 3072 * ((r : ℝ) + 2) := by positivity
        rw [div_le_div_iff₀ hden_pos hNpos]
        nlinarith
      linarith
    · -- Main case: N ≥ 4
      push Not at hN4
      let k : ℕ := Nat.log 2 (N / 2)
      have hk1 : 1 ≤ k := Nat.le_log_of_pow_le (by norm_num) (by omega)
      let q : ℕ := 2 ^ k
      have hq_pos : 0 < q := Nat.pow_pos (by norm_num)
      have hq_le : q ≤ N / 2 := Nat.pow_log_le_self 2 (by omega)
      have h2q_le : 2 * q ≤ N := by omega
      have hN_lt_4q : N < 4 * q := by
        have hlt : N / 2 < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) (N / 2)
        have : 2 ^ (k + 1) = 2 * q := by dsimp only [q]; ring
        omega
      let X : Finset (Fin q) := Finset.univ.filter (fun x : Fin q => x.val + 1 ∈ A)
      obtain ⟨s, hsH, hs_pos, hs_le, hEs⟩ := exists_good_shift_for_subset r hr k hk1 X
      -- Relate X.card to A ∩ [1, q]
      have hX_card : X.card = ((Finset.Icc 1 q).filter (· ∈ A)).card := by
        refine Finset.card_bij (fun (x : Fin q) _ => x.val + 1) ?_ ?_ ?_
        · intro x hx
          rw [Finset.mem_filter] at hx ⊢
          exact ⟨Finset.mem_Icc.mpr ⟨by omega, x.isLt⟩, hx.2⟩
        · intro x₁ _ x₂ _ h
          exact Fin.ext (by omega)
        · intro y hy
          rw [Finset.mem_filter, Finset.mem_Icc] at hy
          refine ⟨⟨y - 1, by omega⟩, ?_, by dsimp; omega⟩
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _, by simpa [show y - 1 + 1 = y by omega] using hy.2⟩
      let z : ℝ := (X.card : ℝ) / (q : ℝ)
      have hz_eq : z = freq A q := by
        dsimp only [z]; unfold freq; rw [hX_card]
      have hα_le_z : α ≤ z := by
        rw [hz_eq]
        exact leastFreq_le_freq A hq_pos (by omega)
      have hz_le1 : z ≤ 1 := by
        dsimp only [z]
        have hle : (X.card : ℝ) ≤ (q : ℝ) := by
          have : X.card ≤ Fintype.card (Fin q) := Finset.card_le_univ X
          rw [Fintype.card_fin] at this
          exact_mod_cast this
        exact (div_le_one (by exact_mod_cast hq_pos)).mpr hle
      -- Build the 3-shift union inside [1, N]
      let A3 : Set ℕ := A ∪ (fun a => a + s) '' A ∪ (fun a => a + q) '' A ∪ (fun a => a + 2 * q) '' A
      let S1 : Finset ℕ := (Finset.Icc 1 q).filter (· ∈ A)
      let S2 : Finset ℕ := S1.image (fun a => a + q)
      let Xleave : Finset (Fin q) :=
        X.filter fun x : Fin q => (⟨(x.val + s) % q, Nat.mod_lt _ hq_pos⟩ : Fin q) ∉ X
      let S3 : Finset ℕ := Xleave.image (fun x : Fin q => x.val + 1 + s)
      let S4 : Finset ℕ := ((Finset.Icc 1 (N - 2 * q)).filter (· ∈ A)).image (fun a => a + 2 * q)
      have hS1_sub : S1 ⊆ (Finset.Icc 1 N).filter (· ∈ A3) := by
        intro y hy
        rw [Finset.mem_filter, Finset.mem_Icc] at hy ⊢
        exact ⟨⟨hy.1.1, by omega⟩, Or.inl (Or.inl (Or.inl hy.2))⟩
      have hS2_sub : S2 ⊆ (Finset.Icc 1 N).filter (· ∈ A3) := by
        intro y hy
        rw [Finset.mem_image] at hy
        obtain ⟨a, ha, rfl⟩ := hy
        rw [Finset.mem_filter, Finset.mem_Icc] at ha ⊢
        exact ⟨⟨by omega, by omega⟩, Or.inl (Or.inr ⟨a, ha.2, rfl⟩)⟩
      have hS3_sub : S3 ⊆ (Finset.Icc 1 N).filter (· ∈ A3) := by
        intro y hy
        rw [Finset.mem_image] at hy
        obtain ⟨x, hx, rfl⟩ := hy
        rw [Finset.mem_filter] at hx
        have hxA : x.val + 1 ∈ A := (Finset.mem_filter.mp hx.1).2
        rw [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨by omega, by omega⟩, Or.inl (Or.inl (Or.inr ⟨x.val + 1, hxA, rfl⟩))⟩
      have hS4_sub : S4 ⊆ (Finset.Icc 1 N).filter (· ∈ A3) := by
        intro y hy
        rw [Finset.mem_image] at hy
        obtain ⟨a, ha, rfl⟩ := hy
        rw [Finset.mem_filter, Finset.mem_Icc] at ha ⊢
        exact ⟨⟨by omega, by omega⟩, Or.inr ⟨a, ha.2, rfl⟩⟩
      -- Pairwise disjointness of S1, S2, S3, S4
      have hdisj12 : Disjoint S1 S2 := by
        rw [Finset.disjoint_left]
        intro y hy1 hy2
        rw [Finset.mem_filter, Finset.mem_Icc] at hy1
        rw [Finset.mem_image] at hy2
        obtain ⟨a, ha, rfl⟩ := hy2
        rw [Finset.mem_filter, Finset.mem_Icc] at ha
        omega
      have hdisj13 : Disjoint S1 S3 := by
        rw [Finset.disjoint_left]
        intro y hy1 hy3
        rw [Finset.mem_filter, Finset.mem_Icc] at hy1
        rw [Finset.mem_image] at hy3
        obtain ⟨x, hx, hy_eq⟩ := hy3
        rw [Finset.mem_filter] at hx
        have hmod : (x.val + s) % q = x.val + s := Nat.mod_eq_of_lt (by omega)
        have hnotA : (x.val + s) % q + 1 ∉ A := by
          intro hmem
          exact hx.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)
        have hxy : x.val + s + 1 = y := by omega
        rw [hmod, hxy] at hnotA
        exact hnotA hy1.2
      have hdisj23 : Disjoint S2 S3 := by
        rw [Finset.disjoint_left]
        intro y hy2 hy3
        rw [Finset.mem_image] at hy2 hy3
        obtain ⟨a, ha, rfl⟩ := hy2
        obtain ⟨x, hx, hy_eq⟩ := hy3
        rw [Finset.mem_filter, Finset.mem_Icc] at ha
        rw [Finset.mem_filter] at hx
        have hmod : (x.val + s) % q = a - 1 := by
          have h1 : x.val + s = q + (a - 1) := by omega
          rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        have hnotA : (x.val + s) % q + 1 ∉ A := by
          intro hmem
          exact hx.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)
        rw [hmod, show a - 1 + 1 = a by omega] at hnotA
        exact hnotA ha.2
      have hdisj123_4 : Disjoint (S1 ∪ S2 ∪ S3) S4 := by
        rw [Finset.disjoint_left]
        intro y hy123 hy4
        rw [Finset.mem_image] at hy4
        obtain ⟨a, ha, rfl⟩ := hy4
        rw [Finset.mem_filter, Finset.mem_Icc] at ha
        simp only [Finset.mem_union] at hy123
        rcases hy123 with (hy1 | hy2) | hy3
        · rw [Finset.mem_filter, Finset.mem_Icc] at hy1; omega
        · rw [Finset.mem_image] at hy2
          obtain ⟨b, hb, hbeq⟩ := hy2
          rw [Finset.mem_filter, Finset.mem_Icc] at hb; omega
        · rw [Finset.mem_image] at hy3
          obtain ⟨x, _, hxeq⟩ := hy3; omega
      have hS2_card : S2.card = S1.card := Finset.card_image_of_injective _ (fun _ _ h => by omega)
      have hS3_card : S3.card = Xleave.card := Finset.card_image_of_injective _ (fun x y h => Fin.ext (by omega))
      have hS4_card : S4.card = ((Finset.Icc 1 (N - 2 * q)).filter (· ∈ A)).card :=
        Finset.card_image_of_injective _ (fun _ _ h => by omega)
      have hA3_card : S1.card + S2.card + S3.card + S4.card ≤ ((Finset.Icc 1 N).filter (· ∈ A3)).card := by
        have hunion_sub : S1 ∪ S2 ∪ S3 ∪ S4 ⊆ (Finset.Icc 1 N).filter (· ∈ A3) :=
          Finset.union_subset (Finset.union_subset (Finset.union_subset hS1_sub hS2_sub) hS3_sub) hS4_sub
        have hdisj12_3 : Disjoint (S1 ∪ S2) S3 := Finset.disjoint_union_left.mpr ⟨hdisj13, hdisj23⟩
        have hcard_u : (S1 ∪ S2 ∪ S3 ∪ S4).card = S1.card + S2.card + S3.card + S4.card := by
          rw [Finset.card_union_of_disjoint hdisj123_4, Finset.card_union_of_disjoint hdisj12_3,
            Finset.card_union_of_disjoint hdisj12]
        rw [← hcard_u]
        exact Finset.card_le_card hunion_sub
      -- Lower bound on S4.card
      have hS4_ge : ((N - 2 * q : ℕ) : ℝ) * α ≤ (S4.card : ℝ) := by
        rw [hS4_card]
        by_cases hrem : N - 2 * q = 0
        · simp [hrem]
        · have hrem1 : 1 ≤ N - 2 * q := by omega
          have hle := leastFreq_le_freq A (N := N) hrem1 (by omega)
          unfold freq at hle
          have hpos : (0 : ℝ) < ((N - 2 * q : ℕ) : ℝ) := by exact_mod_cast hrem1
          have := (le_div_iff₀ hpos).mp hle
          dsimp only [α]
          linarith
      -- Lower bound on S1 + S2 + S3 + S4
      let γ : ℝ := 1 / (8 * ((r : ℝ) + 2))
      have hγ_pos : 0 < γ := by dsimp only [γ]; positivity
      have hγ_le1 : γ ≤ 1 := by
        dsimp only [γ]
        rw [div_le_one (by positivity)]
        have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
        linarith
      have hS1234_ge : (N : ℝ) * α + (q : ℝ) * γ * α * (1 - α) ≤
          (((Finset.Icc 1 N).filter (· ∈ A3)).card : ℝ) := by
        have hA3R : (S1.card : ℝ) + (S2.card : ℝ) + (S3.card : ℝ) + (S4.card : ℝ) ≤
            (((Finset.Icc 1 N).filter (· ∈ A3)).card : ℝ) := by exact_mod_cast hA3_card
        have hS1R : (S1.card : ℝ) = (q : ℝ) * z := by
          dsimp only [S1, z]
          rw [hX_card]
          have hq_ne : (q : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hq_pos)
          field_simp [hq_ne]
        have hS2R : (S2.card : ℝ) = (q : ℝ) * z := by rw [hS2_card]; exact hS1R
        have hS3R : (q : ℝ) * γ * z * (1 - z) ≤ (S3.card : ℝ) := by
          rw [hS3_card]
          have hEs' : γ * (q : ℝ) * z * (1 - z) ≤ (Xleave.card : ℝ) := by
            simpa only [Xleave, γ, z, q, Nat.cast_pow, Nat.cast_ofNat] using hEs
          linarith
        have hmono_g : 2 * α + γ * α * (1 - α) ≤ 2 * z + γ * z * (1 - z) := by
          have hdiff : (2 * z + γ * z * (1 - z)) - (2 * α + γ * α * (1 - α)) =
              (z - α) * (2 + γ * (1 - z - α)) := by ring
          have hfac1 : 0 ≤ z - α := by linarith
          have hfac2 : 0 ≤ 2 + γ * (1 - z - α) := by nlinarith
          nlinarith [mul_nonneg hfac1 hfac2]
        have hq_mul : (q : ℝ) * (2 * α + γ * α * (1 - α)) ≤ (q : ℝ) * (2 * z + γ * z * (1 - z)) :=
          mul_le_mul_of_nonneg_left hmono_g (by positivity)
        have hN_split : ((N - 2 * q : ℕ) : ℝ) + 2 * (q : ℝ) = (N : ℝ) := by
          have : (N - 2 * q) + 2 * q = N := Nat.sub_add_cancel h2q_le
          exact_mod_cast this
        nlinarith
      -- 3-shift union bound: |A3 ∩ [1, N]| ≤ U + 3 * (M - U)
      let U : Finset ℕ := (Finset.Icc 1 N).filter (· ∈ A)
      let B1 : Finset ℕ := (Finset.Icc 1 N).filter (· ∈ A ∪ (fun a => a + s) '' A)
      let B2 : Finset ℕ := (Finset.Icc 1 N).filter (· ∈ A ∪ (fun a => a + q) '' A)
      let B3 : Finset ℕ := (Finset.Icc 1 N).filter (· ∈ A ∪ (fun a => a + 2 * q) '' A)
      have hU_sub1 : U ⊆ B1 := fun y hy => by
        rw [Finset.mem_filter] at hy ⊢; exact ⟨hy.1, Or.inl hy.2⟩
      have hU_sub2 : U ⊆ B2 := fun y hy => by
        rw [Finset.mem_filter] at hy ⊢; exact ⟨hy.1, Or.inl hy.2⟩
      have hU_sub3 : U ⊆ B3 := fun y hy => by
        rw [Finset.mem_filter] at hy ⊢; exact ⟨hy.1, Or.inl hy.2⟩
      have hA3_sub_union : (Finset.Icc 1 N).filter (· ∈ A3) ⊆ U ∪ (B1 \ U) ∪ (B2 \ U) ∪ (B3 \ U) := by
        intro y hy
        rw [Finset.mem_filter] at hy
        simp only [Finset.mem_union, Finset.mem_sdiff]
        by_cases hyU : y ∈ U
        · left; left; left; exact hyU
        · rcases hy.2 with ((hA | h1) | h2) | h3
          · exact absurd (Finset.mem_filter.mpr ⟨hy.1, hA⟩) hyU
          · left; left; right; exact ⟨Finset.mem_filter.mpr ⟨hy.1, Or.inr h1⟩, hyU⟩
          · left; right; exact ⟨Finset.mem_filter.mpr ⟨hy.1, Or.inr h2⟩, hyU⟩
          · right; exact ⟨Finset.mem_filter.mpr ⟨hy.1, Or.inr h3⟩, hyU⟩
      have hcard_union3 : ((Finset.Icc 1 N).filter (· ∈ A3)).card + 2 * U.card ≤
          B1.card + B2.card + B3.card := by
        have h1 := Finset.card_le_card hA3_sub_union
        have h2 : (U ∪ (B1 \ U) ∪ (B2 \ U) ∪ (B3 \ U)).card ≤
            U.card + (B1 \ U).card + (B2 \ U).card + (B3 \ U).card := by
          calc
            _ ≤ (U ∪ (B1 \ U) ∪ (B2 \ U)).card + (B3 \ U).card := Finset.card_union_le _ _
            _ ≤ (U ∪ (B1 \ U)).card + (B2 \ U).card + (B3 \ U).card :=
              Nat.add_le_add_right (Finset.card_union_le _ _) _
            _ ≤ U.card + (B1 \ U).card + (B2 \ U).card + (B3 \ U).card :=
              Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _
        have hs1 : (B1 \ U).card + U.card = B1.card := Finset.card_sdiff_add_card_eq_card hU_sub1
        have hs2 : (B2 \ U).card + U.card = B2.card := Finset.card_sdiff_add_card_eq_card hU_sub2
        have hs3 : (B3 \ U).card + U.card = B3.card := Finset.card_sdiff_add_card_eq_card hU_sub3
        omega
      have hU_ge : (N : ℝ) * α ≤ (U.card : ℝ) := by
        have hle := leastFreq_le_freq A hN le_rfl
        unfold freq at hle
        have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
        have := (le_div_iff₀ hNpos).mp hle
        linarith
      have hsum_B : 3 * ((N : ℝ) * α + (q : ℝ) * γ * α * (1 - α) / 3) ≤
          (B1.card : ℝ) + (B2.card : ℝ) + (B3.card : ℝ) := by
        have h3R : (((Finset.Icc 1 N).filter (· ∈ A3)).card : ℝ) + 2 * (U.card : ℝ) ≤
            (B1.card : ℝ) + (B2.card : ℝ) + (B3.card : ℝ) := by exact_mod_cast hcard_union3
        linarith
      -- Therefore at least one of B1, B2, B3 achieves the target!
      let goalR : ℝ := (N : ℝ) * (α + α * (1 - α) / (3072 * ((r : ℝ) + 2)))
      have hgoal_le : goalR ≤ (N : ℝ) * α + (q : ℝ) * γ * α * (1 - α) / 3 := by
        have h4q : (N : ℝ) < 4 * (q : ℝ) := by exact_mod_cast hN_lt_4q
        have hprod_nn : 0 ≤ α * (1 - α) := by nlinarith
        dsimp only [goalR, γ]
        have hden : (0 : ℝ) < (r : ℝ) + 2 := by positivity
        have hcmp : (N : ℝ) / (3072 * ((r : ℝ) + 2)) ≤ (q : ℝ) / (24 * ((r : ℝ) + 2)) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        have hstep : (N : ℝ) / (3072 * ((r : ℝ) + 2)) * (α * (1 - α)) ≤
            (q : ℝ) / (24 * ((r : ℝ) + 2)) * (α * (1 - α)) :=
          mul_le_mul_of_nonneg_right hcmp hprod_nn
        have hrew1 : (N : ℝ) * (α + α * (1 - α) / (3072 * ((r : ℝ) + 2))) =
            (N : ℝ) * α + (N : ℝ) / (3072 * ((r : ℝ) + 2)) * (α * (1 - α)) := by ring
        have hrew2 : (N : ℝ) * α + (q : ℝ) * (1 / (8 * ((r : ℝ) + 2))) * α * (1 - α) / 3 =
            (N : ℝ) * α + (q : ℝ) / (24 * ((r : ℝ) + 2)) * (α * (1 - α)) := by
          field_simp [ne_of_gt hden]
          ring
        linarith
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
      have hpick : goalR ≤ (B1.card : ℝ) ∨ goalR ≤ (B2.card : ℝ) ∨ goalR ≤ (B3.card : ℝ) := by
        by_contra hno
        push Not at hno
        linarith
      rcases hpick with h1 | h2 | h3
      · refine ⟨s, hsH, hs_pos, ?_⟩
        have hcard : (B1.card : ℝ) = freq (A ∪ (fun a => a + s) '' A) N * (N : ℝ) := by
          unfold freq
          rw [div_mul_cancel₀ _ (ne_of_gt hNpos)]
          congr 1
          exact congrArg Finset.card (Finset.ext fun z => by dsimp only [B1]; simp only [Finset.mem_filter])
        rw [hcard] at h1
        dsimp only [goalR, α] at h1
        exact le_of_mul_le_mul_right (by linarith) hNpos
      · refine ⟨q, Or.inl (Or.inr ⟨k, rfl⟩), hq_pos, ?_⟩
        have hcard : (B2.card : ℝ) = freq (A ∪ (fun a => a + q) '' A) N * (N : ℝ) := by
          unfold freq
          rw [div_mul_cancel₀ _ (ne_of_gt hNpos)]
          congr 1
          exact congrArg Finset.card (Finset.ext fun z => by dsimp only [B2]; simp only [Finset.mem_filter])
        rw [hcard] at h2
        dsimp only [goalR, α] at h2
        exact le_of_mul_le_mul_right (by linarith) hNpos
      · refine ⟨2 * q, Or.inl (Or.inr ⟨k + 1, by dsimp only [q]; ring⟩), by omega, ?_⟩
        have hcard : (B3.card : ℝ) = freq (A ∪ (fun a => a + 2 * q) '' A) N * (N : ℝ) := by
          unfold freq
          rw [div_mul_cancel₀ _ (ne_of_gt hNpos)]
          congr 1
          exact congrArg Finset.card (Finset.ext fun z => by dsimp only [B3]; simp only [Finset.mem_filter])
        rw [hcard] at h3
        dsimp only [goalR, α] at h3
        exact le_of_mul_le_mul_right (by linarith) hNpos

end OneShiftProof

theorem solution (r : ℕ) (hr : 1 ≤ r) :
    ∃ (H : Set ℕ) (C : ℝ), 0 < C ∧ 0 ∈ H ∧ (∀ k : ℕ, 2 ^ k ∈ H) ∧
      (∀ x : ℕ, 2 ≤ x → ((H ∩ Set.Iic x).ncard : ℝ) ≤
        C * Real.log x ^ (1 + 1 / (r : ℝ))) ∧
      ∀ (A : Set ℕ) (N : ℕ), 1 ≤ N →
        ∃ b ∈ H, 0 < b ∧ leastFreq A N + leastFreq A N * (1 - leastFreq A N) /
          (3072 * ((r : ℝ) + 2)) ≤ freq (A ∪ (fun a => a + b) '' A) N := by
  obtain ⟨C, hC_pos, hC_bound⟩ := OneShiftProof.counting_bound r hr
  refine ⟨OneShiftProof.HSet r, C, hC_pos, Or.inl (Or.inl rfl),
    fun k => Or.inl (Or.inr ⟨k, rfl⟩), hC_bound, OneShiftProof.one_shift_gain r hr⟩

