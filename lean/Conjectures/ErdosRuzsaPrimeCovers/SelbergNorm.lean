import Conjectures.ErdosRuzsaPrimeCovers.SelbergForm

/-!
# The remainder of the Selberg bound

Estimate (6) of the written proof: `∑_{S ∈ 𝒟} |λ_S| ≪ Y / log Y`, uniformly in the set `Q` of
primes.  With the value `1/G` of the quadratic form this gives the Selberg bound
`selberg_bound`:
`#{n ≡ c (p), n avoids the classes of Q} ≤ (N/p)/G + 900 Y^2 / log^2 Y`.
-/

namespace ErdosRuzsaPrimeCovers

open Finset Real

/-- `h(T) = σ(d)/φ(d) = ∏_{q ∈ T} (q+1)/(q-1)`. -/
noncomputable def hf (T : Finset ℕ) : ℝ := ∏ q ∈ T, (((q : ℝ) + 1) / ((q : ℝ) - 1))

theorem hf_nonneg {T : Finset ℕ} (hT : ∀ q ∈ T, q.Prime) : 0 ≤ hf T :=
  prod_nonneg fun q hq => by
    have : (1 : ℝ) < q := by exact_mod_cast (hT q hq).one_lt
    apply div_nonneg <;> linarith

theorem sum_inv_mul_pred_le (Q : Finset ℕ) (hQ : ∀ q ∈ Q, 2 ≤ q) :
    ∑ q ∈ Q, 1 / (((q : ℝ) - 1) * q) ≤ 1 := by
  set M := Q.sup id
  have hsub : Q ⊆ Ioc 1 M := by
    intro q hq
    rw [mem_Ioc]; exact ⟨by linarith [hQ q hq], le_sup (f := id) hq⟩
  have hnn : ∀ n ∈ Ioc 1 M, 0 ≤ 1 / (((n : ℝ) - 1) * n) := by
    intro n hn
    have : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by rw [mem_Ioc] at hn; omega)
    apply div_nonneg zero_le_one; nlinarith
  refine le_trans (sum_le_sum_of_subset_of_nonneg hsub fun n hn _ => hnn n hn) ?_
  by_cases hM : 1 ≤ M
  · have htel := tel (fun n => -(1 : ℝ) / n) hM
    have : ∀ n ∈ Ioc 1 M, 1 / (((n : ℝ) - 1) * n) =
        (fun n : ℕ => -(1 : ℝ) / n) n - (fun n : ℕ => -(1 : ℝ) / n) (n - 1) := by
      intro n hn
      rw [mem_Ioc] at hn
      have hc : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
      simp only [hc]
      have h1 : (n : ℝ) - 1 ≠ 0 := by
        have : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
        linarith
      have h2 : (n : ℝ) ≠ 0 := by
        have : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
        linarith
      field_simp; ring
    rw [sum_congr rfl this, htel]
    simp only [Nat.cast_one, div_one]
    have : 0 ≤ (1 : ℝ) / M := by positivity
    linarith [show -(1:ℝ) / M = -(1 / M) by ring]
  · rw [Finset.Ioc_eq_empty (by omega)]; simp

theorem sum_inv_phi_dS_le (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime) :
    ∑ U ∈ Q.powerset, 1 / (phiS U * dS U) ≤ Real.exp 1 := by
  have h := prod_add (fun q : ℕ => 1 / (((q : ℝ) - 1) * q)) (fun _ => (1 : ℝ)) Q
  simp only [prod_const_one, mul_one] at h
  have e : ∀ U ∈ Q.powerset, ∏ i ∈ U, 1 / (((i : ℝ) - 1) * i) = 1 / (phiS U * dS U) := by
    intro U _
    unfold phiS dS
    rw [← prod_mul_distrib, one_div, ← prod_inv_distrib]
    simp only [one_div]
  rw [← sum_congr rfl e, ← h]
  calc ∏ q ∈ Q, (1 / (((q : ℝ) - 1) * q) + 1)
      ≤ ∏ q ∈ Q, Real.exp (1 / (((q : ℝ) - 1) * q)) := by
        apply prod_le_prod₀
        · intro q hq
          have : (1 : ℝ) < q := by exact_mod_cast (hQ q hq).one_lt
          have : 0 ≤ 1 / (((q : ℝ) - 1) * q) := by apply div_nonneg zero_le_one; nlinarith
          linarith
        · intro q _; linarith [Real.add_one_le_exp (1 / (((q : ℝ) - 1) * q))]
    _ = Real.exp (∑ q ∈ Q, 1 / (((q : ℝ) - 1) * q)) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp 1 := Real.exp_le_exp.2
        (sum_inv_mul_pred_le Q fun q hq => (hQ q hq).two_le)

/-- `∑_{T ∈ 𝒟} h(T)/d(T) ≤ e G`. -/
theorem sum_hf_div_le (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime) (Y : ℝ) :
    ∑ T ∈ Dset Q Y, hf T / dS T ≤ Real.exp 1 * Gsum Q Y := by
  classical
  set D := Dset Q Y
  have hDsub : ∀ S ∈ D, S ⊆ Q := fun S hS => mem_powerset.1 (mem_filter.1 hS).1
  have hDprime : ∀ S ∈ D, ∀ q ∈ S, q.Prime := fun S hS q hq => hQ q (hDsub S hS hq)
  -- h(T)/d(T) = ∑_{U ⊆ T} 1/(φ(U) d(U)) · 1/φ(T \ U)
  have hexp : ∀ T ∈ D, hf T / dS T =
      ∑ U ∈ T.powerset, 1 / (phiS U * dS U) * (1 / phiS (T \ U)) := by
    intro T hT
    have hp := hDprime T hT
    have h1 : hf T / dS T = (1 / phiS T) * ∏ q ∈ T, (1 / (q : ℝ) + 1) := by
      unfold hf dS phiS
      rw [div_eq_mul_inv, ← prod_inv_distrib, ← prod_mul_distrib, one_div, ← prod_inv_distrib,
        ← prod_mul_distrib]
      apply prod_congr rfl
      intro q hq
      have : (1 : ℝ) < q := by exact_mod_cast (hp q hq).one_lt
      have h2 : (q : ℝ) - 1 ≠ 0 := by linarith
      have h3 : (q : ℝ) ≠ 0 := by linarith
      field_simp; ring
    rw [h1, prod_add (fun q : ℕ => 1 / (q : ℝ)) (fun _ => (1 : ℝ)) T, mul_sum]
    apply sum_congr rfl
    intro U hU
    have hUT := mem_powerset.1 hU
    have hsplit : phiS T = phiS U * phiS (T \ U) := by
      unfold phiS; rw [mul_comm, prod_sdiff hUT]
    have hpU := phiS_pos fun q hq => hp q (hUT hq)
    have hpTU := phiS_pos (S := T \ U) fun q hq => hp q (mem_sdiff.1 hq).1
    have hdU := dS_pos fun q hq => hp q (hUT hq)
    simp only [prod_const_one, mul_one]
    rw [hsplit]
    unfold dS at hdU ⊢
    rw [prod_div_distrib]
    simp only [prod_const_one]
    field_simp
  rw [sum_congr rfl hexp]
  -- swap and bound the inner sums by `G`
  have hswap : ∑ T ∈ D, ∑ U ∈ T.powerset, 1 / (phiS U * dS U) * (1 / phiS (T \ U)) =
      ∑ U ∈ Q.powerset, 1 / (phiS U * dS U) *
        ∑ T ∈ D.filter (U ⊆ ·), 1 / phiS (T \ U) := by
    have : ∀ T ∈ D, ∑ U ∈ T.powerset, 1 / (phiS U * dS U) * (1 / phiS (T \ U)) =
        ∑ U ∈ Q.powerset, if U ⊆ T then 1 / (phiS U * dS U) * (1 / phiS (T \ U)) else 0 := by
      intro T hT
      rw [← sum_filter]
      apply sum_congr _ (fun _ _ => rfl)
      ext U; simp only [mem_powerset, mem_filter]
      constructor
      · intro h; exact ⟨h.trans (hDsub T hT), h⟩
      · intro h; exact h.2
    rw [sum_congr rfl this, sum_comm]
    apply sum_congr rfl; intro U _
    rw [mul_sum, sum_filter]
  rw [hswap]
  have hinner : ∀ U ∈ Q.powerset, ∑ T ∈ D.filter (U ⊆ ·), 1 / phiS (T \ U) ≤ Gsum Q Y := by
    intro U _
    unfold Gsum
    rw [← sum_image (g := fun T => T \ U) (f := fun V => 1 / phiS V)]
    · apply sum_le_sum_of_subset_of_nonneg
      · intro V hV
        obtain ⟨T, hT, rfl⟩ := mem_image.1 hV
        exact mem_Dset_of_subset hQ (mem_filter.1 hT).1 sdiff_subset
      · intro V hV _
        have : ∀ q ∈ V, q.Prime := fun q hq => hQ q (mem_powerset.1 (mem_filter.1 hV).1 hq)
        exact (one_div_pos.2 (phiS_pos this)).le
    · intro T1 h1 T2 h2 heq
      have e1 : U ∪ (T1 \ U) = T1 := union_sdiff_of_subset (mem_filter.1 h1).2
      have e2 : U ∪ (T2 \ U) = T2 := union_sdiff_of_subset (mem_filter.1 h2).2
      simp only at heq
      rw [← e1, ← e2, heq]
  have hG0 : 0 ≤ Gsum Q Y := by
    unfold Gsum; apply sum_nonneg; intro S hS
    exact (one_div_pos.2 (phiS_pos (hDprime S hS))).le
  calc ∑ U ∈ Q.powerset, 1 / (phiS U * dS U) * ∑ T ∈ D.filter (U ⊆ ·), 1 / phiS (T \ U)
      ≤ ∑ U ∈ Q.powerset, 1 / (phiS U * dS U) * Gsum Q Y := by
        apply sum_le_sum; intro U hU
        have hp : ∀ q ∈ U, q.Prime := fun q hq => hQ q (mem_powerset.1 hU hq)
        have : 0 ≤ 1 / (phiS U * dS U) := (one_div_pos.2 (mul_pos (phiS_pos hp) (dS_pos hp))).le
        exact mul_le_mul_of_nonneg_left (hinner U hU) this
    _ = (∑ U ∈ Q.powerset, 1 / (phiS U * dS U)) * Gsum Q Y := by rw [sum_mul]
    _ ≤ Real.exp 1 * Gsum Q Y := mul_le_mul_of_nonneg_right (sum_inv_phi_dS_le Q hQ) hG0

/-- Chebyshev's bound for a subset of the primes. -/
theorem sum_log_lt_le (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime) {X : ℝ} (hX : 0 ≤ X) :
    ∑ q ∈ Q.filter (fun q : ℕ => (q : ℝ) < X), Real.log q ≤ Real.log 4 * X := by
  have h := Erdos1188CoveringSystems.log_primorial_le ⌊X⌋₊
  rw [← sum_filter] at h
  have hsub : Q.filter (fun q : ℕ => (q : ℝ) < X) ⊆ (range (⌊X⌋₊ + 1)).filter Nat.Prime := by
    intro q hq
    rw [mem_filter] at hq ⊢
    refine ⟨mem_range.2 (Nat.lt_succ_of_le (Nat.le_floor hq.2.le)), hQ q hq.1⟩
  refine le_trans (sum_le_sum_of_subset_of_nonneg hsub fun q _ _ => Real.log_natCast_nonneg q) ?_
  refine le_trans h ?_
  rw [mul_comm (Real.log 4)]
  exact mul_le_mul_of_nonneg_right (Nat.floor_le hX) (Real.log_nonneg (show (1:ℝ) ≤ 4 by norm_num))

/-- `∑_{T ∈ 𝒟} h(T) log d(T) ≤ 3 log 4 · Y · ∑_{T ∈ 𝒟} h(T)/d(T)`. -/
theorem sum_hf_log_le (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime) {Y : ℝ} (hY : 0 ≤ Y) :
    ∑ T ∈ Dset Q Y, hf T * Real.log (dS T) ≤
      3 * Real.log 4 * Y * ∑ T ∈ Dset Q Y, hf T / dS T := by
  classical
  set D := Dset Q Y
  have hDsub : ∀ S ∈ D, S ⊆ Q := fun S hS => mem_powerset.1 (mem_filter.1 hS).1
  have hDprime : ∀ S ∈ D, ∀ q ∈ S, q.Prime := fun S hS q hq => hQ q (hDsub S hS hq)
  have hlog : ∀ T ∈ D, Real.log (dS T) = ∑ q ∈ T, Real.log q := by
    intro T hT
    unfold dS
    rw [Real.log_prod]
    intro q hq; exact_mod_cast (hDprime T hT q hq).ne_zero
  have step1 : ∑ T ∈ D, hf T * Real.log (dS T) =
      ∑ q ∈ Q, Real.log q * ∑ T ∈ D.filter (q ∈ ·), hf T := by
    have : ∀ T ∈ D, hf T * Real.log (dS T) =
        ∑ q ∈ Q, if q ∈ T then Real.log q * hf T else 0 := by
      intro T hT
      rw [hlog T hT, mul_sum, ← sum_filter]
      have : Q.filter (· ∈ T) = T := by
        ext q; simp only [mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨hDsub T hT h, h⟩⟩
      rw [this]; apply sum_congr rfl; intro q _; ring
    rw [sum_congr rfl this, sum_comm]
    apply sum_congr rfl; intro q _
    rw [mul_sum, sum_filter]
  rw [step1]
  -- for each q, erase q
  have step2 : ∀ q ∈ Q, ∑ T ∈ D.filter (q ∈ ·), hf T ≤
      ((q : ℝ) + 1) / ((q : ℝ) - 1) *
        ∑ T ∈ D.filter (fun T => (q : ℝ) * dS T < Y), hf T := by
    intro q hq
    have hq1 : (1 : ℝ) < q := by exact_mod_cast (hQ q hq).one_lt
    have hfac : ∀ T ∈ D.filter (q ∈ ·), hf T = ((q : ℝ) + 1) / ((q : ℝ) - 1) * hf (T.erase q) := by
      intro T hT
      unfold hf
      rw [← mul_prod_erase _ _ (mem_filter.1 hT).2]
    rw [sum_congr rfl hfac, ← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by apply div_nonneg <;> linarith)
    rw [← sum_image (g := fun T : Finset ℕ => T.erase q) (f := hf)]
    · apply sum_le_sum_of_subset_of_nonneg
      · intro V hV
        obtain ⟨T, hT, rfl⟩ := mem_image.1 hV
        obtain ⟨hTD, hqT⟩ := mem_filter.1 hT
        rw [mem_filter]
        refine ⟨mem_Dset_of_subset hQ hTD (erase_subset _ _), ?_⟩
        have : dS T = q * dS (T.erase q) := by unfold dS; rw [mul_prod_erase _ _ hqT]
        rw [← this]; exact (mem_filter.1 hTD).2
      · intro V hV _
        exact hf_nonneg fun p hp => hDprime V (mem_filter.1 hV).1 p hp
    · intro T1 h1 T2 h2 heq
      simp only at heq
      rw [← insert_erase (mem_filter.1 h1).2, ← insert_erase (mem_filter.1 h2).2, heq]
  have step3 : ∑ q ∈ Q, Real.log q * ∑ T ∈ D.filter (q ∈ ·), hf T ≤
      ∑ q ∈ Q, Real.log q * (3 * ∑ T ∈ D.filter (fun T => (q : ℝ) * dS T < Y), hf T) := by
    apply sum_le_sum; intro q hq
    apply mul_le_mul_of_nonneg_left _ (Real.log_natCast_nonneg q)
    refine le_trans (step2 q hq) ?_
    apply mul_le_mul_of_nonneg_right
    · have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast (hQ q hq).two_le
      rw [div_le_iff₀ (by linarith)]; linarith
    · apply sum_nonneg; intro T hT
      exact hf_nonneg fun p hp => hDprime T (mem_filter.1 hT).1 p hp
  refine le_trans step3 ?_
  have step4 : ∑ q ∈ Q, Real.log q * (3 * ∑ T ∈ D.filter (fun T => (q : ℝ) * dS T < Y), hf T) =
      3 * ∑ T ∈ D, hf T * ∑ q ∈ Q.filter (fun q : ℕ => (q : ℝ) < Y / dS T), Real.log q := by
    rw [mul_sum]
    simp only [mul_sum, sum_filter]
    rw [sum_comm]
    apply sum_congr rfl; intro T hT
    apply sum_congr rfl; intro q _
    have hd := dS_pos (hDprime T hT)
    have : ((q : ℝ) * dS T < Y) ↔ ((q : ℝ) < Y / dS T) := by rw [lt_div_iff₀ hd]
    by_cases h : (q : ℝ) * dS T < Y
    · simp only [h, this.1 h, ↓reduceIte]; ring
    · have h' : ¬ (q : ℝ) < Y / dS T := fun h' => h (this.2 h')
      simp only [h, h', ↓reduceIte, mul_zero]
  rw [step4, mul_sum, mul_sum]
  apply sum_le_sum; intro T hT
  have hd := dS_pos (hDprime T hT)
  have hh := hf_nonneg (hDprime T hT)
  have := sum_log_lt_le Q hQ (div_nonneg hY hd.le)
  have e : 3 * Real.log 4 * Y * (hf T / dS T) = 3 * (hf T * (Real.log 4 * (Y / dS T))) := by
    field_simp
  rw [e]
  have h4 : 0 ≤ hf T := hh
  nlinarith

/-- **Estimate (6)**: `∑ |λ_S| ≤ 30 Y / log Y` for `Y ≥ 2`. -/
theorem sum_abs_lam_le (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime) {Y : ℝ} (hY : 2 ≤ Y) :
    ∑ S ∈ Dset Q Y, |lam Q Y S| ≤ 30 * Y / Real.log Y := by
  classical
  set D := Dset Q Y
  set G := Gsum Q Y
  have hG := one_le_Gsum Q hQ (by linarith : (1 : ℝ) < Y)
  have hDsub : ∀ S ∈ D, S ⊆ Q := fun S hS => mem_powerset.1 (mem_filter.1 hS).1
  have hDprime : ∀ S ∈ D, ∀ q ∈ S, q.Prime := fun S hS q hq => hQ q (hDsub S hS hq)
  have hlY : 0 < Real.log Y := Real.log_pos (by linarith)
  -- |λ_S| = d(S)/G ∑_{T ⊇ S} 1/φ(T)
  have habs : ∀ S ∈ D, |lam Q Y S| = dS S / G * ∑ T ∈ D.filter (S ⊆ ·), 1 / phiS T := by
    intro S hS
    unfold lam
    rw [abs_mul, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    rw [abs_of_pos (dS_pos (hDprime S hS)), abs_of_pos (by linarith : (0:ℝ) < Gsum Q Y)]
    rw [abs_of_nonneg]
    apply sum_nonneg; intro T hT
    exact (one_div_pos.2 (phiS_pos (hDprime T (mem_filter.1 hT).1))).le
  rw [sum_congr rfl habs]
  have hswap : ∑ S ∈ D, dS S / G * ∑ T ∈ D.filter (S ⊆ ·), 1 / phiS T =
      1 / G * ∑ T ∈ D, hf T := by
    have h1 : ∑ S ∈ D, dS S / G * ∑ T ∈ D.filter (S ⊆ ·), 1 / phiS T =
        1 / G * ∑ T ∈ D, 1 / phiS T * ∑ S ∈ D.filter (· ⊆ T), dS S := by
      rw [mul_sum]
      simp only [mul_sum, sum_filter]
      rw [sum_comm]
      apply sum_congr rfl; intro T _
      apply sum_congr rfl; intro S _
      by_cases h : S ⊆ T
      · simp only [h, ↓reduceIte]; ring
      · simp only [h, ↓reduceIte, mul_zero]
    rw [h1]
    congr 1
    apply sum_congr rfl; intro T hT
    have hfilt : D.filter (· ⊆ T) = T.powerset := by
      ext S; simp only [mem_filter, mem_powerset]
      exact ⟨fun h => h.2, fun h => ⟨mem_Dset_of_subset hQ hT h, h⟩⟩
    rw [hfilt]
    have hsum : ∑ S ∈ T.powerset, dS S = ∏ q ∈ T, ((q : ℝ) + 1) := by
      have := prod_add (fun q : ℕ => (q : ℝ)) (fun _ => (1 : ℝ)) T
      simp only [prod_const_one, mul_one] at this
      rw [this]; rfl
    rw [hsum]
    unfold hf phiS
    rw [prod_div_distrib]; ring
  rw [hswap]
  -- pointwise split
  have hpt : ∀ T ∈ D, hf T ≤ Real.sqrt Y * (hf T / dS T) +
      2 / Real.log Y * (hf T * Real.log (dS T)) := by
    intro T hT
    have hd := dS_pos (hDprime T hT)
    have hh := hf_nonneg (hDprime T hT)
    have hd1 : 1 ≤ dS T := by
      unfold dS; exact one_le_prod₀ fun q hq => by exact_mod_cast (hDprime T hT q hq).one_lt.le
    have hld : 0 ≤ Real.log (dS T) := Real.log_nonneg hd1
    have hsq : 0 ≤ Real.sqrt Y := Real.sqrt_nonneg Y
    by_cases h : dS T ≤ Real.sqrt Y
    · have : hf T ≤ Real.sqrt Y * (hf T / dS T) := by
        rw [mul_div_assoc', le_div_iff₀ hd]; nlinarith
      have : 0 ≤ 2 / Real.log Y * (hf T * Real.log (dS T)) := by positivity
      linarith
    · push Not at h
      have hl : Real.log Y / 2 ≤ Real.log (dS T) := by
        have := Real.log_le_log (Real.sqrt_pos.2 (by linarith)) h.le
        rw [Real.log_sqrt (by linarith)] at this; exact this
      have : hf T ≤ 2 / Real.log Y * (hf T * Real.log (dS T)) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hlY]; nlinarith
      have : 0 ≤ Real.sqrt Y * (hf T / dS T) := by positivity
      linarith
  have hsum := sum_le_sum hpt
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at hsum
  have h1 := sum_hf_div_le Q hQ Y
  have h2 := sum_hf_log_le Q hQ (by linarith : (0 : ℝ) ≤ Y)
  have hS0 : 0 ≤ ∑ T ∈ D, hf T / dS T := sum_nonneg fun T hT =>
    div_nonneg (hf_nonneg (hDprime T hT)) (dS_pos (hDprime T hT)).le
  have hsqY : Real.sqrt Y ≤ 2 * Y / Real.log Y := by
    have hs := Real.sqrt_pos.2 (by linarith : (0 : ℝ) < Y)
    have := Real.log_le_sub_one_of_pos hs
    rw [Real.log_sqrt (by linarith)] at this
    rw [le_div_iff₀ hlY]
    have hY' : Real.sqrt Y * Real.sqrt Y = Y := Real.mul_self_sqrt (by linarith)
    nlinarith
  have hlog4 : Real.log 4 < 1.3863 := by
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    rw [this]; have := Real.log_two_lt_d9; linarith
  have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  -- combine
  have hfinal : ∑ T ∈ D, hf T ≤ (2 * Y / Real.log Y + 2 / Real.log Y * (3 * Real.log 4 * Y)) *
      (Real.exp 1 * G) := by
    have hA : 0 ≤ 2 / Real.log Y * (3 * Real.log 4 * Y) := by
      have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
      positivity
    calc ∑ T ∈ D, hf T ≤ Real.sqrt Y * ∑ T ∈ D, hf T / dS T +
          2 / Real.log Y * ∑ T ∈ D, hf T * Real.log (dS T) := hsum
      _ ≤ 2 * Y / Real.log Y * ∑ T ∈ D, hf T / dS T +
          2 / Real.log Y * (3 * Real.log 4 * Y * ∑ T ∈ D, hf T / dS T) := by
          gcongr
      _ = (2 * Y / Real.log Y + 2 / Real.log Y * (3 * Real.log 4 * Y)) *
          ∑ T ∈ D, hf T / dS T := by ring
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left h1
          have : 0 ≤ 2 * Y / Real.log Y := by positivity
          linarith
  have hGpos : 0 < G := by linarith
  rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ hGpos hlY]
  have e2 : (2 * Y / Real.log Y + 2 / Real.log Y * (3 * Real.log 4 * Y)) * (Real.exp 1 * G) *
      Real.log Y = (2 + 6 * Real.log 4) * Real.exp 1 * Y * G := by
    field_simp; ring
  have : (∑ T ∈ D, hf T) * Real.log Y ≤ (2 + 6 * Real.log 4) * Real.exp 1 * Y * G := by
    rw [← e2]; exact mul_le_mul_of_nonneg_right hfinal hlY.le
  have hYG : 0 ≤ Y * G := by positivity
  have hl4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hk : (2 + 6 * Real.log 4) * Real.exp 1 ≤ 30 := by nlinarith [Real.exp_pos 1]
  nlinarith

/-- **The Selberg upper bound** in a progression modulo a prime `p`, sieving by arbitrary classes
modulo the primes of `Q`, at level `Y ≥ 2`. -/
theorem selberg_bound (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime) {p : ℕ} (hp : p.Prime)
    (hpQ : p ∉ Q) {Y : ℝ} (hY : 2 ≤ Y) (a : ℤ) (N : ℕ) (c : ℤ) (r : ℕ → ℤ) :
    (((Ioc a (a + N)).filter
        (fun n => n ≡ c [ZMOD p] ∧ ∀ q ∈ Q, ¬ n ≡ r q [ZMOD q])).card : ℝ) ≤
      (N / p) / Gsum Q Y + 900 * Y ^ 2 / Real.log Y ^ 2 := by
  have hY1 : (1 : ℝ) < Y := by linarith
  have h := selberg_majorant Q hQ hp hpQ (Dset Q Y)
    (fun S hS => mem_powerset.1 (mem_filter.1 hS).1) (empty_mem_Dset Q hY1) (lam Q Y)
    (lam_empty Q hQ hY1) a N c r
  rw [form_eq Q hQ hY1] at h
  refine le_trans h ?_
  have hn := sum_abs_lam_le Q hQ hY
  have h0 : 0 ≤ ∑ S ∈ Dset Q Y, |lam Q Y S| := sum_nonneg fun S _ => abs_nonneg _
  have hsq : (∑ S ∈ Dset Q Y, |lam Q Y S|) ^ 2 ≤ (30 * Y / Real.log Y) ^ 2 :=
    pow_le_pow_left₀ h0 hn 2
  have e : (30 * Y / Real.log Y) ^ 2 = 900 * Y ^ 2 / Real.log Y ^ 2 := by ring
  rw [mul_one_div]
  linarith

end ErdosRuzsaPrimeCovers
