import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Hall–Tenenbaum minimum: sums over independent Poisson variables

`poissonMean Λ G` is the expectation of `G (Z)` for independent Poisson variables `Z i` of means
`Λ i`, written as a sum over all vectors of natural numbers. This file contains the total mass,
summability and truncation for functions of at most exponential growth, and upper and lower
bounds for the point masses of one Poisson variable.
-/

namespace HallTenenbaumMinimum

open Finset

/-- The Poisson mass function. -/
noncomputable def pmass (L : ℝ) (n : ℕ) : ℝ := Real.exp (-L) * L ^ n / n.factorial

theorem pmass_nonneg {L : ℝ} (hL : 0 ≤ L) (n : ℕ) : 0 ≤ pmass L n := by
  unfold pmass; positivity

theorem hasSum_exp_series (x : ℝ) : HasSum (fun n : ℕ => x ^ n / n.factorial) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp x

theorem hasSum_pmass (L : ℝ) : HasSum (pmass L) 1 := by
  have h := (hasSum_exp_series L).mul_left (Real.exp (-L))
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
  exact h.congr_fun (fun n => by unfold pmass; ring)

theorem sum_pmass_le {L : ℝ} (hL : 0 ≤ L) (S : Finset ℕ) : ∑ n ∈ S, pmass L n ≤ 1 :=
  sum_le_hasSum S (fun n _ => pmass_nonneg hL n) (hasSum_pmass L)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The expectation of `G` at a vector of independent Poisson variables of means `Λ i`. -/
noncomputable def poissonMean (Λ : ι → ℝ) (G : (ι → ℕ) → ℝ) : ℝ :=
  ∑' m : ι → ℕ, (∏ i, pmass (Λ i) (m i)) * G m

theorem subset_box (S : Finset (ι → ℕ)) :
    ∃ N : ℕ, S ⊆ Fintype.piFinset (fun _ : ι => range N) := by
  refine ⟨S.sup (fun m => univ.sup m) + 1, fun m hm => ?_⟩
  rw [Fintype.mem_piFinset]
  intro i
  have h1 : m i ≤ univ.sup m := le_sup (f := m) (mem_univ i)
  have h2 : univ.sup m ≤ S.sup (fun m => univ.sup m) := le_sup (f := fun m => univ.sup m) hm
  exact mem_range.2 (by omega)

theorem sum_box_prod (t : ι → Finset ℕ) (g : ι → ℕ → ℝ) :
    ∑ m ∈ Fintype.piFinset t, ∏ i, g i (m i) = ∏ i, ∑ n ∈ t i, g i n :=
  (prod_univ_sum t g).symm

/-- Product functions of a vector sum to the product of the sums. -/
theorem hasSum_pi {g : ι → ℕ → ℝ} (hg : ∀ i n, 0 ≤ g i n) {S : ι → ℝ}
    (hS : ∀ i, HasSum (g i) (S i)) :
    HasSum (fun m : ι → ℕ => ∏ i, g i (m i)) (∏ i, S i) := by
  have hnn : ∀ m : ι → ℕ, 0 ≤ ∏ i, g i (m i) := fun m => prod_nonneg fun i _ => hg i _
  have hup : ∀ T : Finset (ι → ℕ), ∑ m ∈ T, ∏ i, g i (m i) ≤ ∏ i, S i := by
    intro T
    obtain ⟨N, hN⟩ := subset_box T
    calc _ ≤ ∑ m ∈ Fintype.piFinset (fun _ : ι => range N), ∏ i, g i (m i) :=
          sum_le_sum_of_subset_of_nonneg hN (fun m _ _ => hnn m)
      _ = ∏ i, ∑ n ∈ range N, g i n := sum_box_prod _ _
      _ ≤ _ := prod_le_prod₀ (fun i _ => sum_nonneg fun n _ => hg i n)
          (fun i _ => sum_le_hasSum _ (fun n _ => hg i n) (hS i))
  have hsum := summable_of_sum_le hnn hup
  have hle : ∑' m : ι → ℕ, ∏ i, g i (m i) ≤ ∏ i, S i := hsum.tsum_le_of_sum_le hup
  have hge : ∏ i, S i ≤ ∑' m : ι → ℕ, ∏ i, g i (m i) := by
    have hlim : Filter.Tendsto (fun N => ∏ i, ∑ n ∈ range N, g i n) Filter.atTop
        (nhds (∏ i, S i)) := tendsto_finsetProd _ fun i _ => (hS i).tendsto_sum_nat
    apply le_of_tendsto' hlim
    intro N
    rw [← sum_box_prod]
    exact hsum.sum_le_tsum _ (fun m _ => hnn m)
  rw [← le_antisymm hle hge]
  exact hsum.hasSum

/-- `G` is at least `G 0` and at most `A G(0) exp (C ∑ m i)`. -/
structure Growth (G : (ι → ℕ) → ℝ) (A C : ℝ) : Prop where
  zero_nonneg : 0 ≤ G 0
  ge : ∀ m, G 0 ≤ G m
  le : ∀ m, G m ≤ A * G 0 * Real.exp (C * ∑ i, (m i : ℝ))

theorem hasSum_weight_exp {μ : ℝ} (hμ : 0 ≤ μ) (C : ℝ) :
    HasSum (fun m : ι → ℕ => (∏ i, μ ^ m i / (m i).factorial) *
      Real.exp (C * ∑ i, (m i : ℝ)))
      (Real.exp (Fintype.card ι * (μ * Real.exp C))) := by
  have h := hasSum_pi (ι := ι) (g := fun _ n => (μ * Real.exp C) ^ n / n.factorial)
    (fun _ _ => by positivity) (fun _ => hasSum_exp_series (μ * Real.exp C))
  rw [prod_const, card_univ, ← Real.exp_nat_mul] at h
  refine h.congr_fun fun m => ?_
  rw [mul_sum, Real.exp_sum, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rw [mul_pow, ← Real.exp_nat_mul, mul_comm ((m i : ℕ) : ℝ)]; ring

omit [DecidableEq ι] in
theorem prod_pmass_const (L : ℝ) (m : ι → ℕ) :
    ∏ i, pmass L (m i) = Real.exp (-(Fintype.card ι * L)) * ∏ i, L ^ m i / (m i).factorial := by
  unfold pmass
  simp_rw [mul_div_assoc]
  rw [prod_mul_distrib, prod_const, card_univ, ← Real.exp_nat_mul]
  congr 2; ring

omit [DecidableEq ι] in
theorem Growth.nonneg {G : (ι → ℕ) → ℝ} {A C : ℝ} (h : Growth G A C) (m : ι → ℕ) : 0 ≤ G m :=
  h.zero_nonneg.trans (h.ge m)

theorem Growth.summable {G : (ι → ℕ) → ℝ} {A C : ℝ} (h : Growth G A C) {μ : ℝ} (hμ : 0 ≤ μ) :
    Summable (fun m : ι → ℕ => (∏ i, μ ^ m i / (m i).factorial) * G m) := by
  refine Summable.of_nonneg_of_le (fun m => mul_nonneg (by positivity) (h.nonneg m)) (fun m => ?_)
    ((hasSum_weight_exp (ι := ι) hμ C).summable.mul_left (A * G 0))
  calc _ ≤ (∏ i, μ ^ m i / (m i).factorial) * (A * G 0 * Real.exp (C * ∑ i, (m i : ℝ))) := by
        have := h.le m
        gcongr
    _ = _ := by ring

omit [DecidableEq ι] in
theorem poissonMean_const (L : ℝ) (G : (ι → ℕ) → ℝ) :
    poissonMean (fun _ => L) G = Real.exp (-(Fintype.card ι * L)) *
      ∑' m : ι → ℕ, (∏ i, L ^ m i / (m i).factorial) * G m := by
  unfold poissonMean
  rw [← tsum_mul_left]
  exact tsum_congr fun m => by rw [prod_pmass_const, mul_assoc]

theorem Growth.zero_le_mean {G : (ι → ℕ) → ℝ} {A C : ℝ} (h : Growth G A C) {L : ℝ} (hL : 0 ≤ L) :
    G 0 ≤ poissonMean (fun _ => L) G := by
  have h1 : HasSum (fun m : ι → ℕ => ∏ i, pmass L (m i)) 1 := by
    have := hasSum_pi (ι := ι) (fun _ => pmass_nonneg hL) (fun _ => hasSum_pmass L)
    simpa using this
  have h2 := (h.summable hL).mul_left (Real.exp (-(Fintype.card ι * L)))
  have h3 : Summable (fun m : ι → ℕ => (∏ i, pmass L (m i)) * G m) :=
    h2.congr fun m => by rw [prod_pmass_const, mul_assoc]
  have h4 := (h1.mul_right (G 0))
  rw [one_mul] at h4
  rw [← h4.tsum_eq]
  exact h4.summable.tsum_le_tsum (fun m => mul_le_mul_of_nonneg_left (h.ge m)
    (prod_nonneg fun i _ => pmass_nonneg hL _)) h3

/-- The part of the sum with `∑ m i > T`. -/
theorem Growth.tail_le {G : (ι → ℕ) → ℝ} {A C : ℝ} (h : Growth G A C) {μ : ℝ} (hμ : 0 ≤ μ)
    (T : ℝ) (S : Finset (ι → ℕ)) (hS : ∀ m ∈ S, T < ∑ i, (m i : ℝ)) :
    ∑ m ∈ S, (∏ i, μ ^ m i / (m i).factorial) * G m ≤
      A * G 0 * (Real.exp (-T) * Real.exp (Fintype.card ι * (μ * Real.exp (C + 1)))) := by
  have h0 := hasSum_weight_exp (ι := ι) hμ (C + 1)
  have hA : 0 ≤ A * G 0 := by
    have := (h.zero_nonneg.trans (h.le 0)); simpa using this
  calc _ ≤ ∑ m ∈ S, A * G 0 * Real.exp (-T) * ((∏ i, μ ^ m i / (m i).factorial) *
        Real.exp ((C + 1) * ∑ i, (m i : ℝ))) := by
        apply sum_le_sum
        intro m hm
        have h1 : Real.exp (C * ∑ i, (m i : ℝ)) ≤
            Real.exp (-T) * Real.exp ((C + 1) * ∑ i, (m i : ℝ)) := by
          rw [← Real.exp_add]
          apply Real.exp_le_exp.2
          have := hS m hm
          linarith
        have h2 : 0 ≤ ∏ i, μ ^ m i / (m i).factorial := by positivity
        calc _ ≤ (∏ i, μ ^ m i / (m i).factorial) *
              (A * G 0 * (Real.exp (-T) * Real.exp ((C + 1) * ∑ i, (m i : ℝ)))) :=
              mul_le_mul_of_nonneg_left ((h.le m).trans (mul_le_mul_of_nonneg_left h1 hA)) h2
          _ = _ := by ring
    _ ≤ A * G 0 * Real.exp (-T) * Real.exp (Fintype.card ι * (μ * Real.exp (C + 1))) := by
        rw [← mul_sum]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact sum_le_hasSum S (fun m _ => by positivity) h0
    _ = _ := by ring

/-- Raising the common mean by a bounded amount costs a bounded factor. -/
theorem Growth.shift {A C : ℝ} (hA : 0 ≤ A) (c : ℝ) (hc : 0 ≤ c) : ∃ K : ℝ, 0 < K ∧
    ∀ G : (ι → ℕ) → ℝ, Growth G A C → ∀ L : ℝ, 1 ≤ L → ∀ μ : ℝ, 0 ≤ μ → μ ≤ L + c →
    Real.exp (-(Fintype.card ι * L)) * ∑' m : ι → ℕ, (∏ i, μ ^ m i / (m i).factorial) * G m ≤
      K * poissonMean (fun _ => L) G := by
  set k : ℝ := ((Fintype.card ι : ℕ) : ℝ) with hkdef
  have hk : 0 ≤ k := by positivity
  set T : ℝ := k * Real.exp (C + 1) with hT
  have hT0 : 0 ≤ T := by positivity
  refine ⟨Real.exp (c * T) + A * Real.exp (k * (c * Real.exp (C + 1))), by positivity,
    fun G h L hL μ hμ hμL => ?_⟩
  have hL0 : 0 < L := by linarith
  have hEp := h.zero_le_mean hL0.le
  have hsL := h.summable hL0.le
  have hsum := h.summable hμ
  have key : ∑' m : ι → ℕ, (∏ i, μ ^ m i / (m i).factorial) * G m ≤
      Real.exp (c * T) * (∑' m : ι → ℕ, (∏ i, L ^ m i / (m i).factorial) * G m) +
      A * G 0 * (Real.exp (-(T * L)) * Real.exp (k * ((L + c) * Real.exp (C + 1)))) := by
    apply hsum.tsum_le_of_sum_le
    intro S
    rw [← sum_filter_not_add_sum_filter S (fun m => T * L < ∑ i, (m i : ℝ))]
    apply add_le_add
    · rw [← tsum_mul_left]
      refine le_trans (sum_le_sum fun m hm => ?_)
        ((hsL.mul_left (Real.exp (c * T))).sum_le_tsum _
          (fun m _ => mul_nonneg (Real.exp_pos _).le (mul_nonneg (by positivity) (h.nonneg m))))
      have hm' : ∑ i, (m i : ℝ) ≤ T * L := not_lt.1 (mem_filter.1 hm).2
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (h.nonneg m)
      have h1 : μ ≤ L * Real.exp (c / L) := by
        have := Real.add_one_le_exp (c / L)
        calc μ ≤ L * (c / L + 1) := by rw [mul_add, mul_div_cancel₀ _ hL0.ne']; linarith
          _ ≤ _ := by gcongr
      calc ∏ i, μ ^ m i / (m i).factorial
          ≤ ∏ i, (L * Real.exp (c / L)) ^ m i / (m i).factorial := by
            apply prod_le_prod₀ (fun i _ => by positivity)
            intro i _
            gcongr
        _ = Real.exp (c / L * ∑ i, (m i : ℝ)) * ∏ i, L ^ m i / (m i).factorial := by
            rw [mul_sum, Real.exp_sum, ← prod_mul_distrib]
            apply prod_congr rfl
            intro i _
            rw [mul_pow, ← Real.exp_nat_mul, mul_comm ((m i : ℕ) : ℝ)]; ring
        _ ≤ _ := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            apply Real.exp_le_exp.2
            calc c / L * ∑ i, (m i : ℝ) ≤ c / L * (T * L) := by gcongr
              _ = c * T := by field_simp
    · refine (h.tail_le hμ (T * L) _ (fun m hm => (mem_filter.1 hm).2)).trans ?_
      have hA' : 0 ≤ A * G 0 := mul_nonneg hA h.zero_nonneg
      gcongr
  have e1 : Real.exp (-(k * L)) * (Real.exp (-(T * L)) *
      Real.exp (k * ((L + c) * Real.exp (C + 1)))) ≤ Real.exp (k * (c * Real.exp (C + 1))) := by
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.2
    have : 0 ≤ k * L := by positivity
    rw [hT]; nlinarith
  calc _ ≤ Real.exp (-(k * L)) * (Real.exp (c * T) *
        (∑' m : ι → ℕ, (∏ i, L ^ m i / (m i).factorial) * G m) +
        A * G 0 * (Real.exp (-(T * L)) * Real.exp (k * ((L + c) * Real.exp (C + 1))))) := by
        gcongr
    _ = Real.exp (c * T) * poissonMean (fun _ => L) G + A * (Real.exp (-(k * L)) *
        (Real.exp (-(T * L)) * Real.exp (k * ((L + c) * Real.exp (C + 1))))) * G 0 := by
        rw [poissonMean_const]; ring
    _ ≤ Real.exp (c * T) * poissonMean (fun _ => L) G +
        A * Real.exp (k * (c * Real.exp (C + 1))) * poissonMean (fun _ => L) G := by
        have hG0 := h.zero_nonneg
        gcongr
    _ = _ := by ring

/-- At least half of the expectation comes from vectors with `∑ m i ≤ T L`. -/
theorem Growth.half {A C : ℝ} (hA : 0 ≤ A) : ∃ T L₀ : ℝ, 0 ≤ T ∧ 1 ≤ L₀ ∧
    ∀ G : (ι → ℕ) → ℝ, Growth G A C → ∀ L : ℝ, L₀ ≤ L → ∃ S : Finset (ι → ℕ),
    (∀ m ∈ S, ∑ i, (m i : ℝ) ≤ T * L) ∧ poissonMean (fun _ => L) G / 4 ≤
      Real.exp (-(Fintype.card ι * L)) * ∑ m ∈ S, (∏ i, L ^ m i / (m i).factorial) * G m := by
  set k : ℝ := ((Fintype.card ι : ℕ) : ℝ) with hkdef
  have hk : 0 ≤ k := by positivity
  set T : ℝ := k * Real.exp (C + 1) + 1 with hT
  refine ⟨T, 1 + 2 * A, by positivity, by linarith, fun G h L hL => ?_⟩
  have hL0 : 0 < L := by linarith
  have hEp := h.zero_le_mean hL0.le
  have hsL := h.summable hL0.le
  set f := fun m : ι → ℕ => (∏ i, L ^ m i / (m i).factorial) * G m with hf
  have hf0 : ∀ m, 0 ≤ f m := fun m => mul_nonneg (by positivity) (h.nonneg m)
  set F₀ := ∑' m, f m
  have hE : poissonMean (fun _ => L) G = Real.exp (-(k * L)) * F₀ := poissonMean_const L G
  rcases (tsum_nonneg hf0).eq_or_lt with h0 | hpos
  · refine ⟨∅, by simp, ?_⟩
    rw [hE, show F₀ = 0 from h0.symm]; simp
  obtain ⟨S, hS⟩ := ((hsL.hasSum.eventually (lt_mem_nhds (show F₀ * (3 / 4) < F₀ by
    linarith [show 0 < F₀ from hpos]))).exists)
  refine ⟨S.filter (fun m => ¬ T * L < ∑ i, (m i : ℝ)),
    fun m hm => not_lt.1 (mem_filter.1 hm).2, ?_⟩
  have h1 := h.tail_le hL0.le (T * L) (S.filter (fun m => T * L < ∑ i, (m i : ℝ)))
    (fun m hm => (mem_filter.1 hm).2)
  have h2 : Real.exp (-(k * L)) * (A * G 0 * (Real.exp (-(T * L)) *
      Real.exp (k * (L * Real.exp (C + 1))))) ≤ G 0 / 2 := by
    have e : Real.exp (-(T * L)) * Real.exp (k * (L * Real.exp (C + 1))) = Real.exp (-L) := by
      rw [← Real.exp_add]; congr 1; rw [hT]; ring
    have e2 : Real.exp (-(k * L)) ≤ 1 := by
      rw [Real.exp_le_one_iff]; have : 0 ≤ k * L := by positivity
      linarith
    have e3 : A * Real.exp (-L) ≤ 1 / 2 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      linarith [Real.add_one_le_exp L]
    have hG0 := h.zero_nonneg
    rw [e]
    calc _ ≤ 1 * (A * G 0 * Real.exp (-L)) := by gcongr
      _ = (A * Real.exp (-L)) * G 0 := by ring
      _ ≤ 1 / 2 * G 0 := by gcongr
      _ = _ := by ring
  have h3 := sum_filter_not_add_sum_filter S (fun m => T * L < ∑ i, (m i : ℝ)) f
  have h4 : Real.exp (-(k * L)) * (F₀ * (3 / 4)) ≤ Real.exp (-(k * L)) * ∑ m ∈ S, f m := by
    have := hS.le; gcongr
  have h5 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-(k * L))).le
  rw [← h3, mul_add] at h4
  have h6 : Real.exp (-(k * L)) * (F₀ * (3 / 4)) = poissonMean (fun _ => L) G * (3 / 4) := by
    rw [hE]; ring
  change _ ≤ Real.exp (-(k * L)) * ∑ m ∈ S.filter (fun m => ¬ T * L < ∑ i, (m i : ℝ)), f m
  linarith

/-! ## Point masses -/

theorem pmass_le_succ {L : ℝ} {n : ℕ} (h : (n : ℝ) + 1 ≤ L) : pmass L n ≤ pmass L (n + 1) := by
  have hL : 0 ≤ L := by have : (0 : ℝ) ≤ n := by positivity
                        linarith
  unfold pmass
  rw [pow_succ, Nat.factorial_succ]
  push_cast
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have : 0 ≤ Real.exp (-L) * L ^ n * n.factorial := by positivity
  nlinarith

theorem pmass_le_of_pos {L : ℝ} (hL : 0 < L) {n : ℕ} (hn : 0 < n) :
    pmass L n ≤ 1 / √n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := Stirling.le_factorial_stirling n
  have h2 : √(n : ℝ) ≤ √(2 * Real.pi * n) := by
    apply Real.sqrt_le_sqrt; nlinarith [Real.two_le_pi]
  have h3 : √(n : ℝ) * (n / Real.exp 1) ^ n ≤ n.factorial := by
    refine le_trans ?_ h1; gcongr
  have h4 : L ^ n * Real.exp (-L) ≤ (n / Real.exp 1) ^ n := by
    have h5 : L / n ≤ Real.exp (L / n - 1) := by linarith [Real.add_one_le_exp (L / n - 1)]
    have h6 : (L / n) ^ n ≤ Real.exp (L - n) := by
      calc (L / n) ^ n ≤ Real.exp (L / n - 1) ^ n := by gcongr
        _ = _ := by rw [← Real.exp_nat_mul]; congr 1; field_simp
    calc L ^ n * Real.exp (-L) = (L / n) ^ n * (n : ℝ) ^ n * Real.exp (-L) := by
          rw [← mul_pow, div_mul_cancel₀ _ hn'.ne']
      _ ≤ Real.exp (L - n) * (n : ℝ) ^ n * Real.exp (-L) := by gcongr
      _ = (n : ℝ) ^ n * (Real.exp (L - n) * Real.exp (-L)) := by ring
      _ = (n / Real.exp 1) ^ n := by
          rw [← Real.exp_add, div_pow, ← Real.exp_nat_mul, div_eq_mul_inv, ← Real.exp_neg]
          congr 2; ring
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
  unfold pmass
  rw [div_le_div_iff₀ (by positivity) hs]
  calc _ = √(n : ℝ) * (L ^ n * Real.exp (-L)) := by ring
    _ ≤ √(n : ℝ) * (n / Real.exp 1) ^ n := by gcongr
    _ ≤ _ := by linarith

/-- Every point mass of a Poisson variable of mean `L ≥ 1` is at most `2 / √L`. -/
theorem pmass_le {L : ℝ} (hL : 1 ≤ L) (n : ℕ) : pmass L n ≤ 2 / √L := by
  have hbig : ∀ n : ℕ, L / 2 ≤ n → pmass L n ≤ 2 / √L := by
    intro n hn
    have hn0 : 0 < n := by
      have : (0 : ℝ) < n := by linarith
      exact_mod_cast this
    refine (pmass_le_of_pos (by linarith) hn0).trans ?_
    have h1 : √L ≤ 2 * √(n : ℝ) := by
      rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (by positivity)]; linarith
    have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn0)
    rw [div_le_div_iff₀ hs (Real.sqrt_pos.2 (by linarith))]; linarith
  have hf : L / 2 ≤ (⌊L⌋₊ : ℝ) := by
    have h1 : (1 : ℝ) ≤ (⌊L⌋₊ : ℝ) := by
      exact_mod_cast Nat.le_floor (by exact_mod_cast hL)
    linarith [Nat.lt_floor_add_one L]
  rcases le_total ⌊L⌋₊ n with h | h
  · exact hbig n (hf.trans (by exact_mod_cast h))
  · have hmono : ∀ d ≤ ⌊L⌋₊, pmass L (⌊L⌋₊ - d) ≤ pmass L ⌊L⌋₊ := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hd
        have h1 := ih (by omega)
        have h2 : ⌊L⌋₊ - d = (⌊L⌋₊ - (d + 1)) + 1 := by omega
        rw [h2] at h1
        refine (pmass_le_succ ?_).trans h1
        have h3 : ((⌊L⌋₊ - (d + 1) : ℕ) : ℝ) + 1 ≤ (⌊L⌋₊ : ℝ) := by
          exact_mod_cast (by omega : ⌊L⌋₊ - (d + 1) + 1 ≤ ⌊L⌋₊)
        exact h3.trans (Nat.floor_le (by linarith))
    have h4 := hmono (⌊L⌋₊ - n) (by omega)
    rw [show ⌊L⌋₊ - (⌊L⌋₊ - n) = n by omega] at h4
    exact h4.trans (hbig _ hf)

theorem factorial_le_stirling {n : ℕ} (hn : 0 < n) :
    (n.factorial : ℝ) ≤ Real.exp 1 * √n * (n / Real.exp 1) ^ n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h := Stirling.stirlingSeq'_antitone (Nat.zero_le m)
  simp only [Function.comp, Nat.succ_eq_add_one, zero_add, Stirling.stirlingSeq_one] at h
  unfold Stirling.stirlingSeq at h
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at h
  rw [Real.sqrt_mul (by norm_num)] at h
  have h2 : (0 : ℝ) < √2 := by positivity
  have h3 : ((m + 1).factorial : ℝ) * √2 ≤
      (Real.exp 1 * √((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1)) * √2 := by
    calc _ ≤ _ := h
      _ = _ := by ring
  exact le_of_mul_le_mul_right h3 h2

/-- Within `a √L` of the mean the point masses are at least a constant times `1 / √L`. -/
theorem pmass_ge {a L : ℝ} (ha : 0 ≤ a) (hL : 1 ≤ L) {n : ℕ} (hn : 0 < n)
    (h : |(n : ℝ) - L| ≤ a * √L) :
    Real.exp (-(a ^ 2 + a + 1)) / √L ≤ pmass L n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hL0 : 0 < L := by linarith
  have hs1 : √L ≤ L := by
    rw [Real.sqrt_le_left hL0.le]; nlinarith
  have hsL : 0 < √L := Real.sqrt_pos.2 hL0
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
  have hsq : √L ^ 2 = L := Real.sq_sqrt hL0.le
  -- `√n ≤ exp a √L`
  have h1 : √(n : ℝ) ≤ Real.exp a * √L := by
    rw [Real.sqrt_le_left (by positivity), mul_pow, hsq]
    have h2 : (n : ℝ) ≤ (1 + a) * L := by
      have := (abs_le.1 h).2
      nlinarith
    have h3 : 1 + a ≤ Real.exp a := by linarith [Real.add_one_le_exp a]
    have h4 : 1 ≤ Real.exp a := Real.one_le_exp ha
    calc (n : ℝ) ≤ (1 + a) * L := h2
      _ ≤ Real.exp a ^ 2 * L := by gcongr; nlinarith
  have h5 : (n / Real.exp 1) ^ n ≤ Real.exp (a ^ 2) * (L ^ n * Real.exp (-L)) := by
    have h6 : (n : ℝ) / L ≤ Real.exp (n / L - 1) := by
      linarith [Real.add_one_le_exp ((n : ℝ) / L - 1)]
    have h7 : ((n : ℝ) / L) ^ n ≤ Real.exp (n * (n / L - 1)) := by
      calc _ ≤ Real.exp (n / L - 1) ^ n := by gcongr
        _ = _ := by rw [← Real.exp_nat_mul]
    have h8 : (n : ℝ) * (n / L - 1) - n ≤ a ^ 2 - L := by
      have h9 : ((n : ℝ) - L) ^ 2 ≤ a ^ 2 * L := by
        calc _ = |(n : ℝ) - L| ^ 2 := (sq_abs _).symm
          _ ≤ (a * √L) ^ 2 := by gcongr
          _ = _ := by rw [mul_pow, hsq]
      have h10 : ((n : ℝ) - L) ^ 2 / L ≤ a ^ 2 := by rwa [div_le_iff₀ hL0]
      have h11 : (n : ℝ) * (n / L - 1) - n + L = ((n : ℝ) - L) ^ 2 / L := by field_simp; ring
      linarith
    calc (n / Real.exp 1) ^ n = ((n : ℝ) / L) ^ n * L ^ n * Real.exp (-n) := by
          rw [← mul_pow, div_mul_cancel₀ _ hL0.ne', div_pow, ← Real.exp_nat_mul, mul_one,
            Real.exp_neg, div_eq_mul_inv]
      _ ≤ Real.exp (n * (n / L - 1)) * L ^ n * Real.exp (-n) := by gcongr
      _ = Real.exp (n * (n / L - 1) - n) * L ^ n := by
          rw [sub_eq_add_neg (_ * _) (n : ℝ), Real.exp_add]; ring
      _ ≤ Real.exp (a ^ 2 - L) * L ^ n := by gcongr
      _ = _ := by rw [sub_eq_add_neg, Real.exp_add]; ring
  have h12 := factorial_le_stirling hn
  unfold pmass
  rw [div_le_div_iff₀ hsL (by positivity)]
  have e : Real.exp (-(a ^ 2 + a + 1)) * (Real.exp 1 * Real.exp a * Real.exp (a ^ 2)) = 1 := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_eq_one_iff]; ring
  calc _ ≤ Real.exp (-(a ^ 2 + a + 1)) * (Real.exp 1 * (Real.exp a * √L) *
        (Real.exp (a ^ 2) * (L ^ n * Real.exp (-L)))) := by
        gcongr
        refine h12.trans ?_
        gcongr
    _ = (Real.exp (-(a ^ 2 + a + 1)) * (Real.exp 1 * Real.exp a * Real.exp (a ^ 2))) *
        (Real.exp (-L) * L ^ n * √L) := by ring
    _ = _ := by rw [e, one_mul]

end HallTenenbaumMinimum
