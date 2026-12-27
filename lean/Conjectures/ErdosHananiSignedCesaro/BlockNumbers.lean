import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Totient
import Conjectures.PerturbedSquaresDivisors
import Mathlib.Tactic

/-!
# The step sizes of the block lemma and the sum of their reciprocals (§3)

`M = (K * P) ^ 2` with `K = lcm (1, …, L)` and `P > K ^ 4` prime.  Each site `i` of `[0, M)` gets a
step size `qsite D M i`.  Intervals of half-length `4 D` around the points `p M / b`, `b ≤ 2 D`, are
set aside and the rest is split into the pairs `{2 j, 2 j + 1}`.  The main result `numbers_small`
says that the number of sites with `gcd (i, M) < D` is `o(M)` and that the sum of
`1 / max (q_{2j}, q_{2j+1})` over pairs with both gcds below `D` tends to zero.
-/

namespace ErdosHananiSignedCesaro

open Filter Finset Topology Complex

/-! ### Sites -/

/-- `z` is one of the points `p * M / b` with `b ≤ 2 * D`. -/
def IsCenter (D M z : ℕ) : Prop := z ≤ M ∧ M / Nat.gcd z M ≤ 2 * D

/-- The site `i` lies in an interval `[z - 4 D, z + 4 D)` that is set aside. -/
def Aside (D M i : ℕ) : Prop := ∃ z, IsCenter D M z ∧ z ≤ i + 4 * D ∧ i < z + 4 * D

/-- A nonzero step `q ≤ M / D` with `i q` within `D` of a multiple of `M`. -/
def GoodStep (D M i q : ℕ) : Prop :=
  1 ≤ q ∧ q ≤ M / D ∧ ∃ k : ℕ, k ≤ q ∧ (i * q : ℤ) - k * M ≠ 0 ∧ |(i * q : ℤ) - k * M| ≤ D

open Classical in
/-- The step size at the site `i`. -/
noncomputable def qsite (D M i : ℕ) : ℕ :=
  if D ≤ Nat.gcd i M then M / Nat.gcd i M
  else if h : ∃ q, GoodStep D M i q then h.choose else 1

/-- The site selected in the pair `{2 j, 2 j + 1}`. -/
noncomputable def sel (D M j : ℕ) : ℕ :=
  if D ≤ Nat.gcd (2 * j) M then 2 * j
  else if D ≤ Nat.gcd (2 * j + 1) M then 2 * j + 1
  else if qsite D M (2 * j + 1) ≤ qsite D M (2 * j) then 2 * j else 2 * j + 1

lemma sel_eq (D M j : ℕ) : sel D M j = 2 * j ∨ sel D M j = 2 * j + 1 := by
  unfold sel
  split_ifs <;> simp

lemma div_gcd_dvd {M x y : ℕ} (hM : 0 < M) (h : M ∣ x * y) : M / Nat.gcd M x ∣ y := by
  have h1 : M ∣ Nat.gcd M x * y := Nat.dvd_gcd_mul_iff_dvd_mul.mpr h
  have hg : 0 < Nat.gcd M x := Nat.gcd_pos_of_pos_left _ hM
  refine Nat.dvd_of_mul_dvd_mul_left hg ?_
  rwa [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]

lemma exists_goodStep {D M i : ℕ} (hD : 0 < D) (hDM : D ∣ M) (hM : D < M) (hi : i < M)
    (hg : Nat.gcd i M < D) : ∃ q, GoodStep D M i q := by
  have hMpos : 0 < M := by omega
  have hMD : 0 < M / D := Nat.div_pos hM.le hD
  have hMR : (0 : ℝ) < M := by exact_mod_cast hMpos
  obtain ⟨k, q, hq0, hqn, hd⟩ := Real.exists_int_int_abs_mul_sub_le ((i : ℝ) / M) hMD
  obtain ⟨q, rfl⟩ : ∃ n : ℕ, q = n := ⟨q.toNat, (Int.toNat_of_nonneg hq0.le).symm⟩
  have hq1 : 1 ≤ q := by omega
  have hqn' : q ≤ M / D := by exact_mod_cast hqn
  have hMDR : (((M / D : ℕ)) : ℝ) = M / D := Nat.cast_div hDM (by positivity)
  have hbound : |(i : ℝ) * q - k * M| ≤ D := by
    have h1 : |(q : ℝ) * ((i : ℝ) / M) - k| ≤ D / M := by
      refine le_trans (by exact_mod_cast hd) ?_
      rw [Nat.cast_add, Nat.cast_one, hMDR, div_le_div_iff₀ (by positivity) hMR, one_mul]
      have hD' : (0 : ℝ) < D := by exact_mod_cast hD
      have : (D : ℝ) * (M / D + 1) = M + D := by field_simp
      rw [this]
      linarith
    have e : (i : ℝ) * q - k * M = ((q : ℝ) * ((i : ℝ) / M) - k) * M := by
      field_simp
    rw [e, abs_mul, abs_of_pos hMR]
    exact (le_div_iff₀ hMR).mp h1
  have hboundZ : |(i * q : ℤ) - k * M| ≤ D := by exact_mod_cast hbound
  have hne : (i * q : ℤ) - k * M ≠ 0 := by
    intro h0
    have h1 : (M : ℤ) ∣ (i : ℤ) * q := ⟨k, by rw [mul_comm (M : ℤ)]; omega⟩
    have h2 : M ∣ i * q := by exact_mod_cast h1
    set g := Nat.gcd i M with hgd
    have hg0 : 0 < g := Nat.gcd_pos_of_pos_right _ hMpos
    have h3 : M / g ∣ q := by
      rw [hgd, Nat.gcd_comm]
      exact div_gcd_dvd hMpos h2
    have h5 : M / g ≤ q := Nat.le_of_dvd (by omega) h3
    have h6 : M / D < M / g := by
      obtain ⟨m, hm⟩ := Nat.gcd_dvd_right i M
      have h7 : M / g = m := Nat.div_eq_of_eq_mul_right hg0 hm
      rw [h7, Nat.div_lt_iff_lt_mul hD]
      have hm0 : 0 < m := Nat.pos_of_ne_zero fun h => by rw [h, Nat.mul_zero] at hm; omega
      calc M = g * m := hm
        _ < D * m := Nat.mul_lt_mul_of_pos_right hg hm0
        _ = m * D := Nat.mul_comm _ _
    omega
  have hiq : (0 : ℤ) ≤ i * q := by positivity
  have hDM' : (D : ℤ) < M := by exact_mod_cast hM
  have hk0 : 0 ≤ k := by
    by_contra h
    have h1 : k * (M : ℤ) ≤ -1 * M := mul_le_mul_of_nonneg_right (by omega) (by positivity)
    have h2 := (abs_le.mp hboundZ).2
    omega
  have hkq : k ≤ q := by
    by_contra h
    have h1 : ((q : ℤ) + 1) * M ≤ k * M := mul_le_mul_of_nonneg_right (by omega) (by positivity)
    have h2 := (abs_le.mp hboundZ).1
    have h3 : (i : ℤ) * q ≤ M * q :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hi.le) (by positivity)
    have h4 : ((q : ℤ) + 1) * M = M * q + M := by ring
    omega
  obtain ⟨k, rfl⟩ : ∃ n : ℕ, k = n := ⟨k.toNat, (Int.toNat_of_nonneg hk0).symm⟩
  exact ⟨q, hq1, hqn', k, by exact_mod_cast hkq, hne, hboundZ⟩

lemma qsite_small {D M i : ℕ} (hD : 0 < D) (hDM : D ∣ M) (hM : D < M) (hi : i < M)
    (hg : Nat.gcd i M < D) : GoodStep D M i (qsite D M i) := by
  have h := exists_goodStep hD hDM hM hi hg
  simp only [qsite, ite_eq_right (not_le.mpr hg), dite_eq_left h]
  exact h.choose_spec

lemma qsite_large {D M i : ℕ} (hg : D ≤ Nat.gcd i M) :
    qsite D M i = M / Nat.gcd i M := by
  simp only [qsite, ite_eq_left hg]

lemma dvd_qsite_mul {D M i : ℕ} (hg : D ≤ Nat.gcd i M) : M ∣ i * qsite D M i := by
  rw [qsite_large hg]
  obtain ⟨a, ha⟩ := Nat.gcd_dvd_left i M
  refine ⟨a, ?_⟩
  calc i * (M / Nat.gcd i M) = a * (Nat.gcd i M * (M / Nat.gcd i M)) := by
        nth_rewrite 1 [ha]; ring
    _ = M * a := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right i M), Nat.mul_comm]

lemma qsite_pos_le {D M i : ℕ} (hD : 0 < D) (hDM : D ∣ M) (hM : D < M) (hi : i < M) :
    1 ≤ qsite D M i ∧ qsite D M i ≤ M / D := by
  rcases le_or_gt D (Nat.gcd i M) with hg | hg
  · rw [qsite_large hg]
    have hMpos : 0 < M := by omega
    refine ⟨?_, Nat.div_le_div_left hg hD⟩
    exact Nat.div_pos (Nat.le_of_dvd hMpos (Nat.gcd_dvd_right i M))
      (Nat.gcd_pos_of_pos_right _ hMpos)
  · have h := qsite_small hD hDM hM hi hg
    exact ⟨h.1, h.2.1⟩

/-! ### Counting the sites with a small gcd -/

lemma card_coprime_range (n t : ℕ) : #{i ∈ range (t * n) | n.Coprime i} = t * Nat.totient n := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h : range ((t + 1) * n) = range (t * n) ∪ Ico (t * n) (t * n + n) := by
      rw [range_eq_Ico, range_eq_Ico, Ico_union_Ico_eq_Ico (Nat.zero_le _) (Nat.le_add_right _ _),
        Nat.add_mul, Nat.one_mul]
    rw [h, filter_union, card_union_of_disjoint, ih, Nat.filter_coprime_Ico_eq_totient]
    · ring
    · exact disjoint_filter_filter (by
        rw [range_eq_Ico]; exact Ico_disjoint_Ico_consecutive _ _ _)

/-- The primes from `D` to `L`. -/
def midPrimes (D L : ℕ) : Finset ℕ := (Icc D L).filter Nat.Prime

lemma card_small_gcd {D L M : ℕ} (hM : ∀ p ∈ midPrimes D L, p ∣ M) (hMpos : 0 < M) :
    (#{i ∈ range M | Nat.gcd i M < D} : ℝ) ≤ M * ∏ p ∈ midPrimes D L, (1 - (p : ℝ)⁻¹) := by
  set n := ∏ p ∈ midPrimes D L, p with hn
  have hprime : ∀ p ∈ midPrimes D L, p.Prime := fun p hp => (mem_filter.mp hp).2
  have hndvd : n ∣ M := prod_primes_dvd _ (fun p hp => (hprime p hp).prime) hM
  obtain ⟨t, ht⟩ := hndvd
  have hsub : {i ∈ range M | Nat.gcd i M < D} ⊆ {i ∈ range (t * n) | n.Coprime i} := by
    intro i hi
    rw [mem_filter] at hi ⊢
    refine ⟨by rw [Nat.mul_comm, ← ht]; exact hi.1, ?_⟩
    refine Nat.Coprime.prod_left fun p hp => ?_
    rw [(hprime p hp).coprime_iff_not_dvd]
    intro hpi
    have h1 : p ∣ Nat.gcd i M := Nat.dvd_gcd hpi (hM p hp)
    have h2 := Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hMpos) h1
    have h3 := (mem_Icc.mp (mem_filter.mp hp).1).1
    omega
  have h1 := card_le_card hsub
  rw [card_coprime_range] at h1
  have htot : (Nat.totient n : ℝ) = n * ∏ p ∈ midPrimes D L, (1 - (p : ℝ)⁻¹) := by
    have h := Nat.totient_eq_mul_prod_factors n
    rw [hn, Nat.primeFactors_prod hprime, ← hn] at h
    have h' := congrArg (fun x : ℚ => (x : ℝ)) h
    push_cast at h'
    exact h'
  have h2 : (#{i ∈ range M | Nat.gcd i M < D} : ℝ) ≤ t * Nat.totient n := by exact_mod_cast h1
  refine h2.trans_eq ?_
  rw [htot, ht]
  push_cast
  ring

lemma tendsto_midPrimes (D : ℕ) :
    Tendsto (fun L => ∏ p ∈ midPrimes D L, (1 - (p : ℝ)⁻¹)) atTop (𝓝 0) := by
  set f : ℕ → ℝ := Set.indicator {p : ℕ | p.Prime} (fun n : ℕ => (1 : ℝ) / n) with hf
  have hf0 : ∀ n, 0 ≤ f n := fun n => Set.indicator_nonneg (fun _ _ => by positivity) n
  have hdiv : Tendsto (fun N => ∑ n ∈ range N, f n) atTop atTop :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg hf0).mp not_summable_one_div_on_primes
  have hsum : Tendsto (fun L => ∑ p ∈ midPrimes D L, (p : ℝ)⁻¹) atTop atTop := by
    have h1 : Tendsto (fun L => ∑ n ∈ range (L + 1), f n + -∑ n ∈ range D, f n) atTop atTop :=
      tendsto_atTop_add_const_right _ _ (hdiv.comp (tendsto_add_atTop_nat 1))
    refine tendsto_atTop_mono' atTop ?_ h1
    filter_upwards [eventually_ge_atTop D] with L hL
    have h2 := sum_range_add_sum_Ico f (show D ≤ L + 1 by omega)
    have h3 : ∑ n ∈ Ico D (L + 1), f n = ∑ p ∈ midPrimes D L, (p : ℝ)⁻¹ := by
      rw [midPrimes, sum_filter]
      refine sum_congr (by ext; simp only [mem_Ico, mem_Icc]; omega) fun n _ => ?_
      simp only [hf, Set.indicator_apply, Set.mem_ofPred_eq, one_div]
    linarith
  refine squeeze_zero (fun L => prod_nonneg fun p hp => ?_) (fun L => ?_)
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp hsum)
  · have : (1 : ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2.one_lt.le
    have := inv_le_one_of_one_le₀ this
    linarith
  · simp only [Function.comp]
    rw [← sum_neg_distrib, Real.exp_sum]
    refine prod_le_prod₀ (fun p hp => ?_) fun p _ => ?_
    · have : (1 : ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2.one_lt.le
      have := inv_le_one_of_one_le₀ this
      linarith
    · have := Real.add_one_le_exp (-(p : ℝ)⁻¹)
      linarith

/-! ### Small factors: the divisor bound -/

/-- Pairs `(q₁, q₂) ∈ [1, X]²` satisfying the factorization identity (6) with `h ≠ 0`. -/
def Spairs (M : ℕ) (r1 r2 : ℤ) (X : ℕ) : Finset (ℕ × ℕ) :=
  (Icc 1 X ×ˢ Icc 1 X).filter fun q =>
    ((q.1 : ℤ) * q.2 + r1 * q.2 - r2 * q.1) ≠ 0 ∧ (M : ℤ) ∣ ((q.1 : ℤ) * q.2 + r1 * q.2 - r2 * q.1)

lemma card_factorizations (r1 r2 N : ℤ) (hN : N ≠ 0) (s : Finset (ℕ × ℕ))
    (hs : ∀ q ∈ s, ((q.1 : ℤ) + r1) * ((q.2 : ℤ) - r2) = N) :
    #s ≤ 2 * #N.natAbs.divisors := by
  set T : Finset ℤ := N.natAbs.divisors.image (fun d : ℕ => (d : ℤ)) ∪
    N.natAbs.divisors.image (fun d : ℕ => -(d : ℤ)) with hT
  have h1 : #s ≤ #T := by
    refine card_le_card_of_injOn (fun q => (q.1 : ℤ) + r1) (fun q hq => ?_) fun q hq q' hq' e => ?_
    · have h := hs q hq
      have hd : ((q.1 : ℤ) + r1).natAbs ∈ N.natAbs.divisors := by
        rw [Nat.mem_divisors]
        exact ⟨Int.natAbs_dvd_natAbs.mpr ⟨_, h.symm⟩, Int.natAbs_ne_zero.mpr hN⟩
      rw [hT, mem_coe, mem_union, mem_image, mem_image]
      rcases Int.natAbs_eq ((q.1 : ℤ) + r1) with c | c
      · exact Or.inl ⟨_, hd, c.symm⟩
      · exact Or.inr ⟨_, hd, c.symm⟩
    · have h := hs q hq
      have h' := hs q' hq'
      simp only at e
      have e1 : q.1 = q'.1 := by omega
      have hx : (q.1 : ℤ) + r1 ≠ 0 := fun c => hN (by rw [← h, c, zero_mul])
      have e2 : (q.2 : ℤ) - r2 = (q'.2 : ℤ) - r2 := by
        rw [← e1] at h'
        exact mul_left_cancel₀ hx (h.trans h'.symm)
      exact Prod.ext e1 (by omega)
  refine h1.trans ((card_union_le _ _).trans ?_)
  have a := card_image_le (s := N.natAbs.divisors) (f := fun d : ℕ => (d : ℤ))
  have b := card_image_le (s := N.natAbs.divisors) (f := fun d : ℕ => -(d : ℤ))
  omega

/-- Estimate (7). -/
lemma Spairs_small (D : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (M : ℕ) (r1 r2 : ℤ) (X : ℕ),
    16 * (D + 1) ^ 2 ≤ M → r1 ≠ 0 → r2 ≠ 0 → |r1| ≤ D → |r2| ≤ D → X ≤ M →
    (#(Spairs M r1 r2 X) : ℝ) ≤ K * (X : ℝ) ^ 2 * (M : ℝ) ^ (-(9 : ℝ) / 10) := by
  obtain ⟨P0, hP0⟩ := PerturbedSquares.divisor_estimate
  set C : ℝ := (4 * (P0 : ℝ) + 1) with hC
  have hC1 : 1 ≤ C := by
    have : (0 : ℝ) ≤ P0 := Nat.cast_nonneg _
    rw [hC]; linarith
  refine ⟨8 * (2 * D + 1) * C, by positivity, fun M r1 r2 X hM h1 h2 hr1 hr2 hXM => ?_⟩
  have hMpos : 0 < M := lt_of_lt_of_le (by positivity) hM
  have hMR : (0 : ℝ) < M := by exact_mod_cast hMpos
  have hDM : D ≤ M := le_trans (by nlinarith) hM
  -- the size of the numbers being factored
  have hN0 : ∀ h : ℤ, h ≠ 0 → h * (M : ℤ) - r1 * r2 ≠ 0 := by
    intro h hh e
    have h3 : |h * (M : ℤ)| = |r1| * |r2| := by rw [← abs_mul]; congr 1; omega
    have h4 : (M : ℤ) ≤ |h * (M : ℤ)| := by
      rw [abs_mul, abs_of_nonneg (show (0 : ℤ) ≤ M by positivity)]
      exact le_mul_of_one_le_left (by positivity) (Int.one_le_abs hh)
    have h5 : |r1| * |r2| ≤ (D : ℤ) * D := mul_le_mul hr1 hr2 (abs_nonneg _) (by positivity)
    have h6 : (16 * (D + 1) ^ 2 : ℤ) ≤ M := by exact_mod_cast hM
    nlinarith
  set H : ℕ := (X ^ 2 + 2 * D * X) / M with hH
  set Sh : ℤ → Finset (ℕ × ℕ) := fun h => (Spairs M r1 r2 X).filter fun q =>
    (q.1 : ℤ) * q.2 + r1 * q.2 - r2 * q.1 = h * M with hSh
  set I : Finset ℤ := (Icc (-(H : ℤ)) H).erase 0 with hI
  have hcover : Spairs M r1 r2 X ⊆ I.biUnion Sh := by
    intro q hq
    have hq' := mem_filter.mp hq
    obtain ⟨hmem, hne, ⟨h, hh⟩⟩ := hq'
    rw [mem_product, mem_Icc, mem_Icc] at hmem
    have hh0 : h ≠ 0 := by rintro rfl; rw [mul_zero] at hh; exact hne hh
    have habs : |h| * (M : ℤ) ≤ (X : ℤ) ^ 2 + 2 * D * X := by
      have e : |h| * (M : ℤ) = |(q.1 : ℤ) * q.2 + r1 * q.2 - r2 * q.1| := by
        rw [hh, abs_mul, abs_of_nonneg (show (0 : ℤ) ≤ M by positivity), mul_comm]
      have q1 : (q.1 : ℤ) ≤ X := by exact_mod_cast hmem.1.2
      have q2 : (q.2 : ℤ) ≤ X := by exact_mod_cast hmem.2.2
      have a : |(q.1 : ℤ) * q.2| ≤ (X : ℤ) ^ 2 := by
        rw [abs_of_nonneg (by positivity), sq]
        exact mul_le_mul q1 q2 (by positivity) (by positivity)
      have b : |r1 * (q.2 : ℤ)| ≤ D * X := by
        rw [abs_mul, abs_of_nonneg (show (0 : ℤ) ≤ q.2 by positivity)]
        exact mul_le_mul hr1 q2 (by positivity) (by positivity)
      have c : |r2 * (q.1 : ℤ)| ≤ D * X := by
        rw [abs_mul, abs_of_nonneg (show (0 : ℤ) ≤ q.1 by positivity)]
        exact mul_le_mul hr2 q1 (by positivity) (by positivity)
      rw [e]
      refine (abs_sub _ _).trans ?_
      refine le_trans (add_le_add (abs_add_le _ _) le_rfl) ?_
      linarith
    have hHb : |h| ≤ (H : ℤ) := by
      have h3 : h.natAbs * M ≤ X ^ 2 + 2 * D * X := by
        have : ((h.natAbs * M : ℕ) : ℤ) ≤ ((X ^ 2 + 2 * D * X : ℕ) : ℤ) := by
          push_cast; exact habs
        exact_mod_cast this
      have h4 : h.natAbs ≤ H := (Nat.le_div_iff_mul_le hMpos).mpr h3
      rw [Int.abs_eq_natAbs]; exact_mod_cast h4
    refine mem_biUnion.mpr ⟨h, ?_, mem_filter.mpr ⟨hq, by rw [hh, mul_comm]⟩⟩
    rw [hI, mem_erase, mem_Icc]
    exact ⟨hh0, abs_le.mp hHb⟩
  -- each fibre is bounded by the divisor function
  have hfib : ∀ h ∈ I, (#(Sh h) : ℝ) ≤ 2 * C * (M : ℝ) ^ ((1 : ℝ) / 10) := by
    intro h hh
    have hh0 : h ≠ 0 := (mem_erase.mp hh).1
    rcases (Sh h).eq_empty_or_nonempty with he | ⟨q0, hq0⟩
    · rw [he, card_empty, Nat.cast_zero]; positivity
    set N : ℤ := h * M - r1 * r2 with hN
    have hfac : ∀ q ∈ Sh h, ((q.1 : ℤ) + r1) * ((q.2 : ℤ) - r2) = N := by
      intro q hq
      have h3 := (mem_filter.mp hq).2
      rw [hN, ← h3]; ring
    have hcard := card_factorizations r1 r2 N (hN0 h hh0) (Sh h) hfac
    have hNle : N.natAbs ≤ 4 * M ^ 2 := by
      have h3 := hfac q0 hq0
      have h4 := (mem_filter.mp (mem_filter.mp hq0).1).1
      rw [mem_product, mem_Icc, mem_Icc] at h4
      have a : ((q0.1 : ℤ) + r1).natAbs ≤ 2 * M := by
        have := abs_le.mp hr1; omega
      have b : ((q0.2 : ℤ) - r2).natAbs ≤ 2 * M := by
        have := abs_le.mp hr2; omega
      rw [← h3, Int.natAbs_mul]
      exact (Nat.mul_le_mul a b).trans_eq (by ring)
    have htau : (#N.natAbs.divisors : ℝ) ≤ C * (M : ℝ) ^ ((1 : ℝ) / 10) := by
      have h5 := (hP0 N.natAbs (Int.natAbs_ne_zero.mpr (hN0 h hh0))).trans
        (Nat.mul_le_mul_left P0 hNle)
      have h6 : (#N.natAbs.divisors : ℝ) ^ 20 ≤ (C * (M : ℝ) ^ ((1 : ℝ) / 10)) ^ 20 := by
        have h7 : (#N.natAbs.divisors : ℝ) ^ 20 ≤ 4 * P0 * (M : ℝ) ^ 2 := by
          have : (#N.natAbs.divisors : ℝ) ^ 20 ≤ (P0 : ℝ) * (4 * (M : ℝ) ^ 2) := by
            exact_mod_cast h5
          linarith
        have h8 : ((M : ℝ) ^ ((1 : ℝ) / 10)) ^ 20 = (M : ℝ) ^ 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hMR.le]
          norm_num
        rw [mul_pow, h8]
        refine h7.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
        have h9 : C ≤ C ^ 20 := le_self_pow₀ hC1 (by norm_num)
        linarith
      exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp h6
    have : (#(Sh h) : ℝ) ≤ 2 * #N.natAbs.divisors := by exact_mod_cast hcard
    linarith
  rcases Nat.eq_zero_or_pos H with hH0 | hH0
  · have : I = ∅ := by rw [hI, hH0]; rfl
    have h0 : Spairs M r1 r2 X = ∅ := by
      rw [this, biUnion_empty] at hcover
      exact subset_empty.mp hcover
    rw [h0, card_empty, Nat.cast_zero]
    positivity
  have hHM : M ≤ X ^ 2 + 2 * D * X := by
    have := (Nat.le_div_iff_mul_le hMpos).mp (show 1 ≤ H by omega)
    omega
  have hX1 : 1 ≤ X := by
    rcases Nat.eq_zero_or_pos X with rfl | h
    · simp at hHM; omega
    · exact h
  have hHX : (H : ℝ) ≤ (2 * D + 1) * (X : ℝ) ^ 2 / M := by
    rw [le_div_iff₀ hMR]
    have h3 : H * M ≤ X ^ 2 + 2 * D * X := Nat.div_mul_le_self _ _
    have h4 : X ^ 2 + 2 * D * X ≤ (2 * D + 1) * X ^ 2 := by
      have : X ≤ X ^ 2 := Nat.le_self_pow two_ne_zero X
      nlinarith
    exact_mod_cast h3.trans h4
  have hIcard : #I ≤ 2 * H := by
    rw [hI, card_erase_of_mem (mem_Icc.mpr ⟨by omega, by omega⟩), Int.card_Icc]
    omega
  have htot : (#(Spairs M r1 r2 X) : ℝ) ≤ (2 * H) * (2 * C * (M : ℝ) ^ ((1 : ℝ) / 10)) := by
    have h3 : (#(Spairs M r1 r2 X) : ℝ) ≤ ∑ h ∈ I, (#(Sh h) : ℝ) := by
      exact_mod_cast (card_le_card hcover).trans card_biUnion_le
    refine h3.trans ((sum_le_sum hfib).trans ?_)
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hIcard) (by positivity)
  have hpow : (M : ℝ) ^ (-(9 : ℝ) / 10) = (M : ℝ) ^ ((1 : ℝ) / 10) / M := by
    rw [show (-(9 : ℝ) / 10) = (1 : ℝ) / 10 - 1 by norm_num, Real.rpow_sub hMR, Real.rpow_one]
  refine htot.trans ?_
  have h5 := mul_le_mul_of_nonneg_right hHX
    (show 0 ≤ 4 * C * (M : ℝ) ^ ((1 : ℝ) / 10) by positivity)
  have e1 : (2 * (H : ℝ)) * (2 * C * (M : ℝ) ^ ((1 : ℝ) / 10))
      = H * (4 * C * (M : ℝ) ^ ((1 : ℝ) / 10)) := by ring
  have e2 : 8 * (2 * (D : ℝ) + 1) * C * (X : ℝ) ^ 2 * (M : ℝ) ^ (-(9 : ℝ) / 10)
      = 2 * ((2 * D + 1) * (X : ℝ) ^ 2 / M * (4 * C * (M : ℝ) ^ ((1 : ℝ) / 10))) := by
    rw [hpow]; ring
  have h6 : (0 : ℝ) ≤ (2 * D + 1) * (X : ℝ) ^ 2 / M * (4 * C * (M : ℝ) ^ ((1 : ℝ) / 10)) := by
    positivity
  rw [e1, e2]
  linarith

/-! ### Large factors: an exponential sum -/

section Expsum

variable (K P : ℕ) [NeZero ((K * P) ^ 2)]

/-- The residue pairs with `x y = c`. -/
def hyp (c : ℤ) : Finset (ZMod ((K * P) ^ 2) × ZMod ((K * P) ^ 2)) :=
  univ.filter fun s => s.1 * s.2 = (c : ZMod ((K * P) ^ 2))

/-- The exponential sum `S(m, n)`. -/
noncomputable def Ssum (c m n : ℤ) : ℂ :=
  ∑ s ∈ hyp K P c, ZMod.stdAddChar ((m : ZMod ((K * P) ^ 2)) * s.1 + (n : ZMod ((K * P) ^ 2)) * s.2)

variable {K P}

lemma card_solutions {M : ℕ} [NeZero M] (c : ℤ) (hc : c ≠ 0) (x : ZMod M) :
    #{y : ZMod M | x * y = (c : ZMod M)} ≤ c.natAbs := by
  classical
  rcases {y : ZMod M | x * y = (c : ZMod M)}.toFinset.eq_empty_or_nonempty with h0 | ⟨y0, hy0⟩
  · have : ({y : ZMod M | x * y = (c : ZMod M)} : Finset (ZMod M)) = ∅ := by
      rw [← subset_empty]
      intro y hy
      have : y ∈ {y : ZMod M | x * y = (c : ZMod M)}.toFinset := by simpa using hy
      rw [h0] at this
      exact this
    rw [this, card_empty]
    exact Nat.zero_le _
  rw [Set.mem_toFinset, Set.mem_ofPred_eq] at hy0
  set g := Nat.gcd x.val M with hg
  have hMpos : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_right _ hMpos
  have hgc : g ∣ c.natAbs := by
    have h1 : ((c - (x.val : ℤ) * y0.val : ℤ) : ZMod M) = 0 := by
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, hy0, sub_self]
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h1
    have h2 : (g : ℤ) ∣ c - (x.val : ℤ) * y0.val :=
      (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)).trans h1
    have h3 : (g : ℤ) ∣ (x.val : ℤ) * y0.val :=
      (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)).mul_right _
    have h4 : (g : ℤ) ∣ c := by
      have := dvd_add h2 h3
      rwa [sub_add_cancel] at this
    exact Int.natCast_dvd.mp h4
  obtain ⟨m, hm⟩ := Nat.gcd_dvd_right x.val M
  have hm0 : 0 < M / g := Nat.div_pos (Nat.le_of_dvd hMpos (Nat.gcd_dvd_right _ _)) hg0
  have hcard : #{y : ZMod M | x * y = (c : ZMod M)} ≤ g := by
    have hmaps : Set.MapsTo (fun y : ZMod M => (y - y0).val / (M / g))
        ({y : ZMod M | x * y = (c : ZMod M)} : Finset (ZMod M)) (range g) := by
      intro y _
      rw [mem_coe, mem_range, Nat.div_lt_iff_lt_mul hm0,
        Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
      exact ZMod.val_lt _
    have hzero : ∀ y ∈ ({y : ZMod M | x * y = (c : ZMod M)} : Finset (ZMod M)),
        M / g ∣ (y - y0).val := by
      intro y hy
      rw [mem_filter] at hy
      have h1 : x * (y - y0) = 0 := by rw [mul_sub, hy.2, hy0, sub_self]
      have h2 : M ∣ x.val * (y - y0).val := by
        rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, ZMod.natCast_zmod_val,
          ZMod.natCast_zmod_val]
        exact h1
      rw [hg, Nat.gcd_comm]
      exact div_gcd_dvd hMpos h2
    refine (card_le_card_of_injOn _ hmaps fun y hy y' hy' e => ?_).trans (card_range g).le
    have a := Nat.div_mul_cancel (hzero y hy)
    have b := Nat.div_mul_cancel (hzero y' hy')
    have e' : (y - y0).val / (M / g) = (y' - y0).val / (M / g) := e
    rw [e'] at a
    have h4 : y - y0 = y' - y0 := ZMod.val_injective M (a.symm.trans b)
    exact sub_left_inj.mp h4
  exact hcard.trans (Nat.le_of_dvd (Int.natAbs_pos.mpr hc) hgc)

lemma card_hyp_le (c : ℤ) (hc : c ≠ 0) (A : Finset (ZMod ((K * P) ^ 2)))
    (B : Finset (ZMod ((K * P) ^ 2) × ZMod ((K * P) ^ 2)))
    (hB : ∀ s ∈ B, s.1 ∈ A ∧ s.1 * s.2 = (c : ZMod ((K * P) ^ 2))) :
    #B ≤ #A * c.natAbs := by
  classical
  have hsub : B ⊆ A.biUnion fun x =>
      ({y : ZMod ((K * P) ^ 2) | x * y = (c : ZMod ((K * P) ^ 2))} : Finset _).image
        fun y => (x, y) := by
    intro s hs
    obtain ⟨h1, h2⟩ := hB s hs
    exact mem_biUnion.mpr ⟨s.1, h1, mem_image.mpr ⟨s.2, by simp [h2], rfl⟩⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  refine (sum_le_sum fun x _ => card_image_le.trans (card_solutions c hc x)).trans ?_
  rw [sum_const, smul_eq_mul]

lemma norm_Ssum_le_card (c m n : ℤ) : ‖Ssum K P c m n‖ ≤ #(hyp K P c) := by
  refine (norm_sum_le _ _).trans_eq ?_
  simp [AddChar.norm_apply]

lemma card_hyp (c : ℤ) (hc : c ≠ 0) : #(hyp K P c) ≤ (K * P) ^ 2 * c.natAbs := by
  have := card_hyp_le (K := K) (P := P) c hc univ (hyp K P c) fun s hs =>
    ⟨mem_univ _, (mem_filter.mp hs).2⟩
  rwa [card_univ, ZMod.card] at this

/-- The sum over `S(m, n)` with small frequencies, not both zero. -/
lemma norm_Ssum_le (hP : P.Prime) (c m n : ℤ) (hc : c ≠ 0) (hcP : c.natAbs < P)
    (hm : m.natAbs < P) (hn : n.natAbs < P) (hmn : ¬(m = 0 ∧ n = 0)) :
    ‖Ssum K P c m n‖ ≤ 2 * (K ^ 2 * P) * c.natAbs := by
  classical
  have : Fact P.Prime := ⟨hP⟩
  have hM0 : (K * P) ^ 2 ≠ 0 := NeZero.ne _
  have hV0 : K * P ≠ 0 := fun h => hM0 (by rw [h]; rfl)
  have hPM : P ∣ (K * P) ^ 2 := dvd_pow (dvd_mul_left P K) two_ne_zero
  set V := K * P with hVdef
  -- invariance under the units `1 + V t`
  set f : ZMod (V ^ 2) × ZMod (V ^ 2) → ℂ := fun s =>
    ZMod.stdAddChar ((m : ZMod (V ^ 2)) * s.1 + (n : ZMod (V ^ 2)) * s.2) with hf
  set w : ZMod (V ^ 2) × ZMod (V ^ 2) → ZMod (V ^ 2) := fun s =>
    (V : ZMod (V ^ 2)) * ((m : ZMod (V ^ 2)) * s.1 - (n : ZMod (V ^ 2)) * s.2) with hw
  have hV2 : (V : ZMod (V ^ 2)) * (V : ZMod (V ^ 2)) = 0 := by
    rw [← Nat.cast_mul, ← sq, ZMod.natCast_self]
  have hinv : ∀ t : ℕ, Ssum K P c m n
      = ∑ s ∈ hyp K P c, f s * ZMod.stdAddChar (w s) ^ t := by
    intro t
    set l : ZMod (V ^ 2) := 1 + (V : ZMod (V ^ 2)) * (t : ZMod (V ^ 2)) with hl
    set l' : ZMod (V ^ 2) := 1 - (V : ZMod (V ^ 2)) * (t : ZMod (V ^ 2)) with hl'
    have hll : l * l' = 1 := by
      have : l * l' = 1 - ((V : ZMod (V ^ 2)) * (V : ZMod (V ^ 2)))
          * ((t : ZMod (V ^ 2)) * (t : ZMod (V ^ 2))) := by rw [hl, hl']; ring
      rw [this, hV2, zero_mul, sub_zero]
    have hll' : l' * l = 1 := by rw [mul_comm]; exact hll
    have hbij : Ssum K P c m n = ∑ s ∈ hyp K P c, f (l * s.1, l' * s.2) := by
      refine (sum_nbij' (fun s => (l * s.1, l' * s.2)) (fun s => (l' * s.1, l * s.2))
        (fun s hs => ?_) (fun s hs => ?_) (fun s _ => ?_) (fun s _ => ?_) fun s _ => rfl).symm
      · rw [hyp, mem_filter] at hs ⊢
        exact ⟨mem_univ _, by rw [mul_mul_mul_comm, hll, one_mul]; exact hs.2⟩
      · rw [hyp, mem_filter] at hs ⊢
        exact ⟨mem_univ _, by rw [mul_mul_mul_comm, hll', one_mul]; exact hs.2⟩
      · exact Prod.ext (show l' * (l * s.1) = s.1 by rw [← mul_assoc, hll', one_mul])
          (show l * (l' * s.2) = s.2 by rw [← mul_assoc, hll, one_mul])
      · exact Prod.ext (show l * (l' * s.1) = s.1 by rw [← mul_assoc, hll, one_mul])
          (show l' * (l * s.2) = s.2 by rw [← mul_assoc, hll', one_mul])
    rw [hbij]
    refine sum_congr rfl fun s _ => ?_
    simp only [hf]
    rw [← AddChar.map_nsmul_eq_pow, ← AddChar.map_add_eq_mul]
    congr 1
    simp only [hw, hl, hl', nsmul_eq_mul]
    ring
  have hVpos : (0 : ℝ) < V := by exact_mod_cast Nat.pos_of_ne_zero hV0
  have hgeom : ∀ s, ‖∑ t ∈ range V, ZMod.stdAddChar (w s) ^ t‖
      ≤ if w s = 0 then (V : ℝ) else 0 := by
    intro s
    split_ifs with h
    · simp [h]
    · have h1 : (ZMod.stdAddChar (w s) : ℂ) ≠ 1 := by
        intro e
        rw [← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := V ^ 2))] at e
        exact h (ZMod.injective_stdAddChar e)
      have h2 : (ZMod.stdAddChar (w s) : ℂ) ^ V = 1 := by
        rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul]
        have : (V : ZMod (V ^ 2)) * w s = 0 := by
          simp only [hw, ← mul_assoc, hV2, zero_mul]
        rw [this, AddChar.map_zero_eq_one]
      rw [geom_sum_eq h1, h2, sub_self, zero_div, norm_zero]
  set G : Finset (ZMod (V ^ 2) × ZMod (V ^ 2)) := (hyp K P c).filter fun s => w s = 0 with hG
  have hSG : ‖Ssum K P c m n‖ ≤ #G := by
    have h1 : (V : ℂ) * Ssum K P c m n
        = ∑ s ∈ hyp K P c, f s * ∑ t ∈ range V, ZMod.stdAddChar (w s) ^ t := by
      simp only [mul_sum]
      rw [sum_comm, ← sum_congr rfl fun t (_ : t ∈ range V) => hinv t, sum_const, card_range,
        nsmul_eq_mul]
    have h2 : (V : ℝ) * ‖Ssum K P c m n‖ ≤ (V : ℝ) * #G := by
      have h3 := congrArg norm h1
      rw [norm_mul, Complex.norm_natCast] at h3
      rw [h3]
      refine (norm_sum_le _ _).trans ?_
      have h4 : ∀ s ∈ hyp K P c, ‖f s * ∑ t ∈ range V, ZMod.stdAddChar (w s) ^ t‖
          ≤ if w s = 0 then (V : ℝ) else 0 := by
        intro s _
        rw [norm_mul]
        simp only [hf, AddChar.norm_apply, one_mul]
        exact hgeom s
      refine (sum_le_sum h4).trans_eq ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    exact le_of_mul_le_mul_left h2 hVpos
  -- reduce modulo `P`
  set π : ZMod (V ^ 2) →+* ZMod P := ZMod.castHom hPM (ZMod P) with hπ
  have hcP0 : ((c : ℤ) : ZMod P) ≠ 0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    intro h
    have := Nat.le_of_dvd (Int.natAbs_pos.mpr hc) (Int.natCast_dvd.mp h)
    omega
  have hsmall : ∀ k : ℤ, k.natAbs < P → (k : ZMod P) = 0 → k = 0 := by
    intro k hk h
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_dvd] at h
    exact Int.natAbs_eq_zero.mp (Nat.eq_zero_of_dvd_of_lt h hk)
  have hred : ∀ s ∈ G, (m : ZMod P) * π s.1 ^ 2 = n * c := by
    intro s hs
    rw [hG, mem_filter] at hs
    have h1 : π s.1 * π s.2 = c := by
      rw [← map_mul, (mem_filter.mp hs.1).2, map_intCast]
    have h2 : (m : ZMod P) * π s.1 = n * π s.2 := by
      set d : ZMod (V ^ 2) := (m : ZMod (V ^ 2)) * s.1 - (n : ZMod (V ^ 2)) * s.2 with hd
      have h3 : (V : ZMod (V ^ 2)) * d = 0 := hs.2
      have h4 : V ^ 2 ∣ V * d.val := by
        rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, ZMod.natCast_zmod_val]
        exact h3
      have h5 : V ∣ d.val := by
        exact Nat.dvd_of_mul_dvd_mul_left (Nat.pos_of_ne_zero hV0)
          ((dvd_of_eq (sq V).symm).trans h4)
      have h6 : π d = 0 := by
        rw [← ZMod.natCast_zmod_val d, map_natCast, ZMod.natCast_eq_zero_iff]
        exact (dvd_mul_left P K).trans h5
      rw [hd, map_sub, map_mul, map_mul, map_intCast, map_intCast, sub_eq_zero] at h6
      exact h6
    linear_combination π s.1 * h2 + (n : ZMod P) * h1
  set A : Finset (ZMod (V ^ 2)) := univ.filter fun x => (m : ZMod P) * π x ^ 2 = n * c with hA
  have hGA : #G ≤ #A * c.natAbs := by
    refine card_hyp_le (K := K) (P := P) c hc A G fun s hs => ?_
    exact ⟨mem_filter.mpr ⟨mem_univ _, hred s hs⟩, (mem_filter.mp (mem_filter.mp hs).1).2⟩
  have hAcard : #A ≤ 2 * (K ^ 2 * P) := by
    set R : Finset (ZMod P) := univ.filter fun y => (m : ZMod P) * y ^ 2 = n * c with hR
    have hR2 : #R ≤ 2 := by
      rcases R.eq_empty_or_nonempty with h0 | ⟨y0, hy0⟩
      · simp [h0]
      have hm0 : (m : ZMod P) ≠ 0 := by
        intro h
        have h1 := (mem_filter.mp hy0).2
        rw [h, zero_mul] at h1
        have h2 : (n : ZMod P) = 0 := (mul_eq_zero.mp h1.symm).resolve_right hcP0
        exact hmn ⟨hsmall m hm h, hsmall n hn h2⟩
      have hsub : R ⊆ {y0, -y0} := by
        intro y hy
        have h1 := (mem_filter.mp hy).2.trans (mem_filter.mp hy0).2.symm
        have h2 := mul_left_cancel₀ hm0 h1
        rw [mem_insert, mem_singleton]
        exact sq_eq_sq_iff_eq_or_eq_neg.mp h2
      exact (card_le_card hsub).trans card_le_two
    have hfib : ∀ y ∈ R, #{x ∈ A | π x = y} ≤ K ^ 2 * P := by
      intro y _
      have hmaps : Set.MapsTo (fun x : ZMod (V ^ 2) => x.val / P)
          ({x ∈ A | π x = y} : Finset _) (range (K ^ 2 * P)) := by
        intro x _
        rw [mem_coe, mem_range, Nat.div_lt_iff_lt_mul hP.pos]
        refine (ZMod.val_lt x).trans_eq ?_
        rw [hVdef]; ring
      refine (card_le_card_of_injOn _ hmaps fun x hx x' hx' e => ?_).trans (card_range _).le
      have key : ∀ z : ZMod (V ^ 2), π z = ((z.val % P : ℕ) : ZMod P) := by
        intro z
        rw [ZMod.natCast_mod]
        conv_lhs => rw [← ZMod.natCast_zmod_val z, map_natCast]
      have h1 : x.val % P = x'.val % P := by
        have h2 : π x = π x' := (mem_filter.mp hx).2.trans (mem_filter.mp hx').2.symm
        rw [key, key, ZMod.natCast_eq_natCast_iff', Nat.mod_mod, Nat.mod_mod] at h2
        exact h2
      apply ZMod.val_injective
      have e' : x.val / P = x'.val / P := e
      rw [← Nat.div_add_mod x.val P, ← Nat.div_add_mod x'.val P, e', h1]
    have hsub : A = R.biUnion fun y => {x ∈ A | π x = y} := by
      ext x
      simp only [mem_biUnion, mem_filter, hA, hR, mem_univ, true_and]
      exact ⟨fun h => ⟨π x, h, h, rfl⟩, fun ⟨_, _, h, _⟩ => h⟩
    rw [hsub]
    refine card_biUnion_le.trans ((sum_le_sum hfib).trans ?_)
    rw [sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_right _ hR2
  refine hSG.trans ?_
  exact_mod_cast hGA.trans (Nat.mul_le_mul_right _ hAcard)

/-- A lower bound for a short exponential sum at a point close to an integer. -/
lemma fejer_lower (M J : ℕ) [NeZero M] (w : ℤ) (h : 4 * ((J : ℤ) * |w|) ≤ M) :
    (J : ℝ) ^ 2 / 2 ≤ normSq (∑ k ∈ range J, ZMod.stdAddChar (((k : ℤ) * w : ℤ) : ZMod M)) := by
  have hMR : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  set θ : ℝ := 2 * Real.pi * w / M with hθ
  set F := ∑ k ∈ range J, ZMod.stdAddChar (((k : ℤ) * w : ℤ) : ZMod M) with hF
  have hF' : F = ∑ k ∈ range J, exp (((k : ℝ) * θ : ℝ) * I) := by
    refine sum_congr rfl fun k _ => ?_
    rw [ZMod.stdAddChar_coe, hθ]
    congr 1
    push_cast
    ring
  set u : ℂ := exp ((-(((J : ℝ) - 1) / 2 * θ) : ℝ) * I) with hu
  have hre : (u * F).re = ∑ k ∈ range J, Real.cos (((k : ℝ) - ((J : ℝ) - 1) / 2) * θ) := by
    rw [hF', mul_sum, re_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [hu, ← Complex.exp_add, ← add_mul, ← ofReal_add, exp_ofReal_mul_I_re]
    congr 1
    ring
  have hcos : ∀ k ∈ range J, Real.sqrt 2 / 2
      ≤ Real.cos (((k : ℝ) - ((J : ℝ) - 1) / 2) * θ) := by
    intro k hk
    rw [mem_range] at hk
    have h1 : |(k : ℝ) - ((J : ℝ) - 1) / 2| ≤ J / 2 := by
      have a : (k : ℝ) + 1 ≤ J := by exact_mod_cast hk
      have b : (0 : ℝ) ≤ k := Nat.cast_nonneg _
      rw [abs_le]; constructor <;> linarith
    have h2 : |θ| = 2 * Real.pi * |(w : ℝ)| / M := by
      rw [hθ, abs_div, abs_mul, abs_of_pos Real.two_pi_pos, abs_of_pos hMR]
    have h3 : |((k : ℝ) - ((J : ℝ) - 1) / 2) * θ| ≤ Real.pi / 4 := by
      rw [abs_mul]
      refine (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)).trans ?_
      have h4 : 4 * ((J : ℝ) * |(w : ℝ)|) ≤ M := by exact_mod_cast h
      rw [h2]
      have e : (J : ℝ) / 2 * (2 * Real.pi * |(w : ℝ)| / M)
          = Real.pi * ((J : ℝ) * |(w : ℝ)|) / M := by ring
      rw [e, div_le_iff₀ hMR]
      have := mul_le_mul_of_nonneg_left h4 Real.pi_pos.le
      linarith
    rw [← Real.cos_pi_div_four, ← Real.cos_abs (((k : ℝ) - ((J : ℝ) - 1) / 2) * θ)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) h3
  have hsum := sum_le_sum hcos
  rw [sum_const, card_range, nsmul_eq_mul, ← hre] at hsum
  have hnu : normSq u = 1 := by
    rw [hu, normSq_eq_norm_sq, norm_exp_ofReal_mul_I, one_pow]
  have h1 : (u * F).re * (u * F).re ≤ normSq F := by
    have := re_sq_le_normSq (u * F)
    rwa [normSq_mul, hnu, one_mul] at this
  have h0 : (0 : ℝ) ≤ J * (Real.sqrt 2 / 2) := by positivity
  have h2 := mul_le_mul hsum hsum h0 (h0.trans hsum)
  have e : (J : ℝ) * (Real.sqrt 2 / 2) * (J * (Real.sqrt 2 / 2)) = (J : ℝ) ^ 2 / 2 := by
    have : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    linear_combination ((J : ℝ) ^ 2 / 4) * this
  rw [e] at h2
  exact h2.trans h1

/-- The second moment of the Fejér kernel over the hyperbola. -/
lemma sum_kernel_le (hP : P.Prime) (c : ℤ) (hc : c ≠ 0) (hcP : c.natAbs < P) (J : ℕ)
    (hJP : J ≤ P) :
    ∑ s ∈ hyp K P c,
        normSq (∑ k ∈ range J, ZMod.stdAddChar ((k : ZMod ((K * P) ^ 2)) * s.1))
          * normSq (∑ l ∈ range J, ZMod.stdAddChar ((l : ZMod ((K * P) ^ 2)) * s.2))
      ≤ (J : ℝ) ^ 2 * (((K * P) ^ 2 : ℕ) * c.natAbs)
        + (J : ℝ) ^ 4 * (2 * (K ^ 2 * P) * c.natAbs) := by
  set M := (K * P) ^ 2 with hM
  set ψ : ZMod M → ℂ := fun x => ZMod.stdAddChar x with hψ
  have hsq : ∀ x : ZMod M, ((normSq (∑ k ∈ range J, ψ ((k : ZMod M) * x)) : ℝ) : ℂ)
      = ∑ k ∈ range J, ∑ k' ∈ range J, ψ ((((k : ℤ) - k' : ℤ) : ZMod M) * x) := by
    intro x
    rw [normSq_eq_conj_mul_self, mul_comm, map_sum, sum_mul_sum]
    refine sum_congr rfl fun k _ => sum_congr rfl fun k' _ => ?_
    simp only [hψ]
    rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul]
    congr 1
    push_cast
    ring
  have hexp : ((∑ s ∈ hyp K P c, normSq (∑ k ∈ range J, ψ ((k : ZMod M) * s.1))
        * normSq (∑ l ∈ range J, ψ ((l : ZMod M) * s.2)) : ℝ) : ℂ)
      = ∑ a ∈ range J ×ˢ range J, ∑ b ∈ range J ×ˢ range J,
          Ssum K P c ((a.1 : ℤ) - a.2) ((b.1 : ℤ) - b.2) := by
    push_cast
    simp only [hsq, Ssum, sum_product]
    have e : ∀ s : ZMod M × ZMod M,
        (∑ k ∈ range J, ∑ k' ∈ range J, ψ ((((k : ℤ) - k' : ℤ) : ZMod M) * s.1))
          * (∑ l ∈ range J, ∑ l' ∈ range J, ψ ((((l : ℤ) - l' : ℤ) : ZMod M) * s.2))
        = ∑ k ∈ range J, ∑ k' ∈ range J, ∑ l ∈ range J, ∑ l' ∈ range J,
            ψ ((((k : ℤ) - k' : ℤ) : ZMod M) * s.1
              + (((l : ℤ) - l' : ℤ) : ZMod M) * s.2) := by
      intro s
      rw [sum_mul]
      refine sum_congr rfl fun k _ => ?_
      rw [sum_mul]
      refine sum_congr rfl fun k' _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun l _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun l' _ => ?_
      simp only [hψ, AddChar.map_add_eq_mul]
    rw [sum_congr rfl fun s _ => e s]
    simp only [hψ]
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun k' _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun l _ => ?_
    rw [sum_comm]
  set E : ℝ := 2 * (K ^ 2 * P) * c.natAbs with hE
  set E0 : ℝ := (M : ℕ) * c.natAbs with hE0
  have hbound : ∀ a ∈ range J ×ˢ range J, ∀ b ∈ range J ×ˢ range J,
      ‖Ssum K P c ((a.1 : ℤ) - a.2) ((b.1 : ℤ) - b.2)‖
        ≤ E + if a.1 = a.2 ∧ b.1 = b.2 then E0 else 0 := by
    intro a ha b hb
    rw [mem_product, mem_range, mem_range] at ha hb
    have hE' : 0 ≤ E := by positivity
    split_ifs with h
    · have h1 := (norm_Ssum_le_card (K := K) (P := P) c ((a.1 : ℤ) - a.2) ((b.1 : ℤ) - b.2))
      have h2 : (#(hyp K P c) : ℝ) ≤ E0 := by
        rw [hE0]; exact_mod_cast card_hyp (K := K) (P := P) c hc
      linarith
    · rw [add_zero]
      refine norm_Ssum_le hP c _ _ hc hcP (by omega) (by omega) ?_
      rintro ⟨h1, h2⟩
      exact h ⟨by omega, by omega⟩
  have h1 := congrArg norm hexp
  rw [Complex.norm_real, Real.norm_of_nonneg
    (sum_nonneg fun s _ => mul_nonneg (normSq_nonneg _) (normSq_nonneg _))] at h1
  change _ ≤ (J : ℝ) ^ 2 * E0 + (J : ℝ) ^ 4 * E
  rw [h1]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun a ha =>
    (norm_sum_le _ _).trans (sum_le_sum (hbound a ha))).trans ?_)
  simp only [sum_add_distrib, sum_const, card_product, card_range, nsmul_eq_mul]
  have hdiag : ∑ a ∈ range J ×ˢ range J, ∑ b ∈ range J ×ˢ range J,
      (if a.1 = a.2 ∧ b.1 = b.2 then E0 else 0) = (J : ℝ) ^ 2 * E0 := by
    have hd : ∑ a ∈ range J ×ˢ range J, (if a.1 = a.2 then (1 : ℝ) else 0) = J := by
      rw [sum_product]
      simp only [sum_ite_eq]
      rw [sum_ite_mem, inter_self, sum_const, card_range, nsmul_eq_mul, mul_one]
    have e : ∀ a b : ℕ × ℕ, (if a.1 = a.2 ∧ b.1 = b.2 then E0 else 0)
        = E0 * ((if a.1 = a.2 then (1 : ℝ) else 0) * (if b.1 = b.2 then 1 else 0)) := by
      intro a b
      by_cases h : a.1 = a.2 <;> by_cases h' : b.1 = b.2 <;> simp [h, h']
    simp only [e, ← mul_sum, ← sum_mul]
    rw [hd]
    ring
  rw [hdiag]
  push_cast
  apply le_of_eq
  ring

end Expsum

/-- Estimate (8). -/
lemma Spairs_large (D : ℕ) (K P : ℕ) (hK : 0 < K) (hP : P.Prime) (hPD : D * D < P)
    (r1 r2 : ℤ) (X : ℕ) (h1 : r1 ≠ 0) (h2 : r2 ≠ 0) (hr1 : |r1| ≤ D) (hr2 : |r2| ≤ D)
    (hDX : D ≤ X) (hX : 10 * X ≤ (K * P) ^ 2) (hXP : (K * P) ^ 2 ≤ 8 * X * P) :
    (#(Spairs ((K * P) ^ 2) r1 r2 X) : ℝ)
      ≤ 1024 * (D : ℝ) ^ 2 * ((X : ℝ) ^ 2 / ((K * P) ^ 2 : ℕ) + ((K * P) ^ 2 : ℕ) / P) := by
  set M := (K * P) ^ 2 with hM
  have hMpos : 0 < M := pow_pos (Nat.mul_pos hK hP.pos) 2
  have : NeZero ((K * P) ^ 2) := ⟨by rw [← hM]; omega⟩
  have : NeZero M := ⟨by omega⟩
  set c : ℤ := -(r1 * r2) with hc
  have hc0 : c ≠ 0 := neg_ne_zero.mpr (mul_ne_zero h1 h2)
  have hcabs : c.natAbs ≤ D * D := by
    rw [hc, Int.natAbs_neg, Int.natAbs_mul]
    have a := abs_le.mp hr1
    have b := abs_le.mp hr2
    exact Nat.mul_le_mul (by omega) (by omega)
  have hD1 : 1 ≤ D := by
    have := abs_le.mp hr1
    omega
  set J : ℕ := M / (8 * X) with hJ
  have hXpos : 0 < X := by omega
  have hJ1 : 1 ≤ J := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hJmul : J * (8 * X) ≤ M := Nat.div_mul_le_self _ _
  have hJlow : M ≤ 16 * X * J := by
    have h3 : M < 8 * X * (J + 1) := by rw [hJ]; exact Nat.lt_mul_div_succ _ (by omega)
    have h4 : 8 * X * 1 ≤ 8 * X * J := Nat.mul_le_mul_left _ hJ1
    have h5 : 8 * X * (J + 1) = 8 * X * J + 8 * X * 1 := by ring
    have h6 : 16 * X * J = 8 * X * J + 8 * X * J := by ring
    omega
  have hJP : J ≤ P := by
    refine Nat.div_le_of_le_mul ?_
    rw [Nat.mul_assoc] at hXP ⊢
    rw [hM]; exact hM ▸ hXP
  set F : ZMod M → ℝ := fun x => normSq (∑ k ∈ range J, ZMod.stdAddChar ((k : ZMod M) * x)) with hF
  set box : Finset (ZMod M × ZMod M) :=
    (Spairs M r1 r2 X).image fun q => ((((q.1 : ℤ) + r1 : ℤ) : ZMod M),
      (((q.2 : ℤ) - r2 : ℤ) : ZMod M)) with hbox
  have hcardbox : #box = #(Spairs M r1 r2 X) := by
    refine card_image_of_injOn fun q hq q' hq' e => ?_
    have a := (mem_filter.mp (mem_coe.mp hq)).1
    have b := (mem_filter.mp (mem_coe.mp hq')).1
    rw [mem_product, mem_Icc, mem_Icc] at a b
    have inj : ∀ u v : ℕ, ∀ r : ℤ, u ≤ X → v ≤ X →
        (((u : ℤ) + r : ℤ) : ZMod M) = (((v : ℤ) + r : ℤ) : ZMod M) → u = v := by
      intro u v r hu hv h
      have h3 : (u : ZMod M) = (v : ZMod M) := by
        push_cast at h
        exact add_right_cancel h
      rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h3
      exact h3
    simp only [Prod.mk.injEq, sub_eq_add_neg] at e
    exact Prod.ext (inj _ _ _ a.1.2 b.1.2 e.1) (inj _ _ _ a.2.2 b.2.2 e.2)
  have hsub : box ⊆ hyp K P c := by
    intro s hs
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hs
    obtain ⟨_, _, hdvd⟩ := mem_filter.mp hq
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    have h3 : ((((q.1 : ℤ) + r1) * ((q.2 : ℤ) - r2) - c : ℤ) : ZMod M) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      have e : ((q.1 : ℤ) + r1) * ((q.2 : ℤ) - r2) - c
          = (q.1 : ℤ) * q.2 + r1 * q.2 - r2 * q.1 := by rw [hc]; ring
      rw [e]; exact hdvd
    rw [Int.cast_sub, Int.cast_mul, sub_eq_zero] at h3
    exact h3
  have hlow : ∀ s ∈ box, (J : ℝ) ^ 2 / 2 ≤ F s.1 ∧ (J : ℝ) ^ 2 / 2 ≤ F s.2 := by
    intro s hs
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hs
    have a := (mem_filter.mp hq).1
    rw [mem_product, mem_Icc, mem_Icc] at a
    have key : ∀ w : ℤ, |w| ≤ 2 * X → (J : ℝ) ^ 2 / 2 ≤ F (w : ZMod M) := by
      intro w hw
      have h3 : 4 * ((J : ℤ) * |w|) ≤ M := by
        have h4 : 4 * ((J : ℤ) * |w|) ≤ (J : ℤ) * (8 * X) := by
          have := mul_le_mul_of_nonneg_left hw (show (0 : ℤ) ≤ J by positivity)
          linarith
        exact h4.trans (by exact_mod_cast hJmul)
      have := fejer_lower M J w h3
      simpa only [hF, Int.cast_mul, Int.cast_natCast] using this
    have b1 := abs_le.mp hr1
    have b2 := abs_le.mp hr2
    exact ⟨key _ (abs_le.mpr (by omega)), key _ (abs_le.mpr (by omega))⟩
  have hcP : c.natAbs < P := lt_of_le_of_lt hcabs hPD
  have hker := sum_kernel_le (K := K) (P := P) hP c hc0 hcP J hJP
  have hchain : (#box : ℝ) * ((J : ℝ) ^ 2 / 2 * ((J : ℝ) ^ 2 / 2))
      ≤ (J : ℝ) ^ 2 * (M * c.natAbs) + (J : ℝ) ^ 4 * (2 * (K ^ 2 * P) * c.natAbs) := by
    have h3 : ∑ s ∈ box, (J : ℝ) ^ 2 / 2 * ((J : ℝ) ^ 2 / 2) ≤ ∑ s ∈ box, F s.1 * F s.2 :=
      sum_le_sum fun s hs => mul_le_mul (hlow s hs).1 (hlow s hs).2 (by positivity)
        (normSq_nonneg _)
    rw [sum_const, nsmul_eq_mul] at h3
    refine h3.trans (le_trans ?_ hker)
    exact sum_le_sum_of_subset_of_nonneg hsub fun s _ _ =>
      mul_nonneg (normSq_nonneg _) (normSq_nonneg _)
  rw [hcardbox] at hchain
  set n : ℝ := ((#(Spairs M r1 r2 X) : ℕ) : ℝ) with hn
  have hJR : (0 : ℝ) < J := by exact_mod_cast hJ1
  have hMR : (0 : ℝ) < M := by exact_mod_cast hMpos
  have hPR : (0 : ℝ) < P := by exact_mod_cast hP.pos
  have hXR : (0 : ℝ) < X := by exact_mod_cast hXpos
  have hcR : (c.natAbs : ℝ) ≤ (D : ℝ) ^ 2 := by
    rw [sq]; exact_mod_cast hcabs
  have hK2P : (K : ℝ) ^ 2 * P = M / P := by
    rw [hM]; push_cast; field_simp
  have h4 : n ≤ 4 * (M : ℝ) * c.natAbs / (J : ℝ) ^ 2 + 8 * ((M : ℝ) / P) * c.natAbs := by
    have e : (4 * (M : ℝ) * c.natAbs / (J : ℝ) ^ 2 + 8 * ((M : ℝ) / P) * c.natAbs)
        * ((J : ℝ) ^ 2 / 2 * ((J : ℝ) ^ 2 / 2))
        = (J : ℝ) ^ 2 * (M * c.natAbs) + (J : ℝ) ^ 4 * (2 * (M / P) * c.natAbs) := by
      field_simp
      ring
    rw [hK2P] at hchain
    exact le_of_mul_le_mul_right (hchain.trans_eq e.symm) (by positivity)
  have h5 : (M : ℝ) / (J : ℝ) ^ 2 ≤ 256 * ((X : ℝ) ^ 2 / M) := by
    have h6 : (M : ℝ) ≤ 16 * X * J := by exact_mod_cast hJlow
    have h7 := mul_le_mul h6 h6 hMR.le (by positivity)
    rw [div_le_iff₀ (by positivity)]
    have e : 256 * ((X : ℝ) ^ 2 / M) * (J : ℝ) ^ 2 = (16 * X * J) * (16 * X * J) / M := by ring
    rw [e, le_div_iff₀ hMR]
    exact h7
  have h8 : 4 * (M : ℝ) * c.natAbs / (J : ℝ) ^ 2 ≤ 1024 * (D : ℝ) ^ 2 * ((X : ℝ) ^ 2 / M) := by
    have e : 4 * (M : ℝ) * c.natAbs / (J : ℝ) ^ 2 = 4 * c.natAbs * ((M : ℝ) / (J : ℝ) ^ 2) := by
      ring
    rw [e]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hcR (by norm_num : (0 : ℝ) ≤ 4)) h5
      (by positivity) (by positivity)).trans_eq (by ring)
  have h9 : 8 * ((M : ℝ) / P) * c.natAbs ≤ 1024 * (D : ℝ) ^ 2 * ((M : ℝ) / P) := by
    have h10 : 0 ≤ (D : ℝ) ^ 2 * ((M : ℝ) / P) := by positivity
    have h11 := mul_le_mul_of_nonneg_left hcR (show 0 ≤ 8 * ((M : ℝ) / P) by positivity)
    linarith
  rw [mul_add]
  linarith

/-! ### The sum of the reciprocal step sizes -/

/-- The pairs `{2 j, 2 j + 1}` outside the set-aside intervals with both gcds below `D`. -/
noncomputable def badPairs (D M : ℕ) : Finset ℕ := by
  classical
  exact (range (M / 2)).filter fun j =>
    Nat.gcd (2 * j) M < D ∧ Nat.gcd (2 * j + 1) M < D ∧ ¬ Aside D M (2 * j)

/-- The larger step size of a pair. -/
noncomputable def Qmax (D M j : ℕ) : ℕ := max (qsite D M (2 * j)) (qsite D M (2 * j + 1))

/-- `B_M`. -/
noncomputable def Bsum (D M : ℕ) : ℝ := ∑ j ∈ badPairs D M, 1 / (Qmax D M j : ℝ)

/-- The number of sites with a gcd below `D`. -/
def Zcount (D M : ℕ) : ℕ := #{i ∈ range M | Nat.gcd i M < D}

/-- The remainders allowed at sites with a small gcd. -/
def remainders (D : ℕ) : Finset ℤ := (Icc (-(D : ℤ)) D).erase 0

/-- The number of bad pairs with small steps is controlled by the factorization counts. -/
lemma card_Qmax_le {D M X : ℕ} (hD : 0 < D) (hM : 2 * D < M)
    (hbM : ∀ b, 0 < b → b ≤ 2 * D → 2 * b ∣ M) :
    #{j ∈ badPairs D M | Qmax D M j ≤ X}
      ≤ D * ∑ r ∈ remainders D ×ˢ remainders D, #(Spairs M r.1 r.2 X) := by
  classical
  set T := {j ∈ badPairs D M | Qmax D M j ≤ X} with hT
  have hMpos : 0 < M := by omega
  have hDM : D ∣ M := (dvd_mul_left D 2).trans (hbM D hD (by omega))
  have heven : Even M := even_iff_two_dvd.mpr (by simpa using hbM 1 one_pos (by omega))
  have hdata : ∀ j ∈ T, ∃ d : ℤ × ℤ × ℕ × ℕ, d.1 ∈ remainders D ∧ d.2.1 ∈ remainders D ∧
      (d.2.2.1, d.2.2.2) ∈ Spairs M d.1 d.2.1 X ∧
      (M : ℤ) ∣ (2 * j : ℤ) * d.2.2.1 - d.1 := by
    intro j hj
    rw [hT, mem_filter, badPairs, mem_filter, mem_range] at hj
    obtain ⟨⟨hjM, hg1, hg2, haside⟩, hQ⟩ := hj
    have h2j : 2 * j + 1 < M := by
      have := Nat.even_iff.mp heven
      omega
    set q1 := qsite D M (2 * j) with hq1
    set q2 := qsite D M (2 * j + 1) with hq2
    obtain ⟨a1, _, k1, hk1, hne1, hr1⟩ :=
      qsite_small hD hDM (by omega) (show 2 * j < M by omega) hg1
    obtain ⟨a2, _, k2, hk2, hne2, hr2⟩ := qsite_small hD hDM (by omega) h2j hg2
    rw [← hq1] at a1 hk1 hne1 hr1
    rw [← hq2] at a2 hk2 hne2 hr2
    set r1 : ℤ := ((2 * j : ℕ) : ℤ) * q1 - k1 * M with hr1d
    set r2 : ℤ := ((2 * j + 1 : ℕ) : ℤ) * q2 - k2 * M with hr2d
    set h : ℤ := (k2 : ℤ) * q1 - k1 * q2 with hh
    have hid : (q1 : ℤ) * q2 + r1 * q2 - r2 * q1 = h * M := by
      rw [hr1d, hr2d, hh]; push_cast; ring
    have hh0 : h ≠ 0 := by
      intro h0
      apply haside
      have hkq : k1 * q2 = k2 * q1 := by
        have : (k1 : ℤ) * q2 = k2 * q1 := by omega
        exact_mod_cast this
      set g := Nat.gcd k1 q1 with hg
      have hg0 : 0 < g := Nat.gcd_pos_of_pos_right _ (by omega)
      set p := k1 / g with hp
      set b := q1 / g with hb
      have hpg : p * g = k1 := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
      have hbg : b * g = q1 := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
      have hcop : Nat.Coprime p b := Nat.coprime_div_gcd_div_gcd hg0
      have hb0 : 0 < b := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right _ _)) hg0
      have hpb : p ≤ b := Nat.div_le_div_right hk1
      have hkq' : p * q2 = k2 * b := by
        refine Nat.eq_of_mul_eq_mul_right hg0 ?_
        calc p * q2 * g = (p * g) * q2 := by ring
          _ = k2 * (b * g) := by rw [hpg, hbg, hkq]
          _ = k2 * b * g := by ring
      have hbq2 : b ∣ q2 := hcop.symm.dvd_of_dvd_mul_left ⟨k2, by rw [hkq', Nat.mul_comm]⟩
      obtain ⟨t, ht⟩ := hbq2
      have hk2p : k2 = p * t := by
        refine Nat.eq_of_mul_eq_mul_right hb0 ?_
        rw [← hkq', ht]; ring
      have ht0 : 0 < t := Nat.pos_of_ne_zero fun h => by rw [h, Nat.mul_zero] at ht; omega
      -- both sites are within `D` of `p M / b`
      have d1 : |((2 * j : ℕ) : ℤ) * b - p * M| ≤ D := by
        have e : r1 = (g : ℤ) * (((2 * j : ℕ) : ℤ) * b - p * M) := by
          rw [hr1d, ← hbg, ← hpg]; push_cast; ring
        have h3 : |((2 * j : ℕ) : ℤ) * b - p * M| ≤ |r1| := by
          rw [e, abs_mul, abs_of_nonneg (show (0 : ℤ) ≤ g by positivity)]
          exact le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast hg0)
        exact h3.trans hr1
      have d2 : |((2 * j + 1 : ℕ) : ℤ) * b - p * M| ≤ D := by
        have e : r2 = (t : ℤ) * (((2 * j + 1 : ℕ) : ℤ) * b - p * M) := by
          rw [hr2d, ht, hk2p]; push_cast; ring
        have h3 : |((2 * j + 1 : ℕ) : ℤ) * b - p * M| ≤ |r2| := by
          rw [e, abs_mul, abs_of_nonneg (show (0 : ℤ) ≤ t by positivity)]
          exact le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast ht0)
        exact h3.trans hr2
      have hb2 : b ≤ 2 * D := by
        have a := abs_le.mp d1
        have c := abs_le.mp d2
        have e : ((2 * j + 1 : ℕ) : ℤ) * b = ((2 * j : ℕ) : ℤ) * b + b := by push_cast; ring
        omega
      have hbM' : b ∣ M := (dvd_mul_left b 2).trans (hbM b hb0 hb2)
      set z := p * (M / b) with hz
      have hMb : M / b * b = M := Nat.div_mul_cancel hbM'
      have hMb0 : 0 < M / b := Nat.div_pos (Nat.le_of_dvd hMpos hbM') hb0
      have hzM : z ≤ M := by
        calc z ≤ b * (M / b) := Nat.mul_le_mul_right _ hpb
          _ = M := by rw [Nat.mul_comm, hMb]
      have hgcd : Nat.gcd z M = M / b := by
        calc Nat.gcd z M = Nat.gcd (p * (M / b)) (b * (M / b)) := by
              rw [hz, Nat.mul_comm b, hMb]
          _ = M / b := by rw [Nat.gcd_mul_right, hcop.gcd_eq_one, Nat.one_mul]
      have hz2 : |((2 * j : ℕ) : ℤ) - z| ≤ D := by
        have e : ((2 * j : ℕ) : ℤ) * b - p * M = (((2 * j : ℕ) : ℤ) - z) * b := by
          have : (M : ℤ) = ((M / b : ℕ) : ℤ) * b := by exact_mod_cast hMb.symm
          rw [this, hz]; push_cast; ring
        rw [e, abs_mul, abs_of_nonneg (show (0 : ℤ) ≤ b by positivity)] at d1
        exact le_trans (le_mul_of_one_le_right (abs_nonneg _) (by exact_mod_cast hb0)) d1
      have hz3 := abs_le.mp hz2
      refine ⟨z, ⟨hzM, ?_⟩, by omega, by omega⟩
      rw [hgcd, Nat.div_div_self hbM' hMpos.ne']
      exact hb2
    have hdvd : (M : ℤ) ∣ (q1 : ℤ) * q2 + r1 * q2 - r2 * q1 := ⟨h, by rw [hid, mul_comm]⟩
    have hne : (q1 : ℤ) * q2 + r1 * q2 - r2 * q1 ≠ 0 := by
      rw [hid]; exact mul_ne_zero hh0 (by exact_mod_cast hMpos.ne')
    have hmem : ∀ r : ℤ, r ≠ 0 → |r| ≤ D → r ∈ remainders D := fun r h0 h1 =>
      mem_erase.mpr ⟨h0, mem_Icc.mpr (abs_le.mp h1)⟩
    refine ⟨(r1, r2, q1, q2), hmem r1 hne1 hr1, hmem r2 hne2 hr2, ?_, ?_⟩
    · have hQ' : q1 ≤ X ∧ q2 ≤ X := max_le_iff.mp hQ
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨a1, hQ'.1⟩, mem_Icc.mpr ⟨a2, hQ'.2⟩⟩,
        hne, hdvd⟩
    · refine ⟨k1, ?_⟩
      rw [hr1d]; push_cast; ring
  choose! d hd1 hd2 hd3 hd4 using hdata
  set U : Finset (ℤ × ℤ × ℕ × ℕ) := (remainders D ×ˢ remainders D).biUnion fun r =>
    (Spairs M r.1 r.2 X).image fun q => (r.1, r.2, q.1, q.2) with hU
  have hmaps : ∀ j ∈ T, d j ∈ U := by
    intro j hj
    refine mem_biUnion.mpr ⟨((d j).1, (d j).2.1), mem_product.mpr ⟨hd1 j hj, hd2 j hj⟩,
      mem_image.mpr ⟨((d j).2.2.1, (d j).2.2.2), hd3 j hj, rfl⟩⟩
  have hfib : ∀ u ∈ U, #{j ∈ T | d j = u} ≤ D := by
    intro u _
    rcases {j ∈ T | d j = u}.eq_empty_or_nonempty with h0 | ⟨j0, hj0⟩
    · simp [h0]
    rw [mem_filter] at hj0
    have hr : u.1 ∈ remainders D := hj0.2 ▸ hd1 j0 hj0.1
    obtain ⟨hr0, hrD⟩ := mem_erase.mp hr
    rw [mem_Icc] at hrD
    set q := u.2.2.1 with hq
    have hc : u.1.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hr0
    have : NeZero M := ⟨hMpos.ne'⟩
    have h1 := card_solutions (M := M) u.1 hr0 (q : ZMod M)
    have h2 : #{j ∈ T | d j = u} ≤ #{y : ZMod M | (q : ZMod M) * y = (u.1 : ZMod M)} := by
      have hlt : ∀ j ∈ {j ∈ T | d j = u}, 2 * j < M := by
        intro j hj
        have h3 := (mem_filter.mp (mem_filter.mp hj).1).1
        rw [badPairs, mem_filter, mem_range] at h3
        omega
      refine card_le_card_of_injOn (fun j => ((2 * j : ℕ) : ZMod M)) (fun j hj => ?_)
        fun j hj j' hj' e => ?_
      · rw [mem_coe] at hj ⊢
        have h3 := mem_filter.mp hj
        have h4 := hd4 j h3.1
        rw [h3.2] at h4
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        have h5 : (((2 * j : ℤ) * q - u.1 : ℤ) : ZMod M) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h4
        push_cast at h5 ⊢
        rw [mul_comm]
        exact sub_eq_zero.mp h5
      · have a := hlt j (mem_coe.mp hj)
        have b := hlt j' (mem_coe.mp hj')
        simp only at e
        rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt a, Nat.mod_eq_of_lt b] at e
        omega
    have h3 : u.1.natAbs ≤ D := by omega
    exact h2.trans (h1.trans h3)
  have h1 := card_le_mul_card_image_of_maps_to hmaps D hfib
  have h2 : #U ≤ ∑ r ∈ remainders D ×ˢ remainders D, #(Spairs M r.1 r.2 X) :=
    card_biUnion_le.trans (sum_le_sum fun r _ => card_image_le)
  exact h1.trans (Nat.mul_le_mul_left _ h2)

set_option maxHeartbeats 1000000 in
-- one long limit argument with many local estimates
/-- **The numerical input of the block lemma** (the bound on `Z` and (5)). -/
theorem numbers_small (D : ℕ) (hD : 10 ≤ D) (η : ℝ) (hη : 0 < η) (N : ℕ) :
    ∃ M, N ≤ M ∧ (∀ b, 0 < b → b ≤ 2 * D → 2 * b ∣ M) ∧
      (Zcount D M : ℝ) ≤ η * M ∧ Bsum D M ≤ η := by
  classical
  obtain ⟨K1, hK1, hsmall⟩ := Spairs_small D
  set R := remainders D ×ˢ remainders D with hR
  set K3 : ℝ := 2 * D * #R * (K1 + 1024 * (D : ℝ) ^ 2) + 1 with hK3
  have hK3pos : 0 < K3 := by positivity
  set ε : ℝ := min (1 / 10) (η / (6 * K3)) with hε
  have hε0 : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε10 : ε ≤ 1 / 10 := min_le_left _ _
  have hεη : K3 * (2 * ε) ≤ η / 3 := by
    have h1 : ε ≤ η / (6 * K3) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  -- choose `L`
  have hpow : Tendsto (fun n : ℕ => K3 * (82 * (n : ℝ) ^ (-((1 : ℝ) / 20)))) atTop (𝓝 0) := by
    have := ((tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 20 by norm_num)).comp
      tendsto_natCast_atTop_atTop).const_mul (K3 * 82)
    rw [mul_zero] at this
    refine this.congr fun n => ?_
    simp only [Function.comp]
    ring
  obtain ⟨n0, hn0⟩ := eventually_atTop.mp
    (hpow.eventually (gt_mem_nhds (show (0 : ℝ) < η / 3 by positivity)))
  obtain ⟨L, hL1, hL2⟩ := (((tendsto_midPrimes D).eventually
    (gt_mem_nhds (lt_min hη (show (0 : ℝ) < ε * η / 3 by positivity)))).and
    (eventually_ge_atTop (N + n0 + 4 * D + 16 * (D + 1) ^ 2))).exists
  set K := (Icc 1 L).lcm id with hKd
  have hdvdK : ∀ n, 0 < n → n ≤ L → n ∣ K := fun n h1 h2 =>
    dvd_lcm (f := id) (mem_Icc.mpr ⟨h1, h2⟩)
  have hK0 : 0 < K := by
    refine Nat.pos_of_ne_zero fun h => ?_
    rw [hKd, Finset.lcm_eq_zero_iff] at h
    obtain ⟨x, hx, h0⟩ := h
    have := (mem_Icc.mp hx).1
    simp only [id] at h0
    omega
  have hLK : L ≤ K := Nat.le_of_dvd hK0 (hdvdK L (by omega) le_rfl)
  obtain ⟨P, hPge, hP⟩ := Nat.exists_infinite_primes (K ^ 4 + D * D + 1)
  set M := (K * P) ^ 2 with hM
  have hLM : L ≤ M := by
    refine hLK.trans ((Nat.le_mul_of_pos_right K hP.pos).trans (Nat.le_self_pow two_ne_zero _))
  have hMpos : 0 < M := by omega
  have hbM : ∀ b, 0 < b → b ≤ 2 * D → 2 * b ∣ M := by
    intro b hb h2
    refine dvd_pow (Dvd.dvd.mul_right ?_ P) two_ne_zero
    exact hdvdK (2 * b) (by omega) (by omega)
  have hDM : D ∣ M := (dvd_mul_left D 2).trans (hbM D (by omega) (by omega))
  have h16 : 16 * (D + 1) ^ 2 ≤ M := by omega
  have hDltM : D < M := by omega
  have hMR : (0 : ℝ) < M := by exact_mod_cast hMpos
  have hPR : (0 : ℝ) < P := by exact_mod_cast hP.pos
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hMpos
  have hZ : (Zcount D M : ℝ) ≤ M * ∏ p ∈ midPrimes D L, (1 - (p : ℝ)⁻¹) := by
    refine card_small_gcd (fun p hp => ?_) hMpos
    rw [midPrimes, mem_filter, mem_Icc] at hp
    exact dvd_pow (Dvd.dvd.mul_right (hdvdK p hp.2.pos hp.1.2) P) two_ne_zero
  have hZη : (Zcount D M : ℝ) ≤ η * M := by
    refine hZ.trans ?_
    rw [mul_comm η]
    exact mul_le_mul_of_nonneg_left (hL1.le.trans (min_le_left _ _)) hMR.le
  have hZε : (Zcount D M : ℝ) / (ε * M) ≤ η / 3 := by
    rw [div_le_iff₀ (by positivity)]
    refine hZ.trans ?_
    have := mul_le_mul_of_nonneg_left (hL1.le.trans (min_le_right _ _)) hMR.le
    linarith
  refine ⟨M, by omega, hbM, hZη, ?_⟩
  -- sizes of `P`
  have hPM : (M : ℝ) ≤ (P : ℝ) ^ ((5 : ℝ) / 2) := by
    have h1 : M ^ 2 ≤ P ^ 5 := by
      have h2 : K ^ 4 ≤ P := by omega
      calc M ^ 2 = K ^ 4 * P ^ 4 := by rw [hM]; ring
        _ ≤ P * P ^ 4 := Nat.mul_le_mul_right _ h2
        _ = P ^ 5 := by ring
    have h3 : (M : ℝ) ^ 2 ≤ ((P : ℝ) ^ ((5 : ℝ) / 2)) ^ 2 := by
      have e : ((P : ℝ) ^ ((5 : ℝ) / 2)) ^ 2 = (P : ℝ) ^ 5 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hPR.le, ← Real.rpow_natCast]
        norm_num
      rw [e]; exact_mod_cast h1
    exact (pow_le_pow_iff_left₀ hMR.le (by positivity) two_ne_zero).mp h3
  have hP25 : (M : ℝ) ^ ((2 : ℝ) / 5) ≤ P := by
    have h1 := Real.rpow_le_rpow hMR.le hPM (show (0 : ℝ) ≤ 2 / 5 by norm_num)
    rw [← Real.rpow_mul hPR.le] at h1
    norm_num at h1 ⊢
    exact h1
  set Y : ℝ := (M : ℝ) ^ ((4 : ℝ) / 5) with hY
  have hYpos : 0 < Y := Real.rpow_pos_of_pos hMR _
  have hDY : (D : ℝ) ≤ Y := by
    have h1 : D ^ 2 ≤ M := le_trans (by nlinarith) h16
    have h2 : (D : ℝ) ≤ (M : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [← Real.sqrt_eq_rpow]
      exact Real.le_sqrt_of_sq_le (by exact_mod_cast h1)
    exact h2.trans (Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num))
  -- the number of bad pairs with `Q ≤ X`
  have hA : ∀ (n : ℕ) (X : ℝ), 0 < X → (n : ℝ) ≤ X → 10 * X ≤ M →
      2 * (#{j ∈ badPairs D M | Qmax D M j ≤ n} : ℝ) / X
        ≤ K3 * ((M : ℝ) ^ (-((1 : ℝ) / 10)) + X / M + (M : ℝ) ^ ((1 : ℝ) / 5) / P) := by
    intro n X hX hnX hXM
    have hn10 : 10 * n ≤ M := by
      have : (10 : ℝ) * n ≤ M := by linarith
      exact_mod_cast this
    have hcard := card_Qmax_le (D := D) (M := M) (X := n) (by omega) (by omega) hbM
    have hcardR : (#{j ∈ badPairs D M | Qmax D M j ≤ n} : ℝ)
        ≤ D * ∑ r ∈ R, (#(Spairs M r.1 r.2 n) : ℝ) := by exact_mod_cast hcard
    have hrem : ∀ r ∈ R, r.1 ≠ 0 ∧ r.2 ≠ 0 ∧ |r.1| ≤ D ∧ |r.2| ≤ D := by
      intro r hr
      rw [hR, mem_product, remainders, mem_erase, mem_erase, mem_Icc, mem_Icc] at hr
      exact ⟨hr.1.1, hr.2.1, abs_le.mpr hr.1.2, abs_le.mpr hr.2.2⟩
    set T1 : ℝ := (M : ℝ) ^ (-((1 : ℝ) / 10)) with hT1
    set T2 : ℝ := X / M with hT2
    set T3 : ℝ := (M : ℝ) ^ ((1 : ℝ) / 5) / P with hT3
    have hT10 : 0 ≤ T1 := by positivity
    have hT20 : 0 ≤ T2 := by positivity
    have hT30 : 0 ≤ T3 := by positivity
    have hper : ∀ r ∈ R, 2 * (#(Spairs M r.1 r.2 n) : ℝ) / X
        ≤ 2 * (K1 + 1024 * (D : ℝ) ^ 2) * (T1 + T2 + T3) := by
      intro r hr
      obtain ⟨a, b, c, d⟩ := hrem r hr
      rw [div_le_iff₀ hX]
      have hK0' : 0 ≤ 1024 * (D : ℝ) ^ 2 := by positivity
      by_cases hnY : (n : ℝ) ≤ Y
      · have h1 := hsmall M r.1 r.2 n h16 a b c d (by omega)
        have h2 : (n : ℝ) ^ 2 ≤ X * Y := by
          rw [sq]; exact mul_le_mul hnX hnY (Nat.cast_nonneg _) hX.le
        have h3 : Y * (M : ℝ) ^ (-(9 : ℝ) / 10) = T1 := by
          rw [hY, hT1, ← Real.rpow_add hMR]
          norm_num
        have h4 : (#(Spairs M r.1 r.2 n) : ℝ) ≤ K1 * X * T1 := by
          refine h1.trans ?_
          have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hK1)
            (Real.rpow_nonneg hMR.le (-(9 : ℝ) / 10))
          refine this.trans_eq ?_
          rw [← h3]; ring
        have h5 : K1 * X * T1 ≤ (K1 + 1024 * (D : ℝ) ^ 2) * (T1 + T2 + T3) * X := by
          have e : K1 * X * T1 = K1 * T1 * X := by ring
          rw [e]
          refine mul_le_mul_of_nonneg_right ?_ hX.le
          exact mul_le_mul (le_add_of_nonneg_right hK0') (by linarith) hT10 (by positivity)
        linarith
      · rw [not_le] at hnY
        have hMnP : M ≤ 8 * n * P := by
          have h1 : (M : ℝ) ≤ Y * (M : ℝ) ^ ((2 : ℝ) / 5) := by
            rw [hY, ← Real.rpow_add hMR]
            conv_lhs => rw [← Real.rpow_one (M : ℝ)]
            exact Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)
          have h2 : (M : ℝ) ≤ n * P := h1.trans
            (mul_le_mul hnY.le hP25 (by positivity) (Nat.cast_nonneg _))
          have h3 : M ≤ n * P := by exact_mod_cast h2
          exact h3.trans (Nat.mul_le_mul_right _ (by omega))
        have hDn : D ≤ n := by exact_mod_cast (hDY.trans hnY.le)
        have h1 := Spairs_large D K P hK0 hP (by omega) r.1 r.2 n a b c d hDn
          (by rw [← hM]; exact hn10) (by rw [← hM]; exact hMnP)
        rw [← hM] at h1
        have h2 : (n : ℝ) ^ 2 / M ≤ T2 * X := by
          have e : T2 * X = X ^ 2 / M := by rw [hT2]; ring
          rw [e]
          exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hnX 2) hMR.le
        have h3 : (M : ℝ) / P ≤ T3 * X := by
          have h4 : (M : ℝ) = (M : ℝ) ^ ((1 : ℝ) / 5) * Y := by
            rw [hY, ← Real.rpow_add hMR]
            norm_num
          have h5 : (M : ℝ) ≤ (M : ℝ) ^ ((1 : ℝ) / 5) * X := by
            conv_lhs => rw [h4]
            exact mul_le_mul_of_nonneg_left (hnY.le.trans hnX) (by positivity)
          have e : T3 * X = (M : ℝ) ^ ((1 : ℝ) / 5) * X / P := by rw [hT3]; ring
          rw [e]
          exact div_le_div_of_nonneg_right h5 hPR.le
        have h4 : (#(Spairs M r.1 r.2 n) : ℝ) ≤ 1024 * (D : ℝ) ^ 2 * ((T2 + T3) * X) := by
          refine h1.trans (mul_le_mul_of_nonneg_left ?_ hK0')
          rw [add_mul]
          exact add_le_add h2 h3
        have h5 : 1024 * (D : ℝ) ^ 2 * ((T2 + T3) * X)
            ≤ (K1 + 1024 * (D : ℝ) ^ 2) * (T1 + T2 + T3) * X := by
          rw [← mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ hX.le
          exact mul_le_mul (le_add_of_nonneg_left hK1) (by linarith) (by positivity)
            (by positivity)
        linarith
    have h1 : 2 * (#{j ∈ badPairs D M | Qmax D M j ≤ n} : ℝ) / X
        ≤ D * ∑ r ∈ R, 2 * (#(Spairs M r.1 r.2 n) : ℝ) / X := by
      rw [← sum_div, ← mul_sum, mul_div_assoc']
      refine div_le_div_of_nonneg_right ?_ hX.le
      linarith
    refine h1.trans ?_
    refine (mul_le_mul_of_nonneg_left (sum_le_sum hper) (Nat.cast_nonneg D)).trans ?_
    rw [sum_const, nsmul_eq_mul]
    have e : (D : ℝ) * ((#R : ℝ) * (2 * (K1 + 1024 * (D : ℝ) ^ 2) * (T1 + T2 + T3)))
        = (K3 - 1) * (T1 + T2 + T3) := by rw [hK3]; ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  -- dyadic decomposition
  set I := Nat.log 2 M + 1 with hI
  set X : ℕ → ℝ := fun i => ε * M / 2 ^ i with hXd
  have hXpos : ∀ i, 0 < X i := fun i => by positivity
  have hQ1 : ∀ j ∈ badPairs D M, 1 ≤ Qmax D M j := by
    intro j hj
    rw [badPairs, mem_filter, mem_range] at hj
    exact le_trans (qsite_pos_le (by omega) hDM hDltM (show 2 * j < M by omega)).1
      (le_max_left _ _)
  have hpt : ∀ j ∈ badPairs D M, 1 / (Qmax D M j : ℝ)
      ≤ 1 / (ε * M) + ∑ i ∈ range I, if Qmax D M j ≤ ⌊X i⌋₊ then 2 / X i else 0 := by
    intro j hj
    have h1 := hQ1 j hj
    have hQR : (0 : ℝ) < Qmax D M j := by exact_mod_cast h1
    have hs0 : 0 ≤ ∑ i ∈ range I, if Qmax D M j ≤ ⌊X i⌋₊ then 2 / X i else 0 :=
      sum_nonneg fun i _ => by
        split_ifs
        · exact (div_pos two_pos (hXpos i)).le
        · exact le_rfl
    by_cases hbig : ε * M < Qmax D M j
    · have := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < ε * M) hbig.le
      linarith
    rw [not_lt] at hbig
    have hex : ∃ i, X i < Qmax D M j := by
      refine ⟨I, lt_of_lt_of_le ?_ (show (1 : ℝ) ≤ Qmax D M j by exact_mod_cast h1)⟩
      rw [hXd]
      dsimp only
      rw [div_lt_one (by positivity)]
      have h2 : M < 2 ^ I := Nat.lt_pow_succ_log_self one_lt_two M
      have h3 : (M : ℝ) < 2 ^ I := by exact_mod_cast h2
      exact lt_of_le_of_lt (mul_le_of_le_one_left hMR.le (by linarith)) h3
    set i1 := Nat.find hex with hi1
    have h2 : X i1 < Qmax D M j := Nat.find_spec hex
    have h3 : i1 ≠ 0 := by
      intro h
      rw [h] at h2
      simp only [hXd, pow_zero, div_one] at h2
      linarith
    obtain ⟨i, hi⟩ : ∃ i, i1 = i + 1 := ⟨i1 - 1, by omega⟩
    have h4 : (Qmax D M j : ℝ) ≤ X i := not_lt.mp (Nat.find_min hex (by omega))
    have h5 : i < I := by
      have : i1 ≤ I := by
        refine Nat.find_min' hex (lt_of_lt_of_le ?_
          (show (1 : ℝ) ≤ Qmax D M j by exact_mod_cast h1))
        simp only [hXd]
        rw [div_lt_one (by positivity)]
        have h6 : M < 2 ^ I := Nat.lt_pow_succ_log_self one_lt_two M
        have h7 : (M : ℝ) < 2 ^ I := by exact_mod_cast h6
        exact lt_of_le_of_lt (mul_le_of_le_one_left hMR.le (by linarith)) h7
      omega
    have h6 : 1 / (Qmax D M j : ℝ) ≤ 2 / X i := by
      have h7 : X (i + 1) = X i / 2 := by simp only [hXd, pow_succ]; ring
      rw [hi, h7] at h2
      rw [div_le_div_iff₀ hQR (hXpos i)]
      linarith
    have h8 : 2 / X i ≤ ∑ i ∈ range I, if Qmax D M j ≤ ⌊X i⌋₊ then 2 / X i else 0 := by
      refine le_trans ?_ (single_le_sum (fun i _ => ?_) (mem_range.mpr h5))
      · rw [ite_eq_left (Nat.le_floor h4)]
      · split_ifs
        · exact (div_pos two_pos (hXpos i)).le
        · exact le_rfl
    have : (0 : ℝ) ≤ 1 / (ε * M) := by positivity
    linarith
  have hbad : (#(badPairs D M) : ℝ) ≤ Zcount D M := by
    refine Nat.cast_le.mpr (card_le_card_of_injOn (fun j => 2 * j) (fun j hj => ?_)
      fun a _ b _ e => by simpa using e)
    rw [mem_coe, badPairs, mem_filter, mem_range] at hj
    rw [mem_coe, mem_filter, mem_range]
    exact ⟨show 2 * j < M by omega, hj.2.1⟩
  have hsum : Bsum D M ≤ (Zcount D M : ℝ) / (ε * M)
      + ∑ i ∈ range I, 2 * (#{j ∈ badPairs D M | Qmax D M j ≤ ⌊X i⌋₊} : ℝ) / X i := by
    refine (sum_le_sum hpt).trans ?_
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, sum_comm]
    refine add_le_add ?_ (le_of_eq (sum_congr rfl fun i _ => ?_))
    · rw [mul_one_div]
      exact div_le_div_of_nonneg_right hbad (by positivity)
    · rw [← sum_filter, sum_const, nsmul_eq_mul]
      ring
  set T1 : ℝ := (M : ℝ) ^ (-((1 : ℝ) / 10)) with hT1
  set T3 : ℝ := (M : ℝ) ^ ((1 : ℝ) / 5) / P with hT3
  have hterm : ∀ i ∈ range I, 2 * (#{j ∈ badPairs D M | Qmax D M j ≤ ⌊X i⌋₊} : ℝ) / X i
      ≤ K3 * (T1 + T3) + K3 * (ε / 2 ^ i) := by
    intro i _
    have h1 : X i ≤ ε * M := div_le_self (by positivity) (one_le_pow₀ one_le_two)
    have h2 := hA ⌊X i⌋₊ (X i) (hXpos i) (Nat.floor_le (hXpos i).le) (by
      have := mul_le_mul_of_nonneg_right hε10 hMR.le
      linarith)
    have e : X i / M = ε / 2 ^ i := by simp only [hXd]; field_simp
    rw [e] at h2
    refine h2.trans_eq ?_
    ring
  have hgeo : ∑ i ∈ range I, ε / 2 ^ i ≤ 2 * ε := by
    have h1 : ∀ n : ℕ, ∑ i ∈ range n, ε / 2 ^ i = 2 * ε - 2 * ε / 2 ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [sum_range_succ, ih, pow_succ]; field_simp; ring
    rw [h1]
    have : 0 ≤ 2 * ε / 2 ^ I := by positivity
    linarith
  have hIle : (I : ℝ) ≤ 41 * (M : ℝ) ^ ((1 : ℝ) / 20) := by
    have h1 : (Nat.log 2 M : ℝ) * Real.log 2 ≤ Real.log M := by
      have h2 : ((2 : ℕ) : ℝ) ^ Nat.log 2 M ≤ M := by
        exact_mod_cast Nat.pow_log_le_self 2 hMpos.ne'
      have h3 := Real.log_le_log (by positivity) h2
      rwa [Real.log_pow] at h3
    have h4 := Real.log_le_rpow_div hMR.le (show (0 : ℝ) < 1 / 20 by norm_num)
    have h5 : (1 : ℝ) / 2 ≤ Real.log 2 := by
      have := Real.log_two_gt_d9
      linarith
    have h6 : (1 : ℝ) ≤ (M : ℝ) ^ ((1 : ℝ) / 20) := Real.one_le_rpow hM1 (by norm_num)
    have h7 := mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg (α := ℝ) (Nat.log 2 M))
    rw [hI]
    push_cast
    linarith
  have hT3le : T3 ≤ T1 := by
    have h1 : (M : ℝ) ^ ((1 : ℝ) / 5) / P ≤ (M : ℝ) ^ ((1 : ℝ) / 5) / (M : ℝ) ^ ((2 : ℝ) / 5) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hP25
    rw [← Real.rpow_sub hMR] at h1
    exact h1.trans (Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num))
  have hIT : (I : ℝ) * (T1 + T3) ≤ 82 * (M : ℝ) ^ (-((1 : ℝ) / 20)) := by
    have h1 : (I : ℝ) * (T1 + T3) ≤ (41 * (M : ℝ) ^ ((1 : ℝ) / 20)) * (2 * T1) :=
      mul_le_mul hIle (by linarith) (by positivity) (by positivity)
    have h2 : (M : ℝ) ^ ((1 : ℝ) / 20) * T1 = (M : ℝ) ^ (-((1 : ℝ) / 20)) := by
      rw [hT1, ← Real.rpow_add hMR]
      norm_num
    refine h1.trans_eq ?_
    rw [← h2]
    ring
  have hfinal := hn0 M (by omega)
  have h1 := sum_le_sum hterm
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum] at h1
  have h2 := mul_le_mul_of_nonneg_left hIT hK3pos.le
  have h3 := mul_le_mul_of_nonneg_left hgeo hK3pos.le
  have e : (I : ℝ) * (K3 * (T1 + T3)) = K3 * ((I : ℝ) * (T1 + T3)) := by ring
  linarith

end ErdosHananiSignedCesaro
