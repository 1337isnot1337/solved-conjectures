import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Nat.Log

/-!
# Chow–Yu in independent bases: the almost sure orbit bound (`LIMIT.md` §2)

`LIMIT.md` §2 deduces the almost sure bound (2), `|S_N(x)| ≪_x √N (log(N+2))^2`, from the
second-moment bound "(6) at zero depth": for `X` a large power of two, every sum of consecutive
terms `f_k` over an interval of length `m` inside `[X, 2X)` has second moment `O(m)`.  The steps
are a dyadic maximal inequality on each shell, Chebyshev's inequality, the first Borel–Cantelli
lemma and summation over the preceding shells.

* `prefix_sq_le_dyadic`: every prefix of `[0, 2^K)` splits into at most `K + 1` aligned dyadic
  blocks; by Cauchy–Schwarz its squared sum is at most `(K + 1)` times the sum of the squared
  sums of all aligned dyadic blocks (`dyadicSqSum`);
* `ae_orbit_sum_bound`: the probabilistic conclusion, for any bounded measurable random
  variables `f_k` satisfying the interval second-moment hypothesis.
-/

namespace ChowYuIndependentBases

open MeasureTheory Filter Topology

/-- The aligned dyadic block sum `∑_{k < 2^i} a(t 2^i + k)`. -/
def dyBlock (a : ℕ → ℝ) (i t : ℕ) : ℝ := ∑ k ∈ Finset.range (2 ^ i), a (t * 2 ^ i + k)

/-- The sum of the squares of all aligned dyadic block sums inside `[0, 2^K)`. -/
def dyadicSqSum (a : ℕ → ℝ) (K : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (K + 1), ∑ t ∈ Finset.range (2 ^ (K - i)), (dyBlock a i t) ^ 2

lemma dyadicSqSum_nonneg (a : ℕ → ℝ) (K : ℕ) : 0 ≤ dyadicSqSum a K :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma dyadicSqSum_succ (a : ℕ → ℝ) (K : ℕ) :
    dyadicSqSum a (K + 1) = dyadicSqSum a K + dyadicSqSum (fun k => a (2 ^ K + k)) K +
      (dyBlock a (K + 1) 0) ^ 2 := by
  unfold dyadicSqSum
  rw [Finset.sum_range_succ (n := K + 1), Nat.sub_self, pow_zero, Finset.sum_range_one]
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [show K + 1 - i = (K - i) + 1 by omega, pow_succ, mul_two, Finset.sum_range_add]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  congr 1
  unfold dyBlock
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  rw [add_mul, ← pow_add, Nat.sub_add_cancel hi']
  ring

lemma dyBlock_top_sq_le (a : ℕ → ℝ) (K : ℕ) : (dyBlock a K 0) ^ 2 ≤ dyadicSqSum a K := by
  unfold dyadicSqSum
  rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, Finset.sum_range_one]
  have := Finset.sum_nonneg (s := Finset.range K) fun i _ =>
    Finset.sum_nonneg (s := Finset.range (2 ^ (K - i))) fun t _ => sq_nonneg (dyBlock a i t)
  linarith

/-- The dyadic maximal inequality of `LIMIT.md` §2: for every `n ≤ 2^K`,
`(∑_{k<n} a_k)^2 ≤ (K + 1) ∑_{aligned dyadic blocks I ⊆ [0, 2^K)} (∑_{k ∈ I} a_k)^2`. -/
theorem prefix_sq_le_dyadic (K : ℕ) : ∀ (a : ℕ → ℝ) (n : ℕ), n ≤ 2 ^ K →
    (∑ k ∈ Finset.range n, a k) ^ 2 ≤ (K + 1) * dyadicSqSum a K := by
  induction K with
  | zero =>
    intro a n hn
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by simpa using hn) with rfl | rfl
    · simp only [Finset.range_zero, Finset.sum_empty]
      have := dyadicSqSum_nonneg a 0
      nlinarith
    · simp [dyadicSqSum, dyBlock]
  | succ K ih =>
    intro a n hn
    have hsucc := dyadicSqSum_succ a K
    have hnn1 := dyadicSqSum_nonneg (fun k => a (2 ^ K + k)) K
    have hnn2 := dyadicSqSum_nonneg a K
    push_cast
    by_cases hle : n ≤ 2 ^ K
    · have := ih a n hle
      nlinarith [sq_nonneg (dyBlock a (K + 1) 0)]
    · push Not at hle
      obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le hle.le
      have hn' : n' ≤ 2 ^ K := by rw [pow_succ] at hn; omega
      rw [Finset.sum_range_add]
      set A := ∑ k ∈ Finset.range (2 ^ K), a k with hA
      set S' := ∑ k ∈ Finset.range n', a (2 ^ K + k) with hS'
      have hAblk : A = dyBlock a K 0 := by simp [hA, dyBlock]
      have hA2 : A ^ 2 ≤ dyadicSqSum a K := by rw [hAblk]; exact dyBlock_top_sq_le a K
      have hS2 : S' ^ 2 ≤ (K + 1) * dyadicSqSum (fun k => a (2 ^ K + k)) K := ih _ n' hn'
      have hK : (0 : ℝ) < K + 1 := by positivity
      -- `(K+1)(A + S')^2 ≤ (K+1)(K+2) A^2 + (K+2) S'^2`
      have hcs : ((K : ℝ) + 1) * (A + S') ^ 2 ≤
          ((K : ℝ) + 1) * ((K : ℝ) + 2) * A ^ 2 + ((K : ℝ) + 2) * S' ^ 2 := by
        nlinarith [sq_nonneg (((K : ℝ) + 1) * A - S')]
      have h3 : ((K : ℝ) + 1) * (A + S') ^ 2 ≤
          ((K : ℝ) + 1) * (((K : ℝ) + 1 + 1) * dyadicSqSum a (K + 1)) := by
        rw [hsucc]
        have e1 := mul_le_mul_of_nonneg_left hA2
          (show (0 : ℝ) ≤ ((K : ℝ) + 1) * ((K : ℝ) + 2) by positivity)
        have e2 := mul_le_mul_of_nonneg_left hS2 (show (0 : ℝ) ≤ (K : ℝ) + 2 by positivity)
        have e3 := mul_nonneg (show (0 : ℝ) ≤ ((K : ℝ) + 1) * ((K : ℝ) + 2) by positivity)
          (sq_nonneg (dyBlock a (K + 1) 0))
        nlinarith
      exact le_of_mul_le_mul_left h3 hK

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

lemma sum_range_shift_eq_Ico (f : ℕ → ℝ) (m n : ℕ) :
    ∑ k ∈ Finset.range n, f (m + k) = ∑ k ∈ Finset.Ico m (m + n), f k := by
  rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]

/-- `LIMIT.md` §2, equation (2): let `f_k` be bounded measurable random variables such that,
for all large `K` and every interval `[a, b) ⊆ [2^K, 2^{K+1})`, the second moment of
`∑_{a ≤ k < b} f_k` is at most `C (b - a)`.  Then almost surely
`|∑_{k<N} f_k| ≤ D √N (log(N+2))^2` for all `N`, with `D` depending on the sample. -/
theorem ae_orbit_sum_bound (f : ℕ → Ω → ℝ) (hf : ∀ k, Measurable (f k)) (B : ℝ)
    (hB : ∀ k ω, |f k ω| ≤ B) (C : ℝ) (K0 : ℕ)
    (h2 : ∀ K, K0 ≤ K → ∀ a b : ℕ, 2 ^ K ≤ a → a ≤ b → b ≤ 2 ^ (K + 1) →
      ∫ ω, (∑ k ∈ Finset.Ico a b, f k ω) ^ 2 ∂P ≤ C * ((b : ℝ) - a)) :
    ∀ᵐ ω ∂P, ∃ D : ℝ, ∀ N : ℕ,
      |∑ k ∈ Finset.range N, f k ω| ≤ D * Real.sqrt N * (Real.log (N + 2)) ^ 2 := by
  -- the dyadic square sum of the shell `K`
  set T : ℕ → Ω → ℝ := fun K ω => dyadicSqSum (fun k => f (2 ^ K + k) ω) K with hT
  have hblk : ∀ K i t ω, dyBlock (fun k => f (2 ^ K + k) ω) i t =
      ∑ k ∈ Finset.Ico (2 ^ K + t * 2 ^ i) (2 ^ K + t * 2 ^ i + 2 ^ i), f k ω := by
    intro K i t ω
    unfold dyBlock
    rw [← sum_range_shift_eq_Ico (fun k => f k ω)]
    exact Finset.sum_congr rfl fun k _ => by rw [add_assoc]
  have hblk_meas : ∀ K i t, Measurable fun ω => (dyBlock (fun k => f (2 ^ K + k) ω) i t) ^ 2 := by
    intro K i t
    exact (Finset.measurable_sum _ fun k _ => hf _).pow_const 2
  have hblk_int : ∀ K i t,
      Integrable (fun ω => (dyBlock (fun k => f (2 ^ K + k) ω) i t) ^ 2) P := by
    intro K i t
    refine Integrable.of_bound (C := ((2 : ℝ) ^ i * B) ^ 2) (hblk_meas K i t).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have : |dyBlock (fun k => f (2 ^ K + k) ω) i t| ≤ (2 : ℝ) ^ i * B := by
      unfold dyBlock
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ k ∈ Finset.range (2 ^ i), |f (2 ^ K + (t * 2 ^ i + k)) ω|
          ≤ ∑ _k ∈ Finset.range (2 ^ i), B := Finset.sum_le_sum fun k _ => hB _ _
        _ = (2 : ℝ) ^ i * B := by simp
    calc (dyBlock (fun k => f (2 ^ K + k) ω) i t) ^ 2
        = |dyBlock (fun k => f (2 ^ K + k) ω) i t| ^ 2 := (sq_abs _).symm
      _ ≤ ((2 : ℝ) ^ i * B) ^ 2 := by gcongr
  have hT_int : ∀ K, Integrable (T K) P := fun K =>
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun t _ => hblk_int K i t
  have hT_nonneg : ∀ K ω, 0 ≤ T K ω := fun K ω => dyadicSqSum_nonneg _ _
  -- the expected dyadic square sum on a shell
  have hET : ∀ K, K0 ≤ K → ∫ ω, T K ω ∂P ≤ ((K : ℝ) + 1) * C * 2 ^ K := by
    intro K hK
    simp only [hT, dyadicSqSum]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun t _ => hblk_int K i t]
    calc ∑ i ∈ Finset.range (K + 1), ∫ ω, ∑ t ∈ Finset.range (2 ^ (K - i)),
            (dyBlock (fun k => f (2 ^ K + k) ω) i t) ^ 2 ∂P
        ≤ ∑ i ∈ Finset.range (K + 1), ∑ _t ∈ Finset.range (2 ^ (K - i)), C * (2 : ℝ) ^ i := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [integral_finsetSum _ fun t _ => hblk_int K i t]
          refine Finset.sum_le_sum fun t ht => ?_
          have hi : i ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have ht' : t < 2 ^ (K - i) := Finset.mem_range.mp ht
          have hfit : 2 ^ K + t * 2 ^ i + 2 ^ i ≤ 2 ^ (K + 1) := by
            have : (t + 1) * 2 ^ i ≤ 2 ^ (K - i) * 2 ^ i := Nat.mul_le_mul_right _ ht'
            rw [← pow_add, Nat.sub_add_cancel hi] at this
            rw [pow_succ]; linarith
          have := h2 K hK _ _ (Nat.le_add_right _ _) (Nat.le_add_right _ _) hfit
          simp_rw [hblk K i t]
          refine this.trans (le_of_eq ?_)
          push_cast; ring
      _ = ∑ _i ∈ Finset.range (K + 1), C * (2 : ℝ) ^ K := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have hi : i ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          rw [show (2 : ℝ) ^ K = 2 ^ (K - i) * 2 ^ i by
            rw [← pow_add, Nat.sub_add_cancel hi]]
          push_cast; ring
      _ = ((K : ℝ) + 1) * C * 2 ^ K := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  -- Chebyshev (Markov) and Borel–Cantelli
  set E : ℕ → Set Ω := fun K =>
    {ω | (2 : ℝ) ^ (K + K0) * ((K + K0 : ℕ) + 1 : ℝ) ^ 4 ≤ ((K + K0 : ℕ) + 1 : ℝ) * T (K + K0) ω}
    with hE
  have hC0 : 0 ≤ C := by
    have := h2 K0 le_rfl (2 ^ K0) (2 ^ K0 + 1) le_rfl (Nat.le_add_right _ _)
      (by rw [pow_succ]; have := Nat.one_le_two_pow (n := K0); omega)
    push_cast at this
    have h0 : 0 ≤ ∫ ω, (∑ k ∈ Finset.Ico (2 ^ K0) (2 ^ K0 + 1), f k ω) ^ 2 ∂P :=
      integral_nonneg fun ω => sq_nonneg _
    linarith
  have hPE : ∀ K, P (E K) ≤ ENNReal.ofReal (C * (1 / ((K : ℝ) + 1) ^ 2)) := by
    intro K
    set L := K + K0 with hL
    have hLpos : (0 : ℝ) < (L : ℝ) + 1 := by positivity
    have hlam : (0 : ℝ) < 2 ^ L * ((L : ℝ) + 1) ^ 4 := by positivity
    have hint : Integrable (fun ω => ((L : ℝ) + 1) * T L ω) P := (hT_int L).const_mul _
    have hmk := mul_meas_ge_le_integral_of_nonneg (μ := P)
      (Filter.Eventually.of_forall fun ω => mul_nonneg hLpos.le (hT_nonneg L ω)) hint
      (2 ^ L * ((L : ℝ) + 1) ^ 4)
    rw [integral_const_mul] at hmk
    have hET' := hET L (by omega)
    have hreal : P.real (E K) ≤ C * (1 / ((L : ℝ) + 1) ^ 2) := by
      have h1 : 2 ^ L * ((L : ℝ) + 1) ^ 4 * P.real (E K) ≤
          ((L : ℝ) + 1) * (((L : ℝ) + 1) * C * 2 ^ L) := by
        refine le_trans ?_ (hmk.trans (by gcongr))
        simp only [hE, hL]
        push_cast
        exact le_rfl
      rw [show ((L : ℝ) + 1) * (((L : ℝ) + 1) * C * 2 ^ L) =
        2 ^ L * ((L : ℝ) + 1) ^ 4 * (C * (1 / ((L : ℝ) + 1) ^ 2)) by field_simp] at h1
      exact le_of_mul_le_mul_left h1 hlam
    have hKL : (K : ℝ) + 1 ≤ (L : ℝ) + 1 := by
      have : (K : ℝ) ≤ L := by exact_mod_cast (show K ≤ L by omega)
      linarith
    rw [← ofReal_measureReal (measure_ne_top P _)]
    refine ENNReal.ofReal_le_ofReal (hreal.trans ?_)
    gcongr
  have hsumm : Summable (fun K : ℕ => C * (1 / ((K : ℝ) + 1) ^ 2)) := by
    have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
    exact (by simpa using this : Summable (fun K : ℕ => 1 / ((K : ℝ) + 1) ^ 2)).mul_left C
  have hBC : ∀ᵐ ω ∂P, ∀ᶠ K in atTop, ω ∉ E K := by
    apply ae_eventually_notMem
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hPE)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun K => by positivity) hsumm]
    exact ENNReal.ofReal_ne_top
  filter_upwards [hBC] with ω hω
  obtain ⟨K2, hK2⟩ := eventually_atTop.mp hω
  set K1 := K2 + K0 with hK1
  set s : ℝ := Real.sqrt 2 with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs1 : (4 : ℝ) / 3 ≤ s := by
    rw [hs, Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  set S : ℕ → ℝ := fun N => ∑ k ∈ Finset.range N, f k ω with hS
  -- shell bound for `K ≥ K1`
  have hshell : ∀ K, K1 ≤ K → ∀ n, n ≤ 2 ^ K →
      |∑ k ∈ Finset.range n, f (2 ^ K + k) ω| ≤ s ^ K * ((K : ℝ) + 1) ^ 2 := by
    intro K hK n hn
    obtain ⟨K', rfl⟩ : ∃ K', K = K' + K0 := ⟨K - K0, by omega⟩
    have hnot := hK2 K' (by omega)
    simp only [hE, Set.mem_ofPred_eq, not_le] at hnot
    have hpre := prefix_sq_le_dyadic (K' + K0) (fun k => f (2 ^ (K' + K0) + k) ω) n hn
    have hsq : (∑ k ∈ Finset.range n, f (2 ^ (K' + K0) + k) ω) ^ 2 <
        (s ^ (K' + K0) * (((K' + K0 : ℕ) : ℝ) + 1) ^ 2) ^ 2 := by
      rw [mul_pow, ← pow_mul, mul_comm (K' + K0) 2, pow_mul, hs2, ← pow_mul]
      push_cast at hpre hnot ⊢
      linarith
    exact (abs_lt_of_sq_lt_sq hsq (by positivity)).le
  -- telescoping over full shells
  have htele : ∀ K, K1 ≤ K →
      |S (2 ^ K)| ≤ |S (2 ^ K1)| + ∑ L ∈ Finset.Ico K1 K, s ^ L * ((L : ℝ) + 1) ^ 2 := by
    intro K hK
    induction K, hK using Nat.le_induction with
    | base => simp
    | succ K hK ih =>
      have hsplit : S (2 ^ (K + 1)) = S (2 ^ K) + ∑ k ∈ Finset.range (2 ^ K), f (2 ^ K + k) ω := by
        simp only [hS]; rw [pow_succ, mul_two, Finset.sum_range_add]
      rw [hsplit, Finset.sum_Ico_succ_top hK]
      have := hshell K hK (2 ^ K) le_rfl
      calc |S (2 ^ K) + ∑ k ∈ Finset.range (2 ^ K), f (2 ^ K + k) ω|
          ≤ |S (2 ^ K)| + |∑ k ∈ Finset.range (2 ^ K), f (2 ^ K + k) ω| := abs_add_le _ _
        _ ≤ _ := by linarith
  -- geometric bound
  have hgeom : ∀ K, ∑ L ∈ Finset.range (K + 1), s ^ L ≤ 4 * s ^ K := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ, pow_succ]
      have : 0 ≤ s ^ K := pow_nonneg hs0 K
      nlinarith
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at this ⊢; linarith
  -- bound for `N ≥ 2^K1`
  have hlarge : ∀ N, 2 ^ K1 ≤ N →
      |S N| ≤ |S (2 ^ K1)| + 64 * Real.sqrt N * (Real.log (N + 2)) ^ 2 := by
    intro N hN
    have hN0 : N ≠ 0 := by have := Nat.one_le_two_pow (n := K1); omega
    set K := Nat.log 2 N with hKdef
    have hKN : 2 ^ K ≤ N := Nat.pow_log_le_self 2 hN0
    have hNK : N < 2 ^ (K + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
    have hK1K : K1 ≤ K := Nat.le_log_of_pow_le (by norm_num) hN
    obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le hKN
    have hnK : n ≤ 2 ^ K := by rw [pow_succ] at hNK; omega
    have hsplit : S N = S (2 ^ K) + ∑ k ∈ Finset.range n, f (2 ^ K + k) ω := by
      simp only [hS]; rw [hn, Finset.sum_range_add]
    have h1 := htele K hK1K
    have h2 := hshell K hK1K n hnK
    have hsum : ∑ L ∈ Finset.Ico K1 K, s ^ L * ((L : ℝ) + 1) ^ 2 + s ^ K * ((K : ℝ) + 1) ^ 2 ≤
        4 * s ^ K * ((K : ℝ) + 1) ^ 2 := by
      rw [← Finset.sum_Ico_succ_top hK1K (fun L => s ^ L * ((L : ℝ) + 1) ^ 2)]
      calc ∑ L ∈ Finset.Ico K1 (K + 1), s ^ L * ((L : ℝ) + 1) ^ 2
          ≤ ∑ L ∈ Finset.range (K + 1), s ^ L * ((K : ℝ) + 1) ^ 2 := by
            refine (Finset.sum_le_sum_of_subset_of_nonneg
              (fun L hL => Finset.mem_range.mpr (Finset.mem_Ico.mp hL).2)
              fun L _ _ => by positivity).trans (Finset.sum_le_sum fun L hL => ?_)
            have : (L : ℝ) ≤ K := by
              exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hL)
            gcongr
        _ = (∑ L ∈ Finset.range (K + 1), s ^ L) * ((K : ℝ) + 1) ^ 2 := by
            rw [Finset.sum_mul]
        _ ≤ 4 * s ^ K * ((K : ℝ) + 1) ^ 2 := by gcongr; exact hgeom K
    have hsK : s ^ K ≤ Real.sqrt N := by
      rw [Real.le_sqrt (pow_nonneg hs0 K) (Nat.cast_nonneg _), ← pow_mul, mul_comm, pow_mul, hs2]
      exact_mod_cast hKN
    have hKlog : (K : ℝ) + 1 ≤ 4 * Real.log (N + 2) := by
      have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN0
      have h2K : (2 : ℝ) ^ K ≤ N := by exact_mod_cast hKN
      have hlogK : (K : ℝ) * Real.log 2 ≤ Real.log (N + 2) := by
        rw [← Real.log_pow]
        exact Real.log_le_log (by positivity) (by linarith)
      have hlog22 : Real.log 2 ≤ Real.log (N + 2) :=
        Real.log_le_log (by norm_num) (by linarith)
      nlinarith
    rw [hsplit]
    calc |S (2 ^ K) + ∑ k ∈ Finset.range n, f (2 ^ K + k) ω|
        ≤ |S (2 ^ K)| + |∑ k ∈ Finset.range n, f (2 ^ K + k) ω| := abs_add_le _ _
      _ ≤ |S (2 ^ K1)| + 4 * s ^ K * ((K : ℝ) + 1) ^ 2 := by linarith
      _ ≤ |S (2 ^ K1)| + 4 * Real.sqrt N * (4 * Real.log (N + 2)) ^ 2 := by
          have : 0 ≤ (K : ℝ) + 1 := by positivity
          gcongr
      _ = |S (2 ^ K1)| + 64 * Real.sqrt N * (Real.log (N + 2)) ^ 2 := by ring
  -- small `N`
  set D0 : ℝ := ∑ N ∈ Finset.range (2 ^ K1), |S N| with hD0
  have hsmall : ∀ N, N < 2 ^ K1 → |S N| ≤ D0 := fun N hN =>
    Finset.single_le_sum (f := fun N => |S N|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.mpr hN)
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  refine ⟨(D0 + |S (2 ^ K1)|) / (Real.log 3) ^ 2 + 64, fun N => ?_⟩
  rcases Nat.eq_zero_or_pos N with rfl | hNpos
  · simp
  have hsqrt : 1 ≤ Real.sqrt N := by
    rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)]
    simpa using (show (1 : ℝ) ≤ N by exact_mod_cast hNpos)
  have hlogN : Real.log 3 ≤ Real.log (N + 2) :=
    Real.log_le_log (by norm_num) (by
      have : (1 : ℝ) ≤ N := by exact_mod_cast hNpos
      linarith)
  have hlogsq : (Real.log 3) ^ 2 ≤ (Real.log (N + 2)) ^ 2 := by gcongr
  have hD0 : 0 ≤ D0 := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hbase : D0 + |S (2 ^ K1)| ≤
      (D0 + |S (2 ^ K1)|) / (Real.log 3) ^ 2 * Real.sqrt N * (Real.log (N + 2)) ^ 2 := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have h0 : 0 ≤ D0 + |S (2 ^ K1)| := by positivity
    have : (Real.log 3) ^ 2 ≤ Real.sqrt N * (Real.log (N + 2)) ^ 2 := by nlinarith
    nlinarith
  have hpos : 0 ≤ Real.sqrt N * (Real.log (N + 2)) ^ 2 := by positivity
  change |S N| ≤ _
  rcases lt_or_ge N (2 ^ K1) with hlt | hge
  · have := hsmall N hlt
    nlinarith [abs_nonneg (S (2 ^ K1))]
  · have := hlarge N hge
    nlinarith [hD0]

end ChowYuIndependentBases
