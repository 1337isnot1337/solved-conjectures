import Mathlib.Tactic
import Conjectures.Erdos301Density.Decomp

/-!
# Erdős 301 density: the comparison function `B` (Sections 4 and 6)

`Bcmp P N = c₁ - ∑_{p ≤ N} d_p ∑_{1 ≤ t < N} h_p(t)/(t(t+1))` is the value at the integer `N` of
the comparison function (6). It is nonincreasing, tends to `C`, and
`∑_{n ≥ 2} |f(n)/n - B(n)|/(n log n)` is at most an absolute constant.

The positive part of `B(n) - f(n)/n` is bounded by the kernel estimate of `Kernel.lean`. For the
signed sum of `f(n)/n - B(n)` only an elementary lower bound for the logarithmic sums of rough
integers is needed (`harm_le`), so no lower-bound sieve is used.
-/

namespace Erdos301Density

open Finset Filter Topology

/-! ## Splitting off the powers of one prime -/

theorem rough_split {p : ℕ} (hp : p.Prime) (N : ℕ) (F : ℕ → ℝ) (hF : ∀ m, N < m → F m = 0) :
    ∑ m ∈ (Finset.Icc 1 N).filter (rough (p - 1)), F m =
      ∑ b ∈ (Finset.Icc 1 N).filter (rough p), ∑ j ∈ Finset.range (N + 1), F (b * p ^ j) := by
  classical
  rw [← Finset.sum_product']
  have hback : ∀ m : ℕ, m / p ^ m.factorization p * p ^ m.factorization p = m := by
    intro m; rw [mul_comm]; exact Nat.ordProj_mul_ordCompl_eq_self m p
  apply Finset.sum_of_injOn (fun m => (m / p ^ m.factorization p, m.factorization p))
  · intro m _ m' _ h
    simp only [Prod.mk.injEq] at h
    rw [← hback m, ← hback m', h.1, h.2]
  · intro m hm
    simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq] at hm
    have hm0 : m ≠ 0 := by omega
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_Icc, Finset.mem_range]
    refine ⟨⟨⟨Nat.ordCompl_pos p hm0, (Nat.ordCompl_le m p).trans hm.1.2⟩,
      rough_ordCompl hp hm0 hm.2⟩, ?_⟩
    have h1 : p ^ m.factorization p ≤ m := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd m p)
    have h2 : m.factorization p < p ^ m.factorization p := Nat.lt_pow_self hp.one_lt
    omega
  · rintro ⟨b, j⟩ hbj hnot
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hbj
    apply hF
    by_contra hle
    push Not at hle
    apply hnot
    have hb0 : b ≠ 0 := by omega
    have hpb : ¬ p ∣ b := fun h => lt_irrefl _ (hbj.1.2 p hp h)
    have hfac : (b * p ^ j).factorization p = j := by
      rw [Nat.factorization_mul hb0 (pow_ne_zero _ hp.ne_zero), Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd hpb, hp.factorization_pow]
      simp
    refine ⟨b * p ^ j, ?_, ?_⟩
    · simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq]
      refine ⟨⟨Nat.mul_pos (by omega) (pow_pos hp.pos j), hle⟩, ?_⟩
      intro q hq hqd
      rcases (Nat.Prime.dvd_mul hq).1 hqd with h | h
      · have := hbj.1.2 q hq h; omega
      · have := (Nat.prime_dvd_prime_iff_eq hq hp).1 (hq.dvd_of_dvd_pow h)
        have := hp.pos
        omega
    · simp only [hfac, Prod.mk.injEq, and_true]
      exact Nat.mul_div_cancel _ (pow_pos hp.pos j)
  · intro m _
    simp only [hback]

/-! ## The exact decomposition -/

variable {P : Finset ℕ → Prop} (hP : Hereditary P)

theorem Fs_prime_eq {p : ℕ} (hp : p.Prime) (N : ℕ) :
    Fs P (p - 1) N - Fs P p N = ∑ b ∈ (Finset.Icc 1 N).filter (rough p), hR P p (N / b) := by
  have h := rough_split hp N (fun m => (gs P (p - 1) (N / m) : ℝ)) (by
    intro m hm
    simp only [Nat.div_eq_of_lt hm, gs_zero, Nat.cast_zero])
  have e : ∀ b ∈ (Finset.Icc 1 N).filter (rough p),
      ∑ j ∈ Finset.range (N + 1), (gs P (p - 1) (N / (b * p ^ j)) : ℝ) =
        hR P p (N / b) + gs P p (N / b) := by
    intro b _
    simp only [← Nat.div_div_eq_div_mul]
    rw [sum_range_pow_div p (p - 1) (N / b) N hp.two_le (Nat.div_le_self N b)]
    unfold hR; ring
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib] at h
  unfold Fs
  linarith

theorem Fs_telescope_eq (N y : ℕ) (hy : 1 ≤ y) :
    Fs P 1 N - Fs P y N = ∑ p ∈ Nat.primesLE y,
      ∑ b ∈ (Finset.Icc 1 N).filter (rough p), hR P p (N / b) := by
  induction y, hy using Nat.le_induction with
  | base => rw [Nat.primesLE_one]; simp
  | succ y hy ih =>
    rw [Nat.primesLE_succ]
    split_ifs with hpr
    · rw [Finset.sum_insert (Nat.notMem_primesLE y)]
      have h := Fs_prime_eq (P := P) hpr N
      rw [Nat.add_sub_cancel] at h
      linarith
    · rw [← Fs_nonprime hpr N]; exact ih

include hP in
/-- The exact form of (5): `f(N) = c₁ N - ∑_{p ≤ N} ∑_{t ≤ N} h_p(t) #{b rough : ⌊N/b⌋ = t}`. -/
theorem fmax_eq_sub (N : ℕ) (hN : 1 ≤ N) :
    (fmax P N : ℝ) = N * Bbound P 1 -
      ∑ p ∈ Nat.primesLE N, ∑ t ∈ Finset.Icc 1 N, hR P p t * kcnt p N t := by
  have h := Fs_telescope_eq (P := P) N N hN
  rw [Fs_one hP, Fs_self N hN] at h
  rw [Finset.sum_congr rfl (fun p _ => sum_hR_fiber (P := P) p N)] at h
  linarith

/-! ## The comparison function -/

/-- The comparison function (6) at an integer argument: on `[t,t+1)` the step function `h_p` is
constant and `∫_t^{t+1} dx/x² = 1/(t(t+1))`, so
`B(N) = c₁ - ∑_{p ≤ N} d_p ∑_{1 ≤ t < N} h_p(t)/(t(t+1))`. -/
noncomputable def Bcmp (P : Finset ℕ → Prop) (N : ℕ) : ℝ :=
  Bbound P 1 - ∑ p ∈ Nat.primesLE N,
    dprod p * ∑ t ∈ Finset.Ico 1 N, hR P p t / ((t : ℝ) * (t + 1))

theorem Bcmp_succ (N : ℕ) :
    Bcmp P (N + 1) = Bbound P 1 - ∑ p ∈ Nat.primesLE N,
      dprod p * ∑ t ∈ Finset.Icc 1 N, hR P p t / ((t : ℝ) * (t + 1)) := by
  unfold Bcmp
  have e : Finset.Ico 1 (N + 1) = Finset.Icc 1 N := by ext; simp
  rw [e, Nat.primesLE_succ]
  split_ifs with hpr
  · rw [Finset.sum_insert (Nat.notMem_primesLE N)]
    have : ∑ t ∈ Finset.Icc 1 N, hR P (N + 1) t / ((t : ℝ) * (t + 1)) = 0 := by
      apply Finset.sum_eq_zero
      intro t ht
      simp only [Finset.mem_Icc] at ht
      rw [hR_eq_zero hpr (by omega), zero_div]
    rw [this]; ring
  · rfl

include hP in
theorem Bcmp_succ_le (N : ℕ) : Bcmp P (N + 1) ≤ Bcmp P N := by
  rw [Bcmp_succ]
  unfold Bcmp
  apply sub_le_sub_left
  apply Finset.sum_le_sum
  intro p hp
  apply mul_le_mul_of_nonneg_left _ (dprod_nonneg p)
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro t ht; simp only [Finset.mem_Ico, Finset.mem_Icc] at ht ⊢; omega
  · intro t _ _
    exact div_nonneg (hR_nonneg hP (Nat.prime_of_mem_primesLE hp) t) (by positivity)

include hP in
theorem Bcmp_antitone : Antitone (Bcmp P) := antitone_nat_of_succ_le (Bcmp_succ_le hP)

include hP in
theorem Cinf_le_Bcmp (N : ℕ) : Cinf P ≤ Bcmp P N := by
  refine le_trans ?_ (Bcmp_antitone hP (show N ≤ N + 1 + 1 by omega))
  rw [Bcmp_succ]
  have := chain_total hP (N + 1) (by omega)
  linarith

include hP in
theorem Bbound_one_le : Bbound P 1 ≤ 1 := by
  rw [Bbound_one]
  have := G_le hP (· ∣ 1) 1
  unfold gM
  exact_mod_cast this

include hP in
theorem Bcmp_le_one (N : ℕ) : Bcmp P N ≤ 1 := by
  refine le_trans ?_ (Bbound_one_le hP)
  unfold Bcmp
  apply sub_le_self
  apply Finset.sum_nonneg
  intro p hp
  apply mul_nonneg (dprod_nonneg p)
  apply Finset.sum_nonneg
  intro t _
  exact div_nonneg (hR_nonneg hP (Nat.prime_of_mem_primesLE hp) t) (by positivity)

include hP in
/-- `B(N) - f(N)/N` in terms of the kernel, up to one step of `B`. -/
theorem Bcmp_sub_eq (N : ℕ) (hN : 1 ≤ N) :
    Bcmp P N - (fmax P N : ℝ) / N =
      ∑ p ∈ Nat.primesLE N, ∑ t ∈ Finset.Icc 1 N,
        hR P p t * ((kcnt p N t : ℝ) / N - dprod p / ((t : ℝ) * (t + 1))) +
      (Bcmp P N - Bcmp P (N + 1)) := by
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  rw [Bcmp_succ, fmax_eq_sub hP N hN, sub_div, mul_div_cancel_left₀ _ hN0]
  have : ∑ p ∈ Nat.primesLE N, ∑ t ∈ Finset.Icc 1 N,
        hR P p t * ((kcnt p N t : ℝ) / N - dprod p / ((t : ℝ) * (t + 1))) =
      (∑ p ∈ Nat.primesLE N, ∑ t ∈ Finset.Icc 1 N, hR P p t * kcnt p N t) / N -
      ∑ p ∈ Nat.primesLE N, dprod p * ∑ t ∈ Finset.Icc 1 N, hR P p t / ((t : ℝ) * (t + 1)) := by
    rw [Finset.sum_div, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro p _
    rw [Finset.sum_div, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro t _
    ring
  rw [this]; ring

/-! ## The reverse kernel estimate -/

/-- `d_y ∑_{n ≤ L} 1/n ≤ ∑_{b ≤ L, b y-rough} 1/b`. -/
theorem harm_le (L y : ℕ) :
    dprod y * ∑ n ∈ Finset.Icc 1 L, 1 / (n : ℝ) ≤
      ∑ b ∈ (Finset.Icc 1 L).filter (rough y), 1 / (b : ℝ) := by
  classical
  induction y with
  | zero =>
    have hf : (Finset.Icc 1 L).filter (rough 0) = Finset.Icc 1 L :=
      Finset.filter_true_of_mem (fun b _ q hq _ => hq.pos)
    rw [hf]
    simp [dprod, Nat.primesLE_zero]
  | succ y ih =>
    by_cases hpr : (y + 1).Prime
    · set p := y + 1 with hpdef
      have hp1 : (1 : ℝ) < p := by exact_mod_cast hpr.one_lt
      have hx0 : 0 ≤ 1 / (p : ℝ) := by positivity
      have hx1 : 1 / (p : ℝ) < 1 := by rw [div_lt_one (by linarith)]; exact hp1
      have hd : dprod p = (1 - 1 / (p : ℝ)) * dprod y := by
        unfold dprod
        rw [hpdef, Nat.primesLE_succ, ite_eq_left hpr, Finset.prod_insert (Nat.notMem_primesLE y)]
      have h := rough_split hpr L (fun m => if m ≤ L then 1 / (m : ℝ) else 0)
        (fun m hm => by simp [Nat.not_le.2 hm])
      have h1 : ∑ m ∈ (Finset.Icc 1 L).filter (rough y), 1 / (m : ℝ) =
          ∑ m ∈ (Finset.Icc 1 L).filter (rough (p - 1)), if m ≤ L then 1 / (m : ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro m hm
        simp only [Finset.mem_filter, Finset.mem_Icc] at hm
        rw [ite_eq_left hm.1.2]
      have h2 : ∀ b ∈ (Finset.Icc 1 L).filter (rough p),
          (∑ j ∈ Finset.range (L + 1), if b * p ^ j ≤ L then 1 / ((b * p ^ j : ℕ) : ℝ) else 0) ≤
            1 / (b : ℝ) * (1 - 1 / (p : ℝ))⁻¹ := by
        intro b _
        calc _ ≤ ∑ j ∈ Finset.range (L + 1), 1 / (b : ℝ) * (1 / (p : ℝ)) ^ j := by
              apply Finset.sum_le_sum
              intro j _
              have e : 1 / ((b * p ^ j : ℕ) : ℝ) = 1 / (b : ℝ) * (1 / (p : ℝ)) ^ j := by
                push_cast; rw [one_div_pow, one_div_mul_one_div]
              split_ifs
              · exact e.le
              · positivity
          _ = 1 / (b : ℝ) * ∑ j ∈ Finset.range (L + 1), (1 / (p : ℝ)) ^ j := by
              rw [Finset.mul_sum]
          _ ≤ _ := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              rw [← tsum_geometric_of_lt_one hx0 hx1]
              exact (summable_geometric_of_lt_one hx0 hx1).sum_le_tsum _
                (fun j _ => by positivity)
      have h3 := Finset.sum_le_sum h2
      rw [← Finset.sum_mul] at h3
      rw [← h, ← h1] at h3
      have hpos : 0 < 1 - 1 / (p : ℝ) := by linarith
      rw [hd, mul_assoc]
      calc (1 - 1 / (p : ℝ)) * (dprod y * ∑ n ∈ Finset.Icc 1 L, 1 / (n : ℝ))
          ≤ (1 - 1 / (p : ℝ)) * ((∑ b ∈ (Finset.Icc 1 L).filter (rough p), 1 / (b : ℝ)) *
              (1 - 1 / (p : ℝ))⁻¹) := mul_le_mul_of_nonneg_left (ih.trans h3) hpos.le
        _ = _ := by field_simp
    · have hd : dprod (y + 1) = dprod y := by
        unfold dprod; rw [Nat.primesLE_succ, ite_eq_right hpr]
      rw [hd, ← Finset.filter_congr (fun b _ => rough_succ_iff (b := b) hpr)]
      exact ih

/-- Abel summation with nonnegative partial sums and a nonincreasing nonnegative weight. -/
theorem abel_nonneg (x w : ℕ → ℝ) (hx : ∀ m, 0 ≤ ∑ n ∈ Finset.Icc 1 m, x n)
    (hw0 : ∀ m, 1 ≤ m → 0 ≤ w m) (hw : ∀ m, 1 ≤ m → w (m + 1) ≤ w m) (L : ℕ) :
    0 ≤ ∑ n ∈ Finset.Icc 1 L, x n * w n := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp
  have key : w L * ∑ n ∈ Finset.Icc 1 L, x n ≤ ∑ n ∈ Finset.Icc 1 L, x n * w n := by
    induction L, hL using Nat.le_induction with
    | base => simp [mul_comm]
    | succ L hL ih =>
      rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega)]
      have := mul_le_mul_of_nonneg_right (hw L hL) (hx L)
      nlinarith
  exact (mul_nonneg (hw0 L hL) (hx L)).trans key

theorem nlog_pos {n : ℕ} (hn : 2 ≤ n) : (0 : ℝ) < n * Real.log n := by
  have h : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have := Real.log_pos (show (1 : ℝ) < n by linarith)
  positivity

theorem one_le_nlog {n : ℕ} (hn : 2 ≤ n) : (1 : ℝ) ≤ n * Real.log n := by
  have h : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) h
  have := Real.log_two_gt_d9
  nlinarith

/-- `∑_{s ≤ n < (L+1)s} 1/(n log n) ≤ ∑_{b ≤ L} 1/(b log(bs))`. -/
theorem block_le (s : ℕ) (hs : 2 ≤ s) (L : ℕ) :
    ∑ n ∈ Finset.Ico s ((L + 1) * s), 1 / ((n : ℝ) * Real.log n) ≤
      ∑ b ∈ Finset.Icc 1 L, 1 / (b : ℝ) * (1 / Real.log ((b : ℝ) * s)) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hle : (L + 1) * s ≤ (L + 1 + 1) * s := Nat.mul_le_mul_right _ (by omega)
    have hle' : s ≤ (L + 1) * s := Nat.le_mul_of_pos_left _ (by omega)
    rw [← Finset.sum_Ico_consecutive _ hle' hle]
    apply add_le_add ih
    have h2 : 2 ≤ (L + 1) * s := hs.trans hle'
    have hpos := nlog_pos h2
    have hs0 : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
    calc ∑ n ∈ Finset.Ico ((L + 1) * s) ((L + 1 + 1) * s), 1 / ((n : ℝ) * Real.log n)
        ≤ ∑ _n ∈ Finset.Ico ((L + 1) * s) ((L + 1 + 1) * s),
            1 / ((((L + 1) * s : ℕ) : ℝ) * Real.log ((L + 1) * s : ℕ)) := by
          apply Finset.sum_le_sum
          intro n hn
          simp only [Finset.mem_Ico] at hn
          have hc : (((L + 1) * s : ℕ) : ℝ) ≤ n := by exact_mod_cast hn.1
          have h20 : (2 : ℝ) ≤ (((L + 1) * s : ℕ) : ℝ) := by exact_mod_cast h2
          apply one_div_le_one_div_of_le hpos
          apply mul_le_mul hc (Real.log_le_log (by linarith) hc)
            (Real.log_nonneg (by linarith)) (by linarith)
      _ = _ := by
          have hc : (L + 1 + 1) * s - (L + 1) * s = s := by
            rw [← Nat.sub_mul]; simp
          rw [Finset.sum_const, Nat.card_Ico, hc, nsmul_eq_mul]
          push_cast
          have hl : Real.log (((L : ℝ) + 1) * s) ≠ 0 := by
            have := hpos.ne'
            push_cast at this
            exact (mul_ne_zero_iff.1 this).2
          field_simp

/-- A lower bound for the weighted rough-number counts. -/
theorem kcnt_sum_ge (p t N₀ : ℕ) (ht : 2 ≤ t) :
    1 / ((t : ℝ) * (t + 1)) * ∑ b ∈ (Finset.Icc 1 ((N₀ + 1) / (t + 1))).filter (rough p),
        1 / (b : ℝ) * (1 / Real.log ((b : ℝ) * ((t + 1 : ℕ) : ℝ))) ≤
      ∑ n ∈ Finset.Icc t N₀, (kcnt p n t : ℝ) / n / (n * Real.log n) := by
  classical
  set S := (Finset.Icc 1 ((N₀ + 1) / (t + 1))).filter (rough p) with hS
  have hpt : ∀ n ∈ Finset.Icc t N₀, ∑ b ∈ S,
      (if n / b = t then 1 / (n : ℝ) / (n * Real.log n) else 0) ≤
        (kcnt p n t : ℝ) / n / (n * Real.log n) := by
    intro n hn
    simp only [Finset.mem_Icc] at hn
    have hw : 0 ≤ 1 / (n : ℝ) / (n * Real.log n) := by
      have := nlog_pos (ht.trans hn.1); positivity
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hc : (S.filter (fun b => n / b = t)).card ≤ kcnt p n t := by
      unfold kcnt
      apply Finset.card_le_card
      intro b hb
      simp only [hS, Finset.mem_filter, Finset.mem_Icc] at hb ⊢
      refine ⟨⟨hb.1.1.1, ?_⟩, hb.1.2, hb.2⟩
      by_contra hlt
      have h0 : n / b = 0 := Nat.div_eq_of_lt (by omega)
      have h1 := hb.2
      omega
    calc _ ≤ (kcnt p n t : ℝ) * (1 / (n : ℝ) / (n * Real.log n)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hw
      _ = _ := by ring
  refine le_trans ?_ (Finset.sum_le_sum hpt)
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro b hb
  simp only [hS, Finset.mem_filter, Finset.mem_Icc] at hb
  have hb0 : 0 < b := by omega
  have hbN : b * (t + 1) ≤ N₀ + 1 := (Nat.le_div_iff_mul_le (by omega)).1 hb.1.2
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb0
  have htR : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have hbt : b * t ≤ b * (t + 1) := Nat.mul_le_mul_left _ (by omega)
  have htbt : t ≤ b * t := Nat.le_mul_of_pos_left _ hb0
  have tele : ∀ m, b * t ≤ m → ∑ n ∈ Finset.Ico (b * t) m, 1 / ((n : ℝ) * (n + 1)) =
      1 / ((b * t : ℕ) : ℝ) - 1 / (m : ℝ) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      rw [Finset.sum_Ico_succ_top hm, ih]
      have : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
      push_cast
      field_simp
      ring
  have hlogpos : 0 < Real.log ((b : ℝ) * ((t + 1 : ℕ) : ℝ)) := by
    apply Real.log_pos
    have : 1 < b * (t + 1) := by omega
    exact_mod_cast this
  calc 1 / ((t : ℝ) * (t + 1)) * (1 / (b : ℝ) * (1 / Real.log ((b : ℝ) * ((t + 1 : ℕ) : ℝ))))
      = (1 / ((b * t : ℕ) : ℝ) - 1 / ((b * (t + 1) : ℕ) : ℝ)) *
          (1 / Real.log ((b : ℝ) * ((t + 1 : ℕ) : ℝ))) := by
        push_cast; field_simp; ring
    _ = ∑ n ∈ Finset.Ico (b * t) (b * (t + 1)), 1 / ((n : ℝ) * (n + 1)) *
          (1 / Real.log ((b : ℝ) * ((t + 1 : ℕ) : ℝ))) := by
        rw [← Finset.sum_mul, tele _ hbt]
    _ ≤ ∑ n ∈ Finset.Ico (b * t) (b * (t + 1)),
          (if n / b = t then 1 / (n : ℝ) / (n * Real.log n) else 0) := by
        apply Finset.sum_le_sum
        intro n hn
        simp only [Finset.mem_Ico] at hn
        rw [ite_eq_left ((div_eq_iff_bounds hb0).2 hn)]
        have hn2 : 2 ≤ n := by omega
        have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn2
        have hl : 0 < Real.log n := Real.log_pos (by linarith)
        have hl2 : Real.log n ≤ Real.log ((b : ℝ) * ((t + 1 : ℕ) : ℝ)) :=
          Real.log_le_log (by linarith) (by exact_mod_cast hn.2.le)
        have e : 1 / (n : ℝ) / (n * Real.log n) = 1 / ((n : ℝ) * n) * (1 / Real.log n) := by
          field_simp
        rw [e]
        apply mul_le_mul _ (one_div_le_one_div_of_le hl hl2) (by positivity) (by positivity)
        apply one_div_le_one_div_of_le (by positivity)
        nlinarith
    _ ≤ _ := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro n hn
          simp only [Finset.mem_Ico, Finset.mem_Icc] at hn ⊢
          omega
        · intro n hn _
          simp only [Finset.mem_Icc] at hn
          split_ifs
          · have := nlog_pos (ht.trans hn.1); positivity
          · exact le_rfl

/-- The reverse kernel estimate. -/
theorem kernel_rev (p t N₀ : ℕ) (hp : p.Prime) (hpt : p ≤ t) :
    ∑ n ∈ Finset.Icc t N₀,
        (dprod p / ((t : ℝ) * (t + 1)) - (kcnt p n t : ℝ) / n) / (n * Real.log n) ≤
      1 * (dprod p / ((t : ℝ) * (t + 1))) := by
  classical
  have ht : 2 ≤ t := hp.two_le.trans hpt
  have htR : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have hd0 := dprod_nonneg p
  rcases Nat.lt_or_ge N₀ t with hN | hN
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity
  set L := (N₀ + 1) / (t + 1) with hL
  set w : ℕ → ℝ := fun b => 1 / Real.log ((b : ℝ) * ((t + 1 : ℕ) : ℝ)) with hw
  have hwlog : ∀ m : ℕ, 1 ≤ m → 0 < Real.log ((m : ℝ) * ((t + 1 : ℕ) : ℝ)) := by
    intro m hm
    apply Real.log_pos
    have : 1 < m * (t + 1) := by nlinarith
    exact_mod_cast this
  have hab := abel_nonneg
    (fun n => (if rough p n then 1 / (n : ℝ) else 0) - dprod p * (1 / (n : ℝ))) w
    (by
      intro m
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_filter]
      linarith [harm_le m p])
    (fun m hm => (one_div_pos.2 (hwlog m hm)).le)
    (by
      intro m hm
      apply one_div_le_one_div_of_le (hwlog m hm)
      have : (0 : ℝ) < m := by exact_mod_cast hm
      apply Real.log_le_log (by positivity)
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      push_cast; linarith) L
  have hab' : dprod p * ∑ b ∈ Finset.Icc 1 L, 1 / (b : ℝ) * w b ≤
      ∑ b ∈ (Finset.Icc 1 L).filter (rough p), 1 / (b : ℝ) * w b := by
    rw [Finset.sum_filter, Finset.mul_sum, ← sub_nonneg, ← Finset.sum_sub_distrib]
    refine hab.trans_eq (Finset.sum_congr rfl fun b _ => ?_)
    split_ifs <;> ring
  have hbl := block_le (t + 1) (by omega) L
  have hcov : N₀ + 1 ≤ (L + 1) * (t + 1) := by
    have := Nat.lt_div_mul_add (a := N₀ + 1) (b := t + 1) (by omega)
    rw [← hL] at this
    nlinarith
  have hsum : ∑ n ∈ Finset.Icc t N₀, 1 / ((n : ℝ) * Real.log n) ≤
      1 + ∑ b ∈ Finset.Icc 1 L, 1 / (b : ℝ) * w b := by
    have e : Finset.Icc t N₀ = Finset.Ico t (N₀ + 1) := by ext; simp
    rw [e, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
    apply add_le_add
    · rw [div_le_one (nlog_pos ht)]; exact one_le_nlog ht
    · refine le_trans ?_ hbl
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · exact Finset.Ico_subset_Ico_right hcov
      · intro n hn _
        simp only [Finset.mem_Ico] at hn
        exact (one_div_pos.2 (nlog_pos (by omega))).le
  have hk := kcnt_sum_ge p t N₀ ht
  rw [← hL] at hk
  have hc0 : 0 ≤ 1 / ((t : ℝ) * (t + 1)) := by positivity
  have h1 := mul_le_mul_of_nonneg_left hab' hc0
  have h2 := mul_le_mul_of_nonneg_left hsum (mul_nonneg hc0 hd0)
  have e1 : ∑ n ∈ Finset.Icc t N₀,
        (dprod p / ((t : ℝ) * (t + 1)) - (kcnt p n t : ℝ) / n) / (n * Real.log n) =
      1 / ((t : ℝ) * (t + 1)) * dprod p * ∑ n ∈ Finset.Icc t N₀, 1 / ((n : ℝ) * Real.log n) -
      ∑ n ∈ Finset.Icc t N₀, (kcnt p n t : ℝ) / n / (n * Real.log n) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro n _
    ring
  rw [e1]
  have e2 : 1 * (dprod p / ((t : ℝ) * (t + 1))) = 1 / ((t : ℝ) * (t + 1)) * dprod p := by ring
  rw [e2]
  nlinarith

/-! ## Summation over the primes -/

include hP in
/-- A kernel bound sums to the same absolute bound. -/
theorem kernel_total (ψ : ℕ → ℕ → ℕ → ℝ) (K : ℝ) (hK : 0 ≤ K) (N₀ : ℕ)
    (hψ : ∀ p t, p.Prime → p ≤ t →
      ∑ n ∈ Finset.Icc t N₀, ψ p n t / (n * Real.log n) ≤ K * (dprod p / ((t : ℝ) * (t + 1)))) :
    ∑ n ∈ Finset.Icc 2 N₀, (∑ p ∈ Nat.primesLE n, ∑ t ∈ Finset.Icc 1 n, hR P p t * ψ p n t) /
      (n * Real.log n) ≤ K := by
  classical
  rcases Nat.lt_or_ge N₀ 1 with hN₀ | hN₀
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; exact hK
  have hext : ∀ n ∈ Finset.Icc 2 N₀,
      (∑ p ∈ Nat.primesLE n, ∑ t ∈ Finset.Icc 1 n, hR P p t * ψ p n t) / (n * Real.log n) =
      ∑ p ∈ Nat.primesLE N₀, ∑ t ∈ Finset.Icc 1 N₀,
        if t ≤ n then hR P p t * (ψ p n t / (n * Real.log n)) else 0 := by
    intro n hn
    simp only [Finset.mem_Icc] at hn
    have hin : ∀ p, ∑ t ∈ Finset.Icc 1 N₀,
        (if t ≤ n then hR P p t * (ψ p n t / (n * Real.log n)) else 0) =
        ∑ t ∈ Finset.Icc 1 n, hR P p t * (ψ p n t / (n * Real.log n)) := by
      intro p
      rw [← Finset.sum_filter]
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext t; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    simp only [hin]
    rw [Finset.sum_div]
    simp only [Finset.sum_div, mul_div_assoc]
    apply Finset.sum_subset (Nat.primesLE_mono hn.2)
    intro p hp hpn
    have hpr := Nat.prime_of_mem_primesLE hp
    apply Finset.sum_eq_zero
    intro t ht
    simp only [Finset.mem_Icc] at ht
    have : ¬ p ≤ n := fun h => hpn (Nat.mem_primesLE.2 ⟨h, hpr⟩)
    rw [hR_eq_zero hpr (by omega), zero_mul]
  rw [Finset.sum_congr rfl hext, Finset.sum_comm]
  calc _ ≤ ∑ p ∈ Nat.primesLE N₀, ∑ t ∈ Finset.Icc 1 N₀,
          hR P p t * (K * (dprod p / ((t : ℝ) * (t + 1)))) := by
        apply Finset.sum_le_sum
        intro p hp
        rw [Finset.sum_comm]
        apply Finset.sum_le_sum
        intro t _
        have hpr := Nat.prime_of_mem_primesLE hp
        rcases Nat.lt_or_ge t p with htp | htp
        · simp [hR_eq_zero hpr htp]
        · have ht2 := hpr.two_le.trans htp
          rw [← Finset.sum_filter]
          have e : (Finset.Icc 2 N₀).filter (fun n => t ≤ n) = Finset.Icc t N₀ := by
            ext n; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
          rw [e, ← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (hψ p t hpr htp) (hR_nonneg hP hpr t)
    _ = K * ∑ p ∈ Nat.primesLE N₀,
          dprod p * ∑ t ∈ Finset.Icc 1 N₀, hR P p t / ((t : ℝ) * (t + 1)) := by
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro p _
        apply Finset.sum_congr rfl; intro t _
        ring
    _ ≤ K * 1 := by
        apply mul_le_mul_of_nonneg_left _ hK
        have := chain_total hP N₀ hN₀
        have := Bbound_one_le hP
        have := Cinf_nonneg hP
        linarith
    _ = K := mul_one _

theorem Kker_nonneg : 0 ≤ Kker := by
  unfold Kker; have := Zc_nonneg; positivity

include hP in
/-- `∑_{2 ≤ n ≤ N₀} |f(n)/n - B(n)|/(n log n) ≤ 2 Kker + 2`. -/
theorem sum_abs_Bcmp_le (N₀ : ℕ) :
    ∑ n ∈ Finset.Icc 2 N₀, |(fmax P n : ℝ) / n - Bcmp P n| / (n * Real.log n) ≤
      2 * Kker + 2 := by
  classical
  have h1 := kernel_total hP phi Kker Kker_nonneg N₀ (by
    intro p t hp hpt
    refine le_trans ?_ (kernel p t N₀ hp hpt)
    have := hp.two_le
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · exact Finset.Icc_subset_Icc_left (by omega)
    · intro n hn _
      simp only [Finset.mem_Icc] at hn
      exact div_nonneg (phi_nonneg _ _ _) (nlog_pos hn.1).le)
  have h2 := kernel_total hP
    (fun p n t => dprod p / ((t : ℝ) * (t + 1)) - (kcnt p n t : ℝ) / n) 1 zero_le_one N₀
    (fun p t hp hpt => kernel_rev p t N₀ hp hpt)
  have h3 : ∑ n ∈ Finset.Icc 2 N₀, (Bcmp P n - Bcmp P (n + 1)) / (n * Real.log n) ≤ 1 := by
    calc _ ≤ ∑ n ∈ Finset.Icc 2 N₀, (Bcmp P n - Bcmp P (n + 1)) := by
          apply Finset.sum_le_sum
          intro n hn
          simp only [Finset.mem_Icc] at hn
          exact div_le_self (sub_nonneg.2 (Bcmp_succ_le hP n)) (one_le_nlog hn.1)
      _ ≤ ∑ n ∈ Finset.range (N₀ + 1), (Bcmp P n - Bcmp P (n + 1)) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro n hn; simp only [Finset.mem_Icc, Finset.mem_range] at hn ⊢; omega
          · intro n _ _; exact sub_nonneg.2 (Bcmp_succ_le hP n)
      _ = Bcmp P 0 - Bcmp P (N₀ + 1) := Finset.sum_range_sub' _ _
      _ ≤ 1 := by
          have := Bcmp_le_one hP 0
          have := Cinf_le_Bcmp hP (N₀ + 1)
          have := Cinf_nonneg hP
          linarith
  have hpt : ∀ n ∈ Finset.Icc 2 N₀, |(fmax P n : ℝ) / n - Bcmp P n| / (n * Real.log n) ≤
      2 * ((∑ p ∈ Nat.primesLE n, ∑ t ∈ Finset.Icc 1 n, hR P p t * phi p n t) /
        (n * Real.log n)) +
      (∑ p ∈ Nat.primesLE n, ∑ t ∈ Finset.Icc 1 n, hR P p t *
        (dprod p / ((t : ℝ) * (t + 1)) - (kcnt p n t : ℝ) / n)) / (n * Real.log n) +
      (Bcmp P n - Bcmp P (n + 1)) / (n * Real.log n) := by
    intro n hn
    simp only [Finset.mem_Icc] at hn
    rw [← mul_div_assoc, ← add_div, ← add_div]
    apply div_le_div_of_nonneg_right _ (nlog_pos hn.1).le
    have he := Bcmp_sub_eq hP n (by omega)
    have hs := Bcmp_succ_le hP n
    set X := ∑ p ∈ Nat.primesLE n, ∑ t ∈ Finset.Icc 1 n,
      hR P p t * ((kcnt p n t : ℝ) / n - dprod p / ((t : ℝ) * (t + 1))) with hX
    have hneg : ∑ p ∈ Nat.primesLE n, ∑ t ∈ Finset.Icc 1 n, hR P p t *
        (dprod p / ((t : ℝ) * (t + 1)) - (kcnt p n t : ℝ) / n) = -X := by
      rw [hX, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro p _
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro t _
      ring
    have hXW : X ≤ ∑ p ∈ Nat.primesLE n, ∑ t ∈ Finset.Icc 1 n, hR P p t * phi p n t := by
      apply Finset.sum_le_sum; intro p hp
      apply Finset.sum_le_sum; intro t _
      exact mul_le_mul_of_nonneg_left (le_max_right _ _)
        (hR_nonneg hP (Nat.prime_of_mem_primesLE hp) t)
    have hW0 : 0 ≤ ∑ p ∈ Nat.primesLE n, ∑ t ∈ Finset.Icc 1 n, hR P p t * phi p n t := by
      apply Finset.sum_nonneg; intro p hp
      apply Finset.sum_nonneg; intro t _
      exact mul_nonneg (hR_nonneg hP (Nat.prime_of_mem_primesLE hp) t) (phi_nonneg _ _ _)
    rw [hneg, abs_le]
    constructor <;> linarith
  have h4 := Finset.sum_le_sum hpt
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at h4
  linarith

/-! ## The limit of the comparison function -/

/-- The series of `1/(n log n)` over any tail diverges. -/
theorem not_summable_tail (n₀ : ℕ) :
    ¬ Summable (fun n : ℕ => if 2 ≤ n ∧ n₀ ≤ n then 1 / ((n : ℝ) * Real.log n) else 0) := by
  intro hs
  set m := max 2 n₀ with hm
  have hm2 : 2 ≤ m := le_max_left _ _
  have hb : ∀ N, m ≤ N → Real.log (Real.log N) - Real.log (Real.log m) ≤
      ∑ n ∈ Finset.Ico m N, if 2 ≤ n ∧ n₀ ≤ n then 1 / ((n : ℝ) * Real.log n) else 0 := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base => simp
    | succ N hN ih =>
      rw [Finset.sum_Ico_succ_top hN,
        ite_eq_left ⟨hm2.trans hN, (le_max_right _ _).trans hN⟩]
      have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hm2.trans hN
      have hl : 0 < Real.log N := Real.log_pos (by linarith)
      have hl' : 0 < Real.log ((N + 1 : ℕ) : ℝ) := by
        apply Real.log_pos; push_cast; linarith
      have a1 : Real.log ((N + 1 : ℕ) : ℝ) - Real.log N ≤ 1 / N := by
        rw [← Real.log_div (by positivity) (by positivity)]
        refine (Real.log_le_sub_one_of_pos (by positivity)).trans_eq ?_
        push_cast; field_simp; ring
      have a2 : Real.log (Real.log ((N + 1 : ℕ) : ℝ)) - Real.log (Real.log N) ≤
          1 / ((N : ℝ) * Real.log N) := by
        rw [← Real.log_div hl'.ne' hl.ne']
        refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
        have e : Real.log ((N + 1 : ℕ) : ℝ) / Real.log N - 1 =
            (Real.log ((N + 1 : ℕ) : ℝ) - Real.log N) / Real.log N := by field_simp
        rw [e]
        refine (div_le_div_of_nonneg_right a1 hl.le).trans_eq ?_
        rw [div_div]
      linarith
  have hnn : ∀ n : ℕ, 0 ≤ (if 2 ≤ n ∧ n₀ ≤ n then 1 / ((n : ℝ) * Real.log n) else 0) := by
    intro n
    split_ifs with h
    · exact (one_div_pos.2 (nlog_pos h.1)).le
    · exact le_rfl
  have hT : Tendsto (fun N : ℕ => Real.log (Real.log N)) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  obtain ⟨N, hN, hNm⟩ := ((hT.eventually_gt_atTop (Real.log (Real.log m) +
    ∑' n : ℕ, if 2 ≤ n ∧ n₀ ≤ n then 1 / ((n : ℝ) * Real.log n) else 0)).and
      (eventually_ge_atTop m)).exists
  have h1 := hb N hNm
  have h2 := hs.sum_le_tsum (Finset.Ico m N) (fun n _ => hnn n)
  linarith

include hP in
/-- `∑_{n ≥ 2} |f(n)/n - B(n)|/(n log n)` converges. -/
theorem summable_abs_Bcmp :
    Summable (fun n : ℕ =>
      if 2 ≤ n then |(fmax P n : ℝ) / n - Bcmp P n| / (n * Real.log n) else 0) := by
  classical
  apply summable_of_sum_range_le (c := 2 * Kker + 2)
  · intro n
    split_ifs with h
    · exact div_nonneg (abs_nonneg _) (nlog_pos h).le
    · exact le_rfl
  · intro n
    rw [← Finset.sum_filter]
    refine le_trans ?_ (sum_abs_Bcmp_le hP n)
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hm ⊢
      omega
    · intro m hm _
      simp only [Finset.mem_Icc] at hm
      exact div_nonneg (abs_nonneg _) (nlog_pos hm.1).le

include hP in
/-- `B(N) → C`. -/
theorem tendsto_Bcmp : Tendsto (Bcmp P) atTop (𝓝 (Cinf P)) := by
  have hbdd : BddBelow (Set.range (Bcmp P)) :=
    ⟨Cinf P, by rintro _ ⟨n, rfl⟩; exact Cinf_le_Bcmp hP n⟩
  have hlim := tendsto_atTop_ciInf (Bcmp_antitone hP) hbdd
  have hge : Cinf P ≤ ⨅ n, Bcmp P n := le_ciInf (Cinf_le_Bcmp hP)
  rcases hge.eq_or_lt with h | h
  · rwa [← h] at hlim
  exfalso
  set ε := ((⨅ n, Bcmp P n) - Cinf P) / 2 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.1
    (eventually_le_and_frequently_ge hP (ε := ε) hε0).1
  apply not_summable_tail n₀
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_)
    ((summable_abs_Bcmp hP).mul_left (1 / ε))
  · split_ifs with h
    · exact (one_div_pos.2 (nlog_pos h.1)).le
    · exact le_rfl
  · by_cases h2 : 2 ≤ n
    · have hpos := nlog_pos h2
      simp only [h2, true_and, ↓reduceIte]
      split_ifs with hn
      · have h3 := hn₀ n hn
        have h4 : (⨅ n, Bcmp P n) ≤ Bcmp P n := ciInf_le hbdd n
        have h5 : ε ≤ |(fmax P n : ℝ) / n - Bcmp P n| := by
          rw [abs_sub_comm]
          refine le_trans ?_ (le_abs_self _)
          linarith
        rw [← mul_div_assoc]
        apply div_le_div_of_nonneg_right _ hpos.le
        rw [one_div_mul_eq_div, le_div_iff₀ hε0]; linarith
      · positivity
    · simp [h2]

end Erdos301Density
