import Mathlib.Tactic
import Conjectures.Erdos301Density.Limsup
import Conjectures.Erdos301Density.Kernel

/-!
# Erdős 301 density: the prime-by-prime decomposition (Section 4)

With `g_y(t)` the maximum admissible size among `y`-smooth integers in `[1,t]` and
`h_p(t) = ∑_j g_{p-1}(⌊t/p^j⌋) - g_p(t) ≥ 0`, we show
`f(N) ≥ c₁ N - ∑_{p ≤ N} ∑_{b ≤ N, b p-rough} h_p(⌊N/b⌋)` and
`∑_{p ≤ N} d_p ∑_{t ≤ N} h_p(t)/(t(t+1)) ≤ c₁ - C`.
-/

namespace Erdos301Density

open Finset

/-- `n` is `y`-smooth: every prime factor is at most `y`. -/
def smooth (y n : ℕ) : Prop := ∀ q, q.Prime → q ∣ n → q ≤ y

variable {P : Finset ℕ → Prop} (hP : Hereditary P)

/-- `g_y(t)`: the largest admissible subset of the `y`-smooth integers in `[1,t]`. -/
noncomputable def gs (P : Finset ℕ → Prop) (y t : ℕ) : ℕ := G P (smooth y) t

/-- `h_p(t) = ∑_{j ≤ t} g_{p-1}(⌊t/p^j⌋) - g_p(t)`. -/
noncomputable def hR (P : Finset ℕ → Prop) (p t : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (t + 1), (gs P (p - 1) (t / p ^ j) : ℝ) - gs P p t

/-- `F_y(N) = ∑_{b ≤ N, b y-rough} g_y(⌊N/b⌋)`. -/
noncomputable def Fs (P : Finset ℕ → Prop) (y N : ℕ) : ℝ :=
  ∑ b ∈ (Finset.Icc 1 N).filter (rough y), (gs P y (N / b) : ℝ)

theorem gs_zero (y : ℕ) : gs P y 0 = 0 := G_zero _

theorem sum_range_pow_div (p y s M : ℕ) (hp : 2 ≤ p) (hsM : s ≤ M) :
    ∑ j ∈ Finset.range (M + 1), (gs P y (s / p ^ j) : ℝ) =
      ∑ j ∈ Finset.range (s + 1), (gs P y (s / p ^ j) : ℝ) := by
  symm
  apply Finset.sum_subset
  · intro j hj; simp only [Finset.mem_range] at hj ⊢; omega
  · intro j _ hj
    simp only [Finset.mem_range, not_lt] at hj
    have : s < p ^ j := lt_of_lt_of_le (by omega) (Nat.lt_pow_self (by omega : 1 < p)).le
    rw [Nat.div_eq_of_lt this, gs_zero, Nat.cast_zero]

theorem smooth_ordCompl {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0) (hs : smooth p n) :
    smooth (p - 1) (n / p ^ n.factorization p) := by
  intro q hq hqd
  have h1 := hs q hq (hqd.trans (Nat.ordCompl_dvd n p))
  have h2 : q ≠ p := by
    rintro rfl
    exact Nat.not_dvd_ordCompl hp hn hqd
  omega

include hP in
theorem hR_nonneg {p : ℕ} (hp : p.Prime) (t : ℕ) : 0 ≤ hR P p t := by
  classical
  have hp2 := hp.two_le
  set T := (Finset.range (t + 1)).image (fun j => p ^ j) with hT
  have hle := G_le_sum hP (smooth (p - 1)) (fun n => smooth p n ∧ n ≤ t) T
    (by intro b hb; simp only [hT, Finset.mem_image] at hb; obtain ⟨j, _, rfl⟩ := hb; positivity)
    (by
      intro n hn hS
      refine ⟨p ^ n.factorization p, ?_, Nat.ordProj_dvd n p, smooth_ordCompl hp (by omega) hS.1⟩
      simp only [hT, Finset.mem_image, Finset.mem_range]
      refine ⟨n.factorization p, ?_, rfl⟩
      have h1 : p ^ n.factorization p ≤ n := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd n p)
      have h2 : n.factorization p < p ^ n.factorization p := Nat.lt_pow_self (by omega)
      omega) t
  have hc : G P (fun n => smooth p n ∧ n ≤ t) t = gs P p t := by
    unfold gs
    apply G_congr
    intro n _ hnt
    simp [hnt]
  rw [hc, hT, Finset.sum_image (fun i _ j _ h => Nat.pow_right_injective hp2 h)] at hle
  unfold hR
  have : (gs P p t : ℝ) ≤ ∑ j ∈ Finset.range (t + 1), (gs P (p - 1) (t / p ^ j) : ℝ) := by
    unfold gs; exact_mod_cast hle
  linarith

theorem hR_eq_zero {p t : ℕ} (hp : p.Prime) (ht : t < p) : hR P p t = 0 := by
  unfold hR
  rw [Finset.sum_range_succ']
  have h1 : ∀ j ∈ Finset.range t, (gs P (p - 1) (t / p ^ (j + 1)) : ℝ) = 0 := by
    intro j _
    have : t < p ^ (j + 1) := lt_of_lt_of_le ht
      (by calc p = p ^ 1 := (pow_one p).symm
            _ ≤ p ^ (j + 1) := Nat.pow_le_pow_right hp.pos (by omega))
    rw [Nat.div_eq_of_lt this, gs_zero, Nat.cast_zero]
  rw [Finset.sum_eq_zero h1, zero_add, pow_zero, Nat.div_one]
  have : gs P (p - 1) t = gs P p t := by
    unfold gs
    apply G_congr
    intro n hn hnt
    constructor
    · intro h q hq hqd; have := h q hq hqd; omega
    · intro h q hq hqd
      have := Nat.le_of_dvd (by omega) hqd
      omega
  rw [this]; ring

/-! ## The steps of the decomposition -/

theorem rough_ordCompl {p m : ℕ} (hp : p.Prime) (hm : m ≠ 0) (hr : rough (p - 1) m) :
    rough p (m / p ^ m.factorization p) := by
  intro q hq hqd
  have h1 := hr q hq (hqd.trans (Nat.ordCompl_dvd m p))
  have h2 : q ≠ p := by
    rintro rfl
    exact Nat.not_dvd_ordCompl hp hm hqd
  omega

theorem Fs_prime_le {p : ℕ} (hp : p.Prime) (N : ℕ) :
    Fs P (p - 1) N ≤ ∑ b ∈ (Finset.Icc 1 N).filter (rough p),
      ∑ j ∈ Finset.range (N + 1), (gs P (p - 1) (N / b / p ^ j) : ℝ) := by
  classical
  have hp2 := hp.two_le
  set S := (Finset.Icc 1 N).filter (rough (p - 1)) with hS
  set T := ((Finset.Icc 1 N).filter (rough p)) ×ˢ Finset.range (N + 1) with hT
  set φ : ℕ → ℕ × ℕ := fun m => (m / p ^ m.factorization p, m.factorization p) with hφ
  set f' : ℕ × ℕ → ℝ := fun x => (gs P (p - 1) (N / x.1 / p ^ x.2) : ℝ) with hf'
  have hinj : Set.InjOn φ S := by
    intro m _ m' _ h
    simp only [hφ, Prod.mk.injEq] at h
    rw [← Nat.ordProj_mul_ordCompl_eq_self m p, ← Nat.ordProj_mul_ordCompl_eq_self m' p,
      h.1, h.2]
  have hval : ∀ m ∈ S, f' (φ m) = (gs P (p - 1) (N / m) : ℝ) := by
    intro m _
    simp only [hf', hφ]
    rw [Nat.div_div_eq_div_mul, mul_comm, Nat.ordProj_mul_ordCompl_eq_self]
  have hsub : S.image φ ⊆ T := by
    intro x hx
    simp only [Finset.mem_image] at hx
    obtain ⟨m, hm, rfl⟩ := hx
    simp only [hS, Finset.mem_filter, Finset.mem_Icc] at hm
    have hm0 : m ≠ 0 := by omega
    simp only [hT, hφ, Finset.mem_product, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
    refine ⟨⟨⟨Nat.ordCompl_pos p hm0, (Nat.ordCompl_le m p).trans hm.1.2⟩,
      rough_ordCompl hp hm0 hm.2⟩, ?_⟩
    have h1 : p ^ m.factorization p ≤ m := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd m p)
    have h2 : m.factorization p < p ^ m.factorization p := Nat.lt_pow_self (by omega)
    omega
  have hnn : ∀ x ∈ T, x ∉ S.image φ → 0 ≤ f' x := fun x _ _ => Nat.cast_nonneg _
  calc Fs P (p - 1) N = ∑ m ∈ S, f' (φ m) := by
        unfold Fs
        exact (Finset.sum_congr rfl hval).symm
    _ = ∑ x ∈ S.image φ, f' x := (Finset.sum_image hinj).symm
    _ ≤ ∑ x ∈ T, f' x := Finset.sum_le_sum_of_subset_of_nonneg hsub hnn
    _ = _ := by rw [hT, Finset.sum_product]

theorem Fs_prime_step {p : ℕ} (hp : p.Prime) (N : ℕ) :
    Fs P (p - 1) N - Fs P p N ≤ ∑ b ∈ (Finset.Icc 1 N).filter (rough p), hR P p (N / b) := by
  have h := Fs_prime_le (P := P) hp N
  have e : ∀ b ∈ (Finset.Icc 1 N).filter (rough p),
      ∑ j ∈ Finset.range (N + 1), (gs P (p - 1) (N / b / p ^ j) : ℝ) =
        hR P p (N / b) + gs P p (N / b) := by
    intro b _
    rw [sum_range_pow_div p (p - 1) (N / b) N hp.two_le (Nat.div_le_self N b)]
    unfold hR; ring
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib] at h
  unfold Fs at h ⊢
  linarith

theorem rough_succ_iff {y b : ℕ} (hy : ¬ (y + 1).Prime) : rough y b ↔ rough (y + 1) b := by
  constructor
  · intro h q hq hqd
    have := h q hq hqd
    have : q ≠ y + 1 := by rintro rfl; exact hy hq
    omega
  · intro h q hq hqd; have := h q hq hqd; omega

theorem smooth_succ_iff {y n : ℕ} (hy : ¬ (y + 1).Prime) : smooth y n ↔ smooth (y + 1) n := by
  constructor
  · intro h q hq hqd; have := h q hq hqd; omega
  · intro h q hq hqd
    have := h q hq hqd
    have : q ≠ y + 1 := by rintro rfl; exact hy hq
    omega

theorem Fs_nonprime {y : ℕ} (hy : ¬ (y + 1).Prime) (N : ℕ) : Fs P y N = Fs P (y + 1) N := by
  unfold Fs
  rw [Finset.filter_congr (fun b _ => rough_succ_iff (b := b) hy)]
  apply Finset.sum_congr rfl
  intro b _
  congr 1
  unfold gs
  congr 1
  funext n
  exact propext (smooth_succ_iff hy)

include hP in
theorem gs_one_eq (s : ℕ) (hs : 1 ≤ s) : gs P 1 s = gM P 1 1 := by
  induction s, hs using Nat.le_induction with
  | base =>
    unfold gs gM
    apply G_congr
    intro n hn hn1
    have : n = 1 := by omega
    subst this
    simp only [dvd_refl, iff_true]
    intro q hq hqd
    exact absurd (Nat.le_of_dvd one_pos hqd) (by have := hq.two_le; omega)
  | succ s hs ih =>
    rw [← ih]
    unfold gs
    apply G_succ_of_not hP
    intro h
    obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd (show s + 1 ≠ 1 by omega)
    have := h q hq hqd
    have := hq.two_le
    omega

theorem Bbound_one : Bbound P 1 = gM P 1 1 := by
  unfold Bbound Dfac gM
  simp [G_zero]

include hP in
theorem Fs_one (N : ℕ) : Fs P 1 N = N * Bbound P 1 := by
  unfold Fs
  have hf : (Finset.Icc 1 N).filter (rough 1) = Finset.Icc 1 N := by
    apply Finset.filter_true_of_mem
    intro b _ q hq _
    exact hq.one_lt
  rw [hf, Bbound_one]
  rw [Finset.sum_congr rfl (fun b hb => by
    simp only [Finset.mem_Icc] at hb
    rw [gs_one_eq hP (N / b) (Nat.div_pos hb.2 (by omega))])]
  simp

theorem Fs_self (N : ℕ) (hN : 1 ≤ N) : Fs P N N = fmax P N := by
  unfold Fs
  have hf : (Finset.Icc 1 N).filter (rough N) = {1} := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨h1, h2⟩, hr⟩
      by_contra hb
      obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hb
      have := hr q hq hqd
      have := Nat.le_of_dvd (by omega) hqd
      omega
    · rintro rfl
      refine ⟨⟨le_rfl, hN⟩, ?_⟩
      intro q hq hqd
      exact absurd (Nat.le_of_dvd one_pos hqd) (by have := hq.two_le; omega)
  rw [hf, Finset.sum_singleton, Nat.div_one, fmax_eq_G]
  unfold gs
  congr 1
  apply G_congr
  intro n hn hnN
  simp only [iff_true]
  intro q hq hqd
  exact (Nat.le_of_dvd (by omega) hqd).trans hnN

/-- `F_1(N) - F_y(N) ≤ ∑_{p ≤ y} ∑_b h_p(⌊N/b⌋)`. -/
theorem Fs_telescope (N y : ℕ) (hy : 1 ≤ y) :
    Fs P 1 N - Fs P y N ≤ ∑ p ∈ Nat.primesLE y,
      ∑ b ∈ (Finset.Icc 1 N).filter (rough p), hR P p (N / b) := by
  induction y, hy using Nat.le_induction with
  | base => rw [Nat.primesLE_one]; simp
  | succ y hy ih =>
    rw [Nat.primesLE_succ]
    split_ifs with hpr
    · rw [Finset.sum_insert (Nat.notMem_primesLE y)]
      have h := Fs_prime_step (P := P) hpr N
      rw [Nat.add_sub_cancel] at h
      linarith
    · rw [← Fs_nonprime hpr N]; exact ih

theorem sum_hR_fiber (p N : ℕ) :
    ∑ b ∈ (Finset.Icc 1 N).filter (rough p), hR P p (N / b) =
      ∑ t ∈ Finset.Icc 1 N, hR P p t * kcnt p N t := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.Icc 1 N) (g := fun b => N / b)]
  · apply Finset.sum_congr rfl
    intro t _
    rw [Finset.sum_congr rfl (fun b hb => by rw [(Finset.mem_filter.1 hb).2]),
      Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 2
    unfold kcnt
    rw [Finset.filter_filter]
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_Icc] at hb ⊢
    exact ⟨Nat.div_pos hb.1.2 (by omega), Nat.div_le_self N b⟩

include hP in
/-- The lower bound for `f(N)`. -/
theorem fmax_ge (N : ℕ) (hN : 1 ≤ N) :
    (N : ℝ) * Bbound P 1 - ∑ p ∈ Nat.primesLE N, ∑ t ∈ Finset.Icc 1 N, hR P p t * kcnt p N t ≤
      fmax P N := by
  have h := Fs_telescope (P := P) N N hN
  rw [Fs_one hP, Fs_self N hN] at h
  rw [Finset.sum_congr rfl (fun p _ => sum_hR_fiber (P := P) p N)] at h
  linarith

/-! ## The chain of finite divisor bounds -/

/-- `M_y = ∏_{q ≤ y} q^K`. -/
noncomputable def Mch (K y : ℕ) : ℕ := ∏ q ∈ Nat.primesLE y, q ^ K

theorem Mch_ne_zero (K y : ℕ) : Mch K y ≠ 0 := by
  unfold Mch
  apply Finset.prod_ne_zero_iff.2
  intro q hq
  exact pow_ne_zero _ (Nat.prime_of_mem_primesLE hq).ne_zero

theorem Mch_zero (K : ℕ) : Mch K 0 = 1 := by
  unfold Mch; rw [Nat.primesLE_zero]; simp

theorem Mch_factorization (K y q : ℕ) :
    (Mch K y).factorization q = if q ∈ Nat.primesLE y then K else 0 := by
  unfold Mch
  rw [Nat.factorization_prod (fun r hr => pow_ne_zero _ (Nat.prime_of_mem_primesLE hr).ne_zero)]
  rw [Finset.sum_apply']
  by_cases hq : q ∈ Nat.primesLE y
  · simp only [hq, ↓reduceIte]
    rw [Finset.sum_eq_single q]
    · rw [(Nat.prime_of_mem_primesLE hq).factorization_pow]; simp
    · intro r hr hrq
      rw [(Nat.prime_of_mem_primesLE hr).factorization_pow]
      simp [hrq]
    · intro h; exact absurd hq h
  · simp only [hq, ↓reduceIte]
    rw [Finset.sum_eq_zero]
    intro r hr
    rw [(Nat.prime_of_mem_primesLE hr).factorization_pow]
    have : r ≠ q := fun h => hq (h ▸ hr)
    simp [this]

theorem Mch_succ_prime (K y : ℕ) (hp : (y + 1).Prime) :
    Mch K (y + 1) = (y + 1) ^ K * Mch K y := by
  unfold Mch
  rw [Nat.primesLE_succ, ite_eq_left hp, Finset.prod_insert (Nat.notMem_primesLE y)]

theorem Mch_succ_nonprime (K y : ℕ) (hp : ¬ (y + 1).Prime) : Mch K (y + 1) = Mch K y := by
  unfold Mch
  rw [Nat.primesLE_succ, ite_eq_right hp]

theorem dvd_Mch_iff (K y n : ℕ) (hn : 1 ≤ n) (hnK : n ≤ K) : n ∣ Mch K y ↔ smooth y n := by
  constructor
  · intro h q hq hqd
    have h1 : q ∣ Mch K y := hqd.trans h
    have h2 : (Mch K y).factorization q ≠ 0 := by
      rw [← Finsupp.mem_support_iff, Nat.support_factorization]
      exact Nat.mem_primeFactors.2 ⟨hq, h1, Mch_ne_zero K y⟩
    rw [Mch_factorization] at h2
    split_ifs at h2 with hm
    · exact Nat.le_of_mem_primesLE hm
    · exact absurd rfl h2
  · intro h
    rw [← Nat.factorization_le_iff_dvd (by omega) (Mch_ne_zero K y)]
    intro q
    rw [Mch_factorization]
    by_cases hq : q.Prime ∧ q ∣ n
    · have hm : q ∈ Nat.primesLE y := Nat.mem_primesLE.2 ⟨h q hq.1 hq.2, hq.1⟩
      simp only [hm, ↓reduceIte]
      have := Nat.factorization_lt q (by omega : n ≠ 0)
      omega
    · have : n.factorization q = 0 := by
        by_cases hq' : q.Prime
        · exact Nat.factorization_eq_zero_of_not_dvd (fun h => hq ⟨hq', h⟩)
        · exact Nat.factorization_eq_zero_of_not_prime n hq'
      rw [this]; exact Nat.zero_le _

theorem primeFactors_Mch (K y : ℕ) (hK : 1 ≤ K) : (Mch K y).primeFactors = Nat.primesLE y := by
  ext q
  rw [← Nat.support_factorization, Finsupp.mem_support_iff, Mch_factorization]
  split_ifs with h
  · simp only [h, iff_true]; omega
  · simp [h]

theorem gM_Mch (K y s : ℕ) (hs : s ≤ K) : gM P (Mch K y) s = gs P y s := by
  unfold gM gs
  apply G_congr
  intro n hn hns
  exact dvd_Mch_iff K y n hn (hns.trans hs)

include hP in
/-- One step of the chain: `d_p ∑_{t ≤ Z} h_p(t)/(t(t+1)) ≤ B(M_{p-1}) - B(M_p)`. -/
theorem chain_step {p : ℕ} (hp : p.Prime) (K Z : ℕ) (hZK : Z ≤ K) (hK : 1 ≤ K) :
    dprod p * ∑ t ∈ Finset.Icc 1 Z, hR P p t / ((t : ℝ) * (t + 1)) ≤
      Bbound P (Mch K (p - 1)) - Bbound P (Mch K p) := by
  classical
  have hp2 := hp.two_le
  set M := Mch K (p - 1) with hM
  set M' := Mch K p with hM'
  have hMM : M' = p ^ K * M := by
    rw [hM', hM]
    have := Mch_succ_prime K (p - 1) (by rw [Nat.sub_add_cancel (by omega)]; exact hp)
    rw [Nat.sub_add_cancel (by omega)] at this
    exact this
  have hMp : M.factorization p = 0 := by
    rw [hM, Mch_factorization]
    have : p ∉ Nat.primesLE (p - 1) := by
      rw [Nat.mem_primesLE]; omega
    simp [this]
  have hM0 : 0 < M := Nat.pos_of_ne_zero (Mch_ne_zero K _)
  have hM'0 : 0 < M' := Nat.pos_of_ne_zero (Mch_ne_zero K _)
  set T := (Finset.range (K + 1)).image (fun j => p ^ j) with hT
  have hTb : ∀ b ∈ T, IsBase M b ∧ b ≠ 0 := by
    intro b hb
    simp only [hT, Finset.mem_image] at hb
    obtain ⟨j, _, rfl⟩ := hb
    refine ⟨?_, by positivity⟩
    intro q
    by_cases hq : q = p
    · subst hq; rw [hMp]; exact one_dvd _
    · rw [hp.factorization_pow]
      simp [Ne.symm hq]
  have hmul : ∀ b ∈ T, ∀ a ∈ M.divisors, b * a ∣ M' := by
    intro b hb a ha
    simp only [hT, Finset.mem_image, Finset.mem_range] at hb
    obtain ⟨j, hj, rfl⟩ := hb
    rw [hMM]
    exact Nat.mul_dvd_mul (pow_dvd_pow p (by omega)) (Nat.mem_divisors.1 ha).1
  have hcov : ∀ n, 1 ≤ n → n ∣ M' → ∃ b ∈ T, b ∣ n ∧ (n / b) ∣ M := by
    intro n hn hnd
    refine ⟨p ^ n.factorization p, ?_, Nat.ordProj_dvd n p, ?_⟩
    · simp only [hT, Finset.mem_image, Finset.mem_range]
      refine ⟨n.factorization p, ?_, rfl⟩
      have h1 := (Nat.factorization_le_iff_dvd (by omega) (Mch_ne_zero K p)).2 hnd p
      rw [← hM', Mch_factorization] at h1
      have : p ∈ Nat.primesLE p := Nat.mem_primesLE.2 ⟨le_rfl, hp⟩
      simp only [this, ↓reduceIte] at h1
      omega
    · have hc : (n / p ^ n.factorization p).Coprime (p ^ K) :=
        (Nat.Coprime.pow_right K ((Nat.coprime_ordCompl hp (by omega)).symm))
      apply hc.dvd_of_dvd_mul_left
      rw [← hMM]
      exact (Nat.ordCompl_dvd n p).trans hnd
  have hg := gap hP M M' hM0 hM'0 T hTb hmul hcov Z
  have heq : ∀ t ∈ Finset.Icc 1 Z, ((∑ b ∈ T, (gM P M (t / b) : ℝ)) - gM P M' t) = hR P p t := by
    intro t ht
    simp only [Finset.mem_Icc] at ht
    have htK : t ≤ K := ht.2.trans hZK
    rw [hT, Finset.sum_image (fun i _ j _ h => Nat.pow_right_injective hp2 h)]
    rw [Finset.sum_congr rfl (fun j _ => by
      rw [gM_Mch K (p - 1) (t / p ^ j) ((Nat.div_le_self _ _).trans htK)])]
    rw [sum_range_pow_div p (p - 1) t K hp2 htK, gM_Mch K p t htK]
    rfl
  rw [Finset.sum_congr rfl (fun t ht => by rw [heq t ht])] at hg
  have hD : dprod p ≤ Dfac M' := by
    have := prod_le_Dfac M'
    rw [primeFactors_Mch K p hK] at this
    exact this
  have hS : 0 ≤ ∑ t ∈ Finset.Icc 1 Z, hR P p t / ((t : ℝ) * (t + 1)) :=
    Finset.sum_nonneg (fun t _ => div_nonneg (hR_nonneg hP hp t) (by positivity))
  calc dprod p * ∑ t ∈ Finset.Icc 1 Z, hR P p t / ((t : ℝ) * (t + 1))
      ≤ Dfac M' * ∑ t ∈ Finset.Icc 1 Z, hR P p t / ((t : ℝ) * (t + 1)) :=
        mul_le_mul_of_nonneg_right hD hS
    _ ≤ _ := hg

include hP in
/-- The telescoped chain: `∑_{p ≤ N} d_p ∑_{t ≤ N} h_p(t)/(t(t+1)) ≤ c₁ - C`. -/
theorem chain_total (N : ℕ) (hN : 1 ≤ N) :
    ∑ p ∈ Nat.primesLE N, dprod p * ∑ t ∈ Finset.Icc 1 N, hR P p t / ((t : ℝ) * (t + 1)) ≤
      Bbound P 1 - Cinf P := by
  have key : ∀ y, ∑ p ∈ Nat.primesLE y,
      dprod p * ∑ t ∈ Finset.Icc 1 N, hR P p t / ((t : ℝ) * (t + 1)) ≤
        Bbound P 1 - Bbound P (Mch N y) := by
    intro y
    induction y with
    | zero => rw [Nat.primesLE_zero, Mch_zero]; simp
    | succ y ih =>
      rw [Nat.primesLE_succ]
      split_ifs with hpr
      · rw [Finset.sum_insert (Nat.notMem_primesLE y)]
        have h := chain_step hP hpr N N le_rfl hN
        rw [Nat.add_sub_cancel] at h
        linarith
      · rw [Mch_succ_nonprime N y hpr]; exact ih
  have h1 := key N
  have h2 := Cinf_le hP (Mch N N) (Nat.pos_of_ne_zero (Mch_ne_zero N N))
  linarith

include hP in
/-- The deviation bound: `C - f(N)/N ≤ ∑_{p ≤ N} ∑_{t ≤ N} h_p(t) φ_p(N,t)`. -/
theorem dev_le (N : ℕ) (hN : 1 ≤ N) :
    Cinf P - (fmax P N : ℝ) / N ≤
      ∑ p ∈ Nat.primesLE N, ∑ t ∈ Finset.Icc 1 N, hR P p t * phi p N t := by
  have h1 := fmax_ge hP N hN
  have h2 := chain_total hP N hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have h3 : Bbound P 1 - ∑ p ∈ Nat.primesLE N, ∑ t ∈ Finset.Icc 1 N,
      hR P p t * ((kcnt p N t : ℝ) / N) ≤ (fmax P N : ℝ) / N := by
    rw [le_div_iff₀ hN0]
    have : (∑ p ∈ Nat.primesLE N, ∑ t ∈ Finset.Icc 1 N, hR P p t * ((kcnt p N t : ℝ) / N)) * N =
        ∑ p ∈ Nat.primesLE N, ∑ t ∈ Finset.Icc 1 N, hR P p t * kcnt p N t := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro p _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro t _
      field_simp
    nlinarith
  have h4 : ∀ p ∈ Nat.primesLE N, ∑ t ∈ Finset.Icc 1 N, hR P p t * ((kcnt p N t : ℝ) / N) -
      dprod p * ∑ t ∈ Finset.Icc 1 N, hR P p t / ((t : ℝ) * (t + 1)) ≤
        ∑ t ∈ Finset.Icc 1 N, hR P p t * phi p N t := by
    intro p hp
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro t _
    have hh := hR_nonneg hP (Nat.prime_of_mem_primesLE hp) t
    have : (kcnt p N t : ℝ) / N - dprod p / ((t : ℝ) * (t + 1)) ≤ phi p N t := le_max_right _ _
    have e : hR P p t * ((kcnt p N t : ℝ) / N) - dprod p * (hR P p t / ((t : ℝ) * (t + 1))) =
        hR P p t * ((kcnt p N t : ℝ) / N - dprod p / ((t : ℝ) * (t + 1))) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_left this hh
  have h5 := Finset.sum_le_sum h4
  rw [Finset.sum_sub_distrib] at h5
  linarith

end Erdos301Density
