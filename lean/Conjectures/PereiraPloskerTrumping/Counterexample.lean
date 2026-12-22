module

public import Conjectures.PereiraPloskerTrumping.Blocks
public import Conjectures.PereiraPloskerTrumping.Conjecture
public import Mathlib.Analysis.PSeries
public import Mathlib.Topology.MetricSpace.Cauchy

/-! # A counterexample with uniformly convergent boundary derivative -/

@[expose] public section

open MeasureTheory Set Filter Topology Finset

namespace PereiraPloskerTrumping

lemma log16_pos : 0 < Real.log 16 := Real.log_pos (by norm_num)

/-- Admissible block weights: dyadic, decreasing to zero, with divergent sum. -/
structure Weights where
  /-- The weights. -/
  wt : ℕ → ℝ
  wt_pos : ∀ k, 0 < wt k
  wt_antitone : Antitone wt
  wt_tendsto : Tendsto wt atTop (𝓝 0)
  wt_not_summable : ¬ Summable wt
  wt_zero : wt 0 ≤ 1 / 80
  dyadic : ∀ k, ∃ e ≤ 4 * k + 11, wt k = (1 / 2) ^ e

lemma four_le_len (k : ℕ) : 4 ≤ len k := by
  unfold len; rw [pow_succ]; have : 0 < 4 ^ k := by positivity
  omega

lemma exists_block {n : ℕ} (h : 4 ≤ n) : ∃ k, len k ≤ n ∧ n < 4 * len k := by
  refine ⟨Nat.log 4 n - 1, ?_, ?_⟩
  · have h1 : 1 ≤ Nat.log 4 n := Nat.log_pos (by norm_num) h
    unfold len
    rw [Nat.sub_add_cancel h1]
    exact Nat.pow_log_le_self 4 (by omega)
  · have h1 : 1 ≤ Nat.log 4 n := Nat.log_pos (by norm_num) h
    have h2 := Nat.lt_pow_succ_log_self (b := 4) (by norm_num) n
    unfold len
    rw [Nat.sub_add_cancel h1]
    rw [pow_succ] at h2; omega

lemma len_mono : Monotone len := fun a b h => by
  unfold len; exact Nat.pow_le_pow_right (by norm_num) (by omega)

lemma len_tendsto : Tendsto len atTop atTop := by
  refine tendsto_atTop_mono (f := fun k : ℕ => k) (fun k => ?_) tendsto_id
  have := Nat.lt_pow_self (n := k + 1) (show 1 < 4 by norm_num)
  unfold len; omega

/-- The variable of the power series. -/
noncomputable def ww (s : ℂ) : ℂ := Complex.exp (-(Real.log 16 * (s - 1)))

lemma norm_ww_le {s : ℂ} (hs : s ∈ closedHalfPlane) : ‖ww s‖ ≤ 1 := by
  rw [ww, Complex.norm_exp, Real.exp_le_one_iff]
  have hs : 1 ≤ s.re := hs
  have := log16_pos
  simp only [Complex.neg_re, Complex.re_ofReal_mul, Complex.sub_re, Complex.one_re]
  nlinarith

lemma blockD_one {L : ℕ} (hL : 0 < L) : blockD L 1 = -1 := by
  have := blockD_near hL (w := 1) (by simp)
  simp only [sub_self, norm_zero, mul_zero] at this
  exact sub_eq_zero.1 (norm_le_zero_iff.1 this)

namespace Weights

variable (W : Weights)

lemma wt_le (k : ℕ) : W.wt k ≤ 1 / 80 := (W.wt_antitone (Nat.zero_le k)).trans W.wt_zero

/-- The coefficients of the power series: `1 - w` followed by alternating signed blocks. -/
noncomputable def cc (n : ℕ) : ℝ :=
  if n = 0 then 1 else if n = 1 then -1 else if n < 4 then 0 else
    (-1) ^ (Nat.log 4 n - 1) * W.wt (Nat.log 4 n - 1) * (1 / (len (Nat.log 4 n - 1) : ℝ) ^ 2) *
      (if n < 2 * len (Nat.log 4 n - 1) then 1 else
        if n < 3 * len (Nat.log 4 n - 1) then -1 else 0)

lemma cc_block {k n : ℕ} (h1 : len k ≤ n) (h2 : n < 4 * len k) :
    W.cc n = (-1) ^ k * W.wt k * (1 / (len k : ℝ) ^ 2) *
      (if n < 2 * len k then 1 else if n < 3 * len k then -1 else 0) := by
  have hl : Nat.log 4 n = k + 1 := by
    refine Nat.log_eq_of_pow_le_of_lt_pow h1 ?_
    have : 4 ^ (k + 1 + 1) = 4 * len k := by unfold len; ring
    omega
  have := four_le_len k
  unfold cc
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), hl,
    Nat.add_sub_cancel]

lemma block_sum {E : Type*} [AddCommGroup E] [Module ℝ E] (φ : ℕ → E) (k : ℕ) :
    ∑ n ∈ Finset.Ico (len k) (len (k + 1)), W.cc n • φ n =
      ((-1) ^ k * W.wt k * (1 / (len k : ℝ) ^ 2)) •
        ∑ i ∈ range (len k), (φ (len k + i) - φ (2 * len k + i)) := by
  have hL := len_pos k
  set A := (-1 : ℝ) ^ k * W.wt k * (1 / (len k : ℝ) ^ 2) with hA
  rw [len_succ, ← sum_Ico_consecutive _ (show len k ≤ 2 * len k by omega)
    (show 2 * len k ≤ 4 * len k by omega), ← sum_Ico_consecutive _
    (show 2 * len k ≤ 3 * len k by omega) (show 3 * len k ≤ 4 * len k by omega)]
  have e1 : ∑ n ∈ Finset.Ico (len k) (2 * len k), W.cc n • φ n =
      A • ∑ i ∈ range (len k), φ (len k + i) := by
    rw [sum_Ico_eq_sum_range, show 2 * len k - len k = len k by omega, smul_sum]
    refine sum_congr rfl fun i hi => ?_
    have hi := Finset.mem_range.1 hi
    rw [W.cc_block (k := k) (by omega) (by omega), ite_eq_left (by omega), mul_one]
  have e2 : ∑ n ∈ Finset.Ico (2 * len k) (3 * len k), W.cc n • φ n =
      -(A • ∑ i ∈ range (len k), φ (2 * len k + i)) := by
    rw [sum_Ico_eq_sum_range, show 3 * len k - 2 * len k = len k by omega, smul_sum,
      ← sum_neg_distrib]
    refine sum_congr rfl fun i hi => ?_
    have hi := Finset.mem_range.1 hi
    rw [W.cc_block (k := k) (by omega) (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
      mul_neg, mul_one, neg_smul]
  have e3 : ∑ n ∈ Finset.Ico (3 * len k) (4 * len k), W.cc n • φ n = 0 := by
    refine sum_eq_zero fun n hn => ?_
    have hn := Finset.mem_Ico.1 hn
    rw [W.cc_block (k := k) (by omega) (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      mul_zero, zero_smul]
  rw [e1, e2, e3, sum_sub_distrib, smul_sub]; abel

lemma abs_cc_block {k n : ℕ} (h1 : len k ≤ n) (h2 : n < 4 * len k) :
    |W.cc n| ≤ if n < 3 * len k then W.wt k * (1 / (len k : ℝ) ^ 2) else 0 := by
  have hw := (W.wt_pos k).le
  rw [W.cc_block h1 h2, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg hw, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (len k : ℝ) ^ 2)]
  split_ifs <;> first | omega | simp

lemma cc_summable : Summable fun n => |W.cc n| := by
  have hs : Summable fun n : ℕ => 64 * (1 / ((n + 1 : ℕ) : ℝ) ^ 2) :=
    ((summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ) ^ 2) 1).2
      (Real.summable_one_div_nat_pow.2 one_lt_two)).mul_left 64
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun n => ?_) hs
  rcases lt_or_ge n 4 with h | h
  · interval_cases n <;> norm_num [cc]
  · obtain ⟨k, h1, h2⟩ := exists_block h
    refine (W.abs_cc_block h1 h2).trans ?_
    have hw : W.wt k ≤ 1 := (W.wt_le k).trans (by norm_num)
    have hL : (0 : ℝ) < len k := by exact_mod_cast len_pos k
    have h3 : ((n + 1 : ℕ) : ℝ) ≤ 4 * len k := by exact_mod_cast h2
    have h4 : 1 / (len k : ℝ) ^ 2 ≤ 64 * (1 / ((n + 1 : ℕ) : ℝ) ^ 2) := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have : ((n + 1 : ℕ) : ℝ) ^ 2 ≤ (4 * len k) ^ 2 := by gcongr
      nlinarith [sq_nonneg (len k : ℝ)]
    split_ifs
    · calc W.wt k * (1 / (len k : ℝ) ^ 2) ≤ 1 * (1 / (len k : ℝ) ^ 2) := by gcongr
        _ ≤ _ := by rw [one_mul]; exact h4
    · positivity

/-! ### The differentiated partial sums -/

/-- Partial sums of `∑ (n+1) cₙ w^{n+1}`. -/
noncomputable def DD (N : ℕ) (w : ℂ) : ℂ := ∑ n ∈ range N, W.cc n • (((n + 1 : ℕ) : ℂ) * w ^ (n + 1))

lemma blockD_sum (k : ℕ) (w : ℂ) :
    ∑ n ∈ Finset.Ico (len k) (len (k + 1)), W.cc n • (((n + 1 : ℕ) : ℂ) * w ^ (n + 1)) =
      (-1 : ℂ) ^ k * W.wt k * blockD (len k) w := by
  rw [W.block_sum, blockD, Complex.real_smul]
  push_cast; ring

lemma DD_blocks (K m : ℕ) (w : ℂ) : W.DD (len (K + m)) w - W.DD (len K) w =
    (-1 : ℂ) ^ K * ∑ i ∈ range m, (-1 : ℂ) ^ i * W.wt (K + i) * blockD (len (K + i)) w := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h : W.DD (len (K + m + 1)) w = W.DD (len (K + m)) w +
        (-1 : ℂ) ^ (K + m) * W.wt (K + m) * blockD (len (K + m)) w := by
      rw [← W.blockD_sum, DD, DD, range_eq_Ico, range_eq_Ico]
      exact (sum_Ico_consecutive _ (Nat.zero_le _) (by rw [len_succ]; omega)).symm
    rw [sum_range_succ, mul_add, ← ih, ← add_assoc, h, pow_add]; ring

lemma partial_block (k N : ℕ) (hN : N ≤ 4 * len k) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖∑ n ∈ Finset.Ico (len k) N, W.cc n • (((n + 1 : ℕ) : ℂ) * w ^ (n + 1))‖ ≤ 6 * W.wt k := by
  have hL : (0 : ℝ) < len k := by exact_mod_cast len_pos k
  have hw0 := (W.wt_pos k).le
  set M := W.wt k * (1 / (len k : ℝ) ^ 2) * (3 * len k) with hM
  have hM0 : 0 ≤ M := by positivity
  have hb : ∀ n ∈ Finset.Ico (len k) N, ‖W.cc n • (((n + 1 : ℕ) : ℂ) * w ^ (n + 1))‖ ≤
      if n < 3 * len k then M else 0 := by
    intro n hn
    have hn := Finset.mem_Ico.1 hn
    have h1 := W.abs_cc_block hn.1 (by omega)
    have h2 : ‖((n + 1 : ℕ) : ℂ) * w ^ (n + 1)‖ ≤ (n + 1 : ℕ) := by
      rw [norm_mul, Complex.norm_natCast, norm_pow]
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) hw)
    rw [norm_smul, Real.norm_eq_abs]
    split_ifs with h
    · rw [ite_eq_left h] at h1
      refine mul_le_mul h1 (h2.trans ?_) (norm_nonneg _) (by positivity)
      exact_mod_cast (by omega : n + 1 ≤ 3 * len k)
    · rw [ite_eq_right h] at h1
      have : |W.cc n| = 0 := le_antisymm h1 (abs_nonneg _)
      rw [this, zero_mul]
  refine (norm_sum_le _ _).trans ((sum_le_sum hb).trans ?_)
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have hc : ((Finset.Ico (len k) N).filter fun n => n < 3 * len k).card ≤ 2 * len k := by
    refine (card_le_card (t := Finset.Ico (len k) (3 * len k)) fun n hn => ?_).trans ?_
    · simp only [Finset.mem_filter, Finset.mem_Ico] at hn ⊢; omega
    · rw [Nat.card_Ico]; omega
  calc _ ≤ ((2 * len k : ℕ) : ℝ) * M := by gcongr
    _ = _ := by rw [hM]; push_cast; field_simp; ring

lemma DD_bound {K N : ℕ} (hN : len K ≤ N) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖W.DD N w - W.DD (len K) w‖ ≤ 46 * W.wt K := by
  obtain ⟨k, h1, h2⟩ := exists_block ((four_le_len K).trans hN)
  have hKk : K ≤ k := by
    by_contra h
    have := len_mono (show k + 1 ≤ K by omega)
    rw [len_succ] at this; omega
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hKk
  have e1 : W.DD N w = W.DD (len (K + m)) w +
      ∑ n ∈ Finset.Ico (len (K + m)) N, W.cc n • (((n + 1 : ℕ) : ℂ) * w ^ (n + 1)) := by
    rw [DD, DD, range_eq_Ico, range_eq_Ico, sum_Ico_consecutive _ (Nat.zero_le _) h1]
  have e2 : W.DD N w - W.DD (len K) w = (W.DD (len (K + m)) w - W.DD (len K) w) +
      ∑ n ∈ Finset.Ico (len (K + m)) N, W.cc n • (((n + 1 : ℕ) : ℂ) * w ^ (n + 1)) := by
    rw [e1]; ring
  have h3 : ‖W.DD (len (K + m)) w - W.DD (len K) w‖ ≤ 40 * W.wt K := by
    rw [W.DD_blocks, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    exact lacunary_bound W.wt (fun k => (W.wt_pos k).le) W.wt_antitone (fun k => blockD (len k) w) (-1)
      (by simp) (norm_nonneg (1 - w)) (fun k => blockD_near (len_pos k) hw)
      (fun k => blockD_far (len_pos k) hw) K m
  have h4 := W.partial_block (K + m) N h2.le hw
  have h5 := W.wt_antitone (show K ≤ K + m by omega)
  rw [e2]
  exact (norm_add_le _ _).trans (by linarith)

/-! ### The Dirichlet series -/

/-- The counterexample `Z(s) = ∑ cₙ 2^{-(n+1)(s-1)}`. -/
noncomputable def ZZ : GenDirichlet where
  coeff n := W.cc n / 16 * Real.exp ((n + 1) * Real.log 16)
  expo n := (n + 1) * Real.log 16
  strictMono a b h := by
    have : (a : ℝ) < b := by exact_mod_cast h
    have := log16_pos
    dsimp only; gcongr
  tendsto := (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).atTop_mul_const
    (log16_pos)
  nonneg n := by have := log16_pos; positivity
  summable := by
    refine (W.cc_summable.div_const 16).congr fun n => ?_
    rw [abs_mul, abs_of_pos (Real.exp_pos _), mul_assoc, ← Real.exp_add, add_neg_cancel,
      Real.exp_zero, mul_one, abs_div, abs_of_pos (show (0 : ℝ) < 16 by norm_num)]

lemma ZZ_atom (n : ℕ) : W.ZZ.atom n = W.cc n / 16 := by
  change W.cc n / 16 * Real.exp ((n + 1) * Real.log 16) *
    Real.exp (-((n + 1) * Real.log 16)) = W.cc n / 16
  rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

lemma ZZ_term (n : ℕ) (s : ℂ) :
    (W.ZZ.coeff n : ℂ) * Complex.exp (-(W.ZZ.expo n * s)) = W.cc n / 16 * ww s ^ (n + 1) := by
  change ((W.cc n / 16 * Real.exp ((n + 1) * Real.log 16) : ℝ) : ℂ) *
    Complex.exp (-(((n + 1) * Real.log 16 : ℝ) * s)) = _
  rw [ww, ← Complex.exp_nat_mul]
  push_cast
  rw [mul_assoc, ← Complex.exp_add]
  congr 2; ring

lemma ZZ_derivPartial (N : ℕ) (s : ℂ) :
    W.ZZ.derivPartial N s = -((Real.log 16 / 16 : ℝ) : ℂ) * W.DD N (ww s) := by
  unfold GenDirichlet.derivPartial DD
  rw [mul_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [W.ZZ_term]
  change -(((n + 1) * Real.log 16 : ℝ) : ℂ) * _ = _
  rw [Complex.real_smul]
  push_cast; ring

/-- The differentiated series converges uniformly on the closed half-plane. -/
theorem ZZ_uniform : ∃ g : ℂ → ℂ, TendstoUniformlyOn W.ZZ.derivPartial g atTop closedHalfPlane := by
  have hlog := log16_pos
  have hlog' : 0 < Real.log 16 / 16 := by positivity
  have hC : UniformCauchySeqOn W.ZZ.derivPartial atTop closedHalfPlane := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    have h := (W.wt_tendsto.const_mul (Real.log 16 / 16 * 92)).eventually
      (gt_mem_nhds (show Real.log 16 / 16 * 92 * 0 < ε by simpa using hε))
    obtain ⟨K, hK⟩ := h.exists
    refine ⟨len K, fun m hm n hn s hs => ?_⟩
    have h1 := W.DD_bound hm (norm_ww_le hs)
    have h2 := W.DD_bound hn (norm_ww_le hs)
    rw [dist_eq_norm, W.ZZ_derivPartial, W.ZZ_derivPartial, ← mul_sub, norm_mul, norm_neg,
      Complex.norm_real, Real.norm_of_nonneg hlog'.le]
    have h3 : ‖W.DD m (ww s) - W.DD n (ww s)‖ ≤ 92 * W.wt K := by
      have : W.DD m (ww s) - W.DD n (ww s) =
          (W.DD m (ww s) - W.DD (len K) (ww s)) - (W.DD n (ww s) - W.DD (len K) (ww s)) := by ring
      rw [this]; exact (norm_sub_le _ _).trans (by linarith)
    calc _ ≤ Real.log 16 / 16 * (92 * W.wt K) := by gcongr
      _ < ε := by linarith
  have hlim : ∀ s ∈ closedHalfPlane, ∃ z, Tendsto (fun N => W.ZZ.derivPartial N s) atTop (𝓝 z) :=
    fun s hs => cauchySeq_tendsto_of_complete (hC.cauchySeq hs)
  choose! g hg using hlim
  exact ⟨g, hC.tendstoUniformlyOn_of_tendsto hg⟩

/-! ### Sign of the series and of its slope -/

lemma sum_first {E : Type*} [AddCommGroup E] [Module ℝ E] (φ : ℕ → E) :
    ∑ n ∈ range (len 0), W.cc n • φ n = φ 0 - φ 1 := by
  rw [show len 0 = 4 from rfl, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_one]
  have h0 : W.cc 0 = 1 := by simp [cc]
  have h1 : W.cc 1 = -1 := by simp [cc]
  have h2 : W.cc 2 = 0 := by simp [cc]
  have h3 : W.cc 3 = 0 := by simp [cc]
  rw [h0, h1, h2, h3]; simp [sub_eq_add_neg]

lemma power_blocks (K : ℕ) (w : ℝ) : ∑ n ∈ range (len K), W.cc n * w ^ n =
    (1 - w) * (1 + ∑ i ∈ range K, (-1) ^ i * W.wt i * blockS (len i) w) := by
  induction K with
  | zero => have := W.sum_first (fun n => w ^ n); simp only [smul_eq_mul] at this; rw [this]; simp
  | succ K ih =>
    have h := W.block_sum (fun n => w ^ n) K
    simp only [smul_eq_mul] at h
    rw [mul_assoc, blockS_eq (len_pos K)] at h
    rw [range_eq_Ico, ← sum_Ico_consecutive _ (Nat.zero_le _)
      (show len K ≤ len (K + 1) by rw [len_succ]; omega), h, ← range_eq_Ico, ih, sum_range_succ]
    ring

lemma power_pos {w : ℝ} (h0 : 0 ≤ w) (h1 : w < 1) : 0 < ∑' n, W.cc n * w ^ n := by
  have hs : Summable fun n => W.cc n * w ^ n := by
    refine Summable.of_norm_bounded W.cc_summable fun n => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg h0 n)]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ h0 h1.le)
  have hlen := len_tendsto
  have ht := hs.hasSum.tendsto_sum_nat.comp hlen
  have hw : 0 < (1 - w) / 2 := by linarith
  refine hw.trans_le (ge_of_tendsto ht (Eventually.of_forall fun K => ?_))
  simp only [Function.comp_apply]
  rw [W.power_blocks]
  have hb := lacunary_bound W.wt (fun k => (W.wt_pos k).le) W.wt_antitone
    (fun k => (blockS (len k) w : ℂ)) 1 (by simp) (show 0 ≤ 1 - w by linarith)
    (fun k => by
      have := (blockS_bounds (len_pos k) h0 h1.le).1
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real]; exact this)
    (fun k => by
      have := (blockS_bounds (len_pos k) h0 h1.le).2
      rw [Complex.norm_real]; exact this) 0 K
  simp only [zero_add] at hb
  have e : ∑ i ∈ range K, (-1 : ℂ) ^ i * W.wt i * (blockS (len i) w : ℂ) =
      ((∑ i ∈ range K, (-1) ^ i * W.wt i * blockS (len i) w : ℝ) : ℂ) := by push_cast; rfl
  rw [e, Complex.norm_real, Real.norm_eq_abs] at hb
  have h2 : 40 * W.wt 0 ≤ 1 / 2 := by linarith [W.wt_zero]
  replace hb := hb.trans h2
  have := (abs_le.1 hb).1
  nlinarith

lemma ZZ_pos {s : ℝ} (hs : 1 < s) : 0 < W.ZZ.eval s := by
  have hlog := log16_pos
  set w := Real.exp (-(Real.log 16 * (s - 1))) with hw
  have hw1 : w < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
  have h := W.ZZ.eval_eq (s - 1)
  rw [show 1 + (s - 1) = s by ring] at h
  have e : W.ZZ.eval s = w / 16 * ∑' n, W.cc n * w ^ n := by
    rw [h, ← tsum_mul_left]
    refine tsum_congr fun n => ?_
    rw [W.ZZ_atom]
    change W.cc n / 16 * Real.exp (-((s - 1) * ((n + 1) * Real.log 16))) = _
    have h2 : Real.exp (-((s - 1) * ((n + 1) * Real.log 16))) = w ^ (n + 1) := by
      rw [hw, ← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [h2]; ring
  rw [e]
  exact mul_pos (div_pos (Real.exp_pos _) (by norm_num)) (W.power_pos (Real.exp_pos _).le hw1)

lemma ZZ_one : W.ZZ.evalC 1 = 0 := by
  have h1 := W.ZZ.evalC_ofReal 1
  rw [Complex.ofReal_one] at h1
  have h2 := W.ZZ.eval_eq 0
  rw [add_zero] at h2
  have hlen := len_tendsto
  have ht := W.cc_summable.of_abs.hasSum.tendsto_sum_nat.comp hlen
  have h3 : ∑' n, W.cc n = 0 := by
    refine tendsto_nhds_unique ht (tendsto_const_nhds.congr fun K => ?_)
    have := W.power_blocks K 1
    simpa using this.symm
  rw [h1, h2]
  simp [W.ZZ_atom, tsum_div_const, h3]

/-- The boundary slope is positive. -/
lemma ZZ_slope {g : ℂ → ℂ} (hg : TendstoUniformlyOn W.ZZ.derivPartial g atTop closedHalfPlane) :
    g 1 ≠ 0 := by
  have hlog := log16_pos
  have hmem : (1 : ℂ) ∈ closedHalfPlane := by simp [closedHalfPlane]
  have hlen := len_tendsto
  have ht := (Complex.continuous_re.tendsto _).comp ((hg.tendsto_at hmem).comp hlen)
  have hw : ww 1 = 1 := by simp [ww]
  have hlog' : 0 < Real.log 16 / 16 := by positivity
  have hge : Real.log 16 / 16 ≤ (g 1).re := by
    refine ge_of_tendsto ht (Eventually.of_forall fun K => ?_)
    simp only [Function.comp_apply]
    rw [W.ZZ_derivPartial, hw]
    have h0 : W.DD (len 0) 1 = -1 := by
      rw [DD, W.sum_first]; norm_num
    have h1 := W.DD_blocks 0 K 1
    rw [zero_add, h0, pow_zero, one_mul] at h1
    have h2 : W.DD (len K) 1 = ((-1 - ∑ i ∈ range K, (-1) ^ i * W.wt (0 + i) : ℝ) : ℂ) := by
      rw [sub_eq_iff_eq_add] at h1
      rw [h1]; push_cast
      rw [sub_eq_add_neg, add_comm, ← sum_neg_distrib]
      congr 1
      refine sum_congr rfl fun i _ => ?_
      rw [blockD_one (len_pos _)]; ring
    have h3 := (alternating_bound W.wt (fun k => (W.wt_pos k).le) W.wt_antitone K 0).1
    rw [h2, ← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re]
    nlinarith
  intro h
  rw [h, Complex.zero_re] at hge
  linarith

/-! ### The cumulative sum is not integrable -/

/-- Partial sums of the coefficients. -/
noncomputable def vv (N : ℕ) : ℝ := ∑ n ∈ range N, W.cc n

lemma vv_len (K : ℕ) : W.vv (len K) = 0 := by
  have := W.power_blocks K 1
  simpa [vv] using this

lemma vv_block (k i : ℕ) (hi : i ≤ len k) :
    W.vv (len k + i) = (-1) ^ k * W.wt k * (1 / (len k : ℝ) ^ 2) * i := by
  have h : W.vv (len k + i) = W.vv (len k) + ∑ j ∈ range i, W.cc (len k + j) := by
    unfold vv; rw [sum_range_add]
  rw [h, W.vv_len, zero_add]
  have : ∀ j ∈ range i, W.cc (len k + j) = (-1) ^ k * W.wt k * (1 / (len k : ℝ) ^ 2) := fun j hj => by
    have hj := Finset.mem_range.1 hj
    rw [W.cc_block (k := k) (by omega) (by omega), ite_eq_left (by omega), mul_one]
  rw [sum_congr rfl this, sum_const, card_range, nsmul_eq_mul, mul_comm]

lemma vv_not_summable : ¬ Summable fun N => |W.vv N| := by
  intro hs
  refine W.wt_not_summable (summable_of_sum_range_le (c := 2 * ∑' N, |W.vv N|)
    (fun k => (W.wt_pos k).le) fun K => ?_)
  have hblock : ∀ k, W.wt k / 2 ≤ ∑ N ∈ Finset.Ico (len k) (len (k + 1)), |W.vv N| := by
    intro k
    have hL := len_pos k
    have hL' : (0 : ℝ) < len k := by exact_mod_cast hL
    have hw := (W.wt_pos k).le
    have hsub : Finset.Ico (len k) (len k + (len k + 1)) ⊆ Finset.Ico (len k) (len (k + 1)) :=
      Finset.Ico_subset_Ico le_rfl (by rw [len_succ]; omega)
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _)
    rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    have e : ∀ i ∈ range (len k + 1), |W.vv (len k + i)| = W.wt k * (1 / (len k : ℝ) ^ 2) * i :=
      fun i hi => by
        rw [W.vv_block k i (by have := Finset.mem_range.1 hi; omega), abs_mul, abs_mul, abs_mul,
          abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg hw,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (len k : ℝ) ^ 2), Nat.abs_cast]
    rw [sum_congr rfl e, ← mul_sum]
    have hg : (∑ i ∈ range (len k + 1), (i : ℝ)) * 2 = (len k + 1) * len k := by
      have := Finset.sum_range_id_mul_two (len k + 1)
      rw [Nat.add_sub_cancel] at this
      have h3 := congrArg (Nat.cast : ℕ → ℝ) this
      push_cast at h3
      exact h3
    have h2 : (len k : ℝ) ^ 2 / 2 ≤ ∑ i ∈ range (len k + 1), (i : ℝ) := by nlinarith
    calc W.wt k / 2 = W.wt k * (1 / (len k : ℝ) ^ 2) * ((len k : ℝ) ^ 2 / 2) := by field_simp
      _ ≤ _ := by gcongr
  have hall : ∀ K, ∑ k ∈ range K, W.wt k / 2 ≤ ∑ N ∈ range (len K), |W.vv N| := by
    intro K
    induction K with
    | zero => rw [Finset.range_zero, sum_empty]; exact sum_nonneg fun _ _ => abs_nonneg _
    | succ K ih =>
      rw [sum_range_succ, range_eq_Ico (len (K + 1)), ← sum_Ico_consecutive _ (Nat.zero_le _)
        (show len K ≤ len (K + 1) by rw [len_succ]; omega), ← range_eq_Ico]
      exact add_le_add ih (hblock K)
  have h1 := (hall K).trans (hs.sum_le_tsum _ fun _ _ => abs_nonneg _)
  rw [← sum_div] at h1
  linarith

lemma ZZ_cumulative {t : ℝ} (ht : 0 ≤ t) : W.ZZ.cumulative t = W.vv ⌊t / Real.log 16⌋₊ / 16 := by
  have hlog := log16_pos
  unfold GenDirichlet.cumulative vv
  rw [sum_div]
  have key : ∀ n, W.ZZ.expo n ≤ t ↔ n ∈ range ⌊t / Real.log 16⌋₊ := fun n => by
    change ((n : ℝ) + 1) * Real.log 16 ≤ t ↔ _
    rw [Finset.mem_range, ← Nat.succ_le_iff, Nat.le_floor_iff (by positivity), le_div_iff₀ hlog]
    push_cast; rfl
  simp only [key, W.ZZ_atom]
  rw [tsum_eq_sum (s := range ⌊t / Real.log 16⌋₊) (fun n hn => ite_eq_right hn)]
  exact sum_congr rfl fun n hn => ite_eq_left hn

lemma ZZ_not_integrable : ¬ IntegrableOn W.ZZ.cumulative (Set.Ioi 0) := by
  intro h
  have hlog := log16_pos
  have h1 : IntegrableOn (fun t => |W.ZZ.cumulative t|) (Set.Ici 0) :=
    (integrableOn_Ici_iff_integrableOn_Ioi).2 h.abs
  have h2 := step_integral hlog (fun n => |W.vv n / 16|) 0 (by
    refine h1.congr_fun (fun t ht => ?_) measurableSet_Ici
    dsimp only
    rw [W.ZZ_cumulative ht]; simp)
  refine W.vv_not_summable ((h2.summable.mul_right 16).congr fun n => ?_)
  rw [abs_div, abs_of_pos (show (0 : ℝ) < 16 by norm_num)]
  simp

/-- The properties of the series that contradict Conjecture 1. -/
theorem ZZ_spec : ∃ Z' : ℂ → ℂ, (∀ n, 0 < W.ZZ.expo n) ∧
    TendstoUniformlyOn W.ZZ.derivPartial Z' atTop closedHalfPlane ∧
    ContinuousOn Z' closedHalfPlane ∧
    (∀ s ∈ closedHalfPlane, HasDerivWithinAt W.ZZ.evalC (Z' s) closedHalfPlane s) ∧
    W.ZZ.evalC 1 = 0 ∧ Z' 1 ≠ 0 ∧ (∀ s : ℝ, 1 < s → 0 < W.ZZ.eval s) ∧
    ¬ W.ZZ.HasPositiveMultiplier := by
  obtain ⟨g, hg⟩ := W.ZZ_uniform
  obtain ⟨h1, h2⟩ := W.ZZ.hasDerivWithinAt_of_uniform hg
  have hmem : (1 : ℂ) ∈ closedHalfPlane := by simp [closedHalfPlane]
  refine ⟨g, fun n => ?_, hg, h1, h2, W.ZZ_one, W.ZZ_slope hg, fun s hs => W.ZZ_pos hs,
    fun h => ?_⟩
  · have := log16_pos
    change 0 < ((n : ℝ) + 1) * Real.log 16
    positivity
  · exact W.ZZ_not_integrable
      ((W.ZZ.multiplier_iff_integrable ⟨W.ZZ_one, g 1, W.ZZ_slope hg, h2 1 hmem⟩).1 h).2

end Weights

/-! ### Dyadic weights below a given sequence -/

/-- Rounding a decreasing null sequence with divergent sum, bounded below by `16^{-(k+1)}`, down
to a power of two and dividing by `128` gives admissible weights. -/
theorem exists_weights {u : ℕ → ℝ} (h1 : ∀ k, u k ≤ 1) (hu : ∀ k, (1 / 16) ^ (k + 1) ≤ u k)
    (ha : Antitone u) (ht : Tendsto u atTop (𝓝 0)) (hs : ¬ Summable u) :
    ∃ W : Weights, ∀ k, W.wt k ≤ u k := by
  classical
  have e16 : ∀ k : ℕ, ((1 : ℝ) / 16) ^ (k + 1) = (1 / 2) ^ (4 * (k + 1)) := fun k => by
    rw [pow_mul]; norm_num
  have hex : ∀ k, ∃ j : ℕ, ((1 : ℝ) / 2) ^ j ≤ u k := fun k => ⟨4 * (k + 1), (e16 k) ▸ hu k⟩
  set j : ℕ → ℕ := fun k => Nat.find (hex k) with hj
  have hj1 : ∀ k, ((1 : ℝ) / 2) ^ j k ≤ u k := fun k => Nat.find_spec (hex k)
  have hj2 : ∀ k, j k ≤ 4 * (k + 1) := fun k => Nat.find_min' (hex k) ((e16 k) ▸ hu k)
  have hj3 : ∀ k, u k ≤ 2 * (1 / 2) ^ j k := by
    intro k
    rcases Nat.eq_zero_or_pos (j k) with h | h
    · rw [h]; linarith [h1 k]
    · have h3 := Nat.find_min (hex k) (show j k - 1 < j k by omega)
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
      rw [hm] at h3 ⊢
      rw [Nat.succ_sub_one, not_le] at h3
      rw [pow_succ]; linarith
  have hw : ∀ k, ((1 : ℝ) / 2) ^ (7 + j k) = 1 / 128 * (1 / 2) ^ j k := fun k => by
    rw [pow_add]; norm_num
  have hp : ∀ k, (0 : ℝ) < (1 / 2) ^ j k := fun k => by positivity
  refine ⟨{ wt := fun k => (1 / 2) ^ (7 + j k)
            wt_pos := fun k => by positivity
            wt_antitone := fun a b hab => ?_
            wt_tendsto := ?_
            wt_not_summable := fun h => hs ?_
            wt_zero := ?_
            dyadic := fun k => ⟨7 + j k, by have := hj2 k; omega, rfl⟩ }, fun k => ?_⟩
  · have h : j a ≤ j b := Nat.find_min' (hex a) ((hj1 b).trans (ha hab))
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  · refine squeeze_zero (fun k => by positivity) (fun k => ?_) ht
    rw [hw]; linarith [hj1 k, hp k]
  · refine Summable.of_nonneg_of_le (fun k => (hp k).le.trans (hj1 k)) (fun k => ?_)
      (h.mul_left 256)
    rw [hw]; linarith [hj3 k]
  · rw [hw]; linarith [hj1 0, h1 0]
  · exact (hw k).trans_le (by linarith [hj1 k, hp k])

/-- Admissible weights exist: round `1/(k+1)`. -/
theorem nonempty_weights : Nonempty Weights := by
  have h1 : ∀ k : ℕ, 1 / ((k : ℝ) + 1) ≤ 1 := fun k => by
    rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ k := by positivity
    linarith
  have h2 : ∀ k : ℕ, ((1 : ℝ) / 16) ^ (k + 1) ≤ 1 / ((k : ℝ) + 1) := fun k => by
    rw [one_div_pow]
    refine one_div_le_one_div_of_le (by positivity) ?_
    exact_mod_cast (Nat.lt_pow_self (n := k + 1) (show 1 < 16 by norm_num)).le
  have h3 : Antitone fun k : ℕ => 1 / ((k : ℝ) + 1) := fun a b h => by
    have : (a : ℝ) ≤ b := by exact_mod_cast h
    dsimp only; gcongr
  have h4 : ¬ Summable fun k : ℕ => 1 / ((k : ℝ) + 1) := fun h => by
    refine Real.not_summable_one_div_natCast
      ((summable_nat_add_iff (f := fun k : ℕ => 1 / (k : ℝ)) 1).1 (h.congr fun k => ?_))
    push_cast; rfl
  obtain ⟨W, -⟩ := exists_weights h1 h2 h3 tendsto_one_div_add_atTop_nhds_zero_nat h4
  exact ⟨W⟩

/-- **The counterexample.**  A generalized Dirichlet series with positive exponents, absolutely
convergent on `Re s ≥ 1` and with termwise derivative series uniformly convergent there, which has
a nonzero continuous derivative from the closed half-plane at its zero `1`, is strictly positive on
`(1, ∞)`, and admits no positive multiplier. -/
theorem exists_counterexample :
    ∃ (Z : GenDirichlet) (Z' : ℂ → ℂ), (∀ n, 0 < Z.expo n) ∧
      TendstoUniformlyOn Z.derivPartial Z' atTop closedHalfPlane ∧
      ContinuousOn Z' closedHalfPlane ∧
      (∀ s ∈ closedHalfPlane, HasDerivWithinAt Z.evalC (Z' s) closedHalfPlane s) ∧
      Z.evalC 1 = 0 ∧ Z' 1 ≠ 0 ∧ (∀ s : ℝ, 1 < s → 0 < Z.eval s) ∧
      ¬ Z.HasPositiveMultiplier := by
  obtain ⟨W⟩ := nonempty_weights
  obtain ⟨Z', h⟩ := W.ZZ_spec
  exact ⟨W.ZZ, Z', h⟩

/-- **Conjecture 1 is false** when a simple zero means a nonzero derivative from the closed
half-plane. -/
theorem conjecture_false_halfPlane :
    ¬ PereiraPloskerConjecture GenDirichlet.SimpleZeroFromHalfPlane := by
  intro h
  obtain ⟨Z, Z', h1, -, -, h2, h3, h4, h5, h6⟩ := exists_counterexample
  have hmem : (1 : ℂ) ∈ closedHalfPlane := by simp [closedHalfPlane]
  exact h6 ((h Z h1 ⟨h3, Z' 1, h4, h2 1 hmem⟩).1 h5)

end PereiraPloskerTrumping
