import Conjectures.BallTouchingBlowups.Numeric
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Log
import Mathlib.Order.Interval.Finset.Nat

/-!
# Rounds and degree thresholds

* `Schedule`, `exists_schedule`: the numbers `D j` and the number `s` of rounds in Section 2 of the
  written proof.
* `lowDeg`, `highDeg`, `threshold`: the quantities `M_U(τ)`, `N_U(τ)` and `τ_j`.
* `sum_threshold_le`: Lemma 4. One dyadic argument covers all exponents.
-/

namespace BallTouchingBlowups

open Real
open scoped Classical

/-! ## The numbers `D j` -/

/-- The numbers `D j` grow doubly exponentially from `1` to `n ^ (ε ^ 2)` in `s` rounds. -/
structure Schedule (ε n c : ℝ) (D : ℕ → ℝ) (s : ℕ) : Prop where
  pos : 1 ≤ s
  zero : D 0 = 1
  one_le : ∀ j, 1 ≤ D j
  grow : ∀ j, 16 * D j ≤ D (j + 1)
  grow_pow : ∀ j, 1 ≤ j → 16 * D j ^ ε ≤ D (j + 1) ^ ε
  pow_le : ∀ j, D (j + 1) ^ ε ≤ c * D j
  last : D s = n ^ (ε ^ 2)
  before : ∀ j < s, D j ≤ n ^ (ε ^ 3)
  le_log : (s : ℝ) ≤ log n

lemma Schedule.mono {ε n c : ℝ} {D : ℕ → ℝ} {s : ℕ} (h : Schedule ε n c D s) : Monotone D :=
  monotone_nat_of_le_succ fun j => by linarith [h.grow j, h.one_le j]

/-- The exponents of `D j`. -/
noncomputable def expo (ε : ℝ) : ℕ → ℝ
  | 0 => 0
  | j + 1 => 1 + 1 / ε * expo ε j

lemma exists_schedule {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) : ∃ c : ℝ, 0 < c ∧
    ∀ n : ℝ, 1 ≤ n → 16 ≤ n ^ (ε ^ 2) → ∃ D s, Schedule ε n c D s := by
  have hp : 1 < 1 / ε := (one_lt_div hε).2 hε1
  have e_succ : ∀ j, expo ε (j + 1) = 1 + 1 / ε * expo ε j := fun j => rfl
  have e_nonneg : ∀ j : ℕ, (j : ℝ) ≤ expo ε j := by
    intro j
    induction j with
    | zero => simp [expo]
    | succ j ih =>
      have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      rw [e_succ]; push_cast; nlinarith
  refine ⟨16 ^ ((1 + 1 / ε) * ε), by positivity, fun n hn hN => ?_⟩
  have hex : ∃ k, n ^ (ε ^ 2) < 16 ^ expo ε k := by
    obtain ⟨k, hk⟩ := exists_nat_gt (n ^ (ε ^ 2))
    refine ⟨k, hk.trans_le ?_⟩
    calc (k : ℝ) ≤ 16 ^ k := by exact_mod_cast (Nat.lt_pow_self (by norm_num : 1 < 16)).le
      _ = 16 ^ (k : ℝ) := (rpow_natCast _ _).symm
      _ ≤ _ := rpow_le_rpow_of_exponent_le (by norm_num) (e_nonneg k)
  obtain ⟨s, hs⟩ : ∃ s, Nat.find hex = s + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h0 => ?_
    have := Nat.find_spec hex
    rw [h0] at this
    simp only [expo, rpow_zero] at this
    linarith
  have hs1 : 1 ≤ s := by
    by_contra h0
    have h0' : s = 0 := by omega
    have := Nat.find_spec hex
    rw [hs, h0'] at this
    simp only [expo, mul_zero, add_zero, rpow_one] at this
    linarith
  have hlo : 16 ^ expo ε s ≤ n ^ (ε ^ 2) := not_lt.1 (Nat.find_min hex (by omega))
  have hup : n ^ (ε ^ 2) < 16 ^ expo ε (s + 1) := hs ▸ Nat.find_spec hex
  have hes : 1 ≤ expo ε s := le_trans (by exact_mod_cast hs1) (e_nonneg s)
  have hes0 : 0 < expo ε s := by linarith
  have hN0 : 0 < n ^ (ε ^ 2) := by linarith
  set L : ℝ := (n ^ (ε ^ 2)) ^ (1 / expo ε s) with hL
  have hL16 : 16 ≤ L := by
    have := rpow_le_rpow (by positivity) hlo (one_div_nonneg.2 hes0.le)
    rwa [← rpow_mul (by norm_num), mul_one_div_cancel hes0.ne', rpow_one] at this
  have hLs : L ^ expo ε s = n ^ (ε ^ 2) := by
    rw [hL, ← rpow_mul hN0.le, one_div_mul_cancel hes0.ne', rpow_one]
  have hLc : L ≤ 16 ^ (1 + 1 / ε) := by
    have h1 := rpow_le_rpow hN0.le hup.le (one_div_nonneg.2 hes0.le)
    refine h1.trans ?_
    rw [← rpow_mul (by norm_num)]
    refine rpow_le_rpow_of_exponent_le (by norm_num) ?_
    rw [mul_one_div, div_le_iff₀ hes0, e_succ]
    nlinarith
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have grow : ∀ j, 16 * L ^ expo ε j ≤ L ^ expo ε (j + 1) := by
    intro j
    have h0 : (0 : ℝ) ≤ expo ε j := (Nat.cast_nonneg j).trans (e_nonneg j)
    calc 16 * L ^ expo ε j ≤ L * L ^ expo ε j := by gcongr
      _ = L ^ (1 + expo ε j) := by rw [rpow_add hL0, rpow_one]
      _ ≤ _ := rpow_le_rpow_of_exponent_le hL1 (by rw [e_succ]; nlinarith)
  have hmono : Monotone fun j => L ^ expo ε j := monotone_nat_of_le_succ fun j => by
    have := grow j
    have : 0 < L ^ expo ε j := by positivity
    linarith
  refine ⟨fun j => L ^ expo ε j, s, hs1, by simp [expo], fun j => ?_, grow, fun j hj => ?_,
    fun j => ?_, hLs, fun j hj => ?_, ?_⟩
  · exact one_le_rpow hL1 ((Nat.cast_nonneg j).trans (e_nonneg j))
  · have h1 : 1 ≤ expo ε j := le_trans (by exact_mod_cast hj) (e_nonneg j)
    rw [← rpow_mul hL0.le, ← rpow_mul hL0.le]
    calc 16 * L ^ (expo ε j * ε) ≤ L * L ^ (expo ε j * ε) := by gcongr
      _ = L ^ (1 + expo ε j * ε) := by rw [rpow_add hL0, rpow_one]
      _ ≤ _ := rpow_le_rpow_of_exponent_le hL1 (by
        rw [e_succ, add_mul, mul_right_comm, one_div_mul_cancel hε.ne']; nlinarith)
  · rw [← rpow_mul hL0.le, e_succ, add_mul, mul_right_comm, one_div_mul_cancel hε.ne', one_mul,
      one_mul, rpow_add hL0]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [rpow_mul (by norm_num)]
    exact rpow_le_rpow hL0.le hLc hε.le
  · obtain ⟨i, rfl⟩ : ∃ i, s = i + 1 := ⟨s - 1, by omega⟩
    refine (hmono (Nat.le_of_lt_succ hj)).trans ?_
    have e1 : n ^ (ε ^ 3) = (n ^ (ε ^ 2)) ^ ε := by
      rw [← rpow_mul (by linarith)]; congr 1
    rw [e1, ← hLs, ← rpow_mul hL0.le]
    refine rpow_le_rpow_of_exponent_le hL1 ?_
    rw [e_succ, add_mul, mul_right_comm, one_div_mul_cancel hε.ne']
    linarith
  · have h1 : (16 : ℝ) ^ (s : ℝ) ≤ n := by
      refine (rpow_le_rpow_of_exponent_le (by norm_num) (e_nonneg s)).trans (hlo.trans ?_)
      calc n ^ (ε ^ 2) ≤ n ^ (1 : ℝ) := rpow_le_rpow_of_exponent_le hn (by nlinarith)
        _ = n := rpow_one n
    have h2 := log_le_log (by positivity) h1
    rw [log_rpow (by norm_num)] at h2
    have h3 : 1 ≤ log 16 := by
      rw [le_log_iff_exp_le (by norm_num)]
      linarith [exp_one_lt_d9]
    have : (0 : ℝ) ≤ s := Nat.cast_nonneg s
    nlinarith

/-! ## Degree thresholds -/

variable {V : Type*}

/-- The sum `M_U(τ)` of `d v ^ (1 / (1 - ε))` over the vertices of `U` with `d v < τ`. -/
noncomputable def lowDeg (ε : ℝ) (d : V → ℕ) (U : Finset V) (τ : ℕ) : ℝ :=
  ∑ v ∈ U with d v < τ, (d v : ℝ) ^ (1 / (1 - ε))

/-- The number `N_U(τ)` of vertices of `U` with `τ ≤ d v`. -/
noncomputable def highDeg (d : V → ℕ) (U : Finset V) (τ : ℕ) : ℝ :=
  ((U.filter fun v => τ ≤ d v).card : ℝ)

/-- The largest `τ ≤ ⌊m⌋ + 1` with `M_W(τ) ≤ B`. -/
noncomputable def threshold (ε : ℝ) (d : V → ℕ) (W : Finset V) (m B : ℝ) : ℕ :=
  Nat.findGreatest (fun τ => lowDeg ε d W τ ≤ B) (⌊m⌋₊ + 1)

lemma lowDeg_threshold {ε : ℝ} {d : V → ℕ} {W : Finset V} {m B : ℝ} (hB : 0 ≤ B) :
    lowDeg ε d W (threshold ε d W m B) ≤ B :=
  Nat.findGreatest_spec (P := fun τ => lowDeg ε d W τ ≤ B) (Nat.zero_le _) (by simpa [lowDeg])

lemma threshold_cases {ε : ℝ} {d : V → ℕ} {W : Finset V} {m B : ℝ}
    (hd : ∀ v ∈ W, (d v : ℝ) ≤ m) :
    highDeg d W (threshold ε d W m B) = 0 ∨ B < lowDeg ε d W (threshold ε d W m B + 1) := by
  by_cases h : threshold ε d W m B = ⌊m⌋₊ + 1
  · left
    rw [h, highDeg, Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro v hv
    have := Nat.le_floor (hd v hv)
    omega
  · right
    have h1 : threshold ε d W m B ≤ ⌊m⌋₊ + 1 := Nat.findGreatest_le _
    exact not_le.1 (Nat.findGreatest_is_greatest (P := fun τ => lowDeg ε d W τ ≤ B)
      (Nat.lt_succ_self _) (by omega))

lemma sum_Icc_le {f : ℕ → ℝ} (hf : ∀ j, 0 ≤ f j) (h : ∀ j, 1 ≤ j → 16 * f j ≤ f (j + 1)) (J : ℕ) :
    ∑ j ∈ Finset.Icc 1 J, f j ≤ 2 * f J := by
  induction J with
  | zero => simpa using hf 0
  | succ J ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    rcases Nat.eq_zero_or_pos J with h0 | h0
    · subst h0; simp; linarith [hf 1]
    · linarith [h J h0, hf J]

/-- A sum of quickly growing numbers is at most twice an upper bound. -/
lemma sum_le_two_mul {f : ℕ → ℝ} (hf : ∀ j, 0 ≤ f j) (h : ∀ j, 1 ≤ j → 16 * f j ≤ f (j + 1))
    {S : Finset ℕ} {B : ℝ} (hS : ∀ j ∈ S, 1 ≤ j ∧ f j ≤ B) (hB : 0 ≤ B) :
    ∑ j ∈ S, f j ≤ 2 * B := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simpa using hB
  · have h1 : S ⊆ Finset.Icc 1 (S.max' hne) := fun j hj =>
      Finset.mem_Icc.2 ⟨(hS j hj).1, S.le_max' j hj⟩
    refine (Finset.sum_le_sum_of_subset_of_nonneg h1 fun j _ _ => hf j).trans
      ((sum_Icc_le hf h _).trans ?_)
    linarith [(hS _ (S.max'_mem hne)).2]

lemma dyadic_low {x : ℝ} (hx : 0 ≤ x) (A : ℕ) :
    ∑ a ∈ Finset.range A, (if x ≤ 2 ^ (a + 1) then x / 2 ^ a else 0) ≤
      max 0 (4 - 2 * (x / 2 ^ A)) := by
  induction A with
  | zero => simp
  | succ A ih =>
    rw [Finset.sum_range_succ]
    have h2 : (0 : ℝ) < 2 ^ A := by positivity
    have e : x / 2 ^ (A + 1) = x / 2 ^ A / 2 := by rw [pow_succ]; field_simp
    have hy : 0 ≤ x / 2 ^ A := by positivity
    rw [e]
    split_ifs with h
    · have h3 : x / 2 ^ A ≤ 2 := by rw [div_le_iff₀ h2]; rw [pow_succ] at h; linarith
      rw [max_eq_right (by linarith)] at ih
      exact le_max_of_le_right (by linarith)
    · have h3 : 2 < x / 2 ^ A := by
        rw [lt_div_iff₀ h2]; rw [pow_succ] at h; linarith [not_le.1 h]
      rw [max_eq_left (by linarith)] at ih
      exact le_max_of_le_left (by linarith)

lemma dyadic_high {x : ℝ} (hx : 0 ≤ x) (A : ℕ) :
    ∑ a ∈ Finset.range A, (if 2 ^ a ≤ x then (2 : ℝ) ^ a else 0) ≤ min (2 * x) (2 ^ A) := by
  induction A with
  | zero => simp [hx]
  | succ A ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have h2 : (0 : ℝ) < 2 ^ A := by positivity
    have h3 := ih.trans (min_le_left _ _)
    have h4 := ih.trans (min_le_right _ _)
    split_ifs with h <;> refine le_min ?_ ?_ <;> linarith

/-- Lemma 4 of the written proof, for all exponents `p = 1 / ε ≥ 2`. -/
theorem sum_threshold_le {ε n e₀ m : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) (hn : 0 < n)
    {D : ℕ → ℝ} (hD0 : ∀ j, 0 ≤ D j) (hD : ∀ j, 1 ≤ j → 16 * D j ^ ε ≤ D (j + 1) ^ ε)
    {d : V → ℕ} {W : Finset V} (hd : ∀ v ∈ W, (d v : ℝ) ≤ m) (hsum : ∑ v ∈ W, (d v : ℝ) ≤ e₀ * n)
    (s : ℕ) :
    ∑ j ∈ Finset.Icc 1 s, D j ^ ε * highDeg d W (threshold ε d W m (n * D j)) ^ (1 - ε) ≤
      12 * e₀ * n ^ (1 - ε) := by
  have hr : 0 < 1 - ε := by linarith
  set τ : ℕ → ℕ := fun j => threshold ε d W m (n * D j)
  set J : Finset ℕ := (Finset.Icc 1 s).filter fun j => highDeg d W (τ j) ≠ 0
  set Z : ℕ → ℝ := fun a => ∑ v ∈ W, if (d v : ℝ) ≤ 2 ^ (a + 1) then (d v : ℝ) ^ 2 else 0 with hZ
  set N : ℕ → ℝ := fun a => ∑ v ∈ W, if (2 : ℝ) ^ a ≤ d v then (1 : ℝ) else 0 with hN
  set α : ℕ → ℕ := fun j => Nat.log 2 (τ j)
  set A : ℕ := J.sup α + 1
  have hZ0 : ∀ a, 0 ≤ Z a := fun a => Finset.sum_nonneg fun v _ => by split_ifs <;> positivity
  have hN0 : ∀ a, 0 ≤ N a := fun a => Finset.sum_nonneg fun v _ => by split_ifs <;> norm_num
  -- the facts about one index
  have hJ : ∀ j ∈ J, 1 ≤ j ∧ D j ≤ Z (α j) / n ∧ highDeg d W (τ j) ≤ N (α j) := by
    intro j hj
    obtain ⟨hj1, hj2⟩ := Finset.mem_filter.1 hj
    have h1 := (threshold_cases (ε := ε) (B := n * D j) hd).resolve_left hj2
    change n * D j < lowDeg ε d W (τ j + 1) at h1
    have hτ : τ j ≠ 0 := by
      intro h0
      have : lowDeg ε d W (τ j + 1) = 0 := by
        rw [h0]
        refine Finset.sum_eq_zero fun v hv => ?_
        have : d v = 0 := by have := (Finset.mem_filter.1 hv).2; omega
        rw [this, Nat.cast_zero, zero_rpow (by positivity)]
      rw [this] at h1
      have := mul_nonneg hn.le (hD0 j)
      linarith
    have hlo : 2 ^ α j ≤ τ j := Nat.pow_log_le_self 2 hτ
    have hhi : τ j < 2 ^ (α j + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
    refine ⟨(Finset.mem_Icc.1 hj1).1, ?_, ?_⟩
    · rw [le_div_iff₀ hn, mul_comm]
      refine h1.le.trans ?_
      rw [lowDeg, Finset.sum_filter]
      refine Finset.sum_le_sum fun v hv => ?_
      split_ifs with h2 h3 h3
      · rcases Nat.eq_zero_or_pos (d v) with h0 | h0
        · rw [h0, Nat.cast_zero, zero_rpow (by positivity)]; positivity
        · rw [← rpow_two]
          refine rpow_le_rpow_of_exponent_le (by exact_mod_cast h0) ?_
          rw [div_le_iff₀ hr]; linarith
      · exact absurd (by exact_mod_cast (by omega : d v ≤ 2 ^ (α j + 1))) h3
      · positivity
      · exact le_rfl
    · rw [highDeg, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
      refine Finset.sum_le_sum fun v hv => ?_
      split_ifs with h2 h3 h3
      · simp
      · exact absurd (by exact_mod_cast hlo.trans h2) h3
      · norm_num
      · exact le_rfl
  have hred : ∑ j ∈ Finset.Icc 1 s, D j ^ ε * highDeg d W (τ j) ^ (1 - ε) =
      ∑ j ∈ J, D j ^ ε * highDeg d W (τ j) ^ (1 - ε) := by
    refine (Finset.sum_filter_of_ne (p := fun j => highDeg d W (τ j) ≠ 0)
      fun j _ h h0 => h ?_).symm
    rw [h0, zero_rpow hr.ne', mul_zero]
  -- sums over the indices with the same dyadic value
  have hfib : ∀ a, ∑ j ∈ J with α j = a, D j ^ ε * highDeg d W (τ j) ^ (1 - ε) ≤
      2 * n ^ (-ε) * (Z a / 2 ^ a + N a * 2 ^ a) := by
    intro a
    have h1 : ∑ j ∈ J with α j = a, D j ^ ε ≤ 2 * (Z a / n) ^ ε := by
      refine sum_le_two_mul (fun j => rpow_nonneg (hD0 j) _) hD (fun j hj => ?_)
        (rpow_nonneg (div_nonneg (hZ0 a) hn.le) _)
      obtain ⟨hj', ha⟩ := Finset.mem_filter.1 hj
      subst ha
      exact ⟨(hJ j hj').1, rpow_le_rpow (hD0 j) (hJ j hj').2.1 hε.le⟩
    have h2 : ∑ j ∈ J with α j = a, D j ^ ε * highDeg d W (τ j) ^ (1 - ε) ≤
        (∑ j ∈ J with α j = a, D j ^ ε) * N a ^ (1 - ε) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j hj => ?_
      obtain ⟨hj', ha⟩ := Finset.mem_filter.1 hj
      subst ha
      exact mul_le_mul_of_nonneg_left (rpow_le_rpow (Nat.cast_nonneg _) (hJ j hj').2.2 hr.le)
        (rpow_nonneg (hD0 j) _)
    have hT : (1 : ℝ) ≤ 2 ^ a := one_le_pow₀ (by norm_num)
    have hT0 : (0 : ℝ) < 2 ^ a := by positivity
    have h3 : Z a ^ ε * N a ^ (1 - ε) ≤ Z a / 2 ^ a + N a * 2 ^ a := by
      have h4 := geom_mean_le_arith_mean2_weighted hε.le hr.le
        (div_nonneg (hZ0 a) hT0.le) (mul_nonneg (hN0 a) hT0.le) (by ring)
      have h5 : Z a ^ ε * N a ^ (1 - ε) ≤ (Z a / 2 ^ a) ^ ε * (N a * 2 ^ a) ^ (1 - ε) := by
        rw [div_rpow (hZ0 a) hT0.le, mul_rpow (hN0 a) hT0.le]
        have h6 : 1 ≤ ((2 : ℝ) ^ a) ^ (1 - ε) / (2 ^ a) ^ ε := by
          rw [one_le_div (by positivity)]
          exact rpow_le_rpow_of_exponent_le hT (by linarith)
        have h7 := mul_le_mul_of_nonneg_left h6 (mul_nonneg (rpow_nonneg (hZ0 a) ε)
          (rpow_nonneg (hN0 a) (1 - ε)))
        rw [mul_one] at h7
        exact h7.trans (le_of_eq (by ring))
      have h8 := div_nonneg (hZ0 a) hT0.le
      have h9 := mul_nonneg (hN0 a) hT0.le
      nlinarith
    have h4 : (Z a / n) ^ ε = Z a ^ ε * n ^ (-ε) := by
      rw [div_rpow (hZ0 a) hn.le, rpow_neg hn.le, div_eq_mul_inv]
    have h5 := mul_le_mul_of_nonneg_right h1 (rpow_nonneg (hN0 a) (1 - ε))
    have h6 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 2 * n ^ (-ε))
    refine h2.trans (h5.trans (le_trans (le_of_eq ?_) h6))
    rw [h4]; ring
  have hmaps : ∀ j ∈ J, α j ∈ Finset.range A := fun j hj =>
    Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup hj))
  have hdeg : ∑ a ∈ Finset.range A, (Z a / 2 ^ a + N a * 2 ^ a) ≤ 6 * ∑ v ∈ W, (d v : ℝ) := by
    have e : ∀ a ∈ Finset.range A, Z a / 2 ^ a + N a * 2 ^ a =
        ∑ v ∈ W, ((d v : ℝ) * (if (d v : ℝ) ≤ 2 ^ (a + 1) then (d v : ℝ) / 2 ^ a else 0) +
          (if (2 : ℝ) ^ a ≤ d v then (2 : ℝ) ^ a else 0)) := by
      intro a _
      rw [hZ, hN, Finset.sum_div, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      congr 1
      · split_ifs <;> ring
      · split_ifs <;> ring
    rw [Finset.sum_congr rfl e, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hx : (0 : ℝ) ≤ d v := Nat.cast_nonneg _
    have h1 : ∑ a ∈ Finset.range A, (if (d v : ℝ) ≤ 2 ^ (a + 1) then (d v : ℝ) / 2 ^ a else 0)
        ≤ 4 := (dyadic_low hx A).trans (max_le (by norm_num) (by
          have : 0 ≤ (d v : ℝ) / 2 ^ A := by positivity
          linarith))
    have h2 := (dyadic_high hx A).trans (min_le_left _ _)
    nlinarith
  have hfin : ∑ j ∈ J, D j ^ ε * highDeg d W (τ j) ^ (1 - ε) ≤
      2 * n ^ (-ε) * (6 * (e₀ * n)) := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine (Finset.sum_le_sum fun a _ => hfib a).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hdeg.trans (by linarith)) (by positivity)
  rw [hred]
  refine hfin.trans (le_of_eq ?_)
  have : n ^ (1 - ε) = n * n ^ (-ε) := by
    rw [show 1 - ε = 1 + -ε by ring, rpow_add hn, rpow_one]
  rw [this]; ring

end BallTouchingBlowups
