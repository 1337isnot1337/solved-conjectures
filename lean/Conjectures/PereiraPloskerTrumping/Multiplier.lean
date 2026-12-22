module

public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Topology.Order.Compact
public import Mathlib.Tactic

/-! # Positive multipliers of summable power series

A real power series with absolutely summable coefficients which is strictly positive on
`[0,1]` has a summable multiplier with nonnegative coefficients such that the product has
nonnegative coefficients.  A second multiplier makes the coefficients integral multiples of a
prescribed geometric sequence.
-/

@[expose] public section

open PowerSeries Finset

namespace PereiraPloskerTrumping

/-- Coefficientwise nonnegativity. -/
def NN (φ : PowerSeries ℝ) : Prop := ∀ n, 0 ≤ coeff n φ

/-- Absolute summability of the coefficients. -/
def L1 (φ : PowerSeries ℝ) : Prop := Summable fun n => |coeff n φ|

lemma NN.mul {φ ψ : PowerSeries ℝ} (h : NN φ) (h' : NN ψ) : NN (φ * ψ) := fun n => by
  rw [coeff_mul]; exact sum_nonneg fun p _ => mul_nonneg (h _) (h' _)

lemma NN.add {φ ψ : PowerSeries ℝ} (h : NN φ) (h' : NN ψ) : NN (φ + ψ) := fun n => by
  rw [map_add]; exact add_nonneg (h _) (h' _)

lemma L1.mul {φ ψ : PowerSeries ℝ} (h : L1 φ) (h' : L1 ψ) : L1 (φ * ψ) := by
  have := summable_norm_sum_mul_antidiagonal_of_summable_norm
    (f := fun n => coeff n φ) (g := fun n => coeff n ψ) h h'
  simpa [L1, coeff_mul] using this

/-- `φ` admits a summable nonnegative multiplier with positive constant term. -/
def HasMult (φ : PowerSeries ℝ) : Prop :=
  ∃ B : PowerSeries ℝ, NN B ∧ 0 < coeff 0 B ∧ L1 B ∧ NN (φ * B)

lemma HasMult.add {φ ψ : PowerSeries ℝ} (h : HasMult φ) (h' : HasMult ψ) :
    HasMult (φ + ψ) := by
  obtain ⟨B, b1, b2, b3, b4⟩ := h
  obtain ⟨C, c1, c2, c3, c4⟩ := h'
  refine ⟨B * C, b1.mul c1, ?_, b3.mul c3, ?_⟩
  · simpa [coeff_mul] using mul_pos b2 c2
  · have : (φ + ψ) * (B * C) = (φ * B) * C + (ψ * C) * B := by ring
    rw [this]
    exact (b4.mul c1).add (c4.mul b1)

/-! ### Small perturbations of a positive constant -/

lemma hasMult_const_add {ε : ℝ} (hε : 0 < ε) (f : ℕ → ℝ) (hf0 : f 0 = 0)
    (hf : Summable fun n => |f n|) (hlt : ∑' n, |f n| < ε) :
    HasMult (C ε + PowerSeries.mk f) := by
  set a : PowerSeries ℝ := PowerSeries.mk fun n => |f n| with ha
  set D : PowerSeries ℝ := C ε - a with hD
  have hc : constantCoeff D = ε := by simp [hD, ha, hf0]
  have hDG : D * D⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by rw [hc]; exact hε.ne')
  set G := D⁻¹ with hG
  have hrec : ∀ n, ε * coeff n G =
      (if n = 0 then 1 else 0) + ∑ p ∈ antidiagonal n, |f p.1| * coeff p.2 G := by
    intro n
    have h1 : C ε * G = 1 + a * G := by
      rw [← hDG, hD]; ring
    have := congrArg (coeff n) h1
    rw [coeff_C_mul, map_add, coeff_one, coeff_mul] at this
    simpa [ha] using this
  have hNN : NN G := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      have h := hrec n
      have h2 : 0 ≤ ε * coeff n G := by
        rw [h]
        refine add_nonneg (by split_ifs <;> norm_num) (sum_nonneg fun p hp => ?_)
        rw [mem_antidiagonal] at hp
        by_cases h0 : p.1 = 0
        · simp [h0, hf0]
        · exact mul_nonneg (abs_nonneg _) (ih _ (by omega))
      exact nonneg_of_mul_nonneg_right h2 hε
  have hG0 : 0 < coeff 0 G := by
    have h := hrec 0
    simp [hf0] at h
    by_contra hcon
    have := hNN 0
    have h0 : coeff 0 G = 0 := le_antisymm (not_lt.mp hcon) this
    simp at h0
    simp [h0] at h
  have hsum : Summable fun n => coeff n G := by
    refine summable_of_sum_range_le (c := 1 / (ε - ∑' n, |f n|)) hNN fun N => ?_
    rw [le_div_iff₀ (by linarith)]
    set S := ∑ i ∈ range N, coeff i G with hS
    have hS0 : 0 ≤ S := sum_nonneg fun i _ => hNN i
    have key : ε * S ≤ 1 + (∑' n, |f n|) * S := by
      rw [hS, mul_sum, sum_congr rfl fun n _ => hrec n, sum_add_distrib]
      refine add_le_add ?_ ?_
      · rcases N with _ | N
        · simp
        · rw [sum_ite_eq' (range (N+1)) 0]; simp
      · calc ∑ n ∈ range N, ∑ p ∈ antidiagonal n, |f p.1| * coeff p.2 G
            ≤ ∑ p ∈ range N ×ˢ range N, |f p.1| * coeff p.2 G := by
              rw [← sum_biUnion]
              · refine sum_le_sum_of_subset_of_nonneg ?_
                  fun p _ _ => mul_nonneg (abs_nonneg _) (hNN _)
                intro p hp
                simp only [mem_biUnion, mem_range, mem_antidiagonal, mem_product] at hp ⊢
                obtain ⟨n, hn, hp⟩ := hp
                omega
              · intro i _ j _ hij
                refine disjoint_left.2 fun p hp hq => hij ?_
                rw [mem_antidiagonal] at hp hq
                omega
          _ = (∑ i ∈ range N, |f i|) * ∑ i ∈ range N, coeff i G := by
              rw [sum_mul_sum, sum_product]
          _ ≤ _ := mul_le_mul_of_nonneg_right
              (hf.sum_le_tsum _ fun _ _ => abs_nonneg _) hS0
    linarith
  refine ⟨G, hNN, hG0, ?_, ?_⟩
  · simpa [L1, abs_of_nonneg (hNN _)] using hsum
  · have h1 : (C ε + PowerSeries.mk f) * G = 1 + (a + PowerSeries.mk f) * G := by
      rw [← hDG, hD]; ring
    rw [h1]
    refine NN.add ?_ (NN.mul ?_ hNN)
    · intro n; rw [coeff_one]; split_ifs <;> norm_num
    · intro n
      simp only [map_add, ha, coeff_mk]
      linarith [neg_abs_le (f n)]

/-! ### Polynomials positive on the unit interval -/

lemma ratio_approx (j : ℕ) : ∀ ε > 0, ∃ M₀ : ℕ, ∀ M ≥ M₀, ∀ m ≤ M,
    |(m.descFactorial j : ℝ) / M.descFactorial j - ((m : ℝ) / M) ^ j| ≤ ε := by
  induction j with
  | zero => intro ε hε; exact ⟨0, fun M _ m _ => by simp [hε.le]⟩
  | succ j ih =>
    intro ε hε
    obtain ⟨M₀, h⟩ := ih (ε / 2) (by positivity)
    obtain ⟨K, hK⟩ := exists_nat_ge (2 * (j : ℝ) / ε)
    refine ⟨max M₀ (max (j + 1) (K + j)), fun M hM m hm => ?_⟩
    have h1 : M₀ ≤ M := le_trans (le_max_left _ _) hM
    have h2 : j + 1 ≤ M := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hM
    have h3 : K + j ≤ M := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hM
    have hA := h M h1 m hm
    have hMj : (0 : ℝ) < ((M - j : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < M - j)
    have hM0 : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
    have hD : (0 : ℝ) < M.descFactorial j := by
      exact_mod_cast Nat.descFactorial_pos.mpr (by omega : j ≤ M)
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ]
    push_cast
    rw [mul_comm, mul_comm ((M - j : ℕ) : ℝ), mul_div_mul_comm]
    set a := (m.descFactorial j : ℝ) / M.descFactorial j
    set b := ((m : ℝ) / M) ^ j
    have hmj : ((m - j : ℕ) : ℝ) / ((M - j : ℕ) : ℝ) ≤ 1 := by
      rw [div_le_one hMj]; exact_mod_cast (by omega : m - j ≤ M - j)
    have hmj0 : 0 ≤ ((m - j : ℕ) : ℝ) / ((M - j : ℕ) : ℝ) := by positivity
    have hmM : (m : ℝ) / M ≤ 1 := by rw [div_le_one hM0]; exact_mod_cast hm
    have hb1 : b ≤ 1 := pow_le_one₀ (by positivity) hmM
    have hb0 : 0 ≤ b := by positivity
    have hB : |((m - j : ℕ) : ℝ) / ((M - j : ℕ) : ℝ) - (m : ℝ) / M| ≤ ε / 2 := by
      have e1 : ((M - j : ℕ) : ℝ) = M - j := by rw [Nat.cast_sub (by omega)]
      have hKj : (K : ℝ) ≤ ((M - j : ℕ) : ℝ) := by exact_mod_cast (by omega : K ≤ M - j)
      have hj : (j : ℝ) / ((M - j : ℕ) : ℝ) ≤ ε / 2 := by
        rw [div_le_iff₀ hMj]
        have : 2 * (j : ℝ) ≤ K * ε := by rwa [div_le_iff₀ hε] at hK
        nlinarith
      refine le_trans ?_ hj
      rw [div_sub_div _ _ hMj.ne' hM0.ne', abs_div, abs_of_pos (mul_pos hMj hM0),
        div_le_div_iff₀ (mul_pos hMj hM0) hMj]
      have : |((m - j : ℕ) : ℝ) * M - ((M - j : ℕ) : ℝ) * m| ≤ j * M := by
        have hmR : (m : ℝ) ≤ M := by exact_mod_cast hm
        have hm0 : (0 : ℝ) ≤ m := by positivity
        have hj0 : (0 : ℝ) ≤ j := by positivity
        rcases le_total j m with hjm | hjm
        · rw [Nat.cast_sub hjm, e1, abs_le]; constructor <;> nlinarith
        · have hjR : (m : ℝ) ≤ j := by exact_mod_cast hjm
          rw [Nat.sub_eq_zero_of_le hjm, e1, abs_le]
          have hMj' : (j : ℝ) ≤ M := by exact_mod_cast (by omega : j ≤ M)
          push_cast
          constructor <;> nlinarith [mul_nonneg hj0 hm0, mul_nonneg hM0.le hm0]
      nlinarith
    calc |a * (((m - j : ℕ) : ℝ) / ((M - j : ℕ) : ℝ)) - b * ((m : ℝ) / M)|
        = |(a - b) * (((m - j : ℕ) : ℝ) / ((M - j : ℕ) : ℝ)) +
            b * (((m - j : ℕ) : ℝ) / ((M - j : ℕ) : ℝ) - (m : ℝ) / M)| := by ring_nf
      _ ≤ |a - b| * (((m - j : ℕ) : ℝ) / ((M - j : ℕ) : ℝ)) +
            b * |((m - j : ℕ) : ℝ) / ((M - j : ℕ) : ℝ) - (m : ℝ) / M| := by
          refine (abs_add_le _ _).trans (le_of_eq ?_)
          rw [abs_mul, abs_mul, abs_of_nonneg hmj0, abs_of_nonneg hb0]
      _ ≤ ε / 2 * 1 + 1 * (ε / 2) := by gcongr
      _ = ε := by ring

lemma choose_ratio (k m j : ℕ) (hj : j ≤ m) :
    ((k + m - j).choose k : ℝ) =
      (k + m).choose k * ((m.descFactorial j : ℝ) / (k + m).descFactorial j) := by
  have h1 := Nat.factorial_mul_descFactorial hj
  have h2 := Nat.factorial_mul_descFactorial (show j ≤ k + m by omega)
  have h3 := Nat.choose_mul_factorial_mul_factorial (show k ≤ k + m - j by omega)
  have h4 := Nat.choose_mul_factorial_mul_factorial (show k ≤ k + m by omega)
  rw [show k + m - j - k = m - j by omega] at h3
  rw [show k + m - k = m by omega] at h4
  have hD : (0 : ℝ) < (k + m).descFactorial j := by
    exact_mod_cast Nat.descFactorial_pos.mpr (by omega)
  rw [← mul_div_assoc, eq_div_iff hD.ne']
  have hf1 : (0 : ℝ) < (k.factorial * (m - j).factorial : ℕ) := by positivity
  have key : (k + m - j).choose k * (k + m).descFactorial j * (k.factorial * (m - j).factorial) =
      (k + m).choose k * m.descFactorial j * (k.factorial * (m - j).factorial) := by
    calc _ = ((k + m - j).choose k * k.factorial * (m - j).factorial) *
          (k + m).descFactorial j := by ring
      _ = (k + m).factorial := by rw [h3, h2]
      _ = (k + m).choose k * k.factorial * m.factorial := h4.symm
      _ = _ := by rw [← h1]; ring
  have := Nat.eq_of_mul_eq_mul_right (by positivity) key
  exact_mod_cast this

lemma poly_positive (p : ℕ → ℝ) (N : ℕ)
    (hpos : ∀ v ∈ Set.Icc (0 : ℝ) 1, 0 < ∑ j ∈ range N, p j * v ^ j) :
    ∃ k : ℕ, ∀ m : ℕ, 0 ≤ ∑ j ∈ range N, if j ≤ m then p j * (k + m - j).choose k else 0 := by
  obtain ⟨v₀, hv₀, hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.2 zero_le_one)
    (f := fun v : ℝ => ∑ j ∈ range N, p j * v ^ j) (by fun_prop)
  set c := ∑ j ∈ range N, p j * v₀ ^ j with hc
  have hc0 : 0 < c := hpos v₀ hv₀
  set S := ∑ j ∈ range N, |p j| with hS
  have hS0 : 0 ≤ S := sum_nonneg fun _ _ => abs_nonneg _
  choose M₀ hM₀ using fun j => ratio_approx j (c / (S + 1)) (by positivity)
  set k := (range N).sup M₀
  refine ⟨k + 1, fun m => ?_⟩
  have e : ∀ j ∈ range N, (if j ≤ m then p j * ((k + 1 + m - j).choose (k + 1) : ℝ) else 0) =
      (k + 1 + m).choose (k + 1) *
        (p j * ((m.descFactorial j : ℝ) / (k + 1 + m).descFactorial j)) := by
    intro j _
    split_ifs with h
    · rw [choose_ratio _ _ _ h]; ring
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)]; simp
  rw [sum_congr rfl e, ← mul_sum]
  refine mul_nonneg (by positivity) ?_
  have hv : ((m : ℝ) / (k + 1 + m : ℕ)) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, by
      rw [div_le_one (by positivity)]; exact_mod_cast (by omega : m ≤ k + 1 + m)⟩
  have h1 := hmin hv
  simp only [Set.mem_ofPred_eq] at h1
  have h2 : |∑ j ∈ range N, p j * ((m.descFactorial j : ℝ) / (k + 1 + m).descFactorial j) -
      ∑ j ∈ range N, p j * ((m : ℝ) / (k + 1 + m : ℕ)) ^ j| ≤ S * (c / (S + 1)) := by
    rw [← sum_sub_distrib, hS, sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
    rw [← mul_sub, abs_mul]
    refine mul_le_mul_of_nonneg_left (hM₀ j _ ?_ m (by omega)) (abs_nonneg _)
    have := le_sup (f := M₀) hj
    simp only [ge_iff_le]
    omega
  have h3 : S * (c / (S + 1)) ≤ c := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; nlinarith
  have := abs_le.mp h2
  change c ≤ _ at h1
  linarith

lemma hasMult_poly (p : ℕ → ℝ) (N : ℕ) (hp : ∀ j, N ≤ j → p j = 0)
    (hpos : ∀ v ∈ Set.Icc (0 : ℝ) 1, 0 < ∑ j ∈ range N, p j * v ^ j) :
    HasMult (PowerSeries.mk p) := by
  obtain ⟨v₀, hv₀, hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.2 zero_le_one)
    (f := fun v : ℝ => ∑ j ∈ range N, p j * v ^ j) (by fun_prop)
  -- positivity persists on a slightly larger interval
  obtain ⟨r, hr1, hr⟩ : ∃ r > (1 : ℝ), ∀ v ∈ Set.Icc (0 : ℝ) 1,
      0 < ∑ j ∈ range N, p j * (r * v) ^ j := by
    have hcont : Continuous fun v : ℝ => ∑ j ∈ range N, p j * v ^ j := by fun_prop
    have hev := (hcont.tendsto 1).eventually (lt_mem_nhds (hpos 1 (by simp)))
    obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.mp hev
    refine ⟨1 + δ / 2, by linarith, fun v hv => ?_⟩
    rcases le_or_gt ((1 + δ / 2) * v) 1 with h | h
    · exact hpos _ ⟨mul_nonneg (by linarith) hv.1, h⟩
    · refine hb ?_
      rw [Real.dist_eq, abs_lt]
      constructor <;> nlinarith [hv.1, hv.2]
  have hr0 : 0 < r := by linarith
  obtain ⟨k, hk⟩ := poly_positive (fun j => p j * r ^ j) N fun v hv => by
    have := hr v hv
    simpa [mul_pow, mul_assoc] using this
  refine ⟨PowerSeries.mk fun m => ((k + m).choose k : ℝ) * (r⁻¹) ^ m, fun m => ?_, ?_, ?_, ?_⟩
  · rw [coeff_mk]; positivity
  · rw [coeff_mk]; simp
  · have := summable_choose_mul_geometric_of_norm_lt_one k (r := r⁻¹) (R := ℝ) (by
      rw [Real.norm_of_nonneg (by positivity)]; exact inv_lt_one_of_one_lt₀ hr1)
    simp only [L1, coeff_mk]
    refine this.congr fun m => ?_
    rw [abs_of_nonneg (by positivity), add_comm]
  · intro m
    have := mul_nonneg (hk m) (show 0 ≤ (r⁻¹) ^ m by positivity)
    refine this.trans_eq ?_
    rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_mul, ← sum_filter_add_sum_filter_not
      (range N) (fun j => j ≤ m)]
    rw [sum_eq_zero (s := (range N).filter fun j => ¬ j ≤ m) (by
      intro j hj; rw [mem_filter] at hj; simp [hj.2]), add_zero]
    refine sum_subset_zero_on_sdiff ?_ ?_ ?_
    · intro j hj; rw [mem_filter] at hj; exact mem_range.2 (by omega)
    · intro j hj
      rw [mem_sdiff, mem_filter, mem_range, mem_range] at hj
      simp [hp j (by by_contra h; exact hj.2 ⟨by omega, by omega⟩)]
    · intro j hj
      rw [mem_filter] at hj
      simp only [hj.2, ite_true, coeff_mk]
      obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj.2
      rw [show k + (j + i) - j = k + (j + i - j) by omega, show j + i - j = i by omega, pow_add]
      have hrj : r ^ j * (r⁻¹) ^ j = 1 := by rw [← mul_pow, mul_inv_cancel₀ hr0.ne', one_pow]
      linear_combination (p j * ((k + i).choose k : ℝ) * (r⁻¹) ^ i) * hrj

/-- The positive multiplier lemma. -/
theorem positive_multiplier (u : ℕ → ℝ) (hu : Summable fun n => |u n|)
    (hpos : ∀ w ∈ Set.Icc (0 : ℝ) 1, 0 < ∑' n, u n * w ^ n) :
    HasMult (PowerSeries.mk u) := by
  have hcont : ContinuousOn (fun w : ℝ => ∑' n, u n * w ^ n) (Set.Icc 0 1) := by
    refine continuousOn_tsum (u := fun n => |u n|) (fun n => by fun_prop) hu fun n w hw => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hw.1 n)]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hw.1 hw.2)
  obtain ⟨v₀, hv₀, hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.2 zero_le_one) hcont
  set c := ∑' n, u n * v₀ ^ n with hc
  have hc0 : 0 < c := hpos v₀ hv₀
  obtain ⟨N, hN⟩ := ((tendsto_order.1 (tendsto_sum_nat_add fun n => |u n|)).2 (c / 3)
    (by positivity)).exists
  -- add one to the cutoff
  have htail : ∑' n, |u (n + (N + 1))| < c / 3 := by
    refine lt_of_le_of_lt ?_ hN
    have hs := (summable_nat_add_iff N).2 hu
    have := hs.tsum_eq_zero_add
    simp only [show ∀ b, b + (N + 1) = b + 1 + N by intro; ring]
    rw [this]; linarith [abs_nonneg (u (0 + N))]
  set P : ℕ → ℝ := fun n => (if n < N + 1 then u n else 0) - if n = 0 then c / 3 else 0
  set f : ℕ → ℝ := fun n => if n < N + 1 then 0 else u n
  have hsplit : PowerSeries.mk u = PowerSeries.mk P + (C (c / 3) + PowerSeries.mk f) := by
    ext n
    simp only [coeff_mk, map_add, coeff_C, P, f]
    split_ifs <;> ring
  have hfs : Summable fun n => |f n| := by
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun n => ?_) hu
    simp only [f]; split_ifs <;> simp
  have hft : ∑' n, |f n| = ∑' n, |u (n + (N + 1))| := by
    rw [← hfs.sum_add_tsum_nat_add (N + 1), sum_eq_zero, zero_add]
    · refine tsum_congr fun n => ?_
      simp only [f]; rw [ite_eq_right (by omega)]
    · intro i hi; simp only [f]; rw [ite_eq_left (mem_range.1 hi), abs_zero]
  rw [hsplit]
  refine HasMult.add (hasMult_poly P (N + 1) ?_ ?_) (hasMult_const_add (by positivity) f ?_ hfs ?_)
  · intro j hj
    simp only [P]; rw [ite_eq_right (by omega), ite_eq_right (by omega), sub_zero]
  · intro v hv
    have h1 : c ≤ ∑' n, u n * v ^ n := hmin hv
    have hb : ∀ n, |u n * v ^ n| ≤ |u n| := fun n => by
      rw [abs_mul, abs_of_nonneg (pow_nonneg hv.1 n)]
      exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hv.1 hv.2)
    have hsa : Summable fun n => |u n * v ^ n| :=
      Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hb hu
    have h2 := hsa.of_abs.sum_add_tsum_nat_add (N + 1)
    have h3 : |∑' n, u (n + (N + 1)) * v ^ (n + (N + 1))| ≤ c / 3 := by
      refine le_trans ?_ htail.le
      have hs := (summable_nat_add_iff (f := fun n => |u n * v ^ n|) (N + 1)).2 hsa
      have hu' := (summable_nat_add_iff (f := fun n => |u n|) (N + 1)).2 hu
      have hs' : Summable fun n => ‖u (n + (N + 1)) * v ^ (n + (N + 1))‖ := hs
      have hle : ∀ n, ‖u (n + (N + 1)) * v ^ (n + (N + 1))‖ ≤ |u (n + (N + 1))| := fun n => hb _
      exact (norm_tsum_le_tsum_norm hs').trans (Summable.tsum_le_tsum hle hs' hu')
    have h4 : ∑ j ∈ range (N + 1), P j * v ^ j =
        ∑ j ∈ range (N + 1), u j * v ^ j - c / 3 := by
      simp only [P, sub_mul, sum_sub_distrib]
      congr 1
      · exact sum_congr rfl fun j hj => by rw [ite_eq_left (mem_range.1 hj)]
      · rw [sum_eq_single 0] <;> simp +contextual
    rw [h4]
    have := abs_le.1 h3
    linarith
  · simp [f]
  · rw [hft]; exact htail

/-! ### Integer multiplicities -/

/-- The recursive correction which makes the multiplicities integral. -/
noncomputable def corr (b : ℕ → ℝ) (R : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 1 / b 0 else
    (((⌊R ^ n * ∑ j : Fin n, corr b R j * b (n - j)⌋₊ + 1 : ℕ) : ℝ) * (R⁻¹) ^ n -
      ∑ j : Fin n, corr b R j * b (n - j)) / b 0
termination_by n
decreasing_by all_goals exact j.is_lt

/-- A nonnegative summable series can be corrected by a nonnegative factor so that the
coefficients become positive integers times a geometric sequence. -/
theorem integer_multiplicities (B : PowerSeries ℝ) (hB : NN B) (hB0 : 0 < coeff 0 B) (hBs : L1 B)
    {R : ℝ} (hR : 1 < R) :
    ∃ (L : PowerSeries ℝ) (m : ℕ → ℕ), NN L ∧ L1 (B * L) ∧ m 0 = 1 ∧ (∀ n, 0 < m n) ∧
      ∀ n, coeff n (B * L) = m n * (R⁻¹) ^ n := by
  have hR0 : 0 < R := by linarith
  set b : ℕ → ℝ := fun n => coeff n B with hb
  have hb0 : 0 < b 0 := hB0
  set q : ℕ → ℝ := fun n => ∑ j : Fin n, corr b R j * b (n - j) with hq
  have hpow : ∀ n, R ^ n * (R⁻¹) ^ n = 1 := fun n => by rw [← mul_pow]; field_simp; simp
  have hc0 : corr b R 0 = 1 / b 0 := by rw [corr]; simp
  have hcn : ∀ n, n ≠ 0 → corr b R n = (((⌊R ^ n * q n⌋₊ + 1 : ℕ) : ℝ) * (R⁻¹) ^ n - q n) / b 0 := by
    intro n hn; rw [corr, ite_eq_right hn]
  have hpos : ∀ n, 0 ≤ corr b R n := by
    intro n
    by_cases hn : n = 0
    · rw [hn, hc0]; positivity
    · rw [hcn n hn]
      refine div_nonneg ?_ hb0.le
      have h1 := (Nat.lt_floor_add_one (R ^ n * q n)).le
      have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ (R⁻¹) ^ n by positivity)
      have h3 : R ^ n * q n * (R⁻¹) ^ n = q n := by linear_combination q n * hpow n
      push_cast
      linarith
  have hq0 : ∀ n, 0 ≤ q n := fun n => sum_nonneg fun j _ => mul_nonneg (hpos _) (hB _)
  have hle : ∀ n, corr b R n ≤ (R⁻¹) ^ n / b 0 := by
    intro n
    by_cases hn : n = 0
    · rw [hn, hc0]; simp
    · rw [hcn n hn]
      refine div_le_div_of_nonneg_right ?_ hb0.le
      have h1 := Nat.floor_le (mul_nonneg (show 0 ≤ R ^ n by positivity) (hq0 n))
      have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ (R⁻¹) ^ n by positivity)
      have h3 : R ^ n * q n * (R⁻¹) ^ n = q n := by linear_combination q n * hpow n
      push_cast
      linarith
  have hsum : Summable fun n => (R⁻¹) ^ n / b 0 :=
    (summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hR)).div_const _
  refine ⟨PowerSeries.mk (corr b R), fun n => if n = 0 then 1 else ⌊R ^ n * q n⌋₊ + 1,
    fun n => by rw [coeff_mk]; exact hpos n, hBs.mul ?_, by simp, ?_, ?_⟩
  · simp only [L1, coeff_mk, abs_of_nonneg (hpos _)]
    exact Summable.of_nonneg_of_le hpos hle hsum
  · intro n; dsimp only; split_ifs <;> omega
  · intro n
    rw [mul_comm, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ]
    simp only [coeff_mk]
    have e : ∑ x ∈ range n, corr b R x * coeff (n - x) B = q n := by
      rw [hq]; simp only [hb]; rw [← Fin.sum_univ_eq_sum_range (fun x => corr b R x * coeff (n - x) B)]
    rw [e, Nat.sub_self]
    change q n + corr b R n * b 0 = _
    by_cases hn : n = 0
    · subst hn; rw [hc0]; simp [hq]; field_simp
    · rw [ite_eq_right hn, hcn n hn]; field_simp; ring

end PereiraPloskerTrumping
