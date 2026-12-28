import Conjectures.HarmonicOvershoots.Obstruction
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Blocks of consecutive reciprocals and the Erdős–Graham power bound
-/

namespace HarmonicOvershoots

open Filter Topology

/-- The sum `1/n + ⋯ + 1/m`. -/
noncomputable def blockSum (n m : ℕ) : ℝ := ∑ k ∈ Finset.Icc n m, 1 / (k : ℝ)

/-- The first index `m ≥ n` for which `1/n + ⋯ + 1/m` is at least one. -/
noncomputable def firstIndex (n : ℕ) : ℕ := sInf {m | n ≤ m ∧ 1 ≤ blockSum n m}

/-- The first overshoot `ε_n`. -/
noncomputable def overshoot (n : ℕ) : ℝ := blockSum n (firstIndex n) - 1

/-- The distance from one to the sums that start at `1/n`. -/
noncomputable def blockDist (n : ℕ) : ℝ := ⨅ m : Set.Ici n, |blockSum n m - 1|

lemma blockSum_succ {n m : ℕ} (h : n ≤ m + 1) :
    blockSum n (m + 1) = blockSum n m + 1 / ((m : ℝ) + 1) := by
  unfold blockSum
  rw [← Finset.insert_Icc_right_eq_Icc_add_one h, Finset.sum_insert (by simp), add_comm]
  push_cast; rfl

lemma blockSum_self (n : ℕ) : blockSum n n = 1 / (n : ℝ) := by simp [blockSum]

lemma blockSum_tendsto (n : ℕ) : Tendsto (blockSum n) atTop atTop := by
  have h1 : ∀ m, n ≤ m → blockSum n m =
      (∑ i ∈ Finset.range m, (1 / ((i : ℝ) + 1))) +
        (blockSum n n - ∑ i ∈ Finset.range n, (1 / ((i : ℝ) + 1))) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => ring
    | succ m hm ih => rw [blockSum_succ (by omega), ih, Finset.sum_range_succ]; ring
  have h2 := tendsto_atTop_add_const_right _
    (blockSum n n - ∑ i ∈ Finset.range n, (1 / ((i : ℝ) + 1)))
    Real.tendsto_sum_range_one_div_nat_succ_atTop
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop n] with m hm using (h1 m hm).symm

lemma firstIndex_spec (n : ℕ) : n ≤ firstIndex n ∧ 1 ≤ blockSum n (firstIndex n) := by
  have h : {m | n ≤ m ∧ 1 ≤ blockSum n m}.Nonempty :=
    ((eventually_ge_atTop n).and ((blockSum_tendsto n).eventually_ge_atTop 1)).exists
  exact Nat.sInf_mem h

/-- The index `firstIndex n` is the least one at which the sum reaches one. -/
lemma isLeast_firstIndex (n : ℕ) : IsLeast {m | n ≤ m ∧ 1 ≤ blockSum n m} (firstIndex n) :=
  ⟨firstIndex_spec n, fun _ hm => Nat.sInf_le hm⟩

/-- The distance is attained, so `blockDist n` is a minimum over all terminal indices. -/
theorem exists_blockDist_eq (n : ℕ) : ∃ m, n ≤ m ∧ blockDist n = |blockSum n m - 1| ∧
    ∀ m', n ≤ m' → |blockSum n m - 1| ≤ |blockSum n m' - 1| := by
  obtain ⟨M, hM⟩ := eventually_atTop.1
    ((blockSum_tendsto n).eventually_ge_atTop (1 + |blockSum n n - 1|))
  obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image (Finset.Icc n (max n M))
    (fun m => |blockSum n m - 1|) ⟨n, by simp⟩
  have hall : ∀ m', n ≤ m' → |blockSum n m - 1| ≤ |blockSum n m' - 1| := by
    intro m' hm'
    by_cases h : m' ≤ max n M
    · exact hmin m' (Finset.mem_Icc.2 ⟨hm', h⟩)
    · refine (hmin n (by simp)).trans ?_
      have h1 := hM m' (by omega)
      have h2 := le_abs_self (blockSum n m' - 1)
      linarith
  refine ⟨m, (Finset.mem_Icc.1 hm).1, le_antisymm ?_ ?_, hall⟩
  · exact ciInf_le ⟨0, by rintro _ ⟨m, rfl⟩; exact abs_nonneg _⟩
      (⟨m, (Finset.mem_Icc.1 hm).1⟩ : Set.Ici n)
  · exact le_ciInf fun m' => hall m' m'.2

lemma blockDist_le (n m : ℕ) (h : n ≤ m) : blockDist n ≤ |blockSum n m - 1| := by
  obtain ⟨m₀, -, h1, h2⟩ := exists_blockDist_eq n
  exact h1 ▸ h2 m h

lemma blockDist_le_overshoot (n : ℕ) : blockDist n ≤ overshoot n := by
  obtain ⟨h1, h2⟩ := firstIndex_spec n
  have := blockDist_le n _ h1
  rwa [abs_of_nonneg (by linarith)] at this

/-! ### The midpoint expansion -/

lemma log_midpoint {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1 / 2) :
    |Real.log (1 + t) - Real.log (1 - t) - 2 * t - 2 * t ^ 3 / 3| ≤ 4 * t ^ 5 := by
  have ht : |t| = t := abs_of_pos h0
  have a := Real.abs_log_sub_add_sum_range_le (x := t) (by rw [ht]; linarith) 4
  have b := Real.abs_log_sub_add_sum_range_le (x := -t) (by rw [abs_neg, ht]; linarith) 4
  have hd : t ^ (4 + 1) / (1 - t) ≤ 2 * t ^ 5 := by
    rw [div_le_iff₀ (by linarith)]
    have : 0 < t ^ 5 := by positivity
    norm_num
    nlinarith
  rw [abs_neg, ht, sub_neg_eq_add] at b
  rw [ht] at a
  have a' := abs_le.1 (a.trans hd)
  have b' := abs_le.1 (b.trans hd)
  norm_num [Finset.sum_range_succ] at a' b'
  rw [abs_le]
  constructor
  · nlinarith [a'.1, a'.2, b'.1, b'.2]
  · nlinarith [a'.1, a'.2, b'.1, b'.2]

lemma midpoint_step {k : ℝ} (hk : 1 ≤ k) :
    |1 / k - ((Real.log (2 * k + 1) - Real.log (2 * k - 1)) +
      (1 / (2 * k + 1) ^ 2 - 1 / (2 * k - 1) ^ 2) / 6)| ≤
      1 / (2 * k - 1) ^ 4 - 1 / (2 * k + 1) ^ 4 := by
  have hk0 : 0 < k := by linarith
  have h1 : 0 < 2 * k - 1 := by linarith
  have h2 : 0 < 2 * k + 1 := by linarith
  set t := 1 / (2 * k) with ht
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 / 2 := by rw [ht, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have h3 := log_midpoint ht0 ht1
  have e1 : Real.log (1 + t) - Real.log (1 - t) = Real.log (2 * k + 1) - Real.log (2 * k - 1) := by
    have a : 1 + t = (2 * k + 1) / (2 * k) := by rw [ht]; field_simp
    have b : 1 - t = (2 * k - 1) / (2 * k) := by rw [ht]; field_simp
    rw [a, b, Real.log_div h2.ne' (by positivity), Real.log_div h1.ne' (by positivity)]; ring
  rw [e1] at h3
  have hP : 0 < 4 * k ^ 2 - 1 := by nlinarith
  have e2 : 2 * t = 1 / k := by rw [ht]; field_simp
  have e3 : |2 * t ^ 3 / 3 + (1 / (2 * k + 1) ^ 2 - 1 / (2 * k - 1) ^ 2) / 6| ≤
      1 / (8 * k ^ 5) := by
    have : 2 * t ^ 3 / 3 + (1 / (2 * k + 1) ^ 2 - 1 / (2 * k - 1) ^ 2) / 6 =
        -((8 * k ^ 2 - 1) / (12 * k ^ 3 * (4 * k ^ 2 - 1) ^ 2)) := by
      have : 4 * k ^ 2 - 1 = (2 * k - 1) * (2 * k + 1) := by ring
      rw [ht, this]; field_simp; ring
    rw [this, abs_neg, abs_of_pos (div_pos (by nlinarith) (by positivity)),
      div_le_div_iff₀ (by positivity) (by positivity)]
    have h5 : 9 * k ^ 4 ≤ (4 * k ^ 2 - 1) ^ 2 := by nlinarith [sq_nonneg (k ^ 2 - 1)]
    have h6 : 0 < k ^ 3 := by positivity
    calc (8 * k ^ 2 - 1) * (8 * k ^ 5) ≤ k ^ 3 * (108 * k ^ 4) := by
          nlinarith [pow_pos hk0 5, pow_pos hk0 7]
      _ ≤ k ^ 3 * (12 * (4 * k ^ 2 - 1) ^ 2) := mul_le_mul_of_nonneg_left (by linarith) h6.le
      _ = _ := by ring
  have e4 : 4 * t ^ 5 = 1 / (8 * k ^ 5) := by rw [ht]; field_simp; norm_num
  have e5 : 1 / (4 * k ^ 5) ≤ 1 / (2 * k - 1) ^ 4 - 1 / (2 * k + 1) ^ 4 := by
    have : 1 / (2 * k - 1) ^ 4 - 1 / (2 * k + 1) ^ 4 =
        (64 * k ^ 3 + 16 * k) / (4 * k ^ 2 - 1) ^ 4 := by
      have : 4 * k ^ 2 - 1 = (2 * k - 1) * (2 * k + 1) := by ring
      rw [this]; field_simp; ring
    rw [this, div_le_div_iff₀ (by positivity) (by positivity)]
    have h5 : (4 * k ^ 2 - 1) ^ 4 ≤ (4 * k ^ 2) ^ 4 := pow_le_pow_left₀ hP.le (by linarith) 4
    nlinarith [pow_pos hk0 6]
  refine le_trans ?_ e5
  have e6 : 1 / (4 * k ^ 5) = 1 / (8 * k ^ 5) + 1 / (8 * k ^ 5) := by field_simp; norm_num
  rw [e6, abs_le]
  rw [e4, e2] at h3
  have h3' := abs_le.1 h3
  have e3' := abs_le.1 e3
  constructor <;> linarith [h3'.1, h3'.2, e3'.1, e3'.2]

/-- The midpoint expansion of the block sums. -/
theorem blockSum_expansion {n m : ℕ} (hn : 1 ≤ n) (hm : n ≤ m) :
    |blockSum n m - ((Real.log (2 * m + 1) - Real.log (2 * n - 1)) +
      (1 / (2 * (m : ℝ) + 1) ^ 2 - 1 / (2 * (n : ℝ) - 1) ^ 2) / 6)| ≤
      1 / (2 * (n : ℝ) - 1) ^ 4 - 1 / (2 * (m : ℝ) + 1) ^ 4 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  induction m, hm using Nat.le_induction with
  | base => rw [blockSum_self]; exact midpoint_step hn'
  | succ m hm ih =>
    have h1 := midpoint_step (k := (m : ℝ) + 1) (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
    rw [blockSum_succ (by omega)]
    push_cast
    have e : 2 * ((m : ℝ) + 1) - 1 = 2 * m + 1 := by ring
    rw [e] at h1
    have := abs_add_le _ _ |>.trans (add_le_add ih h1)
    refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_))
    · congr 1; ring
    · ring

/-- The second-order expansion at `e`. Here `q = 2 n - 1` and `p = 2 m + 1`. -/
theorem second_term {n m : ℕ} (hn : 2 ≤ n) (hm : n ≤ m)
    (hE : |blockSum n m - 1| ≤ 1 / (2 * (n : ℝ) - 1) ^ 2) :
    |(2 * (n : ℝ) - 1) * ((2 * (m : ℝ) + 1) - Real.exp 1 * (2 * (n : ℝ) - 1)) - w| ≤
      3 * (2 * (n : ℝ) - 1) ^ 2 * |blockSum n m - 1| + 32 / (2 * (n : ℝ) - 1) ^ 2 := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hm' : (n : ℝ) ≤ m := by exact_mod_cast hm
  have h0 := blockSum_expansion (by omega) hm
  set q : ℝ := 2 * (n : ℝ) - 1 with hq
  set p : ℝ := 2 * (m : ℝ) + 1 with hp
  set s : ℝ := blockSum n m with hs
  have hq3 : 3 ≤ q := by linarith
  have hpq : q ≤ p := by linarith
  have hq0 : 0 < q := by linarith
  have hp0 : 0 < p := by linarith
  set h : ℝ := 1 / q ^ 2 with hh
  have hh0 : 0 < h := by positivity
  have hh1 : h ≤ 1 / 9 := by
    rw [hh, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hqh : q ^ 2 * h = 1 := by rw [hh]; field_simp
  have hp2 : 0 < 1 / p ^ 2 := by positivity
  have hp2h : 1 / p ^ 2 ≤ h := by rw [hh]; gcongr
  have hh2 : 1 / q ^ 4 = h ^ 2 := by rw [hh]; field_simp
  have h0' : |s - (Real.log p - Real.log q + (1 / p ^ 2 - h) / 6)| ≤ h ^ 2 := by
    rw [hh2] at h0
    exact h0.trans (by have : 0 < 1 / p ^ 4 := by positivity
                       linarith)
  set δ : ℝ := Real.log p - Real.log q - 1 with hδ
  set r : ℝ := s - (Real.log p - Real.log q + (1 / p ^ 2 - h) / 6) with hr
  have hr' := abs_le.1 h0'
  have hE' := abs_le.1 hE
  have hh2' : h ^ 2 ≤ h / 9 := by nlinarith
  have hδ3 : |δ| ≤ 2 * h := by
    rw [abs_le]
    constructor <;> · simp only [hδ]; linarith [hr'.1, hr'.2, hE'.1, hE'.2]
  have he0 := Real.exp_pos 1
  have he3 : Real.exp 1 < 3 := Real.exp_one_lt_three
  have he2 : 2 < Real.exp 1 := Real.exp_one_gt_two
  have hratio : p = Real.exp 1 * q * Real.exp δ := by
    have : Real.exp δ = p / q / Real.exp 1 := by
      rw [hδ, Real.exp_sub, Real.exp_sub, Real.exp_log hp0, Real.exp_log hq0]
    rw [this]; field_simp
  have ha := Real.abs_exp_sub_one_sub_id_le (x := δ) (by linarith)
  have hb := Real.abs_exp_sub_one_le (x := -(2 * δ)) (by
    rw [abs_neg, abs_mul, abs_two]; linarith)
  rw [abs_neg, abs_mul, abs_two] at hb
  have hinv : q ^ 2 * (1 / p ^ 2) = (Real.exp 1)⁻¹ ^ 2 * Real.exp (-(2 * δ)) := by
    rw [hratio, Real.exp_neg, two_mul, Real.exp_add]
    have := Real.exp_pos δ
    field_simp
  have key : q * (p - Real.exp 1 * q) - w =
      Real.exp 1 * q ^ 2 * (s - 1) - Real.exp 1 * q ^ 2 * r +
        Real.exp 1 * q ^ 2 * (Real.exp δ - 1 - δ) -
        (Real.exp 1)⁻¹ / 6 * (Real.exp (-(2 * δ)) - 1) := by
    have h1 : q * (p - Real.exp 1 * q) = Real.exp 1 * q ^ 2 * (Real.exp δ - 1) := by
      rw [hratio]; ring
    have h2 : Real.exp 1 * q ^ 2 * δ = Real.exp 1 * q ^ 2 * (s - 1) - Real.exp 1 * q ^ 2 * r -
        Real.exp 1 * (q ^ 2 * (1 / p ^ 2) - q ^ 2 * h) / 6 := by
      rw [hr, hδ]; ring
    have h3 : Real.exp 1 * ((Real.exp 1)⁻¹ ^ 2 * Real.exp (-(2 * δ)) - 1) =
        (Real.exp 1)⁻¹ * Real.exp (-(2 * δ)) - Real.exp 1 := by field_simp
    rw [hinv, hqh, h3] at h2
    unfold w
    linear_combination h1 + h2
  rw [key]
  have b1 : |Real.exp 1 * q ^ 2 * (s - 1)| ≤ 3 * q ^ 2 * |s - 1| := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < Real.exp 1 * q ^ 2)]
    gcongr
  have b2 : |Real.exp 1 * q ^ 2 * r| ≤ 3 * h := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < Real.exp 1 * q ^ 2)]
    calc _ ≤ 3 * q ^ 2 * h ^ 2 := by gcongr
      _ = 3 * (q ^ 2 * h) * h := by ring
      _ = _ := by rw [hqh]; ring
  have b3 : |Real.exp 1 * q ^ 2 * (Real.exp δ - 1 - δ)| ≤ 12 * h := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < Real.exp 1 * q ^ 2)]
    have : δ ^ 2 ≤ (2 * h) ^ 2 := sq_le_sq.2 (by rwa [abs_of_pos (by linarith : 0 < 2 * h)])
    calc _ ≤ 3 * q ^ 2 * (2 * h) ^ 2 := by gcongr; exact ha.trans this
      _ = 12 * (q ^ 2 * h) * h := by ring
      _ = _ := by rw [hqh]; ring
  have b4 : |(Real.exp 1)⁻¹ / 6 * (Real.exp (-(2 * δ)) - 1)| ≤ 8 * h := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < (Real.exp 1)⁻¹ / 6)]
    have : (Real.exp 1)⁻¹ / 6 ≤ 1 := by
      have : (Real.exp 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      linarith
    calc _ ≤ 1 * (2 * (2 * |δ|)) := by gcongr
      _ ≤ _ := by linarith
  have e32 : 32 / q ^ 2 = 32 * h := by rw [hh]; ring
  rw [e32]
  refine (abs_sub _ _).trans ?_
  have t1 := abs_add_le (Real.exp 1 * q ^ 2 * (s - 1) - Real.exp 1 * q ^ 2 * r)
    (Real.exp 1 * q ^ 2 * (Real.exp δ - 1 - δ))
  have t2 := abs_sub (Real.exp 1 * q ^ 2 * (s - 1)) (Real.exp 1 * q ^ 2 * r)
  linarith

/-- **The Erdős–Graham power bound for all terminal indices.** For every `δ > 0`,
`n ^ (2 + δ) min_{m ≥ n} |1/n + ⋯ + 1/m - 1|` tends to infinity. -/
theorem tendsto_rpow_mul_blockDist {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ (2 + δ) * blockDist n) atTop atTop := by
  rw [tendsto_atTop]
  intro M₀
  set M := max M₀ 1 with hM
  have hM1 : 1 ≤ M := le_max_right _ _
  set δ' := min δ 2 with hδ'
  have hδ'0 : 0 < δ' := lt_min hδ two_pos
  set M' := M * 2 ^ (2 + δ) with hM'
  have hM'0 : 0 < M' := by positivity
  obtain ⟨V₀, hV⟩ := no_second_term (θ := eQ) (β := wQ)
    (by rw [coe_eQ]; exact transcendental_exp_one) hδ'0 (3 * M' + 32)
  rw [coe_eQ, coe_wQ] at hV
  have hqlim : Tendsto (fun n : ℕ => 2 * (n : ℝ) - 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)
  filter_upwards [eventually_ge_atTop 2, hqlim.eventually_ge_atTop V₀,
    ((tendsto_rpow_atTop hδ).comp hqlim).eventually_ge_atTop M'] with n hn hqV hqM
  obtain ⟨m, hm, hd, -⟩ := exists_blockDist_eq n
  refine (le_max_left M₀ 1).trans ?_
  by_contra hcon
  rw [not_le, hd, ← hM] at hcon
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have key := second_term hn hm
  set q : ℝ := 2 * (n : ℝ) - 1 with hq
  set E := |blockSum n m - 1| with hE
  have hE0 : 0 ≤ E := abs_nonneg _
  have hq3 : 3 ≤ q := by linarith
  have hq0 : 0 < q := by linarith
  simp only [Function.comp] at hqM
  have hqpow : q ^ (2 + δ) * E ≤ M' := by
    have h1 : q ^ (2 + δ) ≤ 2 ^ (2 + δ) * (n : ℝ) ^ (2 + δ) := by
      rw [← Real.mul_rpow (by norm_num) (by linarith)]
      exact Real.rpow_le_rpow hq0.le (by linarith) (by linarith)
    calc _ ≤ 2 ^ (2 + δ) * (n : ℝ) ^ (2 + δ) * E := by gcongr
      _ = 2 ^ (2 + δ) * ((n : ℝ) ^ (2 + δ) * E) := by ring
      _ ≤ 2 ^ (2 + δ) * M := by gcongr
      _ = _ := by rw [hM', mul_comm]
  have hq2E : q ^ 2 * E ≤ M' * q ^ (-δ) := by
    rw [Real.rpow_neg hq0.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) hqpow
    rw [Real.rpow_add hq0, Real.rpow_two]; ring
  have hsmall : E ≤ 1 / q ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    have h1 : M' * q ^ (-δ) ≤ 1 := by
      rw [Real.rpow_neg hq0.le, ← div_eq_mul_inv, div_le_one (by positivity)]; exact hqM
    linarith
  have h2 := key hsmall
  have hcast1 : ((2 * (n : ℤ) - 1 : ℤ) : ℝ) = q := by push_cast; ring
  have hcast2 : ((2 * (m : ℤ) + 1 : ℤ) : ℝ) = 2 * (m : ℝ) + 1 := by push_cast; ring
  refine hV (2 * (m : ℤ) + 1) (2 * (n : ℤ) - 1) (by rw [hcast1]; exact hqV) ?_
  rw [hcast1, hcast2]
  refine h2.trans ?_
  have e1 : q ^ (-δ) ≤ q ^ (-δ') :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (neg_le_neg (min_le_left _ _))
  have e2 : 1 / q ^ 2 ≤ q ^ (-δ') := by
    rw [one_div, ← Real.rpow_two, ← Real.rpow_neg hq0.le]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (neg_le_neg (min_le_right _ _))
  have e3 : q ^ 2 * E ≤ M' * q ^ (-δ') := hq2E.trans (mul_le_mul_of_nonneg_left e1 hM'0.le)
  calc 3 * q ^ 2 * E + 32 / q ^ 2 = 3 * (q ^ 2 * E) + 32 * (1 / q ^ 2) := by ring
    _ ≤ 3 * (M' * q ^ (-δ')) + 32 * q ^ (-δ') := by linarith
    _ = _ := by ring

/-- **The Erdős–Graham power bound.** For every `δ > 0`, `n ^ (2 + δ) ε_n` tends to infinity. -/
theorem tendsto_rpow_mul_overshoot {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ (2 + δ) * overshoot n) atTop atTop :=
  tendsto_atTop_mono (fun n => mul_le_mul_of_nonneg_left (blockDist_le_overshoot n)
    (by positivity)) (tendsto_rpow_mul_blockDist hδ)

end HarmonicOvershoots
