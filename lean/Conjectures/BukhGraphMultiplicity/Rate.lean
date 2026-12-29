import Conjectures.BukhGraphMultiplicity.Iterate
import Conjectures.BukhGraphMultiplicity.Conjugates
import Conjectures.BukhGraphMultiplicity.Blowup
import Mathlib.NumberTheory.Bertrand
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.FieldSimp

/-!
# The maximal multiplicity of a totally real algebraic integer

Bukh's conjecture `E_s(n, μ) / n → 1 / d`, with error `O(n / log n)`.
-/

namespace BukhGraphMultiplicity

open Matrix Polynomial Filter Topology

theorem TotallyRealInt.isIntegral_rat {μ : ℝ} (h : TotallyRealInt μ) : IsIntegral ℚ μ :=
  h.1.tower_top

theorem TotallyRealInt.deg_pos {μ : ℝ} (h : TotallyRealInt μ) : 0 < deg μ :=
  minpoly.natDegree_pos h.isIntegral_rat

/-- **Integer matrices with controlled entries.** For a totally real algebraic integer `μ` of
degree `d` there is a constant `K` such that for every `m` some symmetric integer matrix of order
`4 d m` has entries of absolute value at most `K ^ m` and has `μ` as an eigenvalue of multiplicity
at least `4 m - 1`. -/
theorem exists_matrix_bounded {μ : ℝ} (h : TotallyRealInt μ) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ m : ℕ, ∃ H : Matrix (Fin (4 * deg μ * m)) (Fin (4 * deg μ * m)) ℤ,
      H.IsSymm ∧ (∀ i j, |H i j| ≤ (K : ℤ) ^ m) ∧
      4 * m - 1 ≤ mult (H.map (Int.cast : ℤ → ℝ)) μ := by
  obtain ⟨e, r, he, -, hr, -, j, rfl⟩ := h.exists_realRoots
  rw [he]
  exact hr.exists_matrix j

/-- **Theorem 2 of the main proof.** -/
theorem exists_matrix {μ : ℝ} (h : TotallyRealInt μ) (m : ℕ) :
    ∃ H : Matrix (Fin (4 * deg μ * m)) (Fin (4 * deg μ * m)) ℤ,
      H.IsSymm ∧ 4 * m - 1 ≤ mult (H.map (Int.cast : ℤ → ℝ)) μ := by
  obtain ⟨K, -, hK⟩ := exists_matrix_bounded h
  obtain ⟨H, h1, -, h2⟩ := hK m
  exact ⟨H, h1, h2⟩

/-- If `μ` is not representable, `4 m - 1` is the exact maximum at order `4 d m`. -/
theorem mult_le_of_not_representable {μ : ℝ} (h : TotallyRealInt μ) (hμ : ¬ Representable μ)
    {m : ℕ} (hm : 0 < m) (H : Matrix (Fin (4 * deg μ * m)) (Fin (4 * deg μ * m)) ℤ)
    (hH : H.IsSymm) : mult (H.map (Int.cast : ℤ → ℝ)) μ ≤ 4 * m - 1 := by
  have hd := h.deg_pos
  have h1 := deg_mul_mult_le hH h.isIntegral_rat
  rw [Fintype.card_fin] at h1
  have h2 := Nat.le_of_mul_le_mul_left (h1.trans_eq (by ring : _ = deg μ * (4 * m))) hd
  by_contra hcon
  have h3 : mult (H.map (Int.cast : ℤ → ℝ)) μ = 4 * m := by omega
  exact hμ ⟨_, H, by positivity, hH, fun z hz =>
    aeval_eq_zero_of_deg_mul_mult_eq hH h.isIntegral_rat (by rw [h3, Fintype.card_fin]; ring) hz⟩

/-- For a nonrepresentable number the largest multiplicity at order `4 d m` is `4 m - 1`. -/
theorem isGreatest_mult_of_not_representable {μ : ℝ} (h : TotallyRealInt μ)
    (hμ : ¬ Representable μ) {m : ℕ} (hm : 0 < m) :
    IsGreatest {k | ∃ H : Matrix (Fin (4 * deg μ * m)) (Fin (4 * deg μ * m)) ℤ, H.IsSymm ∧
      k = mult (H.map (Int.cast : ℤ → ℝ)) μ} (4 * m - 1) := by
  constructor
  · obtain ⟨H, h1, h2⟩ := exists_matrix h m
    exact ⟨H, h1, le_antisymm h2 (mult_le_of_not_representable h hμ hm H h1)⟩
  · rintro _ ⟨H, h1, rfl⟩
    exact mult_le_of_not_representable h hμ hm H h1

theorem Es_le_div {μ : ℝ} (h : TotallyRealInt μ) (n : ℕ) : (Es n μ : ℝ) ≤ n / deg μ := by
  rw [le_div_iff₀ (by exact_mod_cast h.deg_pos), mul_comm]
  exact_mod_cast deg_mul_Es_le h.isIntegral_rat n

/-- The multiplicity density of one blow-up. -/
theorem block_lower {μ : ℝ} {d m Q q M : ℕ} (hm1 : 1 ≤ m)
    (hmQ : m < Q) (hq1 : Q ^ 2 < q) (hHm : 4 * m - 1 ≤ M)
    (hb : M * q ^ 2 ≤ Es (4 * d * m * q ^ 2) μ + 4 * d * m * (Q + 1) * q) (hd : 0 < d) :
    ((4 * d * m * q ^ 2 : ℕ) : ℝ) / d - 3 * ((4 * d * m * q ^ 2 : ℕ) / m) ≤
      Es (4 * d * m * q ^ 2) μ := by
  have hqpos : 0 < q := by omega
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 : ((4 * m - 1) * q ^ 2 : ℝ) ≤ Es (4 * d * m * q ^ 2) μ + 4 * d * m * (Q + 1) * q := by
    have h2 : (4 * m - 1) * q ^ 2 ≤ Es (4 * d * m * q ^ 2) μ + 4 * d * m * (Q + 1) * q :=
      (Nat.mul_le_mul_right _ hHm).trans hb
    have h3 : ((4 * m - 1 : ℕ) : ℝ) = 4 * m - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [← h3]; exact_mod_cast h2
  have hqR : (0 : ℝ) < q := by exact_mod_cast hqpos
  have h4 : ((4 * d * m * q ^ 2 : ℕ) : ℝ) / d = 4 * m * q ^ 2 := by push_cast; field_simp
  have h5 : ((4 * d * m * q ^ 2 : ℕ) : ℝ) / m = 4 * d * q ^ 2 := by push_cast; field_simp
  have h6 : ((Q : ℝ) + 1) * m ≤ 2 * q := by
    have : (Q + 1) * m ≤ 2 * q := by nlinarith
    exact_mod_cast this
  have h7 : 4 * (d : ℝ) * m * (Q + 1) * q ≤ 8 * d * q ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left h6 (by positivity : (0 : ℝ) ≤ 4 * d * q)]
  have h8 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  rw [h4, h5]
  nlinarith [mul_le_mul_of_nonneg_right h8 (by positivity : (0 : ℝ) ≤ (q : ℝ) ^ 2)]

/-- Copies of a block of order `V ≤ n / m`. -/
theorem copies_lower {μ : ℝ} (h : TotallyRealInt μ) {V n m : ℕ} (hm1 : 1 ≤ m) (hVpos : 0 < V)
    (hVn : V * m ≤ n) (hEV : (V : ℝ) / deg μ - 3 * (V / m) ≤ Es V μ) :
    (n : ℝ) / deg μ - 4 * (n / m) ≤ Es n μ := by
  have hd := h.deg_pos
  set d := deg μ
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hVR : (0 : ℝ) < V := by exact_mod_cast hVpos
  have hVnR : (V : ℝ) * m ≤ n := by exact_mod_cast hVn
  have h1 : ((n / V : ℕ) : ℝ) * Es V μ ≤ Es n μ := by exact_mod_cast div_mul_Es_le n V μ
  have h2 : (n : ℝ) / V - 1 ≤ ((n / V : ℕ) : ℝ) := by
    have := (Nat.lt_div_mul_add (a := n) hVpos)
    have h3 : (n : ℝ) < (n / V : ℕ) * V + V := by exact_mod_cast this
    rw [sub_le_iff_le_add, div_le_iff₀ hVR]; linarith
  have h4 : (Es V μ : ℝ) ≤ V := by
    refine (Es_le_div h V).trans (div_le_self hVR.le (by exact_mod_cast hd))
  have h5 : (0 : ℝ) ≤ Es V μ := Nat.cast_nonneg _
  have h6 : (V : ℝ) ≤ n / m := by rw [le_div_iff₀ (by linarith)]; exact hVnR
  have h7 : (n : ℝ) / V * (V / d - 3 * (V / m)) = n / d - 3 * (n / m) := by field_simp
  have h8 : (n : ℝ) / V * (V / d - 3 * (V / m)) ≤ n / V * Es V μ := by gcongr
  nlinarith [mul_le_mul_of_nonneg_right h2 h5]

/-- **The quantitative lower bound.** `E_s(n, μ) ≥ n / d - C n / log n` for all `n ≥ 2`. -/
theorem Es_lower {μ : ℝ} (h : TotallyRealInt μ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → (n : ℝ) / deg μ - C * (n / Real.log n) ≤ Es n μ := by
  obtain ⟨K₀, hK₀, hK₀m⟩ := exists_matrix_bounded h
  have hd := h.deg_pos
  set d := deg μ with hddef
  obtain ⟨K, hK2, hKm⟩ : ∃ K : ℕ, 2 ≤ K ∧ ∀ m : ℕ,
      ∃ H : Matrix (Fin (4 * d * m)) (Fin (4 * d * m)) ℤ,
      H.IsSymm ∧ (∀ i j, |H i j| ≤ (K : ℤ) ^ m) ∧
      4 * m - 1 ≤ mult (H.map (Int.cast : ℤ → ℝ)) μ := by
    refine ⟨K₀ + 1, by omega, fun m => ?_⟩
    obtain ⟨H, h1, h2, h3⟩ := hK₀m m
    exact ⟨H, h1, fun i j => (h2 i j).trans (pow_le_pow_left₀ (by positivity) (by simp) _), h3⟩
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hKR : (2 : ℝ) ≤ K := by exact_mod_cast hK2
  have hlogK : 0 < Real.log K := Real.log_pos (by linarith)
  set m₀ := 16 * d with hm₀
  set n₀ := (K ^ 8) ^ m₀ with hn₀
  have hK8 : 1 < K ^ 8 := Nat.one_lt_pow (by norm_num) (by omega)
  have hn₀1 : 1 < n₀ := Nat.one_lt_pow (by omega) hK8
  have hlogn₀ : 0 < Real.log n₀ := Real.log_pos (by exact_mod_cast hn₀1)
  refine ⟨64 * Real.log K + Real.log n₀, by positivity, fun n hn => ?_⟩
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlogn : 0 < Real.log n := Real.log_pos (by linarith)
  have hnn : 0 < (n : ℝ) / Real.log n := by positivity
  rcases lt_or_ge n n₀ with hlt | hge
  · -- small orders
    have h1 : Real.log n ≤ Real.log n₀ :=
      Real.log_le_log (by linarith) (by exact_mod_cast hlt.le)
    have h2 : (n : ℝ) / d ≤ Real.log n₀ * (n / Real.log n) := by
      have h3 : (n : ℝ) / d ≤ n := div_le_self (by linarith) (by exact_mod_cast hd)
      have h4 : (n : ℝ) = Real.log n * (n / Real.log n) := by field_simp
      calc (n : ℝ) / d ≤ Real.log n * (n / Real.log n) := by rw [← h4]; exact h3
        _ ≤ _ := by gcongr
    have h5 : (0 : ℝ) ≤ Es n μ := Nat.cast_nonneg _
    nlinarith [mul_pos hlogK hnn]
  · set m := Nat.log (K ^ 8) n with hm
    have hmm : m₀ ≤ m := Nat.le_log_of_pow_le hK8 hge
    have hm1 : 1 ≤ m := by omega
    have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    have hKmn : (K ^ 8) ^ m ≤ n := Nat.pow_log_le_self _ (by omega)
    have hnK : n < (K ^ 8) ^ (m + 1) := Nat.lt_pow_succ_log_self hK8 n
    obtain ⟨H, hH, hHK, hHm⟩ := hKm m
    set Q := K ^ m with hQ
    have hmQ : m < Q := lt_of_lt_of_le (Nat.lt_two_pow_self) (Nat.pow_le_pow_left hK2 _)
    obtain ⟨q, hqp, hq1, hq2⟩ := Nat.exists_prime_lt_and_le_two_mul (Q ^ 2) (by positivity)
    have : Fact q.Prime := ⟨hqp⟩
    have hQ1 : 1 ≤ Q := by omega
    have hQq : Q < q := lt_of_le_of_lt (Nat.le_self_pow two_ne_zero Q) hq1
    have hb := blowup_mult H hH Q (by exact_mod_cast hHK) q hQq μ
    set V := 4 * d * m * q ^ 2 with hV
    have hqpos := hqp.pos
    have hVpos : 0 < V := by positivity
    -- the size of one blow-up
    have hVn : V * m ≤ n := by
      have h1 : q ^ 2 ≤ 4 * Q ^ 4 := by nlinarith
      have h2 : m * m * (16 * d) ≤ Q ^ 4 := by
        have : 16 * d ≤ Q := by omega
        calc m * m * (16 * d) ≤ Q * Q * Q := by gcongr
          _ ≤ Q * Q * Q * Q := Nat.le_mul_of_pos_right _ (by omega)
          _ = Q ^ 4 := by ring
      calc V * m = 4 * d * (m * m) * q ^ 2 := by rw [hV]; ring
        _ ≤ 4 * d * (m * m) * (4 * Q ^ 4) := by gcongr
        _ = (m * m * (16 * d)) * Q ^ 4 := by ring
        _ ≤ Q ^ 4 * Q ^ 4 := by gcongr
        _ = (K ^ 8) ^ m := by rw [hQ, ← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring
        _ ≤ n := hKmn
    -- its multiplicity
    have hEV := block_lower hm1 hmQ hq1 hHm hb hd
    have hcop := copies_lower h hm1 hVpos hVn hEV
    -- comparing with the logarithm
    have hlog : Real.log n ≤ 16 * m * Real.log K := by
      have h1 : Real.log n ≤ Real.log ((K ^ 8) ^ (m + 1) : ℕ) :=
        Real.log_le_log (by linarith) (by exact_mod_cast hnK.le)
      push_cast at h1
      rw [Real.log_pow, Real.log_pow] at h1
      push_cast at h1
      nlinarith [mul_le_mul_of_nonneg_right hmR hlogK.le]
    have hfin : (n : ℝ) / m ≤ 16 * Real.log K * (n / Real.log n) := by
      rw [div_le_iff₀ (by linarith), mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ hlogn]
      nlinarith
    nlinarith [mul_pos hlogn₀ hnn]

/-- **Bukh's conjecture (Theorem 1 of the main proof).** The largest multiplicity of a totally
real algebraic integer `μ` of degree `d` in a simple graph on `n` vertices is asymptotically
`n / d`. -/
theorem tendsto_Es_div {μ : ℝ} (h : TotallyRealInt μ) :
    Tendsto (fun n : ℕ => (Es n μ : ℝ) / n) atTop (𝓝 (1 / deg μ)) := by
  obtain ⟨C, hC, hCn⟩ := Es_lower h
  have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / deg μ - C * (Real.log n)⁻¹) atTop (𝓝 (1 / deg μ)) := by
    have h2 : Tendsto (fun n : ℕ => (Real.log n)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    simpa using tendsto_const_nhds.sub (h2.const_mul C)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    rw [le_div_iff₀ hn']
    refine le_trans (le_of_eq ?_) (hCn n hn)
    simp only [div_eq_mul_inv]; ring
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [div_le_iff₀ hn']
    refine (Es_le_div h n).trans (le_of_eq ?_)
    ring

end BukhGraphMultiplicity
