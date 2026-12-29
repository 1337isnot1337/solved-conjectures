import Conjectures.BugeaudLacunaryIrrationality.Basic

/-!
# Irrationality in Theorem D of `RECURRENCE.md`

The first assertion of Theorem D: for an integer base `b ≥ 2`, lacunary positions `n_j` and
nonzero, eventually periodic rational coefficients `d_j`, the number `∑ d_j b^(-n_j)` is
irrational (`RECURRENCE.md`, Section 1: clear denominators, then dominance of the first
term of each tail). The linear-recurrence hypothesis of Theorem D is not needed for this
assertion and is omitted.
-/

namespace BugeaudLacunaryIrrationality

open Filter Finset

/-- Lacunary gaps eventually exceed any bound. -/
theorem eventually_big_gap {n : ℕ → ℕ} (hn : IsLacunary n) (G : ℕ) :
    ∃ J', ∀ j, J' ≤ j → G + n j < n (j + 1) := by
  obtain ⟨hmono, -, c, hc, J, hJ⟩ := hn
  obtain ⟨k, hk⟩ := exists_nat_gt ((G + 1 : ℝ) / (c - 1))
  refine ⟨max J k, fun j hj => ?_⟩
  have h1 := hJ j ((le_max_left _ _).trans hj)
  have h2 : (k : ℝ) ≤ n j := by exact_mod_cast ((le_max_right J k).trans hj).trans (hmono.id_le _)
  have hc1 : 0 < c - 1 := by linarith
  have h3 : (G + 1 : ℝ) < (c - 1) * n j := by
    rw [div_lt_iff₀ hc1] at hk; nlinarith
  have : (G : ℝ) + n j < n (j + 1) := by nlinarith
  exact_mod_cast this

section base

variable {b : ℕ}

theorem inv_base_le (hb : 2 ≤ b) : (b : ℝ)⁻¹ ≤ 2⁻¹ :=
  inv_anti₀ (by norm_num) (by exact_mod_cast hb)

theorem summable_coef (hb : 2 ≤ b) {n : ℕ → ℕ} (hn : StrictMono n) (e : ℕ → ℤ) (M : ℕ)
    (he : ∀ j, |e j| ≤ M) : Summable fun j => (e j : ℝ) * (b : ℝ)⁻¹ ^ n j := by
  have hb0 : (0 : ℝ) < (b : ℝ)⁻¹ := by
    have : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
    positivity
  refine Summable.of_norm_bounded (g := fun j => (M : ℝ) * (2⁻¹) ^ j)
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _) (fun j => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hb0 _)]
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · have := he j; rw [← Int.cast_abs]; exact_mod_cast this
  · calc (b : ℝ)⁻¹ ^ n j ≤ (2⁻¹) ^ n j :=
          pow_le_pow_left₀ hb0.le (inv_base_le hb) _
      _ ≤ (2⁻¹) ^ j := pow_le_pow_of_le_one (by norm_num) (by norm_num) (hn.id_le j)

theorem tail_coef_le (hb : 2 ≤ b) {n : ℕ → ℕ} (hn : StrictMono n) (e : ℕ → ℤ) (M : ℕ)
    (he : ∀ j, |e j| ≤ M) (K : ℕ) :
    |∑' j, (e (j + K) : ℝ) * (b : ℝ)⁻¹ ^ n (j + K)| ≤ 2 * M * (b : ℝ)⁻¹ ^ n K := by
  have hb0 : (0 : ℝ) < (b : ℝ)⁻¹ := by
    have : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
    positivity
  have hs := (summable_nat_add_iff K).2 (summable_coef hb hn e M he)
  have hbound : ∀ j, ‖(e (j + K) : ℝ) * (b : ℝ)⁻¹ ^ n (j + K)‖
      ≤ (M : ℝ) * (b : ℝ)⁻¹ ^ n K * (2⁻¹) ^ j := by
    intro j
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hb0 _), mul_assoc]
    apply mul_le_mul _ _ (by positivity) (by positivity)
    · have := he (j + K); rw [← Int.cast_abs]; exact_mod_cast this
    · calc (b : ℝ)⁻¹ ^ n (j + K) ≤ (b : ℝ)⁻¹ ^ (n K + j) :=
            pow_le_pow_of_le_one hb0.le (by
              have := inv_base_le hb; linarith) (strictMono_add_le hn K j)
        _ = (b : ℝ)⁻¹ ^ n K * (b : ℝ)⁻¹ ^ j := pow_add _ _ _
        _ ≤ (b : ℝ)⁻¹ ^ n K * (2⁻¹) ^ j :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb0.le (inv_base_le hb) _)
              (by positivity)
  have hg : Summable fun j : ℕ => (M : ℝ) * (b : ℝ)⁻¹ ^ n K * (2⁻¹) ^ j :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  calc |∑' j, (e (j + K) : ℝ) * (b : ℝ)⁻¹ ^ n (j + K)|
      = ‖∑' j, (e (j + K) : ℝ) * (b : ℝ)⁻¹ ^ n (j + K)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' j, ‖(e (j + K) : ℝ) * (b : ℝ)⁻¹ ^ n (j + K)‖ :=
        norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbound hg)
    _ ≤ ∑' j : ℕ, (M : ℝ) * (b : ℝ)⁻¹ ^ n K * (2⁻¹) ^ j :=
        Summable.tsum_le_tsum hbound
          (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbound hg) hg
    _ = 2 * M * (b : ℝ)⁻¹ ^ n K := by rw [tsum_mul_left, tsum_geometric_inv_two]; ring

theorem base_pow_mul_inv_pow (hb : 2 ≤ b) {N k : ℕ} (h : k ≤ N) :
    (b : ℝ) ^ N * (b : ℝ)⁻¹ ^ k = ((b ^ (N - k) : ℕ) : ℝ) := by
  have hb0 : (b : ℝ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left, pow_add, mul_comm ((b : ℝ) ^ k), mul_assoc, ← mul_pow,
    mul_inv_cancel₀ hb0, one_pow, mul_one]
  push_cast; rfl

theorem two_pow_gt (g : ℕ) : (g : ℝ) < 2 ^ g := by exact_mod_cast Nat.lt_two_pow_self

theorem inv_pow_mul_lt (hb : 2 ≤ b) (g : ℕ) : (b : ℝ)⁻¹ ^ g * g < 1 := by
  have hb0 : (0 : ℝ) < (b : ℝ)⁻¹ := by
    have : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
    positivity
  have h1 : (b : ℝ)⁻¹ ^ g ≤ (2⁻¹) ^ g := pow_le_pow_left₀ hb0.le (inv_base_le hb) g
  have h3 : (2 : ℝ)⁻¹ ^ g * 2 ^ g = 1 := by rw [← mul_pow]; norm_num
  calc (b : ℝ)⁻¹ ^ g * g ≤ (2⁻¹) ^ g * g := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ < (2⁻¹) ^ g * 2 ^ g := mul_lt_mul_of_pos_left (two_pow_gt g) (by positivity)
    _ = 1 := h3

/-- If `C < g` then `C b^(-g) < 1`. -/
theorem const_mul_inv_pow_lt (hb : 2 ≤ b) {C : ℝ} {g : ℕ} (hC : C ≤ g) :
    C * (b : ℝ)⁻¹ ^ g < 1 := by
  have hb0 : (0 : ℝ) < (b : ℝ)⁻¹ := by
    have : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
    positivity
  calc C * (b : ℝ)⁻¹ ^ g ≤ g * (b : ℝ)⁻¹ ^ g :=
        mul_le_mul_of_nonneg_right hC (pow_pos hb0 _).le
    _ = (b : ℝ)⁻¹ ^ g * g := mul_comm _ _
    _ < 1 := inv_pow_mul_lt hb g

/-- Bounded nonzero integer coefficients at lacunary positions give an irrational number. -/
theorem irrational_of_bounded_coef (hb : 2 ≤ b) {n : ℕ → ℕ} (hn : IsLacunary n) (e : ℕ → ℤ)
    (he0 : ∀ j, e j ≠ 0) (M : ℕ) (he : ∀ j, |e j| ≤ M) :
    Irrational (∑' j, (e j : ℝ) * (b : ℝ)⁻¹ ^ n j) := by
  have hmono := hn.1
  have hbpos : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hb0 : (0 : ℝ) < (b : ℝ)⁻¹ := by positivity
  have hbinv := inv_base_le hb
  set f : ℕ → ℝ := fun j => (e j : ℝ) * (b : ℝ)⁻¹ ^ n j
  have hs : Summable f := summable_coef hb hmono e M he
  rw [irrational_iff_ne_rational]
  intro A B hB hAB
  obtain ⟨J', hJ'⟩ := eventually_big_gap hn (3 * M * B.natAbs + (2 * M + 1))
  set j := J'
  have g1 := hJ' j le_rfl
  have g2 := hJ' (j + 1) (by omega)
  set N := n j
  set N1 := n (j + 1)
  set N2 := n (j + 1 + 1)
  -- the decomposition `ξ = S + e_{j+1} b^{-N1} + T₂`
  have hsplit := (hs.sum_add_tsum_nat_add (j + 1)).symm
  have hs1 := (summable_nat_add_iff (j + 1)).2 hs
  have htail := hs1.tsum_eq_zero_add
  set T := ∑' i, f (i + (j + 1))
  set T2 := ∑' i, f (i + 1 + (j + 1))
  have hT2eq : T2 = ∑' i, (e (i + (j + 2)) : ℝ) * (b : ℝ)⁻¹ ^ n (i + (j + 2)) := by
    simp only [T2, f]
    congr 1; funext i; rw [show i + 1 + (j + 1) = i + (j + 2) by omega]
  have hT2 : |T2| ≤ 2 * M * (b : ℝ)⁻¹ ^ N2 := by
    rw [hT2eq]; exact tail_coef_le hb hmono e M he (j + 2)
  have hTe : T = f (0 + (j + 1)) + T2 := htail
  simp only [zero_add] at hTe
  have he1 : (1 : ℝ) ≤ |(e (j + 1) : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs (he0 (j + 1))
  have he1' : |(e (j + 1) : ℝ)| ≤ M := by rw [← Int.cast_abs]; exact_mod_cast he (j + 1)
  -- powers along the gaps
  have hpow2 : (b : ℝ)⁻¹ ^ N2 = (b : ℝ)⁻¹ ^ N1 * (b : ℝ)⁻¹ ^ (N2 - N1) := by
    rw [← pow_add]; congr 1; omega
  have hpow1 : (b : ℝ)⁻¹ ^ N1 = (b : ℝ)⁻¹ ^ N * (b : ℝ)⁻¹ ^ (N1 - N) := by
    rw [← pow_add]; congr 1; omega
  have hq2 : 2 * M * (b : ℝ)⁻¹ ^ (N2 - N1) < 1 :=
    const_mul_inv_pow_lt hb (by exact_mod_cast (by omega : 2 * M ≤ N2 - N1))
  have hq1 : 3 * M * B.natAbs * (b : ℝ)⁻¹ ^ (N1 - N) < 1 :=
    const_mul_inv_pow_lt hb (by exact_mod_cast (by omega : 3 * M * B.natAbs ≤ N1 - N))
  -- `T ≠ 0` and `|T| ≤ 3 M b^{-N1}`
  have hP1 : (0 : ℝ) < (b : ℝ)⁻¹ ^ N1 := pow_pos hb0 _
  have hfj : |f (j + 1)| = |(e (j + 1) : ℝ)| * (b : ℝ)⁻¹ ^ N1 := by
    simp only [f]; rw [abs_mul, abs_of_pos hP1]
  have hT2' : |T2| < (b : ℝ)⁻¹ ^ N1 := by
    rw [hpow2] at hT2
    calc |T2| ≤ 2 * M * ((b : ℝ)⁻¹ ^ N1 * (b : ℝ)⁻¹ ^ (N2 - N1)) := hT2
      _ = (b : ℝ)⁻¹ ^ N1 * (2 * M * (b : ℝ)⁻¹ ^ (N2 - N1)) := by ring
      _ < (b : ℝ)⁻¹ ^ N1 * 1 := mul_lt_mul_of_pos_left hq2 hP1
      _ = _ := mul_one _
  have hT0 : T ≠ 0 := by
    intro h0
    have : |f (j + 1)| = |T2| := by
      rw [hTe] at h0; rw [show f (j + 1) = -T2 by linarith, abs_neg]
    rw [hfj] at this
    have := mul_le_mul_of_nonneg_right he1 hP1.le
    linarith
  have hTle : |T| ≤ 3 * M * (b : ℝ)⁻¹ ^ N1 := by
    rw [hTe]
    refine (abs_add_le _ _).trans ?_
    rw [hfj]
    have hM1 : (1 : ℝ) ≤ M := he1.trans he1'
    have h5 : (b : ℝ)⁻¹ ^ N1 ≤ M * (b : ℝ)⁻¹ ^ N1 := by
      have := mul_le_mul_of_nonneg_right hM1 hP1.le; linarith
    have h6 := mul_le_mul_of_nonneg_right he1' hP1.le
    linarith
  -- the integer `B b^N T`
  obtain ⟨z, hz⟩ : ∃ z : ℤ, (b : ℝ) ^ N * ∑ i ∈ range (j + 1), f i = z := by
    refine ⟨∑ i ∈ range (j + 1), e i * ((b ^ (N - n i) : ℕ) : ℤ), ?_⟩
    rw [Finset.mul_sum]; push_cast
    refine Finset.sum_congr rfl fun i hi => ?_
    have hle : n i ≤ N := hmono.monotone (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
    have := base_pow_mul_inv_pow hb hle
    push_cast at this
    simp only [f]; rw [← this]; ring
  have hint : (B : ℝ) * (b : ℝ) ^ N * T = A * (b : ℝ) ^ N - B * z := by
    have hBx : (B : ℝ) * (∑' i, f i) = A := by
      simp only [f]; rw [hAB]; field_simp
    rw [← hz]
    have e' : T = (∑' i, f i) - ∑ i ∈ range (j + 1), f i := by rw [hsplit]; ring
    rw [e']; linear_combination (b : ℝ) ^ N * hBx
  set w : ℤ := A * b ^ N - B * z
  have hw : ((w : ℤ) : ℝ) = B * (b : ℝ) ^ N * T := by rw [hint]; push_cast [w]; ring
  have hw0 : w ≠ 0 := by
    intro h0
    have : (B : ℝ) * (b : ℝ) ^ N * T = 0 := by rw [← hw, h0]; simp
    rcases mul_eq_zero.1 this with h | h
    · rcases mul_eq_zero.1 h with h | h
      · exact hB (by exact_mod_cast h)
      · exact absurd h (by positivity)
    · exact hT0 h
  have habs : |(w : ℝ)| < 1 := by
    rw [hw, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (b : ℝ) ^ N)]
    have hB1 : |(B : ℝ)| = (B.natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
    rw [hB1]
    have hbN : (b : ℝ) ^ N * (b : ℝ)⁻¹ ^ N = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hbpos.ne', one_pow]
    have h1 : (b : ℝ) ^ N * |T| ≤ 3 * M * (b : ℝ)⁻¹ ^ (N1 - N) := by
      calc (b : ℝ) ^ N * |T| ≤ (b : ℝ) ^ N * (3 * M * (b : ℝ)⁻¹ ^ N1) :=
            mul_le_mul_of_nonneg_left hTle (by positivity)
        _ = 3 * M * (b : ℝ)⁻¹ ^ (N1 - N) * ((b : ℝ) ^ N * (b : ℝ)⁻¹ ^ N) := by
            rw [hpow1]; ring
        _ = _ := by rw [hbN, mul_one]
    have h0 : (0 : ℝ) ≤ (b : ℝ)⁻¹ ^ (N1 - N) := by positivity
    have hBn : (0 : ℝ) ≤ B.natAbs := by positivity
    calc (B.natAbs : ℝ) * (b : ℝ) ^ N * |T| = (B.natAbs : ℝ) * ((b : ℝ) ^ N * |T|) := by ring
      _ ≤ (B.natAbs : ℝ) * (3 * M * (b : ℝ)⁻¹ ^ (N1 - N)) :=
          mul_le_mul_of_nonneg_left h1 hBn
      _ = 3 * M * B.natAbs * (b : ℝ)⁻¹ ^ (N1 - N) := by ring
      _ < 1 := hq1
  have : (1 : ℝ) ≤ |(w : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hw0
  linarith

end base

/-- **Theorem D, irrationality.** For an integer base `b ≥ 2`, lacunary positions and
nonzero eventually periodic rational coefficients, `∑ d_j b^(-n_j)` is irrational. -/
theorem theoremD_irrational (b : ℕ) (hb : 2 ≤ b) {n : ℕ → ℕ} (hn : IsLacunary n)
    (d : ℕ → ℚ) (hd : ∀ j, d j ≠ 0)
    (hper : ∃ p, 0 < p ∧ ∃ J₀, ∀ j, J₀ ≤ j → d (j + p) = d j) :
    Irrational (∑' j, (d j : ℝ) * (b : ℝ)⁻¹ ^ n j) := by
  obtain ⟨p, hp, J₀, hJ₀⟩ := hper
  set L := J₀ + p
  have hrep : ∀ j, ∃ i < L, d j = d i := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      by_cases hj : j < L
      · exact ⟨j, hj, rfl⟩
      · obtain ⟨i, hi, hdi⟩ := ih (j - p) (by omega)
        refine ⟨i, hi, ?_⟩
        rw [← hdi, ← hJ₀ (j - p) (by omega), Nat.sub_add_cancel (by omega)]
  set D : ℕ := ∏ i ∈ range L, (d i).den
  have hD : 0 < D := Finset.prod_pos fun i _ => (d i).den_pos
  have hdvd : ∀ j, (d j).den ∣ D := by
    intro j
    obtain ⟨i, hi, hdi⟩ := hrep j
    rw [hdi]; exact Finset.dvd_prod_of_mem _ (Finset.mem_range.2 hi)
  set e : ℕ → ℤ := fun j => (d j).num * ((D / (d j).den : ℕ) : ℤ)
  have he : ∀ j, (e j : ℝ) = (D : ℝ) * d j := by
    intro j
    simp only [e]
    have hden : ((d j).den : ℝ) ≠ 0 := by exact_mod_cast (d j).den_pos.ne'
    rw [Int.cast_mul, Int.cast_natCast, Nat.cast_div (hdvd j) hden, Rat.cast_def]
    have : ((d j).den : ℝ) ≠ 0 := by exact_mod_cast (d j).den_pos.ne'
    field_simp
  have he0 : ∀ j, e j ≠ 0 := by
    intro j
    simp only [e]
    refine mul_ne_zero (Rat.num_ne_zero.2 (hd j)) ?_
    have : 0 < D / (d j).den := Nat.div_pos (Nat.le_of_dvd hD (hdvd j)) (d j).den_pos
    exact_mod_cast this.ne'
  set M : ℕ := ∑ i ∈ range L, (e i).natAbs
  have hM : ∀ j, |e j| ≤ M := by
    intro j
    obtain ⟨i, hi, hdi⟩ := hrep j
    have hei : e j = e i := by simp only [e, hdi]
    rw [hei, ← Int.natCast_natAbs]
    exact_mod_cast Finset.single_le_sum (f := fun i => (e i).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 hi)
  have h := irrational_of_bounded_coef hb hn e he0 M hM
  have heq : (∑' j, (e j : ℝ) * (b : ℝ)⁻¹ ^ n j)
      = ((D : ℚ) : ℝ) * ∑' j, (d j : ℝ) * (b : ℝ)⁻¹ ^ n j := by
    rw [← tsum_mul_left]
    congr 1; funext j; rw [he j]; push_cast; ring
  rw [heq] at h
  exact h.of_ratCast_mul

end BugeaudLacunaryIrrationality
