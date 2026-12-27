import Conjectures.ErdosHananiSignedCesaro.Framework
import Conjectures.ErdosHananiSignedCesaro.Cells
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The construction with power savings (§6)

The block `M + 1, …, 2 M` (with `M` a power of four) is cut into cells of length `G ≈ M ^ α`.  One
site is chosen in each cell, the cells are grouped `8 m` at a time, and in each group two sets of
cells with equal sums of step sizes give a nonzero block with total sum zero.
-/

namespace ErdosHananiSignedCesaro

open Filter Finset Topology Real MeasureTheory intervalIntegral Asymptotics

/-- The length of a cell, `⌊M ^ α⌋` for `M = 4 ^ m`. -/
noncomputable def cellLen (α : ℝ) (m : ℕ) : ℕ := ⌊((4 : ℝ) ^ m) ^ α⌋₊

/-- What the averaging argument provides for `M = 4 ^ m`: in every cell a site `u c` and a step
`q c`, such that the errors `‖q c (A - B (u c) / M)‖` have total at most `δ`. -/
structure Choice (α β : ℝ) (m : ℕ) (δ : ℝ) where
  A : ℝ
  B : ℝ
  u : ℕ → ℕ
  q : ℕ → ℕ
  A_mem : A ∈ Set.Icc (1 : ℝ) 2
  B_mem : B ∈ Set.Icc (2 : ℝ) 3
  u_div : ∀ c, u c / cellLen α m = c
  q_pos : ∀ c, 1 ≤ q c
  q_le : ∀ c, q c ≤ cellLen β m
  err_le : ∑ c ∈ range (4 ^ m / cellLen α m),
    dist1 (q c * (A - B * (u c : ℕ) / ((4 : ℝ) ^ m))) ≤ δ

/-- In each cell the smallest error is at most the bound obtained from the dyadic levels. -/
lemma exists_cell_min (Q G M cell J : ℕ) (hQ : 0 < Q) (hG : 0 < G) (s : ℕ → ℝ) (hs : ∀ j, 0 < s j)
    (hJ : 1 / (Q : ℝ) ≤ s J) (A B : ℝ) :
    ∃ v < G, ∃ q, 1 ≤ q ∧ q ≤ Q ∧ dist1 (q * (A - B * (cell * G + v : ℕ) / M))
      ≤ s 0 + ∑ j ∈ range J, s (j + 1) / ((G : ℝ) * Q * s j) ^ 2 * cellSum Q G M (s j) cell A B ^ 2 := by
  set f : ℕ × ℕ → ℝ := fun p => dist1 (p.2 * (A - B * (cell * G + p.1 : ℕ) / M)) with hf
  have hne : (range G ×ˢ Icc 1 Q).Nonempty :=
    ⟨(0, 1), mem_product.mpr ⟨mem_range.mpr hG, mem_Icc.mpr ⟨le_rfl, hQ⟩⟩⟩
  obtain ⟨p, hp, hmin⟩ := exists_min_image _ f hne
  obtain ⟨hp1, hp2⟩ := mem_product.mp hp
  rw [mem_range] at hp1
  rw [mem_Icc] at hp2
  refine ⟨p.1, hp1, p.2, hp2.1, hp2.2, ?_⟩
  change f p ≤ _
  set T := f p with hT
  have hQR : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hGR : (0 : ℝ) < G := by exact_mod_cast hG
  -- Dirichlet
  have hTQ : T ≤ 1 / Q := by
    set ξ : ℝ := A - B * (cell * G + 0 : ℕ) / M with hξ
    obtain ⟨j, k, hk0, hkQ, h⟩ := Real.exists_int_int_abs_mul_sub_le ξ hQ
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hk0.le
    have hk1 : 1 ≤ k := by exact_mod_cast hk0
    have hk2 : k ≤ Q := by exact_mod_cast hkQ
    refine (hmin (0, k) (mem_product.mpr ⟨mem_range.mpr hG, mem_Icc.mpr ⟨hk1, hk2⟩⟩)).trans ?_
    change dist1 ((k : ℝ) * ξ) ≤ _
    refine (round_le _ j).trans (le_trans ?_ (one_div_le_one_div_of_le hQR (le_add_of_nonneg_right zero_le_one)))
    exact_mod_cast h
  have hterm0 : ∀ j, 0 ≤ s (j + 1) / ((G : ℝ) * Q * s j) ^ 2 * cellSum Q G M (s j) cell A B ^ 2 :=
    fun j => mul_nonneg (div_nonneg (hs _).le (sq_nonneg _)) (sq_nonneg _)
  -- a level below `T` contributes the next level
  have hbig : ∀ j, s j < T →
      s (j + 1) / ((G : ℝ) * Q * s j) ^ 2 * cellSum Q G M (s j) cell A B ^ 2 = s (j + 1) := by
    intro j hj
    have hzero : ∀ v ∈ range G,
        ctri Q (s j) (A - B * (cell * G + v : ℕ) / M) = -((Q : ℝ) * s j) := by
      intro v hv
      have h1 : ∀ q ∈ Icc 1 Q,
          tri (s j) (q * (A - B * (cell * G + v : ℕ) / M)) - s j = - s j := by
        intro q hq
        have h2 : T ≤ dist1 (q * (A - B * (cell * G + v : ℕ) / M)) :=
          hmin (v, q) (mem_product.mpr ⟨hv, hq⟩)
        have h3 : 1 ≤ dist1 (q * (A - B * (cell * G + v : ℕ) / M)) / s j :=
          (one_le_div (hs j)).mpr (hj.le.trans h2)
        rw [tri, max_eq_left (by linarith), zero_sub]
      rw [ctri, sum_congr rfl h1, sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
        mul_neg]
    have hcs : cellSum Q G M (s j) cell A B = -((G : ℝ) * Q * s j) := by
      rw [cellSum, sum_congr rfl hzero, sum_const, card_range, nsmul_eq_mul]
      ring
    have : (G : ℝ) * Q * s j ≠ 0 := (mul_pos (mul_pos hGR hQR) (hs j)).ne'
    rw [hcs, neg_sq, div_mul_cancel₀ _ (pow_ne_zero 2 this)]
  by_cases h0 : T ≤ s 0
  · exact h0.trans (le_add_of_nonneg_right (sum_nonneg fun j _ => hterm0 j))
  have hex : ∃ j, T ≤ s j := ⟨J, hTQ.trans hJ⟩
  set j := Nat.find hex with hj
  have hj1 : T ≤ s j := Nat.find_spec hex
  have hj0 : j ≠ 0 := fun h => h0 (h ▸ hj1)
  have hjJ : j ≤ J := Nat.find_min' hex (hTQ.trans hJ)
  have hprev : s (j - 1) < T := not_le.mp (Nat.find_min hex (show j - 1 < j by omega))
  have hle := single_le_sum (fun i _ => hterm0 i) (mem_range.mpr (show j - 1 < J by omega))
  rw [hbig _ hprev, show j - 1 + 1 = j by omega] at hle
  have := (hs 0).le
  linarith

/-- **The averaging argument.** -/
lemma exists_choice (α β : ℝ) (hα : 0 < α) (hβ : max (1 - 2 * α) (2 * (1 - α) / 3) < β)
    (hβ' : β < 1 - α) :
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧ ∀ᶠ m in atTop, Nonempty (Choice α β m (δ m)) := by
  have hα1 : α < 1 := by
    have h1 := (le_max_right (1 - 2 * α) (2 * (1 - α) / 3)).trans_lt hβ
    linarith
  have hβ0 : 0 < β := by
    have h1 := (le_max_right (1 - 2 * α) (2 * (1 - α) / 3)).trans_lt hβ
    linarith
  have hβ1 : β < 1 := by linarith
  set η : ℝ := min (2 * α + β - 1) (2 * α + 3 * β - 2) with hη
  have hη0 : 0 < η := by
    have h1 := (le_max_left (1 - 2 * α) (2 * (1 - α) / 3)).trans_lt hβ
    have h2 := (le_max_right (1 - 2 * α) (2 * (1 - α) / 3)).trans_lt hβ
    exact lt_min (by linarith) (by linarith)
  set K : ℕ := max 4 ⌈32 / η⌉₊ with hK
  have hK4 : 4 ≤ K := le_max_left _ _
  have hKη : 16 / (K : ℝ) ≤ η / 2 := by
    have h1 : 32 / η ≤ K := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 4 ⌈32 / η⌉₊)
    rw [div_le_iff₀ hη0] at h1
    have h2 : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
    rw [div_le_iff₀ h2]
    linarith
  obtain ⟨C, hC, hint⟩ := integral_cellSum_le K hK4
  set r : ℝ := (4 : ℝ) ^ (-(η / 2)) with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  set δ : ℕ → ℝ := fun m => (1 / 4) ^ m + 768 * C * (m * r ^ m) with hδ
  refine ⟨δ, ?_, ?_⟩
  · have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ 1 / 4 by norm_num)
      (by norm_num)
    have h2 := (tendsto_self_mul_const_pow_of_lt_one hr0 hr1).const_mul (768 * C)
    have h3 := h1.add h2
    rwa [mul_zero, add_zero] at h3
  -- `G` and `Q` are large
  have hbig : ∀ e : ℝ, 0 < e → ∀ᶠ m : ℕ in atTop, (2 : ℝ) ≤ ((4 : ℝ) ^ m) ^ e := by
    intro e he
    exact ((tendsto_rpow_atTop he).comp
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 4))).eventually_ge_atTop 2
  filter_upwards [hbig α hα, hbig β hβ0] with m hGm hQm
  set M : ℕ := 4 ^ m with hM
  have hMR : (M : ℝ) = (4 : ℝ) ^ m := by rw [hM]; push_cast; rfl
  have hM0 : (0 : ℝ) < M := by rw [hMR]; positivity
  have hM1 : (1 : ℝ) ≤ M := by rw [hMR]; exact one_le_pow₀ (by norm_num)
  set G : ℕ := cellLen α m with hG
  set Q : ℕ := cellLen β m with hQ
  have hGfloor : G = ⌊(M : ℝ) ^ α⌋₊ := by rw [hG, cellLen, hMR]
  have hQfloor : Q = ⌊(M : ℝ) ^ β⌋₊ := by rw [hQ, cellLen, hMR]
  rw [← hMR] at hGm hQm
  have hG2 : 2 ≤ G := by rw [hGfloor]; exact Nat.le_floor (by exact_mod_cast hGm)
  have hQ2 : 2 ≤ Q := by rw [hQfloor]; exact Nat.le_floor (by exact_mod_cast hQm)
  have hGR : (0 : ℝ) < G := by exact_mod_cast (show 0 < G by omega)
  have hQR : (0 : ℝ) < Q := by exact_mod_cast (show 0 < Q by omega)
  have hhalf : ∀ (n : ℕ) (x : ℝ), n = ⌊x⌋₊ → 2 ≤ n → x / 2 ≤ n := by
    intro n x h h2
    have h3 : x < n + 1 := by rw [h]; exact Nat.lt_floor_add_one x
    have h4 : (2 : ℝ) ≤ n := by exact_mod_cast h2
    linarith
  have hGlow := hhalf G _ hGfloor hG2
  have hQlow := hhalf Q _ hQfloor hQ2
  have hQM : (Q : ℝ) ≤ M := by
    rw [hQfloor]
    refine (Nat.floor_le (by positivity)).trans ?_
    have := rpow_le_rpow_of_exponent_le hM1 hβ1.le
    rwa [rpow_one] at this
  -- the dyadic levels
  set s : ℕ → ℝ := fun j => 2 ^ j / (M : ℝ) ^ 3 with hs
  have hs0 : ∀ j, 0 < s j := fun j => by simp only [hs]; positivity
  have hsucc : ∀ j, s (j + 1) = 2 * s j := fun j => by simp only [hs, pow_succ]; ring
  have hex : ∃ j, 1 / (Q : ℝ) ≤ s j := by
    refine ⟨6 * m, ?_⟩
    have : s (6 * m) = 1 := by
      simp only [hs]
      rw [div_eq_one_iff_eq (by positivity), hMR, ← pow_mul, show (4 : ℝ) = 2 ^ 2 by norm_num,
        ← pow_mul]
      congr 1; ring
    rw [this, div_le_one hQR]
    exact_mod_cast (show 1 ≤ Q by omega)
  set J := Nat.find hex with hJ
  have hJ1 : 1 / (Q : ℝ) ≤ s J := Nat.find_spec hex
  have hJm : J ≤ 6 * m := by
    refine Nat.find_min' hex ?_
    have : s (6 * m) = 1 := by
      simp only [hs]
      rw [div_eq_one_iff_eq (by positivity), hMR, ← pow_mul, show (4 : ℝ) = 2 ^ 2 by norm_num,
        ← pow_mul]
      congr 1; ring
    rw [this, div_le_one hQR]
    exact_mod_cast (show 1 ≤ Q by omega)
  set H := M / G with hH
  have hHR : (H : ℝ) ≤ M / G := Nat.cast_div_le
  set wt : ℕ → ℝ := fun j => s (j + 1) / ((G : ℝ) * Q * s j) ^ 2 with hwt
  have hwt0 : ∀ j, 0 ≤ wt j := fun j => div_nonneg (hs0 _).le (sq_nonneg _)
  set Φ : ℝ × ℝ → ℝ := fun p => ∑ c ∈ range H, ∑ j ∈ range J,
    wt j * cellSum Q G M (s j) c p.1 p.2 ^ 2 with hΦ
  have hΦc : Continuous Φ :=
    continuous_finsetSum _ fun c _ => continuous_finsetSum _ fun j _ =>
      continuous_const.mul ((continuous_cellSum Q G M (s j) c).pow 2)
  obtain ⟨p, hp, hmin⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMinOn
    (show (Set.Icc (1 : ℝ) 2 ×ˢ Set.Icc (2 : ℝ) 3).Nonempty from
      ⟨(1, 2), Set.mk_mem_prod (Set.left_mem_Icc.mpr (by norm_num))
        (Set.left_mem_Icc.mpr (by norm_num))⟩) hΦc.continuousOn
  -- the average of `Φ`
  have hsq : ∀ c j, Continuous fun B => ∫ A in (1 : ℝ)..2, cellSum Q G M (s j) c A B ^ 2 := by
    intro c j
    refine continuous_parametric_intervalIntegral_of_continuous' ?_ 1 2
    exact ((continuous_cellSum Q G M (s j) c).comp continuous_swap).pow 2
  have hAc : ∀ c j B, Continuous fun A => cellSum Q G M (s j) c A B ^ 2 := fun c j B =>
    ((continuous_cellSum Q G M (s j) c).comp (continuous_id.prodMk continuous_const)).pow 2
  have hinner : ∀ B, ∫ A in (1 : ℝ)..2, Φ (A, B)
      = ∑ c ∈ range H, ∑ j ∈ range J, wt j * ∫ A in (1 : ℝ)..2, cellSum Q G M (s j) c A B ^ 2 := by
    intro B
    simp only [hΦ]
    rw [integral_finsetSum fun c _ => by
      refine Continuous.intervalIntegrable ?_ _ _
      exact continuous_finsetSum _ fun j _ => continuous_const.mul (hAc c j B)]
    refine sum_congr rfl fun c _ => ?_
    have hi : ∀ j ∈ range J, IntervalIntegrable
        (fun A => wt j * cellSum Q G M (s j) c A B ^ 2) volume 1 2 :=
      fun j _ => (continuous_const.mul (hAc c j B)).intervalIntegrable _ _
    rw [integral_finsetSum hi]
    exact sum_congr rfl fun j _ => intervalIntegral.integral_const_mul _ _
  have houter : ∫ B in (2 : ℝ)..3, ∫ A in (1 : ℝ)..2, Φ (A, B)
      = ∑ c ∈ range H, ∑ j ∈ range J, wt j *
          ∫ B in (2 : ℝ)..3, ∫ A in (1 : ℝ)..2, cellSum Q G M (s j) c A B ^ 2 := by
    simp only [hinner]
    rw [integral_finsetSum fun c _ => by
      refine Continuous.intervalIntegrable ?_ _ _
      exact continuous_finsetSum _ fun j _ => continuous_const.mul (hsq c j)]
    refine sum_congr rfl fun c _ => ?_
    have hi : ∀ j ∈ range J, IntervalIntegrable
        (fun B => wt j * ∫ A in (1 : ℝ)..2, cellSum Q G M (s j) c A B ^ 2) volume 2 3 :=
      fun j _ => (continuous_const.mul (hsq c j)).intervalIntegrable _ _
    rw [integral_finsetSum hi]
    exact sum_congr rfl fun j _ => intervalIntegral.integral_const_mul _ _
  have hΦp : Φ p ≤ ∫ B in (2 : ℝ)..3, ∫ A in (1 : ℝ)..2, Φ (A, B) := by
    have hi : ∀ B, IntervalIntegrable (fun A => Φ (A, B)) volume 1 2 := fun B =>
      (hΦc.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
    have h1 : ∀ B ∈ Set.Icc (2 : ℝ) 3, Φ p ≤ ∫ A in (1 : ℝ)..2, Φ (A, B) := by
      intro B hB
      have h2 := integral_mono_on (μ := volume) (a := (1 : ℝ)) (b := 2) (by norm_num)
        intervalIntegrable_const (hi B)
        (f := fun _ => Φ p) fun A hA => hmin (Set.mk_mem_prod hA hB)
      rw [intervalIntegral.integral_const] at h2
      norm_num at h2
      exact h2
    have hco : Continuous fun B => ∫ A in (1 : ℝ)..2, Φ (A, B) := by
      refine continuous_parametric_intervalIntegral_of_continuous' ?_ 1 2
      exact hΦc.comp continuous_swap
    have h2 := integral_mono_on (μ := volume) (a := (2 : ℝ)) (b := 3) (by norm_num)
      intervalIntegrable_const (hco.intervalIntegrable _ _) (f := fun _ => Φ p) h1
    rw [intervalIntegral.integral_const] at h2
    norm_num at h2
    exact h2
  -- the bound for each cell and level
  set V : ℝ := 2 * C * (M : ℝ) ^ (16 / (K : ℝ)) * (1 / (G * Q) + M / (G * (Q : ℝ) ^ 3)) with hV
  have hV0 : 0 ≤ V := by positivity
  have hcell : ∀ c, ∀ j ∈ range J,
      wt j * ∫ B in (2 : ℝ)..3, ∫ A in (1 : ℝ)..2, cellSum Q G M (s j) c A B ^ 2 ≤ V := by
    intro c j hj
    have hsQ : s j < 1 / Q := not_le.mp (Nat.find_min hex (mem_range.mp hj))
    have hsj := hs0 j
    have hQ2R : (2 : ℝ) ≤ Q := by exact_mod_cast hQ2
    have hs2 : s j ≤ 1 / 2 := hsQ.le.trans (one_div_le_one_div_of_le two_pos hQ2R)
    have hs1 : s j ≤ 1 := hs2.trans (by norm_num)
    have hX1 : 1 ≤ (Q : ℝ) / s j := (one_le_div hsj).mpr (hs1.trans (by linarith))
    have hsM : 1 / (M : ℝ) ^ 3 ≤ s j := by
      simp only [hs]
      exact div_le_div_of_nonneg_right (one_le_pow₀ (by norm_num)) (by positivity)
    have hXM : (Q : ℝ) / s j ≤ (M : ℝ) ^ (4 : ℕ) := by
      rw [div_le_iff₀ hsj]
      have h1 := mul_le_mul_of_nonneg_left hsM (show (0 : ℝ) ≤ (M : ℝ) ^ (4 : ℕ) by positivity)
      have h2 : (M : ℝ) ^ (4 : ℕ) * (1 / (M : ℝ) ^ 3) = M := by field_simp
      linarith
    have hXe : ((Q : ℝ) / s j) ^ (4 / (K : ℝ)) ≤ (M : ℝ) ^ (16 / (K : ℝ)) := by
      refine (rpow_le_rpow (by positivity) hXM (by positivity)).trans_eq ?_
      rw [← rpow_natCast, ← rpow_mul hM0.le]
      congr 1; push_cast; ring
    have h := hint Q G M c (s j) hsj hs2 (by positivity) hX1
    have h' : ∫ B in (2 : ℝ)..3, ∫ A in (1 : ℝ)..2, cellSum Q G M (s j) c A B ^ 2
        ≤ G * (C * s j ^ 2 * (M : ℝ) ^ (16 / (K : ℝ)) * ((Q : ℝ) / s j + M)) := by
      refine h.trans (mul_le_mul_of_nonneg_left ?_ hGR.le)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hXe (by positivity))
        (by positivity)
    refine (mul_le_mul_of_nonneg_left h' (hwt0 j)).trans ?_
    have e : wt j * (G * (C * s j ^ 2 * (M : ℝ) ^ (16 / (K : ℝ)) * ((Q : ℝ) / s j + M)))
        = 2 * C * (M : ℝ) ^ (16 / (K : ℝ)) * (1 / (G * Q) + M * s j / (G * (Q : ℝ) ^ 2)) := by
      simp only [hwt, hsucc]
      field_simp
    rw [e, hV]
    refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by positivity)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : s j * Q ≤ 1 := by
      have := mul_le_mul_of_nonneg_right hsQ.le hQR.le
      rwa [one_div_mul_cancel hQR.ne'] at this
    have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ M * G * (Q : ℝ) ^ 2 by positivity)
    linear_combination h2
  have havg : Φ p ≤ 768 * C * (m * r ^ m) := by
    refine hΦp.trans (houter.trans_le ?_)
    refine (sum_le_sum fun c _ => sum_le_sum (hcell c)).trans ?_
    rw [sum_const, sum_const, card_range, card_range, nsmul_eq_mul, nsmul_eq_mul]
    have hJR : (J : ℝ) ≤ 6 * m := by exact_mod_cast hJm
    refine (mul_le_mul hHR (mul_le_mul_of_nonneg_right hJR hV0) (by positivity)
      (by positivity)).trans ?_
    -- the two negative exponents
    have hpow : ∀ x y : ℝ, ∀ a b : ℕ, (M : ℝ) ^ x / 2 ≤ G → (M : ℝ) ^ y / 2 ≤ Q →
        x = α → y = β → (M : ℝ) ^ a / ((G : ℝ) ^ 2 * (Q : ℝ) ^ b)
          ≤ 2 ^ (2 + b) * (M : ℝ) ^ ((a : ℝ) - 2 * α - b * β) := by
      intro x y a b h1 h2 hx hy
      subst x y
      have h3 : ((M : ℝ) ^ α / 2) ^ 2 * ((M : ℝ) ^ β / 2) ^ b ≤ (G : ℝ) ^ 2 * (Q : ℝ) ^ b :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) h1 2) (pow_le_pow_left₀ (by positivity) h2 b)
          (by positivity) (by positivity)
      refine (div_le_div_of_nonneg_left (by positivity) (by positivity) h3).trans_eq ?_
      have e1 : (M : ℝ) ^ ((a : ℝ) - 2 * α - b * β)
          = (M : ℝ) ^ a / (((M : ℝ) ^ α) ^ 2 * ((M : ℝ) ^ β) ^ b) := by
        rw [rpow_sub hM0, rpow_sub hM0, rpow_natCast, show 2 * α = α * (2 : ℕ) by push_cast; ring,
          show (b : ℝ) * β = β * b by ring, rpow_mul_natCast hM0.le, rpow_mul_natCast hM0.le,
          div_div]
      rw [e1, div_pow, div_pow, pow_add]
      field_simp
    have hA := hpow α β 1 1 hGlow hQlow rfl rfl
    have hB := hpow α β 2 3 hGlow hQlow rfl rfl
    have hExp : ∀ e : ℝ, e ≤ -η → (M : ℝ) ^ e ≤ (M : ℝ) ^ (-η) := fun e he =>
      rpow_le_rpow_of_exponent_le hM1 he
    have hA' : (M : ℝ) / ((G : ℝ) ^ 2 * Q) ≤ 32 * (M : ℝ) ^ (-η) := by
      rw [pow_one, pow_one] at hA
      refine hA.trans (mul_le_mul (by norm_num) (hExp _ ?_) (by positivity) (by norm_num))
      have := min_le_left (2 * α + β - 1) (2 * α + 3 * β - 2)
      rw [← hη] at this
      push_cast; linarith
    have hB' : (M : ℝ) ^ 2 / ((G : ℝ) ^ 2 * (Q : ℝ) ^ 3) ≤ 32 * (M : ℝ) ^ (-η) := by
      refine hB.trans (mul_le_mul (by norm_num) (hExp _ ?_) (by positivity) (by norm_num))
      have := min_le_right (2 * α + β - 1) (2 * α + 3 * β - 2)
      rw [← hη] at this
      push_cast; linarith
    have e2 : (M : ℝ) / G * (6 * m * V)
        = 12 * C * m * (M : ℝ) ^ (16 / (K : ℝ))
          * ((M : ℝ) / ((G : ℝ) ^ 2 * Q) + (M : ℝ) ^ 2 / ((G : ℝ) ^ 2 * (Q : ℝ) ^ 3)) := by
      rw [hV]; field_simp; ring
    rw [e2]
    have h4 : (M : ℝ) ^ (16 / (K : ℝ)) * (M : ℝ) ^ (-η) ≤ r ^ m := by
      rw [← rpow_add hM0]
      refine (rpow_le_rpow_of_exponent_le hM1 (show _ ≤ -(η / 2) by linarith)).trans_eq ?_
      rw [hMR, hr, ← rpow_natCast, ← rpow_natCast, ← rpow_mul (by norm_num),
        ← rpow_mul (by norm_num), mul_comm]
    refine (mul_le_mul_of_nonneg_left (add_le_add hA' hB') (by positivity)).trans ?_
    have h5 := mul_le_mul_of_nonneg_left h4 (show (0 : ℝ) ≤ 768 * C * m by positivity)
    linear_combination h5
  -- the minimisers
  have hmins := fun c => exists_cell_min Q G M c J (by omega) (by omega) s hs0 hJ1 p.1 p.2
  choose v hv q hq1 hq2 hq using hmins
  have hp' := Set.mem_prod.mp hp
  refine ⟨⟨p.1, p.2, fun c => c * G + v c, q, hp'.1, hp'.2, fun c => ?_, hq1, hq2, ?_⟩⟩
  · rw [← hG, Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (hv c), Nat.add_zero]
  rw [← hG, ← hM, ← hH, ← hMR]
  refine (sum_le_sum fun c _ => hq c).trans ?_
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
  refine add_le_add ?_ havg
  have h1 : (H : ℝ) ≤ M := by exact_mod_cast Nat.div_le_self M G
  have h2 : s 0 = 1 / (M : ℝ) ^ 3 := by simp [hs]
  rw [h2]
  refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans ?_
  have h3 : (M : ℝ) * (1 / (M : ℝ) ^ 3) = 1 / (M : ℝ) ^ 2 := by field_simp
  rw [h3, hMR, div_pow, one_pow]
  refine one_div_le_one_div_of_le (by positivity) ?_
  exact le_self_pow₀ (one_le_pow₀ (by norm_num)) two_ne_zero

/-! ### Returning to zero inside a block -/

/-- Among `t` step sizes at most `Q`, with `2 ^ t > t Q + 1`, a nonzero signed selection sums to
zero. -/
lemma exists_balanced (t Q : ℕ) (hlt : t * Q + 1 < 2 ^ t) (q : ℕ → ℕ) (hq : ∀ l < t, q l ≤ Q) :
    ∃ w : ℕ → ℤ, (∀ l, |w l| ≤ 1) ∧ (∀ l, t ≤ l → w l = 0) ∧ ∑ l ∈ range t, w l * q l = 0 ∧
      ∃ l < t, w l ≠ 0 := by
  have hcard : #(range (t * Q + 1)) < #((range t).powerset) := by
    rwa [card_range, card_powerset, card_range]
  have hmaps : Set.MapsTo (fun S => ∑ l ∈ S, q l) ((range t).powerset : Set (Finset ℕ))
      (range (t * Q + 1)) := by
    intro S hS
    rw [mem_coe, mem_powerset] at hS
    rw [mem_coe, mem_range, Nat.lt_succ_iff]
    refine (sum_le_sum_of_subset hS).trans ((sum_le_sum (g := fun _ => Q) fun l hl =>
      hq l (mem_range.mp hl)).trans_eq ?_)
    rw [sum_const, card_range, smul_eq_mul]
  obtain ⟨S, hS, T, hT, hne, heq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  rw [mem_powerset] at hS hT
  set w : ℕ → ℤ := fun l => (if l ∈ S then 1 else 0) - (if l ∈ T then 1 else 0) with hw
  refine ⟨w, fun l => ?_, fun l hl => ?_, ?_, ?_⟩
  · simp only [hw]; split_ifs <;> simp
  · have h1 : l ∉ S := fun h => by have := mem_range.mp (hS h); omega
    have h2 : l ∉ T := fun h => by have := mem_range.mp (hT h); omega
    simp [hw, h1, h2]
  · have key : ∀ U ⊆ range t, ∑ l ∈ range t, (if l ∈ U then (1 : ℤ) else 0) * q l
        = ((∑ l ∈ U, q l : ℕ) : ℤ) := by
      intro U hU
      simp only [ite_mul, one_mul, zero_mul]
      rw [sum_ite_mem, inter_eq_right.mpr hU, Nat.cast_sum]
    simp only [hw, sub_mul, sum_sub_distrib]
    rw [key S hS, key T hT, heq, sub_self]
  · by_contra h
    push Not at h
    refine hne (Finset.ext fun l => ?_)
    by_cases hl : l < t
    · have h1 := h l hl
      simp only [hw] at h1
      by_cases ha : l ∈ S <;> by_cases hb : l ∈ T <;> simp [ha, hb] at h1 ⊢
    · exact iff_of_false (fun h => hl (mem_range.mp (hS h))) fun h => hl (mem_range.mp (hT h))

/-- A function supported on one site `u c` in every cell, summed over the first `n` cells. -/
lemma sum_cells {R : Type*} [AddCommMonoid R] {G : ℕ} (hG : 0 < G) (u : ℕ → ℕ)
    (hu : ∀ c, u c / G = c) (f : ℕ → R) (n : ℕ) :
    ∑ i ∈ range (n * G), (if i = u (i / G) then f (i / G) else 0) = ∑ c ∈ range n, f c := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hdm := Nat.div_add_mod (u n) G
    have hmod := Nat.mod_lt (u n) hG
    rw [hu n] at hdm
    have h1 : n * G ≤ u n := by rw [Nat.mul_comm]; omega
    have h2 : u n < n * G + G := by rw [Nat.mul_comm]; omega
    rw [sum_range_succ, ← ih, Nat.succ_mul, sum_range_add]
    congr 1
    have hdiv : ∀ x < G, (n * G + x) / G = n := fun x hx => by
      rw [Nat.mul_comm, Nat.mul_add_div hG, Nat.div_eq_of_lt hx, Nat.add_zero]
    rw [sum_eq_single (u n - n * G)]
    · have e : n * G + (u n - n * G) = u n := by omega
      rw [e, hu n, ite_eq_left rfl]
    · intro x hx hne
      rw [mem_range] at hx
      rw [hdiv x hx]
      exact ite_eq_right fun h => hne (by omega)
    · exact fun h => absurd (mem_range.mpr (by omega)) h

/-- **One block.**  Signed entries `v`, supported on the chosen sites, with group sums zero, whose
sums of partial sums stay bounded. -/
lemma exists_block {G t Q : ℕ} (M : ℕ) (hG : 0 < G) (ht : 0 < t)
    (hlt : t * Q + 1 < 2 ^ t) (u q : ℕ → ℕ) (hu : ∀ c, u c / G = c)
    (hq : ∀ c, q c ≤ Q) :
    ∃ w : ℕ → ℤ, (∀ c, |w c| ≤ 1) ∧ (∀ c, M / G / t * t ≤ c → w c = 0) ∧
      (∀ g < M / G / t, ∃ l < t, w (g * t + l) ≠ 0) ∧
      (∑ i ∈ range M, (if i = u (i / G) then 2 * (q (i / G) : ℤ) * w (i / G) else 0) = 0) ∧
      ∀ L ≤ M, |∑ m ∈ range L, ∑ i ∈ range (m + 1),
          (if i = u (i / G) then 2 * (q (i / G) : ℤ) * w (i / G) else 0)|
        ≤ 4 * (t : ℤ) ^ 2 * G * Q := by
  set gt := M / G / t with hgt
  set T := t * G with hT
  have hT0 : 0 < T := Nat.mul_pos ht hG
  have hbal : ∀ g, ∃ w : ℕ → ℤ, (∀ l, |w l| ≤ 1) ∧ (∀ l, t ≤ l → w l = 0) ∧
      ∑ l ∈ range t, w l * q (g * t + l) = 0 ∧ ∃ l < t, w l ≠ 0 :=
    fun g => exists_balanced t Q hlt (fun l => q (g * t + l)) fun l _ => hq _
  choose wg hwg1 _ hwg0 hwgne using hbal
  set w0 : ℕ → ℤ := fun c => if c / t < gt then wg (c / t) (c % t) else 0 with hw0
  have hw0g : ∀ g l, l < t → w0 (g * t + l) = if g < gt then wg g l else 0 := by
    intro g l hl
    have h1 : (g * t + l) / t = g := by
      rw [Nat.mul_comm, Nat.mul_add_div ht, Nat.div_eq_of_lt hl, Nat.add_zero]
    have h2 : (g * t + l) % t = l := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hl]
    simp only [hw0, h1, h2]
  -- the sum of partial sums of group `g` for the unsigned pattern
  set v : (ℕ → ℤ) → ℕ → ℤ := fun w i =>
    if i = u (i / G) then 2 * (q (i / G) : ℤ) * w (i / G) else 0 with hv
  set κ : ℕ → ℤ := fun g => ∑ m ∈ Ico (g * T) ((g + 1) * T), ∑ i ∈ Ico (g * T) (m + 1), v w0 i
    with hκ
  set acc : ℕ → ℤ := fun g => Nat.rec 0 (fun g a => a + (if 0 ≤ a * κ g then -1 else 1) * κ g) g
    with hacc
  set σ : ℕ → ℤ := fun g => if 0 ≤ acc g * κ g then -1 else 1 with hσ
  have hacc0 : acc 0 = 0 := rfl
  have haccs : ∀ g, acc (g + 1) = acc g + σ g * κ g := fun g => rfl
  have hσ1 : ∀ g, |σ g| = 1 := fun g => by simp only [hσ]; split_ifs <;> rfl
  set w : ℕ → ℤ := fun c => σ (c / t) * w0 c with hw
  have hwabs : ∀ c, |w c| ≤ 1 := by
    intro c
    simp only [hw, abs_mul, hσ1, one_mul, hw0]
    split_ifs
    · exact hwg1 _ _
    · simp
  have hwtail : ∀ c, gt * t ≤ c → w c = 0 := by
    intro c hc
    have : ¬ c / t < gt := not_lt.mpr ((Nat.le_div_iff_mul_le ht).mpr hc)
    simp only [hw, hw0, ite_eq_right this, mul_zero]
  have hblock : ∀ g c, c ∈ Ico (g * t) ((g + 1) * t) → c / t = g := by
    intro g c hc
    rw [mem_Ico] at hc
    exact Nat.div_eq_of_lt_le hc.1 hc.2
  -- group boundaries
  have hbound : ∀ g, ∑ i ∈ range (g * T), v w i = 0 := by
    intro g
    have hcells : ∑ i ∈ range (g * T), v w i = ∑ c ∈ range (g * t), 2 * (q c : ℤ) * w c := by
      rw [hT, ← Nat.mul_assoc]
      exact sum_cells hG u hu (fun c => 2 * (q c : ℤ) * w c) (g * t)
    rw [hcells]
    induction g with
    | zero => simp
    | succ g ih =>
      have h1 : ∑ c ∈ range (g * t), 2 * (q c : ℤ) * w c = 0 := by
        refine ih ?_
        rw [hT, ← Nat.mul_assoc]
        exact sum_cells hG u hu (fun c => 2 * (q c : ℤ) * w c) (g * t)
      rw [Nat.succ_mul, sum_range_add, h1, zero_add]
      have h2 : ∀ l ∈ range t, 2 * (q (g * t + l) : ℤ) * w (g * t + l)
          = (2 * σ g * if g < gt then 1 else 0) * (wg g l * q (g * t + l)) := by
        intro l hl
        rw [mem_range] at hl
        have h3 : (g * t + l) / t = g := hblock g _ (by
          rw [mem_Ico, Nat.succ_mul]; omega)
        simp only [hw, h3, hw0g g l hl]
        split_ifs <;> ring
      rw [sum_congr rfl h2, ← mul_sum, hwg0, mul_zero]
  have hIco : ∀ g n, g * T ≤ n → ∑ i ∈ range n, v w i = ∑ i ∈ Ico (g * T) n, v w i := by
    intro g n h
    rw [← sum_range_add_sum_Ico _ h, hbound, zero_add]
  -- inside group `g` the signs are those of the unsigned pattern times `σ g`
  have hsign : ∀ g i, i ∈ Ico (g * T) ((g + 1) * T) → v w i = σ g * v w0 i := by
    intro g i hi
    rw [mem_Ico] at hi
    have h1 : i / G / t = g := by
      rw [Nat.div_div_eq_div_mul, Nat.mul_comm G, ← hT]
      exact Nat.div_eq_of_lt_le hi.1 hi.2
    simp only [hv, hw, h1]
    split_ifs <;> ring
  have hgroup : ∀ g n, n ≤ (g + 1) * T → |∑ i ∈ Ico (g * T) n, v w i| ≤ 2 * (t : ℤ) * Q := by
    intro g n hn
    have hsub : Ico (g * T) n ⊆ Ico (g * T) ((g + 1) * T) := Ico_subset_Ico_right hn
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum_of_subset_of_nonneg hsub
      fun _ _ _ => abs_nonneg _).trans ?_)
    have habs : ∀ i, |v w i| = if i = u (i / G) then 2 * (q (i / G) : ℤ) * |w (i / G)| else 0 := by
      intro i
      simp only [hv]
      split_ifs
      · rw [abs_mul, abs_of_nonneg (show (0 : ℤ) ≤ 2 * (q (i / G) : ℤ) by positivity)]
      · exact abs_zero
    have hcells : ∀ k, ∑ i ∈ range (k * T), |v w i| = ∑ c ∈ range (k * t), 2 * (q c : ℤ) * |w c| := by
      intro k
      simp only [habs]
      rw [hT, ← Nat.mul_assoc]
      exact sum_cells hG u hu (fun c => 2 * (q c : ℤ) * |w c|) (k * t)
    rw [sum_Ico_eq_sub _ (Nat.mul_le_mul_right _ g.le_succ), hcells, hcells,
      ← sum_Ico_eq_sub _ (Nat.mul_le_mul_right _ g.le_succ)]
    refine (sum_le_sum (g := fun _ => 2 * (Q : ℤ)) fun c _ => ?_).trans_eq ?_
    · have h1 : (q c : ℤ) ≤ Q := by exact_mod_cast hq c
      have h2 := mul_le_mul (mul_le_mul_of_nonneg_left h1 zero_le_two) (hwabs c)
        (abs_nonneg _) (by positivity)
      rwa [mul_one] at h2
    · rw [sum_const, Nat.card_Ico, Nat.succ_mul, Nat.add_sub_cancel_left, nsmul_eq_mul]
      ring
  set C : ℤ := 2 * (t : ℤ) ^ 2 * G * Q with hC
  have hC0 : 0 ≤ C := by positivity
  -- partial contributions of one group
  have hpart : ∀ g L, g * T ≤ L → L ≤ (g + 1) * T →
      |∑ m ∈ Ico (g * T) L, ∑ i ∈ range (m + 1), v w i| ≤ C := by
    intro g L h1 h2
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => 2 * (t : ℤ) * Q)
      fun m hm => ?_).trans ?_)
    · rw [mem_Ico] at hm
      rw [hIco g (m + 1) (by omega)]
      exact hgroup g (m + 1) (by omega)
    · rw [sum_const, Nat.card_Ico, nsmul_eq_mul]
      have h3 : L - g * T ≤ T := by rw [Nat.succ_mul] at h2; omega
      have h4 : ((L - g * T : ℕ) : ℤ) ≤ (t : ℤ) * G := by
        rw [← Nat.cast_mul, ← hT]; exact_mod_cast h3
      refine (mul_le_mul_of_nonneg_right h4 (by positivity)).trans_eq ?_
      rw [hC]; ring
  have htot : ∀ g, ∑ m ∈ Ico (g * T) ((g + 1) * T), ∑ i ∈ range (m + 1), v w i = σ g * κ g := by
    intro g
    simp only [hκ, mul_sum]
    refine sum_congr rfl fun m hm => ?_
    rw [mem_Ico] at hm
    rw [hIco g (m + 1) (by omega), ← mul_sum]
    rw [mul_sum]
    exact sum_congr rfl fun i hi => hsign g i (Ico_subset_Ico_right (by omega) hi)
  have hκC : ∀ g, |κ g| ≤ C := by
    intro g
    have h := hpart g ((g + 1) * T) (Nat.mul_le_mul_right _ g.le_succ) le_rfl
    rwa [htot, abs_mul, hσ1, one_mul] at h
  have haccC : ∀ g, |acc g| ≤ C := by
    intro g
    induction g with
    | zero => rwa [hacc0, abs_zero]
    | succ g ih =>
      have h1 := hκC g
      rw [haccs]
      simp only [hσ]
      rw [abs_le] at ih h1 ⊢
      split_ifs with h
      · rcases mul_nonneg_iff.mp h with ⟨a, b⟩ | ⟨a, b⟩ <;> constructor <;> omega
      · rcases mul_neg_iff.mp (not_le.mp h) with ⟨a, b⟩ | ⟨a, b⟩ <;> constructor <;> omega
  have hsum : ∀ g, ∑ m ∈ range (g * T), ∑ i ∈ range (m + 1), v w i = acc g := by
    intro g
    induction g with
    | zero => rw [Nat.zero_mul, range_zero, sum_empty, hacc0]
    | succ g ih =>
      rw [← sum_range_add_sum_Ico _ (Nat.mul_le_mul_right T g.le_succ), ih, htot, haccs]
  refine ⟨w, hwabs, hwtail, fun g hg => ?_, ?_, fun L _ => ?_⟩
  · obtain ⟨l, hl, hne⟩ := hwgne g
    refine ⟨l, hl, ?_⟩
    have h3 : (g * t + l) / t = g := hblock g _ (by rw [mem_Ico, Nat.succ_mul]; omega)
    have h4 : σ g ≠ 0 := fun h => by
      have := hσ1 g
      rw [h, abs_zero] at this
      exact zero_ne_one this
    simp only [hw, h3, hw0g g l hl, ite_eq_left hg]
    exact mul_ne_zero h4 hne
  · have hgtT : gt * T ≤ M := by
      rw [hT, ← Nat.mul_assoc]
      exact (Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)).trans (Nat.div_mul_le_self _ _)
    change ∑ i ∈ range M, v w i = 0
    rw [hIco gt M hgtT]
    refine sum_eq_zero fun i hi => ?_
    rw [mem_Ico] at hi
    have h1 : gt * t ≤ i / G := by
      rw [Nat.le_div_iff_mul_le hG, Nat.mul_assoc, ← hT]; exact hi.1
    simp only [hv, hwtail _ h1, mul_zero, ite_self]
  · change |∑ m ∈ range L, ∑ i ∈ range (m + 1), v w i| ≤ _
    set g := L / T with hg
    have h1 : g * T ≤ L := Nat.div_mul_le_self _ _
    have h2 : L ≤ (g + 1) * T := by
      rw [Nat.mul_comm]; exact (Nat.lt_mul_div_succ L hT0).le
    rw [← sum_range_add_sum_Ico _ h1, hsum]
    refine (abs_add_le _ _).trans ((add_le_add (haccC g) (hpart g L h1 h2)).trans_eq ?_)
    rw [hC]; ring

/-! ### The sequence -/

/-- **The construction of §6.**  Terms are at most `2 j ^ β` and, far enough out, a positive term
is followed by another one within `17 j ^ α log j` steps. -/
theorem power_saving_blocks (α β : ℝ) (hα : 0 < α)
    (hβ : max (1 - 2 * α) (2 * (1 - α) / 3) < β) (hβ' : β < 1 - α) :
    ∃ B : Blocks, cesaroAttainable B.rseq = evenIntegers ∧
      (∀ j : ℕ, 0 < j → (B.seq j : ℝ) ≤ 2 * (j : ℝ) ^ β) ∧
      (∀ᶠ j : ℕ in atTop, B.seq j ≠ 0 →
        ∃ j', j < j' ∧ B.seq j' ≠ 0 ∧ (j' : ℝ) - j ≤ 17 * ((j : ℝ) ^ α * Real.log j)) := by
  have hα1 : α < 1 := by
    have h1 := (le_max_right (1 - 2 * α) (2 * (1 - α) / 3)).trans_lt hβ
    linarith
  have hβ0 : 0 < β := by
    have h1 := (le_max_right (1 - 2 * α) (2 * (1 - α) / 3)).trans_lt hβ
    linarith
  obtain ⟨δ, hδ, hch⟩ := exists_choice α β hα hβ hβ'
  have h4 : Tendsto (fun m : ℕ => (4 : ℝ) ^ m) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  -- the number theory needed of `M = 4 ^ m`
  have hfit : ∀ᶠ m : ℕ in atTop, 8 * m * cellLen α m ≤ 4 ^ m := by
    have h := (tendsto_self_mul_const_pow_of_lt_one (r := (4 : ℝ) ^ (α - 1)) (by positivity)
      (rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))).const_mul 8
    rw [mul_zero] at h
    filter_upwards [h.eventually (gt_mem_nhds one_pos)] with m hm
    have h1 : (cellLen α m : ℝ) ≤ ((4 : ℝ) ^ m) ^ α := Nat.floor_le (by positivity)
    have h2 : ((4 : ℝ) ^ (α - 1)) ^ m * (4 : ℝ) ^ m = ((4 : ℝ) ^ m) ^ α := by
      rw [← rpow_natCast (_ ^ (α - 1)), ← rpow_natCast (4 : ℝ) m, ← rpow_mul (by norm_num),
        ← rpow_mul (by norm_num), ← rpow_add (by norm_num)]
      congr 1; ring
    have h3 := mul_le_mul_of_nonneg_right hm.le (show (0 : ℝ) ≤ (4 : ℝ) ^ m by positivity)
    rw [one_mul, mul_assoc, mul_assoc, h2] at h3
    have h5 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 8 * m by positivity)
    rw [← mul_assoc] at h3
    have : (8 : ℝ) * m * cellLen α m ≤ (4 : ℝ) ^ m := h5.trans h3
    exact_mod_cast this
  have hcount : ∀ᶠ m : ℕ in atTop, 8 * m * cellLen β m + 1 < 2 ^ (8 * m) := by
    have h := tendsto_self_mul_const_pow_of_lt_one (r := (1 / 64 : ℝ)) (by norm_num) (by norm_num)
    filter_upwards [h.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 16 by norm_num)),
      eventually_ge_atTop 1] with m hm hm1
    have h1 : cellLen β m ≤ 4 ^ m := by
      refine Nat.floor_le_of_le ?_
      have := rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ (4 : ℝ) ^ m from one_le_pow₀ (by norm_num))
        (show β ≤ 1 by linarith)
      rw [rpow_one] at this
      exact_mod_cast this
    have h2 : 16 * m < 64 ^ m := by
      rw [div_pow, one_pow, mul_one_div, div_lt_div_iff₀ (by positivity) (by norm_num),
        one_mul] at hm
      have : (16 : ℝ) * m < 64 ^ m := by linarith
      exact_mod_cast this
    have h3 : 2 ^ (8 * m) = 4 ^ m * 64 ^ m := by
      rw [pow_mul, ← mul_pow]; norm_num
    have h5 : 8 * m * cellLen β m ≤ 8 * m * 4 ^ m := Nat.mul_le_mul_left _ h1
    have h6 : 1 ≤ 8 * m * 4 ^ m := Nat.mul_pos (by omega) (pow_pos (by norm_num) _)
    have h7 : 4 ^ m * (16 * m) < 4 ^ m * 64 ^ m := Nat.mul_lt_mul_of_pos_left h2 (pow_pos (by norm_num) _)
    have h8 : 4 ^ m * (16 * m) = 8 * m * 4 ^ m + 8 * m * 4 ^ m := by ring
    omega
  have hG1 : ∀ᶠ m : ℕ in atTop, 1 ≤ cellLen α m := by
    filter_upwards [((tendsto_rpow_atTop hα).comp h4).eventually_ge_atTop 1] with m hm
    exact Nat.le_floor (by exact_mod_cast hm)
  obtain ⟨m0, hm0⟩ := eventually_atTop.mp
    (hch.and (hfit.and (hcount.and (hG1.and (eventually_ge_atTop 1)))))
  -- the data of block `k`
  set m : ℕ → ℕ := fun k => k + m0 with hm
  have hmk : ∀ k, m0 ≤ m k := fun k => by simp [hm]
  have ch : ∀ k, Choice α β (m k) (δ (m k)) := fun k => Classical.choice (hm0 _ (hmk k)).1
  set G : ℕ → ℕ := fun k => cellLen α (m k) with hG
  set Q : ℕ → ℕ := fun k => cellLen β (m k) with hQ
  set t : ℕ → ℕ := fun k => 8 * m k with ht
  set M : ℕ → ℕ := fun k => 4 ^ m k with hM
  have hG0 : ∀ k, 0 < G k := fun k => (hm0 _ (hmk k)).2.2.2.1
  have ht0 : ∀ k, 0 < t k := fun k => by
    have := (hm0 _ (hmk k)).2.2.2.2
    simp only [ht]; omega
  have htG : ∀ k, t k * G k ≤ M k := fun k => (hm0 _ (hmk k)).2.1
  have hblk := fun k => exists_block (M k) (hG0 k) (ht0 k) (hm0 _ (hmk k)).2.2.1
    (ch k).u (ch k).q (ch k).u_div (ch k).q_le
  choose w hw1 hwtail hwne hwtot hwF using hblk
  set v : ℕ → ℕ → ℤ := fun k i =>
    if i = (ch k).u (i / G k) then 2 * ((ch k).q (i / G k) : ℤ) * w k (i / G k) else 0 with hv
  have hMeven : ∀ k, Even (M k) := fun k => by
    have := (hm0 _ (hmk k)).2.2.2.2
    exact (show Even 4 by decide).pow_of_ne_zero (by omega)
  let B : Blocks :=
    { N := M
      len := M
      b := fun k i => (v k i).natAbs
      N_even := hMeven
      len_even := hMeven
      N_zero := by
        have h1 := (hm0 _ (hmk 0)).2.2.2.2
        have h2 := Nat.pow_le_pow_right (n := 4) (by norm_num) h1
        simpa [hM] using h2
      growth := fun k => by
        have : m (k + 1) = m k + 1 := by simp only [hm]; omega
        simp only [hM, this, pow_succ]; omega
      le_len := fun _ => le_rfl
      len_le := fun k => Nat.le_add_right _ _ }
  have hBN : ∀ k, B.N k = M k := fun _ => rfl
  have hBlen : ∀ k, B.len k = M k := fun _ => rfl
  have hBb : ∀ k i, B.b k i = (v k i).natAbs := fun _ _ => rfl
  have hMR : ∀ k, (M k : ℝ) = (4 : ℝ) ^ m k := fun k => by simp [hM]
  have hmtend : Tendsto m atTop atTop := tendsto_add_atTop_nat m0
  have hMtend : Tendsto (fun k => (M k : ℝ)) atTop atTop := by
    simp only [hMR]; exact h4.comp hmtend
  have hveven : ∀ k i, Even (v k i) := fun k i => by
    simp only [hv]
    split_ifs
    · exact (even_two_mul _).mul_right _
    · exact Even.zero
  -- exclusion
  have hexcl : ∀ x ∈ cesaroAttainable B.rseq, x ∈ evenIntegers := by
    intro x hx
    set arg : ℕ → ℕ → ℝ := fun k c => (ch k).A - (ch k).B * ((ch k).u c : ℕ) / ((4 : ℝ) ^ m k)
      with harg
    set E : ℕ → ℕ → ℤ := fun k c =>
      if arg k c < 0 then 0 else
        if 1 < arg k c then (ch k).q c else round ((ch k).q c * arg k c) with hE
    set e : ℕ → ℕ → ℤ := fun k i =>
      if i = (ch k).u (i / G k) then 2 * |w k (i / G k)| * E k (i / G k) else 0 with he
    have hEerr : ∀ k c, |((ch k).q c : ℝ) * clip (arg k c) - E k c|
        ≤ dist1 ((ch k).q c * arg k c) := by
      intro k c
      simp only [hE]
      split_ifs with h1 h2
      · rw [clip_of_nonpos h1.le]; simp [dist1_nonneg]
      · rw [clip_of_one_le h2.le]; simp [dist1_nonneg]
      · rw [clip_of_mem (not_lt.mp h1) (not_lt.mp h2)]; exact le_rfl
    refine B.limit_even (fun k => even_sum _ fun i _ => ?_) (fun k => (ch k).A) (fun k => (ch k).B)
      (fun k => (ch k).A_mem.1) (fun k => (ch k).A_mem.2.trans (ch k).B_mem.1)
      (fun k => (ch k).B_mem.2) e (fun k => even_sum _ fun i _ => ?_) (fun k => 2 * δ (m k))
      ?_ (fun k => ?_) hx
    · rw [hBb, Int.natAbs_even]; exact hveven k i
    · simp only [he]
      split_ifs
      · exact (even_two_mul _).mul_right _
      · exact Even.zero
    · have := (hδ.comp hmtend).const_mul 2
      rwa [mul_zero] at this
    · set gt := M k / G k / t k with hgt
      have hsize : gt * t k * G k ≤ M k :=
        (Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)).trans (Nat.div_mul_le_self _ _)
      set f : ℕ → ℝ := fun c => |(2 * ((ch k).q c : ℝ) * |(w k c : ℝ)|) * clip (arg k c)
          - 2 * |(w k c : ℝ)| * E k c| with hf
      have hterm : ∀ i, |(B.b k i : ℝ) * clip ((ch k).A - (ch k).B * i / B.N k) - e k i|
          = if i = (ch k).u (i / G k) then f (i / G k) else 0 := by
        intro i
        rw [hBb, Nat.cast_natAbs, hBN, hMR]
        simp only [hv, he]
        split_ifs with h
        · have e1 : (ch k).A - (ch k).B * (i : ℝ) / (4 : ℝ) ^ m k = arg k (i / G k) := by
            simp only [harg]; rw [← h]
          have e2 : (((|2 * ((ch k).q (i / G k) : ℤ) * w k (i / G k)| : ℤ)) : ℝ)
              = 2 * ((ch k).q (i / G k) : ℝ) * |(w k (i / G k) : ℝ)| := by
            push_cast
            rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 2 * ((ch k).q (i / G k) : ℝ) by positivity)]
          rw [e1, e2, hf]
          push_cast
          rfl
        · simp
      have hvanish : ∀ i ∈ range (M k), i ∉ range (gt * t k * G k) →
          (if i = (ch k).u (i / G k) then f (i / G k) else 0) = 0 := by
        intro i _ hi
        rw [mem_range, not_lt] at hi
        have h1 : gt * t k ≤ i / G k := (Nat.le_div_iff_mul_le (hG0 k)).mpr hi
        have h2 : f (i / G k) = 0 := by simp [hf, hwtail k _ h1]
        rw [h2, ite_self]
      rw [sum_congr rfl fun i _ => hterm i, hBlen,
        ← sum_subset (range_subset_range.mpr hsize) hvanish,
        sum_cells (hG0 k) (ch k).u (ch k).u_div f]
      have hf2 : ∀ c ∈ range (gt * t k), f c ≤ 2 * dist1 ((ch k).q c * arg k c) := by
        intro c _
        have e3 : (2 * ((ch k).q c : ℝ) * |(w k c : ℝ)|) * clip (arg k c) - 2 * |(w k c : ℝ)| * E k c
            = (2 * |(w k c : ℝ)|) * (((ch k).q c : ℝ) * clip (arg k c) - E k c) := by ring
        have h1 : |(w k c : ℝ)| ≤ 1 := by exact_mod_cast hw1 k c
        simp only [hf]
        rw [e3, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 2 * |(w k c : ℝ)| by positivity)]
        exact mul_le_mul (by linarith) (hEerr k c) (abs_nonneg _) zero_le_two
      refine (sum_le_sum hf2).trans ?_
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left (le_trans ?_ (ch k).err_le) zero_le_two
      exact sum_le_sum_of_subset_of_nonneg
        (range_subset_range.mpr (Nat.div_mul_le_self _ _)) fun _ _ _ => dist1_nonneg _
  -- attainment
  have hatt : ∀ z : ℤ, 2 * (z : ℝ) ∈ cesaroAttainable B.rseq := by
    intro z
    set σ : ℕ → ℕ → ℝ := fun k i => if v k i < 0 then -1 else 1 with hσ
    have hσb : ∀ k i, σ k i * (B.b k i : ℝ) = (v k i : ℝ) := by
      intro k i
      rw [hBb, Nat.cast_natAbs]
      simp only [hσ]
      split_ifs with h
      · rw [abs_of_neg h]; push_cast; ring
      · rw [abs_of_nonneg (not_lt.mp h), one_mul]
    have hbs : ∀ k n, B.blockSum σ k n = ((∑ i ∈ range n, v k i : ℤ) : ℝ) := by
      intro k n
      rw [Blocks.blockSum, Int.cast_sum]
      exact sum_congr rfl fun i _ => hσb k i
    refine B.attain σ (fun k i => ?_) (fun k => ?_)
      (fun k => 4 * (t k : ℝ) ^ 2 * G k * Q k) (fun k L hL => ?_) ?_ z
    · simp only [hσ]; split_ifs <;> simp
    · rw [hbs, Int.cast_eq_zero]
      exact hwtot k
    · have h := hwF k L hL
      have e1 : ∑ n ∈ range L, B.blockSum σ k (n + 1)
          = ((∑ n ∈ range L, ∑ i ∈ range (n + 1), v k i : ℤ) : ℝ) := by
        rw [Int.cast_sum]
        exact sum_congr rfl fun n _ => hbs k (n + 1)
      rw [e1, ← Int.cast_abs]
      exact_mod_cast h
    · have h := tendsto_pow_const_mul_const_pow_of_lt_one 2 (r := (4 : ℝ) ^ (α + β - 1))
        (by positivity) (rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
      have h' := (h.comp hmtend).const_mul 256
      rw [mul_zero] at h'
      refine squeeze_zero (fun k => by positivity) (fun k => ?_) h'
      have hM0 : (0 : ℝ) < (4 : ℝ) ^ m k := by positivity
      have h1 : (G k : ℝ) ≤ ((4 : ℝ) ^ m k) ^ α := Nat.floor_le (by positivity)
      have h2 : (Q k : ℝ) ≤ ((4 : ℝ) ^ m k) ^ β := Nat.floor_le (by positivity)
      have h3 : ((4 : ℝ) ^ (α + β - 1)) ^ m k * (4 : ℝ) ^ m k
          = ((4 : ℝ) ^ m k) ^ α * ((4 : ℝ) ^ m k) ^ β := by
        rw [← rpow_add hM0, ← rpow_natCast (_ ^ (α + β - 1)), ← rpow_natCast (4 : ℝ) (m k),
          ← rpow_mul (by norm_num), ← rpow_mul (by norm_num), ← rpow_add (by norm_num)]
        congr 1; ring
      rw [hBN, hMR, div_le_iff₀ hM0]
      simp only [Function.comp_apply, ht]
      push_cast
      rw [mul_assoc (256 : ℝ), mul_assoc ((m k : ℝ) ^ 2), h3]
      have h5 := mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)
      have h6 := mul_le_mul_of_nonneg_left h5 (show (0 : ℝ) ≤ 256 * (m k : ℝ) ^ 2 by positivity)
      linear_combination h6
  have hSC : cesaroAttainable B.rseq = evenIntegers :=
    Set.Subset.antisymm hexcl (by rintro _ ⟨z, rfl⟩; exact hatt z)
  refine ⟨B, hSC, fun j hj => ?_, ?_⟩
  · have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
    by_cases hmem : ∃ k, B.Mem k j
    · obtain ⟨k, hk⟩ := hmem
      have hk' := hk
      unfold Blocks.Mem at hk'
      rw [hBN] at hk'
      rw [B.seq_mem hk, hBb]
      set i := j - B.N k - 1
      have h1 : (v k i).natAbs ≤ 2 * Q k := by
        have h2 : |v k i| ≤ 2 * (Q k : ℤ) := by
          simp only [hv]
          split_ifs
          · rw [abs_mul, abs_of_nonneg (show (0 : ℤ) ≤ 2 * ((ch k).q (i / G k) : ℤ) by positivity)]
            have h3 : ((ch k).q (i / G k) : ℤ) ≤ Q k := by exact_mod_cast (ch k).q_le _
            have h4 := mul_le_mul (mul_le_mul_of_nonneg_left h3 zero_le_two) (hw1 k (i / G k))
              (abs_nonneg _) (by positivity)
            rwa [mul_one] at h4
          · rw [abs_zero]; positivity
        rw [Int.abs_eq_natAbs] at h2
        exact_mod_cast h2
      have h3 : (Q k : ℝ) ≤ (j : ℝ) ^ β := by
        refine (show (Q k : ℝ) ≤ ((4 : ℝ) ^ m k) ^ β from Nat.floor_le (by positivity)).trans ?_
        refine rpow_le_rpow (by positivity) ?_ hβ0.le
        rw [← hMR]; exact_mod_cast hk'.1.le
      have h5 : ((v k i).natAbs : ℝ) ≤ 2 * (Q k : ℝ) := by exact_mod_cast h1
      linarith
    · rw [B.seq_unit hj.ne' fun k hk => hmem ⟨k, hk⟩, Nat.cast_one]
      have := one_le_rpow hj1 hβ0.le
      linarith
  -- gaps
  have hposc : ∀ k g, g < M k / G k / t k → ∃ i, g * (t k * G k) ≤ i ∧ i < (g + 1) * (t k * G k)
      ∧ i < M k ∧ B.seq (M k + 1 + i) ≠ 0 := by
    intro k g hg
    obtain ⟨l, hl, hne⟩ := hwne k g hg
    set c := g * t k + l with hc
    have hdm := Nat.div_add_mod ((ch k).u c) (G k)
    have hmod := Nat.mod_lt ((ch k).u c) (hG0 k)
    have huc : (ch k).u c / G k = c := (ch k).u_div c
    rw [huc] at hdm
    have h1 : g * (t k * G k) ≤ (ch k).u c := by
      have : g * (t k * G k) ≤ G k * c := by
        rw [Nat.mul_comm (G k), ← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
      omega
    have h2 : (ch k).u c < (g + 1) * (t k * G k) := by
      have : G k * (c + 1) ≤ (g + 1) * (t k * G k) := by
        rw [Nat.mul_comm (G k), ← Nat.mul_assoc]
        exact Nat.mul_le_mul_right _ (by rw [Nat.succ_mul]; omega)
      rw [Nat.mul_add, Nat.mul_one] at this
      omega
    have h3 : (g + 1) * (t k * G k) ≤ M k := by
      refine (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hg)).trans ?_
      rw [← Nat.mul_assoc]
      exact (Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)).trans (Nat.div_mul_le_self _ _)
    refine ⟨(ch k).u c, h1, h2, by omega, ?_⟩
    have h4 := B.seq_block (k := k) (i := (ch k).u c) (by rw [hBlen]; omega)
    rw [hBN] at h4
    rw [h4, hBb, Int.natAbs_ne_zero]
    simp only [hv, huc, ite_true]
    have h5 : ((ch k).q c : ℤ) ≠ 0 := by
      have := (ch k).q_pos c
      exact_mod_cast (show (ch k).q c ≠ 0 by omega)
    exact mul_ne_zero (mul_ne_zero two_ne_zero h5) hne
  have hgt1 : ∀ k, 1 ≤ M k / G k / t k := fun k => by
    rw [Nat.div_div_eq_div_mul, Nat.le_div_iff_mul_le (Nat.mul_pos (hG0 k) (ht0 k)), one_mul,
      Nat.mul_comm]
    exact htG k
  have hnext : ∀ j, 0 < j → B.seq j ≠ 0 →
      (∃ j', j < j' ∧ B.seq j' ≠ 0 ∧ j' = j + 1) ∨
      ∃ k, M k ≤ j ∧ ∃ j', j < j' ∧ B.seq j' ≠ 0 ∧ j' ≤ j + 2 * (t k * G k) + 1 := by
    intro j hj0 hj
    by_cases hmem : ∃ k, B.Mem k j
    · obtain ⟨k, hk⟩ := hmem
      have hk' := hk
      unfold Blocks.Mem at hk'
      rw [hBN, hBlen] at hk'
      obtain ⟨i, rfl⟩ : ∃ i, j = M k + 1 + i := ⟨j - M k - 1, by omega⟩
      have hvi : v k i ≠ 0 := by
        have h3 := B.seq_block (k := k) (i := i) (by rw [hBlen]; omega)
        rw [hBN] at h3
        rw [h3, hBb, Int.natAbs_ne_zero] at hj
        exact hj
      set T := t k * G k with hT
      have hT0 : 0 < T := Nat.mul_pos (ht0 k) (hG0 k)
      set gt := M k / G k / t k with hgt
      set g := i / T with hg
      have h1 : g * T ≤ i := Nat.div_mul_le_self _ _
      have h2 : i < (g + 1) * T := by
        rw [Nat.mul_comm]; exact Nat.lt_mul_div_succ i hT0
      have hggt : g < gt := by
        refine not_le.mp fun h => hvi ?_
        have h3 : gt * t k ≤ i / G k := by
          rw [Nat.le_div_iff_mul_le (hG0 k), Nat.mul_assoc, ← hT]
          exact (Nat.mul_le_mul_right _ h).trans h1
        simp only [hv, hwtail k _ h3, mul_zero, ite_self]
      by_cases hlast : g + 1 < gt
      · obtain ⟨i', h3, h4, _, h6⟩ := hposc k (g + 1) hlast
        rw [← hT] at h3 h4
        rw [Nat.succ_mul (g + 1)] at h4
        rw [Nat.succ_mul] at h2 h3 h4
        exact Or.inr ⟨k, by omega, M k + 1 + i', by omega, h6, by omega⟩
      · have hgt' : gt = g + 1 := by omega
        have h3 : M k < gt * T + T := by
          have h4 : M k / G k < gt * t k + t k := by
            have := Nat.lt_mul_div_succ (M k / G k) (ht0 k)
            rw [← hgt, Nat.mul_comm, Nat.succ_mul] at this
            exact this
          have h5 : M k < (M k / G k + 1) * G k := by
            rw [Nat.mul_comm]; exact Nat.lt_mul_div_succ (M k) (hG0 k)
          have h6 : (M k / G k + 1) * G k ≤ (gt * t k + t k) * G k :=
            Nat.mul_le_mul_right _ (Nat.succ_le_of_lt h4)
          have h7 : (gt * t k + t k) * G k = gt * T + T := by rw [hT]; ring
          omega
        have h4 := B.end_add_four k
        simp only [hBN, hBlen] at h4
        have hunit : B.seq (M k + M k + 1) = 1 :=
          B.seq_unit (by omega) (B.not_mem_of_between (k := k)
            (by simp only [hBN, hBlen]; omega) (by simp only [hBN]; omega))
        rw [hgt', Nat.succ_mul] at h3
        refine Or.inr ⟨k, by omega, M k + M k + 1, by omega, by rw [hunit]; norm_num, by omega⟩
    · have hout : ∀ k, ¬ B.Mem k j := fun k hk => hmem ⟨k, hk⟩
      by_cases hstart : ∃ k, j = M k
      · obtain ⟨k, hk⟩ := hstart
        obtain ⟨i, _, h2, _, h4⟩ := hposc k 0 (hgt1 k)
        rw [Nat.zero_add, Nat.one_mul] at h2
        exact Or.inr ⟨k, hk ▸ le_rfl, M k + 1 + i, by omega, h4, by omega⟩
      · refine Or.inl ⟨j + 1, Nat.lt_succ_self _, ?_, rfl⟩
        have hnot : ∀ k, ¬ B.Mem k (j + 1) := by
          intro k hk
          have h2 := hout k
          unfold Blocks.Mem at hk h2
          rw [hBN, hBlen] at hk h2
          exact hstart ⟨k, by omega⟩
        rw [B.seq_unit (by omega) hnot]; norm_num
  filter_upwards [eventually_ge_atTop 3] with j hj3 hj
  have hjR : (3 : ℝ) ≤ j := by exact_mod_cast hj3
  have hlog : 1 ≤ Real.log j := by
    rw [le_log_iff_exp_le (by linarith)]
    exact (exp_one_lt_d9.le.trans (by norm_num)).trans hjR
  have hpow : 1 ≤ (j : ℝ) ^ α := one_le_rpow (by linarith) hα.le
  have hprod : 1 ≤ (j : ℝ) ^ α * Real.log j := one_le_mul_of_one_le_of_one_le hpow hlog
  rcases hnext j (by omega) hj with ⟨j', a, b, e⟩ | ⟨k, hkj, j', a, b, e⟩
  · refine ⟨j', a, b, ?_⟩
    rw [e]; push_cast; linarith
  · refine ⟨j', a, b, ?_⟩
    have h1 : (j' : ℝ) ≤ j + 2 * ((t k : ℝ) * G k) + 1 := by exact_mod_cast e
    have hkjR : (4 : ℝ) ^ m k ≤ j := by rw [← hMR]; exact_mod_cast hkj
    have h2 : (G k : ℝ) ≤ (j : ℝ) ^ α :=
      (show (G k : ℝ) ≤ ((4 : ℝ) ^ m k) ^ α from Nat.floor_le (by positivity)).trans
        (rpow_le_rpow (by positivity) hkjR hα.le)
    have h3 : (m k : ℝ) ≤ Real.log j := by
      have h4 := Real.log_le_log (by positivity) hkjR
      rw [Real.log_pow] at h4
      have h5 : 1 ≤ Real.log 4 := by
        rw [le_log_iff_exp_le (by norm_num)]
        exact exp_one_lt_d9.le.trans (by norm_num)
      exact (le_mul_of_one_le_right (Nat.cast_nonneg _) h5).trans h4
    have h6 : (t k : ℝ) = 8 * m k := by simp [ht]
    have h7 := mul_le_mul h3 h2 (Nat.cast_nonneg _) (by linarith)
    rw [h6] at h1
    linarith

/-! ### The theorem of §6 -/

/-- **Power savings.**  For `0 < α` and `max (1 - 2 α) (2 (1 - α) / 3) < β < 1 - α` there is a
sequence with `SC = 2ℤ`, gaps `O(n ^ α log n)` and terms `O(n ^ β)`. -/
theorem power_saving (α β : ℝ) (hα : 0 < α)
    (hβ : max (1 - 2 * α) (2 * (1 - α) / 3) < β) (hβ' : β < 1 - α) :
    ∃ a : ℕ → ℕ, ∃ n : ℕ → ℕ,
      IsLSeries 1 (fun j => (a j : ℝ)) n ∧ Tendsto n atTop atTop ∧
      cesaroAttainable (fun j => (a j : ℝ)) = evenIntegers ∧
      (fun i => (n (i + 1) : ℝ) - n i) =O[atTop]
        (fun i => (n i : ℝ) ^ α * Real.log (n i)) ∧
      (fun i => (a (n i) : ℝ)) =O[atTop] (fun i => (n i : ℝ) ^ β) := by
  obtain ⟨B, hSC, hsize, hgap⟩ := power_saving_blocks α β hα hβ hβ'
  obtain ⟨n, hL, hn, hne, hnext⟩ := B.exists_support
  refine ⟨B.seq, n, hL, hn, hSC, ?_, ?_⟩
  · refine IsBigO.of_bound 17 ?_
    filter_upwards [hn.eventually hgap, hn.eventually_ge_atTop 1] with i hi h1
    obtain ⟨j', h2, h3, h4⟩ := hi (hne i)
    have h5 : (n (i + 1) : ℝ) ≤ j' := by exact_mod_cast hnext i j' h2 h3
    have h6 : (n i : ℝ) ≤ n (i + 1) := by exact_mod_cast (hL.2.1 i.lt_succ_self).le
    have h7 : 0 ≤ Real.log (n i) := Real.log_nonneg (by exact_mod_cast h1)
    rw [Real.norm_of_nonneg (sub_nonneg.mpr h6),
      Real.norm_of_nonneg (mul_nonneg (rpow_nonneg (Nat.cast_nonneg _) _) h7)]
    linarith
  · refine IsBigO.of_bound 2 (Eventually.of_forall fun i => ?_)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (rpow_nonneg (Nat.cast_nonneg _) _)]
    exact hsize _ (hL.2.2.1 i)

/-- **Both bounds with strictly smaller powers**, for every interior exponent `γ`. -/
theorem power_saving_interior (γ : ℝ) (h0 : 0 < γ) (h1 : γ < 1) :
    ∃ α β : ℝ, α < γ ∧ β < 1 - γ ∧ ∃ a : ℕ → ℕ, ∃ n : ℕ → ℕ,
      IsLSeries 1 (fun j => (a j : ℝ)) n ∧ Tendsto n atTop atTop ∧
      cesaroAttainable (fun j => (a j : ℝ)) = evenIntegers ∧
      (fun i => (n (i + 1) : ℝ) - n i) =O[atTop] (fun i => (n i : ℝ) ^ α) ∧
      (fun i => (a (n i) : ℝ)) =O[atTop] (fun i => (n i : ℝ) ^ β) := by
  set d : ℝ := min γ (1 - γ) / 6 with hd
  have hd0 : 0 < d := div_pos (lt_min h0 (by linarith)) (by norm_num)
  have hdγ : 6 * d ≤ γ := by have := min_le_left γ (1 - γ); rw [hd]; linarith
  have hd1 : 6 * d ≤ 1 - γ := by have := min_le_right γ (1 - γ); rw [hd]; linarith
  obtain ⟨a, n, hL, hn, hSC, hgap, hsize⟩ := power_saving (γ - d) (1 - γ - d) (by linarith)
    (max_lt (by linarith) (by linarith)) (by linarith)
  refine ⟨γ - d / 2, 1 - γ - d, by linarith, by linarith, a, n, hL, hn, hSC, ?_, hsize⟩
  refine hgap.trans ?_
  have hlog : (fun x : ℝ => x ^ (γ - d) * Real.log x) =O[atTop] fun x => x ^ (γ - d / 2) := by
    have h := (isBigO_refl (fun x : ℝ => x ^ (γ - d)) atTop).mul
      (isLittleO_log_rpow_atTop (half_pos hd0)).isBigO
    refine h.congr' EventuallyEq.rfl ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [← rpow_add hx]; congr 1; ring
  exact hlog.comp_tendsto (tendsto_natCast_atTop_atTop.comp hn)

end ErdosHananiSignedCesaro
