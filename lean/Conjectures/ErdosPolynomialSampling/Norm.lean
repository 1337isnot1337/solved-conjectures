/-
Sampling polynomials with all zeros on the unit circle: absolute norms of the sampled
moduli (Theorem 3) and the optimal design for symmetric norms (Theorem 4).
-/
import Conjectures.ErdosPolynomialSampling.Design
import Mathlib.Analysis.Normed.Module.Seminorm.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace ErdosPolynomialSampling

open Complex Polynomial Finset Filter
open scoped Real Topology

variable {n : ℕ}

/-! ### Absolute norms and their duals -/

/-- A norm on `ℝ^N` which does not see the signs of the coordinates. -/
structure IsAbsNorm (Φ : Seminorm ℝ (Fin (n + 1) → ℝ)) : Prop where
  definite : ∀ v, Φ v = 0 → v = 0
  absolute : ∀ u v : Fin (n + 1) → ℝ, (∀ j, |u j| = |v j|) → Φ u = Φ v

/-- The dual norm. -/
noncomputable def dual (Φ : Seminorm ℝ (Fin (n + 1) → ℝ)) (y : Fin (n + 1) → ℝ) : ℝ :=
  sSup ((fun v => ∑ j, y j * v j) '' {v | Φ v ≤ 1})

variable {Φ : Seminorm ℝ (Fin (n + 1) → ℝ)}

/-- The coordinate vector. -/
def e (j : Fin (n + 1)) : Fin (n + 1) → ℝ := Pi.single j 1

lemma IsAbsNorm.pos (hΦ : IsAbsNorm Φ) {v} (hv : v ≠ 0) : 0 < Φ v :=
  lt_of_le_of_ne (apply_nonneg _ _) fun h => hv (hΦ.definite v h.symm)

lemma IsAbsNorm.e_pos (hΦ : IsAbsNorm Φ) (j) : 0 < Φ (e j) :=
  hΦ.pos fun h => one_ne_zero (α := ℝ) (by
    have := congrFun h j
    rwa [e, Pi.single_eq_same] at this)

/-- An absolute norm is nondecreasing in the moduli of the coordinates. -/
lemma IsAbsNorm.mono (hΦ : IsAbsNorm Φ) {u v : Fin (n + 1) → ℝ} (h : ∀ j, |u j| ≤ |v j|) :
    Φ u ≤ Φ v := by
  have step : ∀ (x : Fin (n + 1) → ℝ) (j) (c : ℝ), |c| ≤ |x j| →
      Φ (Function.update x j c) ≤ Φ x := by
    intro x j c hc
    rcases eq_or_ne (x j) 0 with h0 | h0
    · rw [h0, abs_zero] at hc
      rw [abs_nonpos_iff.1 hc, ← h0, Function.update_eq_self]
    set d := c / x j with hd
    have hd1 : |d| ≤ 1 := by
      rw [hd, abs_div, div_le_one (abs_pos.2 h0)]; exact hc
    obtain ⟨hd2, hd3⟩ := abs_le.1 hd1
    have hflip : Φ (Function.update x j (-x j)) = Φ x := by
      refine hΦ.absolute _ _ fun k => ?_
      rcases eq_or_ne k j with rfl | hk
      · rw [Function.update_self, abs_neg]
      · rw [Function.update_of_ne hk]
    have he : Function.update x j c
        = ((1 + d) / 2) • x + ((1 - d) / 2) • Function.update x j (-x j) := by
      funext k
      rcases eq_or_ne k j with rfl | hk
      · simp only [Function.update_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hd]
        field_simp; ring
      · simp only [Function.update_of_ne hk, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [he]
    refine (map_add_le_add Φ _ _).trans_eq ?_
    rw [map_smul_eq_mul, map_smul_eq_mul, hflip, Real.norm_of_nonneg (by linarith),
      Real.norm_of_nonneg (by linarith)]
    ring
  have : ∀ S : Finset (Fin (n + 1)), Φ (fun j => if j ∈ S then u j else v j) ≤ Φ v := by
    intro S
    induction S using Finset.induction with
    | empty => simp
    | insert a S ha ih =>
      refine le_trans (le_of_eq_of_le (congrArg Φ ?_) (step
        (fun j => if j ∈ S then u j else v j) a (u a) (by simpa [ha] using h a))) ih
      funext j
      rcases eq_or_ne j a with rfl | hj
      · rw [Function.update_self, ite_eq_left (mem_insert_self _ _)]
      · rw [Function.update_of_ne hj]
        simp only [mem_insert, hj, false_or]
  simpa using this univ

lemma IsAbsNorm.abs_coord_le (hΦ : IsAbsNorm Φ) (v : Fin (n + 1) → ℝ) (j) :
    |v j| * Φ (e j) ≤ Φ v := by
  have h1 : Φ (v j • e j) ≤ Φ v := by
    refine hΦ.mono fun k => ?_
    rcases eq_or_ne k j with rfl | hk
    · simp [e]
    · simp [e, hk]
  rwa [map_smul_eq_mul, Real.norm_eq_abs] at h1

lemma le_sum_e (Φ : Seminorm ℝ (Fin (n + 1) → ℝ)) (v : Fin (n + 1) → ℝ) :
    Φ v ≤ ∑ j, |v j| * Φ (e j) := by
  have hv : v = ∑ j, v j • e j := by
    funext k
    rw [Finset.sum_apply]
    simp [e, Pi.single_apply]
  conv_lhs => rw [hv]
  refine le_trans (le_sum_of_subadditive Φ (map_zero Φ).le (map_add_le_add Φ) _ _) ?_
  exact sum_le_sum fun j _ => by rw [map_smul_eq_mul, Real.norm_eq_abs]

lemma continuous_seminorm (Φ : Seminorm ℝ (Fin (n + 1) → ℝ)) : Continuous Φ := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hg : Continuous fun y : Fin (n + 1) → ℝ => ∑ j, |y j - x j| * Φ (e j) := by fun_prop
  have h0 := hg.tendsto x
  simp only [sub_self, abs_zero, zero_mul, sum_const_zero] at h0
  refine squeeze_zero (fun _ => norm_nonneg _) (fun y => ?_) h0
  rw [Real.norm_eq_abs]
  refine (abs_sub_map_le_sub Φ y x).trans ?_
  exact le_sum_e Φ (y - x)

lemma IsAbsNorm.isCompact_ball (hΦ : IsAbsNorm Φ) : IsCompact {v | Φ v ≤ 1} := by
  refine IsCompact.of_isClosed_subset
    (isCompact_univ_pi fun j => isCompact_Icc (a := -(Φ (e j))⁻¹) (b := (Φ (e j))⁻¹))
    (isClosed_le (continuous_seminorm Φ) continuous_const) fun v hv j _ => ?_
  have h1 := (hΦ.abs_coord_le v j).trans hv
  rw [← le_div_iff₀ (hΦ.e_pos j), one_div] at h1
  exact abs_le.1 h1

lemma IsAbsNorm.exists_dual (hΦ : IsAbsNorm Φ) (y : Fin (n + 1) → ℝ) :
    ∃ v, Φ v ≤ 1 ∧ ∑ j, y j * v j = dual Φ y ∧ ∀ u, Φ u ≤ 1 → ∑ j, y j * u j ≤ dual Φ y := by
  have hne : ({v | Φ v ≤ 1} : Set (Fin (n + 1) → ℝ)).Nonempty :=
    ⟨0, by simp [map_zero]⟩
  obtain ⟨v, hv, hmax⟩ := hΦ.isCompact_ball.exists_isMaxOn hne
    (f := fun v => ∑ j, y j * v j) (by fun_prop)
  have : dual Φ y = ∑ j, y j * v j := by
    refine IsGreatest.csSup_eq ⟨⟨v, hv, rfl⟩, ?_⟩
    rintro x ⟨u, hu, rfl⟩
    exact hmax hu
  exact ⟨v, hv, this.symm, fun u hu => this ▸ hmax hu⟩

lemma IsAbsNorm.le_dual (hΦ : IsAbsNorm Φ) (y v : Fin (n + 1) → ℝ) :
    ∑ j, y j * v j ≤ dual Φ y * Φ v := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hp := hΦ.pos hv
  obtain ⟨_, _, _, h⟩ := hΦ.exists_dual y
  have := h ((Φ v)⁻¹ • v) (by
    rw [map_smul_eq_mul, norm_inv, Real.norm_of_nonneg hp.le, inv_mul_cancel₀ hp.ne'])
  simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm (y _), ← mul_sum] at this
  rwa [inv_mul_le_iff₀ hp, mul_comm] at this

lemma IsAbsNorm.dual_le (hΦ : IsAbsNorm Φ) {y : Fin (n + 1) → ℝ} {c : ℝ}
    (h : ∀ v, Φ v ≤ 1 → ∑ j, y j * v j ≤ c) : dual Φ y ≤ c := by
  obtain ⟨v, hv, e, _⟩ := hΦ.exists_dual y
  exact e ▸ h v hv

/-- For nonnegative `y` a dual maximizer may be taken nonnegative. -/
lemma IsAbsNorm.exists_dual_nonneg (hΦ : IsAbsNorm Φ) {y : Fin (n + 1) → ℝ}
    (hy : ∀ j, 0 ≤ y j) : ∃ v, (∀ j, 0 ≤ v j) ∧ Φ v ≤ 1 ∧ ∑ j, y j * v j = dual Φ y := by
  obtain ⟨v, hv, he, hle⟩ := hΦ.exists_dual y
  have hv' : Φ (fun j => |v j|) ≤ 1 :=
    (hΦ.absolute _ v fun j => abs_abs _).le.trans hv
  refine ⟨fun j => |v j|, fun j => abs_nonneg _, hv', le_antisymm (hle _ hv') ?_⟩
  rw [← he]
  exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (le_abs_self _) (hy j)

lemma IsAbsNorm.dual_mono (hΦ : IsAbsNorm Φ) {y y' : Fin (n + 1) → ℝ} (hy : ∀ j, 0 ≤ y j)
    (h : ∀ j, y j ≤ y' j) : dual Φ y ≤ dual Φ y' := by
  obtain ⟨v, hv0, hv, he⟩ := hΦ.exists_dual_nonneg hy
  obtain ⟨_, _, _, hle⟩ := hΦ.exists_dual y'
  rw [← he]
  exact (sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (h j) (hv0 j)).trans (hle v hv)

lemma IsAbsNorm.dual_sum_le (hΦ : IsAbsNorm Φ) {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (hc : ∀ i ∈ s, 0 ≤ c i) (y : ι → Fin (n + 1) → ℝ) :
    dual Φ (fun j => ∑ i ∈ s, c i * y i j) ≤ ∑ i ∈ s, c i * dual Φ (y i) := by
  refine hΦ.dual_le fun v hv => ?_
  have : ∑ j, (∑ i ∈ s, c i * y i j) * v j = ∑ i ∈ s, c i * ∑ j, y i j * v j := by
    simp only [sum_mul, mul_sum, mul_assoc]
    exact sum_comm
  rw [this]
  refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hc i hi)
  obtain ⟨_, _, _, hle⟩ := hΦ.exists_dual (y i)
  exact hle v hv

lemma IsAbsNorm.dual_smul (hΦ : IsAbsNorm Φ) {c : ℝ} (hc : 0 ≤ c) (y : Fin (n + 1) → ℝ) :
    dual Φ (fun j => c * y j) = c * dual Φ y := by
  have key : ∀ {c : ℝ}, 0 ≤ c → ∀ y : Fin (n + 1) → ℝ,
      dual Φ (fun j => c * y j) ≤ c * dual Φ y := by
    intro c hc y
    have := hΦ.dual_sum_le (univ : Finset Unit) (fun _ => c) (fun _ _ => hc) fun _ => y
    simpa using this
  refine le_antisymm (key hc y) ?_
  rcases hc.eq_or_lt with rfl | hc
  · simp only [zero_mul]
    obtain ⟨v, _, he, _⟩ := hΦ.exists_dual (fun _ => (0 : ℝ))
    simp [← he]
  have := key (inv_nonneg.2 hc.le) fun j => c * y j
  simp only [inv_mul_cancel_left₀ hc.ne'] at this
  rwa [le_inv_mul_iff₀ hc] at this

lemma IsAbsNorm.dual_nonneg (hΦ : IsAbsNorm Φ) (y : Fin (n + 1) → ℝ) : 0 ≤ dual Φ y := by
  obtain ⟨_, _, _, h⟩ := hΦ.exists_dual y
  simpa using h 0 (by simp [map_zero])

lemma IsAbsNorm.le_dual_e (hΦ : IsAbsNorm Φ) {y : Fin (n + 1) → ℝ} (hy : ∀ j, 0 ≤ y j) (k) :
    y k * dual Φ (e k) ≤ dual Φ y := by
  rw [← hΦ.dual_smul (hy k)]
  refine hΦ.dual_mono (fun j => mul_nonneg (hy k) ?_) fun j => ?_
  · simp only [e, Pi.single_apply]; split_ifs <;> norm_num
  · rcases eq_or_ne j k with rfl | h
    · simp [e]
    · simp [e, h, hy j]

lemma IsAbsNorm.dual_pos (hΦ : IsAbsNorm Φ) {y : Fin (n + 1) → ℝ}
    {k} (hk : 0 < y k) : 0 < dual Φ y := by
  have h := hΦ.le_dual y (e k)
  have : ∑ j, y j * e k j = y k := by simp [e, Pi.single_apply]
  rw [this] at h
  exact pos_of_mul_pos_left (hk.trans_le h) (apply_nonneg _ _)

lemma IsAbsNorm.continuous_dual (hΦ : IsAbsNorm Φ) : Continuous (dual Φ) := by
  have hsub : ∀ a b : Fin (n + 1) → ℝ, dual Φ a - dual Φ b
      ≤ ∑ j, |a j - b j| * (Φ (e j))⁻¹ := by
    intro a b
    rw [sub_le_iff_le_add]
    refine hΦ.dual_le fun v hv => ?_
    obtain ⟨_, _, _, hle⟩ := hΦ.exists_dual b
    have h1 : ∑ j, a j * v j = ∑ j, (a j - b j) * v j + ∑ j, b j * v j := by
      rw [← sum_add_distrib]; exact sum_congr rfl fun j _ => by ring
    rw [h1]
    refine add_le_add (sum_le_sum fun j _ => ?_) (hle v hv)
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have := (hΦ.abs_coord_le v j).trans hv
    rwa [← le_div_iff₀ (hΦ.e_pos j), one_div] at this
  rw [continuous_iff_continuousAt]
  intro x
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hg : Continuous fun y : Fin (n + 1) → ℝ => ∑ j, |y j - x j| * (Φ (e j))⁻¹ := by
    fun_prop
  have h0 := hg.tendsto x
  simp only [sub_self, abs_zero, zero_mul, sum_const_zero] at h0
  refine squeeze_zero (fun _ => norm_nonneg _) (fun y => ?_) h0
  rw [Real.norm_eq_abs, abs_sub_le_iff]
  refine ⟨hsub y x, (hsub x y).trans_eq ?_⟩
  exact sum_congr rfl fun j _ => by rw [abs_sub_comm]

/-! ### Theorem 3: formula (8) -/

/-- The vector `H(θ)` of formula (8). -/
noncomputable def H (t lam : Fin (n + 1) → ℝ) (θ : ℝ) (j : Fin (n + 1)) : ℝ :=
  |Real.sin ((θ - t j) / 2)| / (lam j * absW t j)

/-- The weighted sampled moduli of `P`. -/
noncomputable def samp (t lam : Fin (n + 1) → ℝ) (P : ℂ[X]) (j : Fin (n + 1)) : ℝ :=
  lam j * ‖P.eval (w t j)‖

/-- `θ` maximizes the dual norm of `H`. -/
def IsMaxΦ (Φ : Seminorm ℝ (Fin (n + 1) → ℝ)) (t lam : Fin (n + 1) → ℝ) (θ : ℝ) : Prop :=
  ∀ θ', dual Φ (H t lam θ') ≤ dual Φ (H t lam θ)

variable {t lam : Fin (n + 1) → ℝ}

lemma H_eq (t lam : Fin (n + 1) → ℝ) (s : ℝ) (j) :
    H t lam (2 * s - π) j = |Real.cos (s - t j / 2)| / (lam j * absW t j) := by
  rw [H, show (2 * s - π - t j) / 2 = (s - t j / 2) - π / 2 by ring, Real.sin_sub_pi_div_two,
    abs_neg]

lemma H_eq' (t lam : Fin (n + 1) → ℝ) (θ : ℝ) (j) :
    H t lam θ j = |Real.cos ((θ + π) / 2 - t j / 2)| / (lam j * absW t j) := by
  rw [← H_eq, show 2 * ((θ + π) / 2) - π = θ by ring]

lemma H_nonneg (hlam : ∀ j, 0 < lam j) (ht : IsSorted t) (θ : ℝ) (j) : 0 ≤ H t lam θ j :=
  div_nonneg (abs_nonneg _) (mul_pos (hlam j) (absW_pos ht j)).le

lemma H_periodic (t lam : Fin (n + 1) → ℝ) : Function.Periodic (H t lam) (2 * π) := by
  intro θ
  funext j
  unfold H
  rw [show (θ + 2 * π - t j) / 2 = (θ - t j) / 2 + π by ring, Real.sin_add_pi, abs_neg]

lemma continuous_H (t lam : Fin (n + 1) → ℝ) : Continuous (H t lam) := by
  unfold H
  fun_prop

lemma IsAbsNorm.exists_isMaxΦ (hΦ : IsAbsNorm Φ) (t lam : Fin (n + 1) → ℝ) :
    ∃ θ, IsMaxΦ Φ t lam θ := by
  obtain ⟨θ, _, hθ⟩ := (isCompact_Icc (a := 0) (b := 2 * π)).exists_isMaxOn
    (Set.nonempty_Icc.2 Real.two_pi_pos.le)
    (hΦ.continuous_dual.comp (continuous_H t lam)).continuousOn
  refine ⟨θ, fun θ' => ?_⟩
  obtain ⟨y, hy, he⟩ := (H_periodic t lam).exists_mem_Ico₀ Real.two_pi_pos θ'
  rw [he]
  exact hθ (Set.Ico_subset_Icc_self hy)

lemma dualH_pos (hΦ : IsAbsNorm Φ) (hlam : ∀ j, 0 < lam j) (ht : IsSorted t) {θ : ℝ}
    (hθ : IsMaxΦ Φ t lam θ) : 0 < dual Φ (H t lam θ) := by
  refine lt_of_lt_of_le ?_ (hθ (t 0 + π))
  refine hΦ.dual_pos (k := 0) ?_
  rw [H, show (t 0 + π - t 0) / 2 = π / 2 by ring, Real.sin_pi_div_two, abs_one]
  exact div_pos one_pos (mul_pos (hlam 0) (absW_pos ht 0))

/-- The projection of `V` is bounded by pairing with `H`. -/
lemma sum_le_H (hlam : ∀ j, 0 < lam j) (ht : IsSorted t) (v : Fin (n + 1) → ℝ) (s : ℝ) (j) :
    (-1) ^ (n - j.val) * v j / absW t j * Real.cos (s - t j / 2)
      ≤ H t lam (2 * s - π) j * (lam j * |v j|) := by
  have ha := absW_pos ht j
  have hl := (hlam j).ne'
  refine (le_abs_self _).trans_eq ?_
  rw [abs_mul, abs_div, abs_mul, abs_neg_one_pow, one_mul, abs_of_pos ha, H_eq]
  field_simp

lemma norm_V_le_dual (hΦ : IsAbsNorm Φ) (hlam : ∀ j, 0 < lam j) (ht : IsSorted t) {θ : ℝ}
    (hθ : IsMaxΦ Φ t lam θ) {v : Fin (n + 1) → ℝ} {M : ℝ}
    (hv : Φ (fun j => lam j * |v j|) ≤ M) : ‖V t v‖ ≤ dual Φ (H t lam θ) * M := by
  set s := arg (V t v)
  rw [← re_arg (V t v), re_V]
  refine (sum_le_sum fun j _ => sum_le_H hlam ht v s j).trans ?_
  refine (hΦ.le_dual _ _).trans ?_
  exact mul_le_mul (hθ _) hv (apply_nonneg _ _) (hΦ.dual_nonneg _)

/-- Data with `Φ(λ |b|) ≤ 1` for a given nonnegative `v`. -/
lemma lam_alt (hlam : ∀ j, 0 < lam j) {v : Fin (n + 1) → ℝ} (hv : ∀ j, 0 ≤ v j) (s : ℝ) (j) :
    lam j * |alt t s (fun k => v k / lam k) j| = v j := by
  rw [alt, abs_mul, abs_mul, abs_neg_one_pow, abs_sg, one_mul, one_mul,
    abs_of_nonneg (div_nonneg (hv j) (hlam j).le), mul_div_cancel₀ _ (hlam j).ne']

/-- A pair `(θ, v)` attaining the maximum. -/
structure IsExtremal (Φ : Seminorm ℝ (Fin (n + 1) → ℝ)) (t lam : Fin (n + 1) → ℝ) (θ : ℝ)
    (v : Fin (n + 1) → ℝ) : Prop where
  max : IsMaxΦ Φ t lam θ
  nonneg : ∀ j, 0 ≤ v j
  le_one : Φ v ≤ 1
  pair : ∑ j, H t lam θ j * v j = dual Φ (H t lam θ)

/-- The polynomial determined by an extremal pair. -/
noncomputable def PΦ (t lam : Fin (n + 1) → ℝ) (θ : ℝ) (v : Fin (n + 1) → ℝ) : ℂ[X] :=
  normQ t (alt t ((θ + π) / 2) fun k => v k / lam k)

lemma V_extremal (hΦ : IsAbsNorm Φ) (hlam : ∀ j, 0 < lam j) (ht : IsSorted t) {θ : ℝ}
    {v : Fin (n + 1) → ℝ} (h : IsExtremal Φ t lam θ v) :
    V t (alt t ((θ + π) / 2) fun k => v k / lam k)
      = (dual Φ (H t lam θ) : ℂ) * exp (((θ + π) / 2 : ℝ) * I) := by
  set s := (θ + π) / 2 with hs
  refine eq_of_re ?_ ?_
  · have := norm_V_le_dual hΦ hlam ht h.max (M := 1) (v := alt t s fun k => v k / lam k) (by
      rw [show (fun j => lam j * |alt t s (fun k => v k / lam k) j|) = v from
        funext fun j => lam_alt hlam h.nonneg s j]
      exact h.le_one)
    rwa [mul_one] at this
  · rw [re_V_alt, ← h.pair]
    refine sum_congr rfl fun j _ => ?_
    rw [H_eq', ← hs]
    have := (hlam j).ne'
    have := (absW_pos ht j).ne'
    field_simp

/-- A coordinate whose cosine vanishes carries no mass. -/
lemma extremal_zero (hΦ : IsAbsNorm Φ) (hlam : ∀ j, 0 < lam j) (ht : IsSorted t) {θ : ℝ}
    {v : Fin (n + 1) → ℝ} (h : IsExtremal Φ t lam θ v) {m : Fin (n + 1)}
    (h0 : Real.cos ((θ + π) / 2 - t m / 2) = 0) : v m = 0 := by
  set s := (θ + π) / 2 with hs
  set b := alt t s fun k => v k / lam k with hb
  set b' := Function.update b m (-b m) with hb'
  have hVb := V_extremal hΦ hlam ht h
  rw [← hs, ← hb] at hVb
  have hre : (exp (-(s : ℂ) * I) * V t b').re = dual Φ (H t lam θ) := by
    have h1 : (exp (-(s : ℂ) * I) * V t b).re = dual Φ (H t lam θ) := by
      rw [hVb, mul_left_comm, ← exp_add, neg_mul, neg_add_cancel, exp_zero, mul_one, ofReal_re]
    rw [← h1, re_V, re_V]
    refine sum_congr rfl fun j _ => ?_
    rcases eq_or_ne j m with rfl | hj
    · rw [h0, mul_zero, mul_zero]
    · rw [hb', Function.update_of_ne hj]
  have hn : ‖V t b'‖ ≤ dual Φ (H t lam θ) := by
    have := norm_V_le_dual hΦ hlam ht h.max (M := 1) (v := b') (by
      have : (fun j => lam j * |b' j|) = v := by
        funext j
        have : |b' j| = |b j| := by
          rcases eq_or_ne j m with rfl | hj
          · rw [hb', Function.update_self, abs_neg]
          · rw [hb', Function.update_of_ne hj]
        rw [this]; exact lam_alt hlam h.nonneg s j
      rw [this]; exact h.le_one)
    rwa [mul_one] at this
  have heq : V t b' - V t b = 0 := by rw [eq_of_re hn hre, hVb, sub_self]
  rw [V, V, ← sum_sub_distrib, sum_eq_single m] at heq
  · rw [hb', Function.update_self, ← sub_mul, mul_eq_zero, or_iff_left (exp_ne_zero _),
      ← ofReal_sub, ofReal_eq_zero] at heq
    have h1 : (-1 : ℝ) ^ (n - m.val) * b m / absW t m = 0 := by
      have e : (-1 : ℝ) ^ (n - m.val) * -b m / absW t m
          = -((-1 : ℝ) ^ (n - m.val) * b m / absW t m) := by ring
      rw [e] at heq; linarith
    have h2 : b m = 0 := by
      rcases div_eq_zero_iff.1 h1 with h | h
      · exact (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ (by norm_num))
      · exact absurd h (absW_pos ht m).ne'
    have := lam_alt (t := t) hlam h.nonneg s m
    rw [← hb, h2, abs_zero, mul_zero] at this
    exact this.symm
  · intro j _ hj
    rw [hb', Function.update_of_ne hj, sub_self]
  · simp

/-- Being the normalization of data is a closed condition. -/
lemma isAdm_normQ_of_tendsto (ht : IsSorted t) {ι : Type*} {l : Filter ι} [l.NeBot]
    {bs : ι → Fin (n + 1) → ℝ} {b : Fin (n + 1) → ℝ} (hb : Tendsto bs l (𝓝 b))
    (hL : L t b ≠ 0) (h : ∀ᶠ i in l, IsAdm n (normQ t (bs i))) : IsAdm n (normQ t b) := by
  set ev : (Fin n → ℂ) → Fin (n + 1) → ℂ := fun z k => (∏ i, (X - C (z i))).eval (w t k) with hev
  set K := ev '' (Set.univ.pi fun _ => Metric.sphere (0 : ℂ) 1) with hK
  have hKc : IsClosed K := by
    refine ((isCompact_univ_pi fun _ => isCompact_sphere _ _).image ?_).isClosed
    refine continuous_pi fun k => ?_
    simp only [hev, eval_prod, eval_sub, eval_X, eval_C]
    fun_prop
  have hval : ∀ b k, (normQ t b).eval (w t k)
      = (L t b)⁻¹ * (exp (((n : ℝ) * t k / 2 : ℝ) * I) * (b k : ℂ)) := by
    intro b k
    rw [normQ, eval_mul, eval_C, eval_Q_node ht]
  have hLc : Continuous fun b => L t b := by
    have : (fun b => L t b) = fun b => phase t * V t b := funext fun b => L_eq ht b
    rw [this]
    unfold V
    fun_prop
  have hlim : Tendsto (fun i => fun k => (normQ t (bs i)).eval (w t k)) l
      (𝓝 fun k => (normQ t b).eval (w t k)) := by
    refine tendsto_pi_nhds.2 fun k => ?_
    simp only [hval]
    refine (((hLc.tendsto b).comp hb).inv₀ hL).mul (tendsto_const_nhds.mul ?_)
    exact (continuous_ofReal.tendsto _).comp (tendsto_pi_nhds.1 hb k)
  have hmem : (fun k => (normQ t b).eval (w t k)) ∈ K := by
    refine hKc.mem_of_tendsto hlim (h.mono fun i hi => ?_)
    obtain ⟨z, hz, e⟩ := hi
    exact ⟨z, fun m _ => mem_sphere_zero_iff_norm.2 (hz m), funext fun k => by rw [e]⟩
  obtain ⟨z, hz, he⟩ := hmem
  refine ⟨z, fun m => mem_sphere_zero_iff_norm.1 (hz m trivial), ?_⟩
  refine eq_of_degrees_lt_of_eval_index_eq (s := univ) (v := w t) (w_injective ht).injOn ?_ ?_
    fun k _ => (congrFun he k).symm
  · rw [card_univ, Fintype.card_fin, normQ]
    refine (degree_mul_le _ _).trans_lt ?_
    refine lt_of_le_of_lt (add_le_add degree_C_le le_rfl) ?_
    rw [zero_add]; exact degree_Q ht b
  · have : (∏ i, (X - C (z i))).natDegree = n := by
      rw [natDegree_finsetProd_X_sub_C_eq_card, card_univ, Fintype.card_fin]
    rw [card_univ, Fintype.card_fin]
    refine degree_le_natDegree.trans_lt ?_
    rw [this]
    exact_mod_cast n.lt_succ_self

/-- The polynomial of an extremal pair is admissible. -/
lemma isAdm_PΦ (hΦ : IsAbsNorm Φ) (hlam : ∀ j, 0 < lam j) (ht : IsSorted t) {θ : ℝ}
    {v : Fin (n + 1) → ℝ} (h : IsExtremal Φ t lam θ v) : IsAdm n (PΦ t lam θ v) := by
  set s := (θ + π) / 2 with hs
  set a : ℝ → Fin (n + 1) → ℝ := fun ε k => v k / lam k + ε with ha
  set bs : ℝ → Fin (n + 1) → ℝ := fun ε => alt t (s + ε) (a ε) with hbs
  have hsmall : Tendsto (fun ε : ℝ => ε) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hcos : ∀ j, Tendsto (fun ε => Real.cos (s + ε - t j / 2)) (𝓝[>] (0 : ℝ))
      (𝓝 (Real.cos (s - t j / 2))) := by
    intro j
    have : Continuous fun ε => Real.cos (s + ε - t j / 2) := by fun_prop
    have h1 := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    rwa [add_zero] at h1
  have hlim : Tendsto bs (𝓝[>] (0 : ℝ)) (𝓝 (alt t s fun k => v k / lam k)) := by
    refine tendsto_pi_nhds.2 fun j => ?_
    have haj : Tendsto (fun ε => a ε j) (𝓝[>] (0 : ℝ)) (𝓝 (v j / lam j)) := by
      have := (tendsto_const_nhds (x := v j / lam j)).add hsmall
      rwa [add_zero] at this
    by_cases h0 : Real.cos (s - t j / 2) = 0
    · have hv0 : v j = 0 := extremal_zero hΦ hlam ht h h0
      have e0 : alt t s (fun k => v k / lam k) j = 0 := by
        rw [alt, hv0, zero_div, mul_zero]
      rw [e0]
      refine squeeze_zero_norm (a := fun ε => |a ε j|) (fun ε => ?_) ?_
      · simp only [hbs, alt]
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg_one_pow, abs_sg, one_mul, one_mul]
      · have := haj.abs
        rwa [hv0, zero_div, abs_zero] at this
    · have hsg : ∀ᶠ ε in 𝓝[>] (0 : ℝ), sg (Real.cos (s + ε - t j / 2))
          = sg (Real.cos (s - t j / 2)) := by
        rcases lt_or_gt_of_ne h0 with hneg | hpos
        · filter_upwards [(hcos j).eventually_lt_const hneg] with ε hε
          rw [sg, sg, ite_eq_right (not_le.2 hε), ite_eq_right (not_le.2 hneg)]
        · filter_upwards [(hcos j).eventually_const_lt hpos] with ε hε
          rw [sg, sg, ite_eq_left hε.le, ite_eq_left hpos.le]
      refine Tendsto.congr' (f₁ := fun ε => (-1) ^ (n - j.val) * sg (Real.cos (s - t j / 2))
        * a ε j) ?_ (tendsto_const_nhds.mul haj)
      filter_upwards [hsg] with ε hε
      simp only [hbs, alt, hε]
  have hne : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ j, Real.cos (s + ε - t j / 2) ≠ 0 := by
    rw [eventually_all]
    intro j
    by_cases h0 : Real.cos (s - t j / 2) = 0
    · filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with ε hε
      have hs0 : Real.sin (s - t j / 2) ≠ 0 := by
        intro h
        have := Real.sin_sq_add_cos_sq (s - t j / 2)
        rw [h, h0] at this
        norm_num at this
      rw [show s + ε - t j / 2 = s - t j / 2 + ε by ring, Real.cos_add, h0, zero_mul, zero_sub]
      exact neg_ne_zero.2 (mul_ne_zero hs0 (Real.sin_pos_of_pos_of_lt_pi hε.1 hε.2).ne')
    · exact (hcos j).eventually_ne h0
  have hadm : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsAdm n (normQ t (bs ε)) := by
    filter_upwards [hne, self_mem_nhdsWithin] with ε hε hpos
    have hap : ∀ j, 0 < a ε j := fun j =>
      add_pos_of_nonneg_of_pos (div_nonneg (h.nonneg j) (hlam j).le) hpos
    obtain ⟨i, hi⟩ := exists_omitted ht hε
    exact (alt_omits ht hap hε hi).isAdm
  have hL : L t (alt t s fun k => v k / lam k) ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_L ht, V_extremal hΦ hlam ht h, norm_mul,
      norm_exp_ofReal_mul_I, mul_one, norm_real]
    exact norm_ne_zero_iff.2 (dualH_pos hΦ hlam ht h.max).ne'
  exact isAdm_normQ_of_tendsto ht hlim hL hadm

lemma norm_L_extremal (hΦ : IsAbsNorm Φ) (hlam : ∀ j, 0 < lam j) (ht : IsSorted t) {θ : ℝ}
    {v : Fin (n + 1) → ℝ} (h : IsExtremal Φ t lam θ v) :
    ‖L t (alt t ((θ + π) / 2) fun k => v k / lam k)‖ = dual Φ (H t lam θ) := by
  rw [norm_L ht, V_extremal hΦ hlam ht h, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real,
    Real.norm_of_nonneg (hΦ.dual_nonneg _)]

lemma samp_PΦ (hΦ : IsAbsNorm Φ) (hlam : ∀ j, 0 < lam j) (ht : IsSorted t) {θ : ℝ}
    {v : Fin (n + 1) → ℝ} (h : IsExtremal Φ t lam θ v) :
    samp t lam (PΦ t lam θ v) = (dual Φ (H t lam θ))⁻¹ • v := by
  funext j
  rw [samp, PΦ, eval_normQ_node ht, norm_L_extremal hΦ hlam ht h, ← mul_div_assoc,
    lam_alt hlam h.nonneg, Pi.smul_apply, smul_eq_mul, inv_mul_eq_div]

lemma exists_extremal (hΦ : IsAbsNorm Φ) (hlam : ∀ j, 0 < lam j) (ht : IsSorted t) :
    ∃ θ v, IsExtremal Φ t lam θ v := by
  obtain ⟨θ, hθ⟩ := hΦ.exists_isMaxΦ t lam
  obtain ⟨v, h0, h1, h2⟩ := hΦ.exists_dual_nonneg (H_nonneg hlam ht θ)
  exact ⟨θ, v, hθ, h0, h1, h2⟩

/-- Every admissible polynomial has sampled norm at least `1 / R_Φ`. -/
lemma lower_boundΦ (hΦ : IsAbsNorm Φ) (hlam : ∀ j, 0 < lam j) (ht : IsSorted t) {θ : ℝ}
    (hθ : IsMaxΦ Φ t lam θ) {P : ℂ[X]} (hP : IsAdm n P) :
    (dual Φ (H t lam θ))⁻¹ ≤ Φ (samp t lam P) := by
  obtain ⟨b, hb, hab, _⟩ := admissible_data ht hP
  have := norm_V_le_dual hΦ hlam ht hθ (M := Φ (samp t lam P)) (v := b) (by
    unfold samp; simp only [hab]; exact le_rfl)
  rw [hb] at this
  rwa [inv_le_iff_one_le_mul₀ (dualH_pos hΦ hlam ht hθ), mul_comm]

/-- Every minimizer comes from an extremal pair. -/
lemma eq_PΦ_of_le (hΦ : IsAbsNorm Φ) (hlam : ∀ j, 0 < lam j) (ht : IsSorted t) {θ : ℝ}
    (hθ : IsMaxΦ Φ t lam θ) {P : ℂ[X]} (hP : IsAdm n P)
    (hM : Φ (samp t lam P) ≤ (dual Φ (H t lam θ))⁻¹) :
    ∃ θ' v, IsExtremal Φ t lam θ' v ∧ P = PΦ t lam θ' v := by
  obtain ⟨b, hb, hab, hPb⟩ := admissible_data ht hP
  set R := dual Φ (H t lam θ) with hR
  have hR0 : 0 < R := dualH_pos hΦ hlam ht hθ
  set s := arg (V t b) with hs
  set θ' := 2 * s - π with hθ'
  have hθs : (θ' + π) / 2 = s := by rw [hθ']; ring
  set v : Fin (n + 1) → ℝ := fun j => R * (lam j * |b j|) with hv
  have hsum : ∑ j, (-1) ^ (n - j.val) * b j / absW t j * Real.cos (s - t j / 2) = 1 := by
    rw [← re_V, hs, re_arg, hb]
  have hsamp : (fun j => lam j * |b j|) = samp t lam P := by
    funext j; rw [hab]; rfl
  have hv1 : Φ v ≤ 1 := by
    have : v = R • samp t lam P := by rw [← hsamp]; rfl
    rw [this, map_smul_eq_mul, Real.norm_of_nonneg hR0.le]
    have := mul_le_mul_of_nonneg_left hM hR0.le
    rwa [mul_inv_cancel₀ hR0.ne'] at this
  have hHv : ∑ j, H t lam θ' j * v j = R * ∑ j, H t lam θ' j * (lam j * |b j|) := by
    rw [mul_sum]; exact sum_congr rfl fun j _ => by rw [hv]; ring
  have h1 : 1 ≤ ∑ j, H t lam θ' j * (lam j * |b j|) :=
    hsum ▸ sum_le_sum fun j _ => sum_le_H hlam ht b s j
  have h2 : ∑ j, H t lam θ' j * v j ≤ dual Φ (H t lam θ') := by
    refine (hΦ.le_dual _ _).trans ?_
    exact mul_le_of_le_one_right (hΦ.dual_nonneg _) hv1
  have hmax : IsMaxΦ Φ t lam θ' := by
    have h3 : R ≤ dual Φ (H t lam θ') := by
      refine le_trans ?_ h2
      rw [hHv]
      exact le_mul_of_one_le_right hR0.le h1
    exact fun x => (hθ x).trans h3
  have hR' : dual Φ (H t lam θ') = R := le_antisymm (hθ _) (hmax _)
  have h4 : ∑ j, H t lam θ' j * (lam j * |b j|) = 1 := by
    refine le_antisymm ?_ h1
    rw [hHv, hR'] at h2
    exact (mul_le_iff_le_one_right hR0).1 h2
  have hext : IsExtremal Φ t lam θ' v :=
    ⟨hmax, fun j => mul_nonneg hR0.le (mul_nonneg (hlam j).le (abs_nonneg _)), hv1, by
      rw [hHv, h4, mul_one, hR']⟩
  refine ⟨θ', v, hext, ?_⟩
  have heq := (sum_eq_sum_iff_of_le fun j _ => sum_le_H hlam ht b s j).1 (hsum.trans h4.symm)
  have hb' : b = fun j => R⁻¹ * alt t s (fun k => v k / lam k) j := by
    funext j
    have ha := (absW_pos ht j).ne'
    have hl := (hlam j).ne'
    have hvl : v j / lam j = R * |b j| := by rw [hv]; field_simp
    rw [alt, hvl]
    by_cases hc : Real.cos (s - t j / 2) = 0
    · have h5 := extremal_zero hΦ hlam ht hext (m := j) (by rw [hθs]; exact hc)
      have h6 : |b j| = 0 := by
        rw [hv] at h5
        exact (mul_eq_zero.1 ((mul_eq_zero.1 h5).resolve_left hR0.ne')).resolve_left hl
      rw [abs_eq_zero.1 h6]; simp
    · have h5 := heq j (mem_univ j)
      rw [← hθ', H_eq] at h5
      have h6 : (-1) ^ (n - j.val) * b j = sg (Real.cos (s - t j / 2)) * |b j| := by
        refine mul_right_cancel₀ (div_ne_zero hc ha) ?_
        have e : |Real.cos (s - t j / 2)| / (lam j * absW t j) * (lam j * |b j|)
            = sg (Real.cos (s - t j / 2)) * |b j| * (Real.cos (s - t j / 2) / absW t j) := by
          rw [← sg_mul_self]; field_simp
        rw [e] at h5
        rw [← h5]; ring
      have e : R⁻¹ * ((-1) ^ (n - j.val) * sg (Real.cos (s - t j / 2)) * (R * |b j|))
          = (-1) ^ (n - j.val) * (sg (Real.cos (s - t j / 2)) * |b j|) := by
        field_simp
      rw [e, ← h6, ← mul_assoc, neg_one_pow_sq, one_mul]
  rw [PΦ, hθs, hPb]
  conv_lhs => rw [hb']
  exact eq_Pmin_of_le.normQ_smul _ (inv_ne_zero hR0.ne')

/-- **Theorem 3, formula (8)**: the minimum of the sampled norm is `1 / max Φ*(H)`, and the
minimizers are the polynomials of the extremal pairs. -/
theorem theorem_three (hΦ : IsAbsNorm Φ) (hlam : ∀ j, 0 < lam j) (ht : IsSorted t) {θ : ℝ}
    (hθ : IsMaxΦ Φ t lam θ) :
    0 < dual Φ (H t lam θ) ∧
    IsLeast {M | ∃ P, IsAdm n P ∧ Φ (samp t lam P) = M} (dual Φ (H t lam θ))⁻¹ ∧
    ∀ P, (IsAdm n P ∧ Φ (samp t lam P) = (dual Φ (H t lam θ))⁻¹) ↔
      ∃ θ' v, IsExtremal Φ t lam θ' v ∧ P = PΦ t lam θ' v := by
  have hR := dualH_pos hΦ hlam ht hθ
  have key : ∀ θ' v, IsExtremal Φ t lam θ' v →
      IsAdm n (PΦ t lam θ' v) ∧ Φ (samp t lam (PΦ t lam θ' v)) = (dual Φ (H t lam θ))⁻¹ := by
    intro θ' v h
    have hR' : dual Φ (H t lam θ') = dual Φ (H t lam θ) := le_antisymm (hθ _) (h.max _)
    have hadm := isAdm_PΦ hΦ hlam ht h
    refine ⟨hadm, le_antisymm ?_ (lower_boundΦ hΦ hlam ht hθ hadm)⟩
    rw [samp_PΦ hΦ hlam ht h, map_smul_eq_mul, hR', norm_inv, Real.norm_of_nonneg hR.le]
    exact mul_le_of_le_one_right (inv_nonneg.2 hR.le) h.le_one
  obtain ⟨θ1, v1, h1⟩ := exists_extremal hΦ hlam ht
  refine ⟨hR, ⟨⟨_, key θ1 v1 h1⟩, ?_⟩, fun P => ⟨fun h => ?_, ?_⟩⟩
  · rintro M ⟨P, hP, rfl⟩
    exact lower_boundΦ hΦ hlam ht hθ hP
  · exact eq_PΦ_of_le hΦ hlam ht hθ h.1 h.2.le
  · rintro ⟨θ', v, h, rfl⟩
    exact key θ' v h

/-! ### Gaps as coordinates -/

/-- The open simplex of gap vectors. -/
def gapSet (n : ℕ) : Set (Fin (n + 1) → ℝ) := {d | (∀ k, 0 < d k) ∧ ∑ k, d k = 2 * π}

/-- Angles with `t_0 = 0` and gaps `d`. -/
noncomputable def tg (d : Fin (n + 1) → ℝ) (j : Fin (n + 1)) : ℝ := ∑ k ∈ Iio j, d k

/-- The angular distance from node `j` to node `j + m`. -/
noncomputable def pos (d : Fin (n + 1) → ℝ) (j m : Fin (n + 1)) : ℝ := ∑ l ∈ Iio m, d (j + l)

lemma Iio_succ (i : Fin n) : Iio i.succ = insert i.castSucc (Iio i.castSucc) := by
  ext k
  simp only [mem_Iio, mem_insert, Fin.lt_def, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]
  omega

lemma sum_Iio_succ (f : Fin (n + 1) → ℝ) (i : Fin n) :
    ∑ k ∈ Iio i.succ, f k = f i.castSucc + ∑ k ∈ Iio i.castSucc, f k := by
  rw [Iio_succ, sum_insert (by simp)]

lemma Iio_last_sum (f : Fin (n + 1) → ℝ) :
    ∑ k, f k = f (Fin.last n) + ∑ k ∈ Iio (Fin.last n), f k := by
  have : (univ : Finset (Fin (n + 1))) = insert (Fin.last n) (Iio (Fin.last n)) := by
    ext k
    simp only [mem_univ, mem_insert, mem_Iio, true_iff]
    exact (Fin.le_last k).eq_or_lt
  rw [this, sum_insert (by simp)]

lemma tg_zero (d : Fin (n + 1) → ℝ) : tg d 0 = 0 := by
  have : Iio (0 : Fin (n + 1)) = ∅ := by
    ext k; simp
  rw [tg, this, sum_empty]

lemma nxt_tg {d : Fin (n + 1) → ℝ} (hd : d ∈ gapSet n) (j) : nxt (tg d) j - tg d j = d j := by
  induction j using Fin.lastCases with
  | last =>
    rw [nxt, ite_eq_left rfl, tg_zero, zero_add, ← hd.2, Iio_last_sum d, tg]; ring
  | cast i =>
    rw [nxt, ite_eq_right (Fin.castSucc_lt_last i).ne, Fin.coeSucc_eq_succ, tg, tg, sum_Iio_succ]; ring

lemma isSorted_tg {d : Fin (n + 1) → ℝ} (hd : d ∈ gapSet n) : IsSorted (tg d) := by
  refine ⟨Fin.strictMono_iff_lt_succ.2 fun i => ?_, ?_⟩
  · unfold tg
    rw [sum_Iio_succ]
    exact lt_add_of_pos_left _ (hd.1 _)
  · rw [tg_zero, zero_add, ← hd.2, Iio_last_sum d, tg]
    exact lt_add_of_pos_left _ (hd.1 _)

/-- Every sorted set of angles is a rotation of `tg` of its gaps. -/
lemma sorted_eq_tg {t : Fin (n + 1) → ℝ} (ht : IsSorted t) :
    (fun j => nxt t j - t j) ∈ gapSet n ∧ ∀ j, t j = t 0 + tg (fun k => nxt t k - t k) j := by
  refine ⟨⟨fun k => sub_pos.2 (lt_nxt ht k), sum_gaps t⟩, fun j => ?_⟩
  induction j using Fin.induction with
  | zero => rw [tg_zero, add_zero]
  | succ i ih =>
    have : tg (fun k => nxt t k - t k) i.succ
        = (nxt t i.castSucc - t i.castSucc) + tg (fun k => nxt t k - t k) i.castSucc :=
      sum_Iio_succ _ i
    rw [this, nxt, ite_eq_right (Fin.castSucc_lt_last i).ne, Fin.coeSucc_eq_succ]
    linarith

lemma pos_modeq {d : Fin (n + 1) → ℝ} (hd : d ∈ gapSet n) (j m) :
    ∃ q : ℤ, pos d j m = tg d (j + m) - tg d j + q * (2 * π) := by
  induction m using Fin.induction with
  | zero =>
    have : Iio (0 : Fin (n + 1)) = ∅ := by ext k; simp
    exact ⟨0, by rw [pos, this, sum_empty, add_zero, sub_self, Int.cast_zero, zero_mul, add_zero]⟩
  | succ i ih =>
    obtain ⟨q, hq⟩ := ih
    have h1 : pos d j i.succ = d (j + i.castSucc) + pos d j i.castSucc :=
      sum_Iio_succ (fun l => d (j + l)) i
    have h2 := nxt_tg hd (j + i.castSucc)
    have h3 : j + i.castSucc + 1 = j + i.succ := by rw [add_assoc, Fin.coeSucc_eq_succ]
    unfold nxt at h2
    split_ifs at h2 with h
    · refine ⟨q + 1, ?_⟩
      rw [← h3, h, Fin.last_add_one, h1, hq]
      rw [h, tg_zero, zero_add] at h2
      rw [h, tg_zero, ← h2]; push_cast; ring
    · refine ⟨q, ?_⟩
      rw [h3] at h2
      rw [h1, hq, ← h2]; ring

lemma pos_nonneg {d : Fin (n + 1) → ℝ} (hd : d ∈ gapSet n) (j m) : 0 ≤ pos d j m :=
  sum_nonneg fun _ _ => (hd.1 _).le

lemma pos_add_le {d : Fin (n + 1) → ℝ} (hd : d ∈ gapSet n) (j r : Fin (n + 1)) :
    pos d j r + d (j + r) ≤ 2 * π := by
  have h1 : ∑ l, d (j + l) = 2 * π := by
    rw [← hd.2]; exact Equiv.sum_comp (Equiv.addLeft j) d
  have h2 : pos d j r + d (j + r) = ∑ l ∈ insert r (Iio r), d (j + l) := by
    rw [sum_insert (by simp), pos, add_comm]
  rw [h2, ← h1]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => (hd.1 _).le

lemma pos_lt {d : Fin (n + 1) → ℝ} (hd : d ∈ gapSet n) (j m) : pos d j m < 2 * π := by
  have := pos_add_le hd j m
  linarith [hd.1 (j + m)]

lemma pos_pos {d : Fin (n + 1) → ℝ} (hd : d ∈ gapSet n) (j) {m : Fin (n + 1)} (hm : m ≠ 0) :
    0 < pos d j m :=
  sum_pos (fun _ _ => hd.1 _) ⟨0, mem_Iio.2 (Fin.pos_iff_ne_zero.2 hm)⟩

lemma sin_half_pos {d : Fin (n + 1) → ℝ} (hd : d ∈ gapSet n) (j) {m : Fin (n + 1)} (hm : m ≠ 0) :
    0 < Real.sin (pos d j m / 2) :=
  Real.sin_pos_of_pos_of_lt_pi (by linarith [pos_pos hd j hm]) (by linarith [pos_lt hd j m])

lemma abs_sin_add_int (x : ℝ) (q : ℤ) :
    |Real.sin ((x + q * (2 * π)) / 2)| = |Real.sin (x / 2)| := by
  rw [show (x + q * (2 * π)) / 2 = x / 2 + q * π by ring, Real.sin_add_int_mul_pi, abs_mul,
    abs_neg_one_zpow, one_mul]

lemma absW_tg {d : Fin (n + 1) → ℝ} (hd : d ∈ gapSet n) (j) :
    absW (tg d) j = ∏ m ∈ univ.erase 0, 2 * Real.sin (pos d j m / 2) := by
  rw [absW_eq]
  refine prod_bij' (fun k _ => k - j) (fun m _ => j + m) (fun k hk => ?_) (fun m hm => ?_)
    (fun k _ => add_sub_cancel _ _) (fun m _ => add_sub_cancel_left _ _) fun k hk => ?_
  · exact mem_erase.2 ⟨sub_ne_zero.2 (mem_erase.1 hk).1, mem_univ _⟩
  · exact mem_erase.2 ⟨fun h => (mem_erase.1 hm).1 (add_left_cancel (h.trans (add_zero j).symm)),
      mem_univ _⟩
  · have hm : k - j ≠ 0 := sub_ne_zero.2 (mem_erase.1 hk).1
    congr 1
    obtain ⟨q, hq⟩ := pos_modeq hd j (k - j)
    rw [add_sub_cancel] at hq
    rw [← abs_of_pos (sin_half_pos hd j hm), hq, abs_sin_add_int,
      show (tg d j - tg d k) / 2 = -((tg d k - tg d j) / 2) by ring, Real.sin_neg, abs_neg]

/-- The evaluation point at fraction `a` of gap `i`. -/
noncomputable def pt (d : Fin (n + 1) → ℝ) (i : Fin (n + 1)) (a : ℝ) : ℝ := tg d i + a * d i

/-- `H_j` at `pt d i a`, in the coordinates relative to node `j`. -/
lemma H_pt {d : Fin (n + 1) → ℝ} (hd : d ∈ gapSet n) (lam : Fin (n + 1) → ℝ) (i j) {a : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    H (tg d) lam (pt d i a) j
      = Real.sin ((pos d j (i - j) + a * d (j + (i - j))) / 2)
        / (lam j * ∏ m ∈ univ.erase 0, 2 * Real.sin (pos d j m / 2)) := by
  rw [H, absW_tg hd]
  congr 1
  obtain ⟨q, hq⟩ := pos_modeq hd j (i - j)
  rw [add_sub_cancel] at hq ⊢
  have h1 : pt d i a - tg d j = pos d j (i - j) + a * d i + (-q : ℤ) * (2 * π) := by
    rw [hq, pt]; push_cast; ring
  rw [h1, abs_sin_add_int, abs_of_nonneg]
  have h2 := pos_add_le hd j (i - j)
  rw [add_sub_cancel] at h2
  have h3 := pos_nonneg hd j (i - j)
  have h4 := hd.1 i
  have h5 : a * d i ≤ d i := mul_le_of_le_one_left h4.le ha1
  exact Real.sin_nonneg_of_nonneg_of_le_pi
    (by linarith [mul_nonneg ha0 h4.le]) (by linarith)

/-! ### The convex functions behind the concavity -/

lemma strictConcaveOn_log_sin :
    StrictConcaveOn ℝ (Set.Ioo 0 π) fun x => Real.log (Real.sin x) := by
  refine ⟨convex_Ioo _ _, fun x hx y hy hxy a b ha hb hab => ?_⟩
  have hsx := Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2
  have hsy := Real.sin_pos_of_pos_of_lt_pi hy.1 hy.2
  have h1 := strictConcaveOn_sin_Icc.2 (Set.Ioo_subset_Icc_self hx) (Set.Ioo_subset_Icc_self hy)
    hxy ha hb hab
  have h2 := strictConcaveOn_log_Ioi.concaveOn.2 hsx hsy ha.le hb.le hab
  simp only [smul_eq_mul] at h1 h2 ⊢
  exact h2.trans_lt (Real.log_lt_log (by positivity) h1)

/-- `-log sin`. -/
noncomputable def A (x : ℝ) : ℝ := -Real.log (Real.sin x)

lemma strictConvexOn_A : StrictConvexOn ℝ (Set.Ioo 0 π) A := strictConcaveOn_log_sin.neg

lemma hasDerivAt_log_sin_comp {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x)
    (h : Real.sin (f x) ≠ 0) :
    HasDerivAt (fun y => Real.log (Real.sin (f y))) (f' * (Real.cos (f x) / Real.sin (f x))) x := by
  refine (hf.sin.log h).congr_deriv ?_
  ring

lemma hasDerivAt_cot_comp {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x)
    (h : Real.sin (f x) ≠ 0) :
    HasDerivAt (fun y => Real.cos (f y) / Real.sin (f y)) (-f' / Real.sin (f x) ^ 2) x := by
  refine (hf.cos.div hf.sin h).congr_deriv ?_
  have := Real.sin_sq_add_cos_sq (f x)
  congr 1
  linear_combination (-f') * this

lemma sin_mul_lt {b x : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (hx : x ∈ Set.Ioo 0 π) :
    b * Real.sin x < Real.sin (b * x) := by
  have := strictConcaveOn_sin_Icc.2 (x := 0) (y := x) ⟨le_rfl, Real.pi_pos.le⟩
    (Set.Ioo_subset_Icc_self hx) hx.1.ne (sub_pos.2 hb1) hb0 (sub_add_cancel 1 b)
  simpa using this

lemma strictConvexOn_ratio {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) :
    StrictConvexOn ℝ (Set.Ioo 0 π)
      fun x => Real.log (Real.sin (b * x)) - Real.log (Real.sin x) := by
  have hsin : ∀ x ∈ Set.Ioo 0 π, 0 < Real.sin x ∧ 0 < Real.sin (b * x) := by
    intro x hx
    refine ⟨Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2, Real.sin_pos_of_pos_of_lt_pi
      (mul_pos hb0 hx.1) ?_⟩
    exact (mul_lt_of_lt_one_left hx.1 hb1).trans hx.2
  set f' : ℝ → ℝ := fun x => b * (Real.cos (b * x) / Real.sin (b * x))
    - 1 * (Real.cos x / Real.sin x) with hf'
  have hd : ∀ x ∈ Set.Ioo 0 π, HasDerivAt
      (fun x => Real.log (Real.sin (b * x)) - Real.log (Real.sin x)) (f' x) x := by
    intro x hx
    have h1 : HasDerivAt (fun y => b * y) b x := by simpa using (hasDerivAt_id x).const_mul b
    exact (hasDerivAt_log_sin_comp h1 (hsin x hx).2.ne').sub
      (hasDerivAt_log_sin_comp (hasDerivAt_id x) (hsin x hx).1.ne')
  have hd' : ∀ x ∈ Set.Ioo 0 π, HasDerivAt f'
      (b * (-b / Real.sin (b * x) ^ 2) - 1 * (-1 / Real.sin x ^ 2)) x := by
    intro x hx
    have h1 : HasDerivAt (fun y => b * y) b x := by simpa using (hasDerivAt_id x).const_mul b
    exact ((hasDerivAt_cot_comp h1 (hsin x hx).2.ne').const_mul b).sub
      ((hasDerivAt_cot_comp (hasDerivAt_id x) (hsin x hx).1.ne').const_mul 1)
  have hmono : StrictMonoOn f' (Set.Ioo 0 π) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioo _ _)
      (f' := fun x => b * (-b / Real.sin (b * x) ^ 2) - 1 * (-1 / Real.sin x ^ 2))
      (fun x hx => (hd' x hx).continuousAt.continuousWithinAt) (fun x hx => ?_) fun x hx => ?_
    · rw [interior_Ioo] at hx; exact (hd' x hx).hasDerivWithinAt
    · rw [interior_Ioo] at hx
      obtain ⟨h1, h2⟩ := hsin x hx
      have h3 := sin_mul_lt hb0 hb1 hx
      have h4 : (b * Real.sin x) ^ 2 < Real.sin (b * x) ^ 2 :=
        pow_lt_pow_left₀ h3 (mul_pos hb0 h1).le two_ne_zero
      have e : b * (-b / Real.sin (b * x) ^ 2) - 1 * (-1 / Real.sin x ^ 2)
          = (Real.sin (b * x) ^ 2 - (b * Real.sin x) ^ 2)
            / (Real.sin (b * x) ^ 2 * Real.sin x ^ 2) := by
        field_simp
        ring
      rw [e]
      exact div_pos (sub_pos.2 h4) (by positivity)
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ioo _ _)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt) ?_
  rw [interior_Ioo]
  exact hmono.congr fun x hx => (hd x hx).deriv.symm

/-- The term grouping the numerator with both endpoint chords. -/
noncomputable def Fa (a : ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.log (Real.sin ((1 - a) * p.1 + a * p.2)) - Real.log (Real.sin p.1)
    - Real.log (Real.sin p.2)

lemma strictConvexOn_Fa {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    StrictConvexOn ℝ (Set.Ioo 0 π ×ˢ Set.Ioo 0 π) (Fa a) := by
  refine ⟨(convex_Ioo _ _).prod (convex_Ioo _ _), fun p hp q hq hpq α β hα hβ hαβ => ?_⟩
  set u := q.1 - p.1 with hu
  set v := q.2 - p.2 with hv
  set X : ℝ → ℝ := fun τ => p.1 + τ * u with hX
  set Y : ℝ → ℝ := fun τ => p.2 + τ * v with hY
  set M : ℝ → ℝ := fun τ => (1 - a) * X τ + a * Y τ with hM
  have hmem : ∀ τ ∈ Set.Icc (0 : ℝ) 1, X τ ∈ Set.Ioo 0 π ∧ Y τ ∈ Set.Ioo 0 π
      ∧ M τ ∈ Set.Ioo 0 π := by
    intro τ hτ
    have h1 : X τ ∈ Set.Ioo 0 π := by
      have := (convex_Ioo (0 : ℝ) π) hp.1 hq.1 (sub_nonneg.2 hτ.2) hτ.1 (sub_add_cancel 1 τ)
      have e : X τ = (1 - τ) • p.1 + τ • q.1 := by simp only [hX, hu, smul_eq_mul]; ring
      rwa [e]
    have h2 : Y τ ∈ Set.Ioo 0 π := by
      have := (convex_Ioo (0 : ℝ) π) hp.2 hq.2 (sub_nonneg.2 hτ.2) hτ.1 (sub_add_cancel 1 τ)
      have e : Y τ = (1 - τ) • p.2 + τ • q.2 := by simp only [hY, hv, smul_eq_mul]; ring
      rwa [e]
    exact ⟨h1, h2, (convex_Ioo (0 : ℝ) π) h1 h2 (sub_nonneg.2 ha1.le) ha0.le (sub_add_cancel 1 a)⟩
  have hs : ∀ x ∈ Set.Ioo (0 : ℝ) π, 0 < Real.sin x := fun x hx =>
    Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2
  have dX : ∀ τ, HasDerivAt X u τ := fun τ => by
    simpa [hX] using ((hasDerivAt_id τ).mul_const u).const_add p.1
  have dY : ∀ τ, HasDerivAt Y v τ := fun τ => by
    simpa [hY] using ((hasDerivAt_id τ).mul_const v).const_add p.2
  have dM : ∀ τ, HasDerivAt M ((1 - a) * u + a * v) τ := fun τ =>
    ((dX τ).const_mul _).add ((dY τ).const_mul _)
  set m' := (1 - a) * u + a * v with hm'
  set g : ℝ → ℝ := fun τ => Real.log (Real.sin (M τ)) - Real.log (Real.sin (X τ))
    - Real.log (Real.sin (Y τ)) with hg
  set g' : ℝ → ℝ := fun τ => m' * (Real.cos (M τ) / Real.sin (M τ))
    - u * (Real.cos (X τ) / Real.sin (X τ)) - v * (Real.cos (Y τ) / Real.sin (Y τ)) with hg'
  have hd : ∀ τ ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (g' τ) τ := by
    intro τ hτ
    obtain ⟨h1, h2, h3⟩ := hmem τ hτ
    exact ((hasDerivAt_log_sin_comp (dM τ) (hs _ h3).ne').sub
      (hasDerivAt_log_sin_comp (dX τ) (hs _ h1).ne')).sub
      (hasDerivAt_log_sin_comp (dY τ) (hs _ h2).ne')
  have hd' : ∀ τ ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g'
      (m' * (-m' / Real.sin (M τ) ^ 2) - u * (-u / Real.sin (X τ) ^ 2)
        - v * (-v / Real.sin (Y τ) ^ 2)) τ := by
    intro τ hτ
    obtain ⟨h1, h2, h3⟩ := hmem τ hτ
    exact (((hasDerivAt_cot_comp (dM τ) (hs _ h3).ne').const_mul m').sub
      ((hasDerivAt_cot_comp (dX τ) (hs _ h1).ne').const_mul u)).sub
      ((hasDerivAt_cot_comp (dY τ) (hs _ h2).ne').const_mul v)
  have huv : u ≠ 0 ∨ v ≠ 0 := by
    by_contra h
    push Not at h
    exact hpq (Prod.ext (sub_eq_zero.1 h.1).symm (sub_eq_zero.1 h.2).symm)
  have hpos : ∀ τ ∈ Set.Icc (0 : ℝ) 1, 0 < m' * (-m' / Real.sin (M τ) ^ 2)
      - u * (-u / Real.sin (X τ) ^ 2) - v * (-v / Real.sin (Y τ) ^ 2) := by
    intro τ hτ
    obtain ⟨h1, h2, h3⟩ := hmem τ hτ
    set sx := Real.sin (X τ) with hsx
    set sy := Real.sin (Y τ) with hsy
    set sm := Real.sin (M τ) with hsm
    have px : 0 < sx := hs _ h1
    have py : 0 < sy := hs _ h2
    have pm : 0 < sm := hs _ h3
    have hconc : (1 - a) * sx + a * sy ≤ sm :=
      strictConcaveOn_sin_Icc.concaveOn.2 (Set.Ioo_subset_Icc_self h1)
        (Set.Ioo_subset_Icc_self h2) (sub_nonneg.2 ha1.le) ha0.le (sub_add_cancel 1 a)
    set P := u / sx with hP
    set Q := v / sy with hQ
    have hPQ : 0 < P ^ 2 + Q ^ 2 := by
      rcases huv with h | h
      · exact add_pos_of_pos_of_nonneg (pow_two_pos_of_ne_zero (div_ne_zero h px.ne'))
          (sq_nonneg _)
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _)
          (pow_two_pos_of_ne_zero (div_ne_zero h py.ne'))
    have hm : m' = ((1 - a) * sx) * P + (a * sy) * Q := by
      rw [hm', hP, hQ]; field_simp
    have cs : m' ^ 2 ≤ (((1 - a) * sx) ^ 2 + (a * sy) ^ 2) * (P ^ 2 + Q ^ 2) := by
      rw [hm]; nlinarith [sq_nonneg ((1 - a) * sx * Q - a * sy * P)]
    have lt : ((1 - a) * sx) ^ 2 + (a * sy) ^ 2 < sm ^ 2 := by
      have h5 : 0 < ((1 - a) * sx) * (a * sy) :=
        mul_pos (mul_pos (sub_pos.2 ha1) px) (mul_pos ha0 py)
      have h6 : ((1 - a) * sx + a * sy) ^ 2 ≤ sm ^ 2 :=
        pow_le_pow_left₀ (add_nonneg (mul_nonneg (sub_nonneg.2 ha1.le) px.le)
          (mul_nonneg ha0.le py.le)) hconc 2
      nlinarith
    have : m' ^ 2 < sm ^ 2 * (P ^ 2 + Q ^ 2) :=
      cs.trans_lt (mul_lt_mul_of_pos_right lt hPQ)
    have e : m' * (-m' / sm ^ 2) - u * (-u / sx ^ 2) - v * (-v / sy ^ 2)
        = (sm ^ 2 * (P ^ 2 + Q ^ 2) - m' ^ 2) / sm ^ 2 := by
      rw [hP, hQ]; field_simp; ring
    rw [e]
    exact div_pos (sub_pos.2 this) (pow_pos pm 2)
  have hsc : StrictConvexOn ℝ (Set.Icc (0 : ℝ) 1) g := by
    refine StrictMonoOn.strictConvexOn_of_deriv (convex_Icc _ _)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt) ?_
    have hmono : StrictMonoOn g' (Set.Icc (0 : ℝ) 1) := by
      refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
        (fun x hx => (hd' x hx).continuousAt.continuousWithinAt)
        (fun x hx => (hd' x (interior_subset hx)).hasDerivWithinAt)
        fun x hx => hpos x (interior_subset hx)
    exact (hmono.mono interior_subset).congr fun x hx => (hd x (interior_subset hx)).deriv.symm
  have h01 := hsc.2 (x := 0) (y := 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_ne_one
    hα hβ hαβ
  have e0 : g 0 = Fa a p := by simp [hg, hM, hX, hY, Fa]
  have e1 : g 1 = Fa a q := by simp [hg, hM, hX, hY, Fa, hu, hv]
  have eβ : g (α • (0 : ℝ) + β • 1) = Fa a (α • p + β • q) := by
    have hα' : α = 1 - β := eq_sub_of_add_eq hαβ
    have h1 : X β = α * p.1 + β * q.1 := by simp only [hX, hu, hα']; ring
    have h2 : Y β = α * p.2 + β * q.2 := by simp only [hY, hv, hα']; ring
    simp only [smul_eq_mul, mul_zero, mul_one, zero_add, hg, hM, h1, h2, Fa, Prod.fst_add,
      Prod.smul_fst, Prod.snd_add, Prod.smul_snd]
  rwa [eβ, e0, e1] at h01

/-! ### Jensen inequalities in the gaps -/

section Jensen

variable {ι : Type*} (S : Finset ι) (c : ι → ℝ) (d : ι → Fin (n + 1) → ℝ)

/-- The barycentre of gap vectors. -/
noncomputable def bary : Fin (n + 1) → ℝ := fun k => ∑ x ∈ S, c x * d x k

/-- The hypotheses of the Jensen inequalities. -/
structure Weights : Prop where
  pos : ∀ x ∈ S, 0 < c x
  sum : ∑ x ∈ S, c x = 1
  mem : ∀ x ∈ S, d x ∈ gapSet n

variable {S c d}

lemma Weights.bary_mem (h : Weights S c d) : bary S c d ∈ gapSet n := by
  have hne : S.Nonempty := by
    by_contra h0
    have := h.sum
    rw [not_nonempty_iff_eq_empty.1 h0, sum_empty] at this
    exact zero_ne_one this
  refine ⟨fun k => sum_pos (fun x hx => mul_pos (h.pos x hx) ((h.mem x hx).1 k)) hne, ?_⟩
  unfold bary
  rw [sum_comm]
  simp only [← mul_sum]
  rw [sum_congr rfl fun x hx => by rw [(h.mem x hx).2], ← sum_mul, h.sum, one_mul]

lemma pos_bary (j m : Fin (n + 1)) : pos (bary S c d) j m = ∑ x ∈ S, c x * pos (d x) j m := by
  unfold pos bary
  rw [sum_comm]
  simp only [mul_sum]

/-- Jensen for a convex function of one coordinate, with strictness. -/
lemma jensen_term {E : Type*} [AddCommGroup E] [Module ℝ E] {D : Set E} {f : E → ℝ}
    (hf : StrictConvexOn ℝ D f) (h : Weights S c d) {q : ι → E} (hq : ∀ x ∈ S, q x ∈ D)
    {z : E} (hz : z = ∑ x ∈ S, c x • q x) :
    f z ≤ ∑ x ∈ S, c x * f (q x) ∧
    ((∃ a ∈ S, ∃ b ∈ S, q a ≠ q b) → f z < ∑ x ∈ S, c x * f (q x)) := by
  subst hz
  refine ⟨?_, fun hne => ?_⟩
  · simpa only [smul_eq_mul] using
      hf.convexOn.map_sum_le (fun x hx => (h.pos x hx).le) h.sum hq
  · simpa only [smul_eq_mul] using hf.map_sum_lt h.pos h.sum hq hne

lemma pos_half_mem (h : Weights S c d) (j : Fin (n + 1)) {m : Fin (n + 1)} (hm : m ≠ 0) :
    ∀ x ∈ S, pos (d x) j m / 2 ∈ Set.Ioo 0 π := fun x hx =>
  ⟨by linarith [pos_pos (h.mem x hx) j hm], by linarith [pos_lt (h.mem x hx) j m]⟩

lemma pos_half_bary (j m : Fin (n + 1)) :
    pos (bary S c d) j m / 2 = ∑ x ∈ S, c x • (pos (d x) j m / 2) := by
  rw [pos_bary, sum_div]
  exact sum_congr rfl fun x _ => by rw [smul_eq_mul, mul_div_assoc]

/-- Jensen for the chord terms `-log sin (pos m / 2)`, `m` in a set `T`. -/
lemma jensen_chords (h : Weights S c d) (j : Fin (n + 1)) {T : Finset (Fin (n + 1))}
    (hT : ∀ m ∈ T, m ≠ 0) :
    ∑ m ∈ T, A (pos (bary S c d) j m / 2) ≤ ∑ x ∈ S, c x * ∑ m ∈ T, A (pos (d x) j m / 2) ∧
    (∀ m ∈ T, (∃ a ∈ S, ∃ b ∈ S, pos (d a) j m ≠ pos (d b) j m) →
      ∑ m ∈ T, A (pos (bary S c d) j m / 2)
        < ∑ x ∈ S, c x * ∑ m ∈ T, A (pos (d x) j m / 2)) := by
  have e : ∑ x ∈ S, c x * ∑ m ∈ T, A (pos (d x) j m / 2)
      = ∑ m ∈ T, ∑ x ∈ S, c x * A (pos (d x) j m / 2) := by
    simp only [mul_sum]; exact sum_comm
  have key := fun m (hm : m ∈ T) => jensen_term strictConvexOn_A h
    (q := fun x => pos (d x) j m / 2) (pos_half_mem h j (hT m hm)) (pos_half_bary j m)
  rw [e]
  refine ⟨sum_le_sum fun m hm => (key m hm).1, fun m hm ⟨a, ha, b, hb, hne⟩ => ?_⟩
  refine sum_lt_sum (fun m hm => (key m hm).1) ⟨m, hm, (key m hm).2 ⟨a, ha, b, hb, ?_⟩⟩
  exact fun h => hne (by linarith)

/-- The part of `log H_j` depending on the gaps, at fraction `a` of the gap `j + r`. -/
noncomputable def K (a : ℝ) (j r : Fin (n + 1)) (d : Fin (n + 1) → ℝ) : ℝ :=
  Real.log (Real.sin ((pos d j r + a * d (j + r)) / 2))
    + ∑ m ∈ univ.erase 0, A (pos d j m / 2)

lemma pos_one (d : Fin (n + 1) → ℝ) (j : Fin (n + 1)) (hn : n ≠ 0) : pos d j 1 = d j := by
  have : Iio (1 : Fin (n + 1)) = {0} := by
    ext k
    have h1 : ((1 : Fin (n + 1)) : ℕ) = 1 := by
      rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
    rw [mem_Iio, mem_singleton, Fin.lt_def, h1, Fin.ext_iff, Fin.val_zero]
    omega
  rw [pos, this, sum_singleton, add_zero]

lemma pos_zero (d : Fin (n + 1) → ℝ) (j : Fin (n + 1)) : pos d j 0 = 0 := by
  have : Iio (0 : Fin (n + 1)) = ∅ := by ext k; simp
  rw [pos, this, sum_empty]

lemma pos_add_one (d : Fin (n + 1) → ℝ) (j : Fin (n + 1)) {r : Fin (n + 1)}
    (hr : r ≠ Fin.last n) : pos d j (r + 1) = pos d j r + d (j + r) := by
  obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 hr
  rw [Fin.coeSucc_eq_succ, add_comm (pos _ _ _)]
  exact sum_Iio_succ (fun l => d (j + l)) i

lemma pos_last {d : Fin (n + 1) → ℝ} (hd : d ∈ gapSet n) (j : Fin (n + 1)) :
    pos d j (Fin.last n) + d (j + Fin.last n) = 2 * π := by
  have h1 : ∑ l, d (j + l) = 2 * π := by
    rw [← hd.2]; exact Equiv.sum_comp (Equiv.addLeft j) d
  rw [← h1, Iio_last_sum (fun l => d (j + l)), add_comm]
  rfl

/-- Jensen for `K`, strict as soon as the gap `j` varies. -/
lemma jensen_K (hn : n ≠ 0) (h : Weights S c d) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (j r : Fin (n + 1)) :
    K a j r (bary S c d) ≤ ∑ x ∈ S, c x * K a j r (d x) ∧
    ((∃ x ∈ S, ∃ y ∈ S, d x j ≠ d y j) →
      K a j r (bary S c d) < ∑ x ∈ S, c x * K a j r (d x)) := by
  have h10 : (1 : Fin (n + 1)) ≠ 0 := by
    intro h
    rw [Fin.one_eq_zero_iff] at h
    omega
  have hbm := h.bary_mem
  have hne1 : (∃ x ∈ S, ∃ y ∈ S, d x j ≠ d y j) →
      ∃ x ∈ S, ∃ y ∈ S, pos (d x) j 1 ≠ pos (d y) j 1 := by
    simp only [pos_one _ _ hn]; exact id
  have split : ∀ (F G : (Fin (n + 1) → ℝ) → ℝ),
      (∀ d ∈ gapSet n, K a j r d = F d + G d) →
      F (bary S c d) ≤ ∑ x ∈ S, c x * F (d x) → G (bary S c d) ≤ ∑ x ∈ S, c x * G (d x) →
      K a j r (bary S c d) ≤ ∑ x ∈ S, c x * K a j r (d x) ∧
      ((F (bary S c d) < ∑ x ∈ S, c x * F (d x) ∨ G (bary S c d) < ∑ x ∈ S, c x * G (d x)) →
        K a j r (bary S c d) < ∑ x ∈ S, c x * K a j r (d x)) := by
    intro F G e hF hG
    have e' : ∑ x ∈ S, c x * K a j r (d x)
        = ∑ x ∈ S, c x * F (d x) + ∑ x ∈ S, c x * G (d x) := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun x hx => by rw [e _ (h.mem x hx), mul_add]
    rw [e _ hbm, e']
    refine ⟨add_le_add hF hG, fun h => ?_⟩
    rcases h with h | h
    · exact add_lt_add_of_lt_of_le h hG
    · exact add_lt_add_of_le_of_lt hF h
  rcases eq_or_ne r 0 with rfl | hr0
  · have hG := jensen_chords h j (T := (univ.erase 0).erase 1)
      (fun m hm => (mem_erase.1 (mem_erase.1 hm).2).1)
    have hF := jensen_term (strictConvexOn_ratio ha0 ha1) h
      (q := fun x => pos (d x) j 1 / 2) (pos_half_mem h j h10) (pos_half_bary j 1)
    have := split (fun d => Real.log (Real.sin (a * (pos d j 1 / 2)))
        - Real.log (Real.sin (pos d j 1 / 2)))
      (fun d => ∑ m ∈ (univ.erase 0).erase 1, A (pos d j m / 2)) (fun d _ => by
        rw [K, ← add_sum_erase (univ.erase 0) _ (mem_erase.2 ⟨h10, mem_univ _⟩), pos_zero,
          zero_add, add_zero, pos_one _ _ hn, A, mul_div_assoc]
        ring) hF.1 hG.1
    refine ⟨this.1, fun hv => this.2 (Or.inl (hF.2 ?_))⟩
    obtain ⟨x, hx, y, hy, hne⟩ := hne1 hv
    exact ⟨x, hx, y, hy, fun h => hne (by linarith)⟩
  rcases eq_or_ne r (Fin.last n) with rfl | hrl
  · have hG := jensen_chords h j (T := (univ.erase 0).erase (Fin.last n))
      (fun m hm => (mem_erase.1 (mem_erase.1 hm).2).1)
    have hmem : ∀ x ∈ S, π - pos (d x) j (Fin.last n) / 2 ∈ Set.Ioo 0 π := by
      intro x hx
      have := pos_half_mem h j hr0 x hx
      exact ⟨by linarith [this.2], by linarith [this.1]⟩
    have hF := jensen_term (strictConvexOn_ratio (sub_pos.2 ha1) (by linarith : 1 - a < 1)) h
      (q := fun x => π - pos (d x) j (Fin.last n) / 2) hmem
      (z := π - pos (bary S c d) j (Fin.last n) / 2) (by
        rw [pos_half_bary]
        simp only [smul_eq_mul, mul_sub, sum_sub_distrib]
        rw [← sum_mul, h.sum, one_mul])
    have := split (fun d => Real.log (Real.sin ((1 - a) * (π - pos d j (Fin.last n) / 2)))
        - Real.log (Real.sin (π - pos d j (Fin.last n) / 2)))
      (fun d => ∑ m ∈ (univ.erase 0).erase (Fin.last n), A (pos d j m / 2)) (fun d hd => by
        rw [K, ← add_sum_erase (univ.erase 0) _ (mem_erase.2 ⟨hr0, mem_univ _⟩), A,
          Real.sin_pi_sub]
        have h1 := pos_last hd j
        have h2 : d (j + Fin.last n) = 2 * π - pos d j (Fin.last n) := by linarith
        have h3 : (pos d j (Fin.last n) + a * d (j + Fin.last n)) / 2
            = π - (1 - a) * (π - pos d j (Fin.last n) / 2) := by rw [h2]; ring
        rw [h3, Real.sin_pi_sub]; ring) hF.1 hG.1
    refine ⟨this.1, fun hv => this.2 ?_⟩
    obtain ⟨x, hx, y, hy, hne⟩ := hne1 hv
    by_cases h1 : (1 : Fin (n + 1)) = Fin.last n
    · rw [h1] at hne
      exact Or.inl (hF.2 ⟨x, hx, y, hy, fun h => hne (by linarith)⟩)
    · exact Or.inr (hG.2 1 (mem_erase.2 ⟨h1, mem_erase.2 ⟨h10, mem_univ _⟩⟩)
        ⟨x, hx, y, hy, hne⟩)
  · have hr1 : r + 1 ≠ 0 := by
      intro h
      apply hrl
      exact add_right_cancel (h.trans (Fin.last_add_one n).symm)
    have hrr : r + 1 ≠ r := by
      intro h
      exact h10 (add_left_cancel (h.trans (add_zero r).symm))
    have hG := jensen_chords h j (T := ((univ.erase 0).erase r).erase (r + 1))
      (fun m hm => (mem_erase.1 (mem_erase.1 (mem_erase.1 hm).2).2).1)
    have hmem : ∀ x ∈ S, (pos (d x) j r / 2, pos (d x) j (r + 1) / 2)
        ∈ Set.Ioo 0 π ×ˢ Set.Ioo 0 π := fun x hx =>
      ⟨pos_half_mem h j hr0 x hx, pos_half_mem h j hr1 x hx⟩
    have hF := jensen_term (strictConvexOn_Fa ha0 ha1) h
      (q := fun x => (pos (d x) j r / 2, pos (d x) j (r + 1) / 2)) hmem
      (z := (pos (bary S c d) j r / 2, pos (bary S c d) j (r + 1) / 2)) (by
        rw [pos_half_bary, pos_half_bary]
        refine Prod.ext ?_ ?_
        · rw [Prod.fst_sum]; rfl
        · rw [Prod.snd_sum]; rfl)
    have := split (fun d => Fa a (pos d j r / 2, pos d j (r + 1) / 2))
      (fun d => ∑ m ∈ ((univ.erase 0).erase r).erase (r + 1), A (pos d j m / 2)) (fun d _ => by
        rw [K, ← add_sum_erase (univ.erase 0) _ (mem_erase.2 ⟨hr0, mem_univ _⟩),
          ← add_sum_erase ((univ.erase 0).erase r) _
            (mem_erase.2 ⟨hrr, mem_erase.2 ⟨hr1, mem_univ _⟩⟩)]
        have h3 : (pos d j r + a * d (j + r)) / 2
            = (1 - a) * (pos d j r / 2) + a * (pos d j (r + 1) / 2) := by
          rw [pos_add_one _ _ hrl]; ring
        rw [h3]; unfold Fa A; ring) hF.1 hG.1
    refine ⟨this.1, fun hv => this.2 ?_⟩
    obtain ⟨x, hx, y, hy, hne⟩ := hne1 hv
    by_cases h1 : (1 : Fin (n + 1)) = r
    · rw [h1] at hne
      exact Or.inl (hF.2 ⟨x, hx, y, hy, fun h => hne (by
        have := (Prod.ext_iff.1 h).1
        simp only at this; linarith)⟩)
    · refine Or.inr (hG.2 1 (mem_erase.2 ⟨fun h => ?_, mem_erase.2 ⟨h1,
        mem_erase.2 ⟨h10, mem_univ _⟩⟩⟩) ⟨x, hx, y, hy, hne⟩)
      exact hr0 (add_right_cancel (h.symm.trans (zero_add 1).symm))

end Jensen

/-- `H_j` at an interior point of a gap, in exponential form. -/
lemma H_pt_exp {d : Fin (n + 1) → ℝ} (hd : d ∈ gapSet n) (ℓ : Fin (n + 1) → ℝ) (i j) {a : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) :
    H (tg d) (fun k => Real.exp (ℓ k)) (pt d i a) j
      = Real.exp (-ℓ j - Real.log 2 * n + K a j (i - j) d) := by
  have hpos : ∀ m ∈ univ.erase (0 : Fin (n + 1)), 0 < Real.sin (pos d j m / 2) := fun m hm =>
    sin_half_pos hd j (mem_erase.1 hm).1
  have hnum : 0 < Real.sin ((pos d j (i - j) + a * d (j + (i - j))) / 2) := by
    have h2 := pos_add_le hd j (i - j)
    have h3 := pos_nonneg hd j (i - j)
    have h4 := hd.1 (j + (i - j))
    have h5 : a * d (j + (i - j)) < d (j + (i - j)) := mul_lt_of_lt_one_left h4 ha1
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith [mul_pos ha0 h4]) (by linarith)
  have hcard : (univ.erase (0 : Fin (n + 1))).card = n := card_erase_univ 0
  have hprod : ∏ m ∈ univ.erase (0 : Fin (n + 1)), 2 * Real.sin (pos d j m / 2)
      = Real.exp (Real.log 2 * n - ∑ m ∈ univ.erase 0, A (pos d j m / 2)) := by
    have e : ∀ m ∈ univ.erase (0 : Fin (n + 1)), 2 * Real.sin (pos d j m / 2)
        = Real.exp (Real.log 2 - A (pos d j m / 2)) := by
      intro m hm
      rw [A, sub_neg_eq_add, Real.exp_add, Real.exp_log two_pos, Real.exp_log (hpos m hm)]
    rw [prod_congr rfl e, ← Real.exp_sum, sum_sub_distrib, sum_const, hcard, nsmul_eq_mul,
      mul_comm]
  rw [H_pt hd _ _ _ ha0.le ha1.le, hprod, ← Real.exp_add]
  conv_lhs => rw [← Real.exp_log hnum]
  rw [← Real.exp_sub]
  unfold K
  congr 1
  ring

/-- **Log convexity of `R_Φ`** in the gaps and the logarithms of the weights. -/
lemma dualH_logconvex (hΦ : IsAbsNorm Φ) (hn : n ≠ 0) {d0 d1 ℓ0 ℓ1 : Fin (n + 1) → ℝ}
    (hd0 : d0 ∈ gapSet n) (hd1 : d1 ∈ gapSet n) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α + β = 1) {R0 R1 : ℝ}
    (hR0 : ∀ θ, dual Φ (H (tg d0) (fun k => Real.exp (ℓ0 k)) θ) ≤ R0)
    (hR1 : ∀ θ, dual Φ (H (tg d1) (fun k => Real.exp (ℓ1 k)) θ) ≤ R1) (θ : ℝ) :
    dual Φ (H (tg (α • d0 + β • d1)) (fun k => Real.exp ((α • ℓ0 + β • ℓ1) k)) θ)
      ≤ R0 ^ α * R1 ^ β := by
  set dm := α • d0 + β • d1 with hdm
  set ℓm := α • ℓ0 + β • ℓ1 with hℓm
  set c : Fin 2 → ℝ := ![α, β] with hc
  set D : Fin 2 → Fin (n + 1) → ℝ := ![d0, d1] with hD
  have hW : Weights univ c D := by
    refine ⟨fun x _ => ?_, by simp [hc, Fin.sum_univ_two, hαβ], fun x _ => ?_⟩
    · fin_cases x <;> simpa [hc]
    · fin_cases x <;> simpa [hD]
  have hbary : bary univ c D = dm := by
    funext k
    simp [bary, hc, hD, hdm, Fin.sum_univ_two]
  have hdmm : dm ∈ gapSet n := hbary ▸ hW.bary_mem
  have hsorted : ∀ {d : Fin (n + 1) → ℝ}, d ∈ gapSet n → IsSorted (tg d) := isSorted_tg
  have hHn : ∀ {d : Fin (n + 1) → ℝ}, d ∈ gapSet n → ∀ (ℓ : Fin (n + 1) → ℝ) θ j,
      0 ≤ H (tg d) (fun k => Real.exp (ℓ k)) θ j := fun hd ℓ θ j =>
    H_nonneg (fun _ => Real.exp_pos _) (hsorted hd) θ j
  have hpos : ∀ {d : Fin (n + 1) → ℝ} (hd : d ∈ gapSet n) (ℓ : Fin (n + 1) → ℝ) (R : ℝ),
      (∀ θ, dual Φ (H (tg d) (fun k => Real.exp (ℓ k)) θ) ≤ R) → 0 < R := by
    intro d hd ℓ R hR
    refine lt_of_lt_of_le ?_ (hR (tg d 0 + π))
    refine hΦ.dual_pos (k := 0) ?_
    rw [H, show (tg d 0 + π - tg d 0) / 2 = π / 2 by ring, Real.sin_pi_div_two, abs_one]
    exact div_pos one_pos (mul_pos (Real.exp_pos _) (absW_pos (hsorted hd) 0))
  have p0 := hpos hd0 ℓ0 R0 hR0
  have p1 := hpos hd1 ℓ1 R1 hR1
  have hM : 0 < R0 ^ α * R1 ^ β := mul_pos (Real.rpow_pos_of_pos p0 _) (Real.rpow_pos_of_pos p1 _)
  -- interior points of the gaps
  have hint : ∀ (i : Fin (n + 1)) (a : ℝ), a ∈ Set.Ioo (0 : ℝ) 1 →
      dual Φ (H (tg dm) (fun k => Real.exp (ℓm k)) (pt dm i a)) ≤ R0 ^ α * R1 ^ β := by
    intro i a ha
    refine hΦ.dual_le fun v hv => ?_
    set y : Fin (n + 1) → ℝ := fun j => |v j| with hy
    have hy1 : Φ y ≤ 1 := (hΦ.absolute _ v fun j => abs_abs _).le.trans hv
    set h0 := H (tg d0) (fun k => Real.exp (ℓ0 k)) (pt d0 i a) with hh0
    set h1 := H (tg d1) (fun k => Real.exp (ℓ1 k)) (pt d1 i a) with hh1
    have hS0 : ∑ j, h0 j * y j ≤ R0 := by
      refine (hΦ.le_dual _ _).trans (le_trans ?_ (hR0 (pt d0 i a)))
      exact mul_le_of_le_one_right (hΦ.dual_nonneg _) hy1
    have hS1 : ∑ j, h1 j * y j ≤ R1 := by
      refine (hΦ.le_dual _ _).trans (le_trans ?_ (hR1 (pt d1 i a)))
      exact mul_le_of_le_one_right (hΦ.dual_nonneg _) hy1
    have hle : ∀ j, H (tg dm) (fun k => Real.exp (ℓm k)) (pt dm i a) j
        ≤ (h0 j / R0) ^ α * (h1 j / R1) ^ β * (R0 ^ α * R1 ^ β) := by
      intro j
      have e : (h0 j / R0) ^ α * (h1 j / R1) ^ β * (R0 ^ α * R1 ^ β) = h0 j ^ α * h1 j ^ β := by
        rw [Real.div_rpow (hHn hd0 _ _ _) p0.le, Real.div_rpow (hHn hd1 _ _ _) p1.le]
        rw [div_mul_div_comm, div_mul_cancel₀ _ (mul_ne_zero (Real.rpow_pos_of_pos p0 α).ne'
          (Real.rpow_pos_of_pos p1 β).ne')]
      rw [e, hh0, hh1, H_pt_exp hdmm _ _ _ ha.1 ha.2, H_pt_exp hd0 _ _ _ ha.1 ha.2,
        H_pt_exp hd1 _ _ _ ha.1 ha.2, ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add,
        Real.exp_le_exp]
      have hj := (jensen_K hn hW ha.1 ha.2 j (i - j)).1
      rw [hbary] at hj
      simp only [hc, hD, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] at hj
      have hβ' : β = 1 - α := eq_sub_of_add_eq' hαβ
      simp only [hℓm, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [hβ'] at hj ⊢
      nlinarith only [hj]
    have hAM : ∑ j, (h0 j / R0) ^ α * (h1 j / R1) ^ β * y j ≤ 1 := by
      have : ∀ j, (h0 j / R0) ^ α * (h1 j / R1) ^ β * y j
          ≤ α / R0 * (h0 j * y j) + β / R1 * (h1 j * y j) := by
        intro j
        have := Real.geom_mean_le_arith_mean2_weighted hα.le hβ.le
          (div_nonneg (hHn hd0 ℓ0 (pt d0 i a) j) p0.le)
          (div_nonneg (hHn hd1 ℓ1 (pt d1 i a) j) p1.le) hαβ
        refine (mul_le_mul_of_nonneg_right this (abs_nonneg _)).trans_eq ?_
        rw [← hh0, ← hh1, hy]; ring
      refine (sum_le_sum fun j _ => this j).trans ?_
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      have t0 : α / R0 * ∑ j, h0 j * y j ≤ α := by
        refine (mul_le_mul_of_nonneg_left hS0 (div_nonneg hα.le p0.le)).trans_eq ?_
        rw [div_mul_cancel₀ _ p0.ne']
      have t1 : β / R1 * ∑ j, h1 j * y j ≤ β := by
        refine (mul_le_mul_of_nonneg_left hS1 (div_nonneg hβ.le p1.le)).trans_eq ?_
        rw [div_mul_cancel₀ _ p1.ne']
      linarith
    calc ∑ j, H (tg dm) (fun k => Real.exp (ℓm k)) (pt dm i a) j * v j
        ≤ ∑ j, (h0 j / R0) ^ α * (h1 j / R1) ^ β * y j * (R0 ^ α * R1 ^ β) := by
          refine sum_le_sum fun j _ => ?_
          refine (mul_le_mul_of_nonneg_left (le_abs_self (v j)) (hHn hdmm _ _ _)).trans ?_
          refine (mul_le_mul_of_nonneg_right (hle j) (abs_nonneg _)).trans_eq ?_
          rw [hy]; ring
      _ ≤ R0 ^ α * R1 ^ β := by
          rw [← sum_mul]
          exact mul_le_of_le_one_left hM.le hAM
  have hclosed : ∀ (i : Fin (n + 1)) (a : ℝ), a ∈ Set.Icc (0 : ℝ) 1 →
      dual Φ (H (tg dm) (fun k => Real.exp (ℓm k)) (pt dm i a)) ≤ R0 ^ α * R1 ^ β := by
    intro i a ha
    have hcont : Continuous fun a => dual Φ (H (tg dm) (fun k => Real.exp (ℓm k)) (pt dm i a)) := by
      refine hΦ.continuous_dual.comp ((continuous_H _ _).comp ?_)
      unfold pt; fun_prop
    have := le_on_closure (s := Set.Ioo (0 : ℝ) 1) (fun a ha => hint i a ha) hcont.continuousOn
      continuousOn_const (x := a) (by rwa [closure_Ioo zero_ne_one])
    exact this
  -- every angle lies in some closed gap
  obtain ⟨y, hy, hθ⟩ := (H_periodic (tg dm) fun k => Real.exp (ℓm k)).exists_mem_Ico
    Real.two_pi_pos θ 0
  rw [hθ]
  rw [zero_add] at hy
  have ht := hsorted hdmm
  have hcover : ∃ i, tg dm i ≤ y ∧ y ≤ nxt (tg dm) i := by
    have hne : (univ.filter fun i => tg dm i ≤ y).Nonempty :=
      ⟨0, mem_filter.2 ⟨mem_univ _, (tg_zero dm).trans_le hy.1⟩⟩
    set i := (univ.filter fun i => tg dm i ≤ y).max' hne with hi
    have hil := (mem_filter.1 (max'_mem _ hne)).2
    refine ⟨i, hil, ?_⟩
    unfold nxt
    split_ifs with h
    · rw [tg_zero, zero_add]; exact hy.2.le
    · by_contra hc
      have hlt : i < i + 1 := Fin.lt_add_one_iff.2 (lt_of_le_of_ne (Fin.le_last _) h)
      have : i + 1 ≤ i := le_max' (univ.filter fun i => tg dm i ≤ y) (i + 1)
        (mem_filter.2 ⟨mem_univ _, (not_le.1 hc).le⟩)
      exact absurd hlt this.not_gt
  obtain ⟨i, h1, h2⟩ := hcover
  have hdi := hdmm.1 i
  have hn2 := nxt_tg hdmm i
  have : y = pt dm i ((y - tg dm i) / dm i) := by
    rw [pt, div_mul_cancel₀ _ hdi.ne']; ring
  rw [this]
  refine hclosed i _ ⟨div_nonneg (sub_nonneg.2 h1) hdi.le, ?_⟩
  rw [div_le_one hdi]
  linarith

/-- The minimum `B_{Φ,λ}` as a function of the gaps and the log weights. -/
noncomputable def B (Φ : Seminorm ℝ (Fin (n + 1) → ℝ))
    (p : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) : ℝ :=
  sInf {M | ∃ P, IsAdm n P ∧ Φ (samp (tg p.1) (fun k => Real.exp (p.2 k)) P) = M}

lemma B_eq (hΦ : IsAbsNorm Φ) (ht : IsSorted t) (hlam : ∀ j, 0 < lam j) {θ : ℝ}
    (hθ : IsMaxΦ Φ t lam θ) :
    sInf {M | ∃ P, IsAdm n P ∧ Φ (samp t lam P) = M} = (dual Φ (H t lam θ))⁻¹ :=
  (theorem_three hΦ hlam ht hθ).2.1.csInf_eq

/-- **Theorem 3, concavity**: `log B_{Φ,λ}` is jointly concave in the gaps and the real numbers
`log λ_j`. -/
theorem concaveOn_log_B (hΦ : IsAbsNorm Φ) (hn : n ≠ 0) :
    ConcaveOn ℝ (gapSet n ×ˢ Set.univ) fun p => Real.log (B Φ p) := by
  have hconv : Convex ℝ (gapSet n) := by
    intro x hx y hy α β hα hβ hαβ
    refine ⟨fun k => ?_, ?_⟩
    · have h1 := hx.1 k
      have h2 := hy.1 k
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rcases hα.eq_or_lt with h | h
      · rw [← h, zero_add] at hαβ
        rw [← h, hαβ, zero_mul, zero_add, one_mul]; exact h2
      · exact add_pos_of_pos_of_nonneg (mul_pos h h1) (mul_nonneg hβ h2.le)
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum, hx.2, hy.2]
      rw [← add_mul, hαβ, one_mul]
  refine concaveOn_iff_forall_pos.2 ⟨hconv.prod convex_univ, fun p hp q hq α β hα hβ hαβ => ?_⟩
  have hm := hconv hp.1 hq.1 hα.le hβ.le hαβ
  have key : ∀ r : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ), r.1 ∈ gapSet n →
      ∃ θ, IsMaxΦ Φ (tg r.1) (fun k => Real.exp (r.2 k)) θ ∧
        0 < dual Φ (H (tg r.1) (fun k => Real.exp (r.2 k)) θ) ∧
        Real.log (B Φ r) = -Real.log (dual Φ (H (tg r.1) (fun k => Real.exp (r.2 k)) θ)) := by
    intro r hr
    obtain ⟨θ, hθ⟩ := hΦ.exists_isMaxΦ (tg r.1) fun k => Real.exp (r.2 k)
    refine ⟨θ, hθ, dualH_pos hΦ (fun _ => Real.exp_pos _) (isSorted_tg hr) hθ, ?_⟩
    rw [B, B_eq hΦ (isSorted_tg hr) (fun _ => Real.exp_pos _) hθ, Real.log_inv]
  obtain ⟨θp, hp1, hp2, hp3⟩ := key p hp.1
  obtain ⟨θq, hq1, hq2, hq3⟩ := key q hq.1
  obtain ⟨θm, _, hm2, hm3⟩ := key (α • p + β • q) hm
  have h := dualH_logconvex hΦ hn hp.1 hq.1 hα hβ hαβ (ℓ0 := p.2) (ℓ1 := q.2) hp1 hq1 θm
  have h' := Real.log_le_log hm2 h
  rw [Real.log_mul (Real.rpow_pos_of_pos hp2 _).ne' (Real.rpow_pos_of_pos hq2 _).ne',
    Real.log_rpow hp2, Real.log_rpow hq2] at h'
  simp only [smul_eq_mul]
  rw [hp3, hq3, hm3]
  change _ ≤ -Real.log (dual Φ (H (tg (α • p.1 + β • q.1))
    (fun k => Real.exp ((α • p.2 + β • q.2) k)) θm))
  linear_combination h'

/-! ### Theorem 4: symmetric norms -/

/-- Invariance under cyclic permutation of the coordinates. -/
def IsCyclic (Φ : Seminorm ℝ (Fin (n + 1) → ℝ)) : Prop :=
  ∀ v : Fin (n + 1) → ℝ, Φ (fun j => v (j + 1)) = Φ v

open Fin.NatCast in
lemma IsCyclic.shift (hc : IsCyclic Φ) (v : Fin (n + 1) → ℝ) (m : Fin (n + 1)) :
    Φ (fun j => v (j + m)) = Φ v := by
  have : ∀ k : ℕ, Φ (fun j => v (j + (k : Fin (n + 1)))) = Φ v := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← ih, ← hc (fun j => v (j + (k : Fin (n + 1))))]
      congr 1; funext j; congr 1; rw [Nat.cast_succ]; abel
  simpa using this m.val

lemma dual_shift (hΦ : IsAbsNorm Φ) (hc : IsCyclic Φ) (y : Fin (n + 1) → ℝ) (m : Fin (n + 1)) :
    dual Φ (fun j => y (j + m)) = dual Φ y := by
  have key : ∀ (y : Fin (n + 1) → ℝ) (m), dual Φ (fun j => y (j + m)) ≤ dual Φ y := by
    intro y m
    refine hΦ.dual_le fun v hv => ?_
    obtain ⟨_, _, _, hle⟩ := hΦ.exists_dual y
    have e : ∑ j, y (j + m) * v j = ∑ j, y j * v (j + -m) := by
      refine Fintype.sum_equiv (Equiv.addRight m) _ _ fun j => ?_
      simp
    rw [e]
    exact hle _ ((hc.shift v (-m)).le.trans hv)
  refine le_antisymm (key y m) ?_
  have := key (fun j => y (j + m)) (-m)
  simp only [neg_add_cancel_right] at this
  exact this

/-- The vector `(|sin (π (k - a) / N)|)_k`. -/
noncomputable def sinVec (n : ℕ) (a : ℝ) (k : Fin (n + 1)) : ℝ :=
  |Real.sin (π * ((k.val : ℝ) - a) / (n + 1))|

lemma H_regT (t0 c a : ℝ) (j : Fin (n + 1)) :
    H (regT n t0) (fun _ => c) (t0 + 2 * π * a / (n + 1)) j
      = (c * (n + 1))⁻¹ * sinVec n a j := by
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [H, absW_regT, sinVec, inv_mul_eq_div]
  congr 1
  have : (t0 + 2 * π * a / (n + 1) - regT n t0 j) / 2 = -(π * ((j.val : ℝ) - a) / (n + 1)) := by
    unfold regT; field_simp; ring
  rw [this, Real.sin_neg, abs_neg]

lemma abs_sin_int (x : ℝ) (m : ℤ) : |Real.sin (x + m * π)| = |Real.sin x| := by
  rw [Real.sin_add_int_mul_pi, abs_mul, abs_neg_one_zpow, one_mul]

lemma sinVec_add_one (a : ℝ) (k : Fin (n + 1)) : sinVec n (a + 1) k = sinVec n a (k - 1) := by
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  unfold sinVec
  by_cases h : k = 0
  · subst h
    rw [show (0 : Fin (n + 1)) - 1 = Fin.last n from
      sub_eq_of_eq_add (Fin.last_add_one n).symm, Fin.val_last, Fin.val_zero]
    have : π * (((0 : ℕ) : ℝ) - (a + 1)) / (n + 1)
        = π * ((n : ℝ) - a) / (n + 1) + ((-1 : ℤ) : ℝ) * π := by
      push_cast; field_simp; ring
    rw [this, abs_sin_int]
  · have : 1 ≤ k.val := Nat.one_le_iff_ne_zero.2 fun h0 => h (Fin.ext h0)
    rw [Fin.val_sub_one_of_ne_zero h, Nat.cast_sub this]
    congr 2; push_cast; ring

lemma dual_sinVec_add_int (hΦ : IsAbsNorm Φ) (hc : IsCyclic Φ) (a : ℝ) (q : ℤ) :
    dual Φ (sinVec n (a + q)) = dual Φ (sinVec n a) := by
  have hp : Function.Periodic (fun a => dual Φ (sinVec n a)) 1 := by
    intro a
    have : sinVec n (a + 1) = fun k => sinVec n a (k + -1) := by
      funext k; rw [sinVec_add_one, sub_eq_add_neg]
    simp only [this]
    exact dual_shift hΦ hc _ _
  have := hp.int_mul q a
  simpa using this

lemma continuous_sinVec : Continuous (sinVec n) := by
  unfold sinVec; fun_prop

lemma IsAbsNorm.exists_maxSin (hΦ : IsAbsNorm Φ) :
    ∃ M, IsGreatest ((fun a => dual Φ (sinVec n a)) '' Set.Icc 0 1) M :=
  (isCompact_Icc.image (hΦ.continuous_dual.comp continuous_sinVec)).exists_isGreatest
    ((Set.nonempty_Icc.2 zero_le_one).image _)

/-- `R_Φ` on a regular polygon. -/
lemma regular_dual (hΦ : IsAbsNorm Φ) (hc : IsCyclic Φ) {c : ℝ} (hc0 : 0 < c) (t0 : ℝ) {M : ℝ}
    (hM : IsGreatest ((fun a => dual Φ (sinVec n a)) '' Set.Icc 0 1) M) {θ : ℝ}
    (hθ : IsMaxΦ Φ (regT n t0) (fun _ => c) θ) :
    dual Φ (H (regT n t0) (fun _ => c) θ) = (c * (n + 1))⁻¹ * M := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  have key : ∀ a, dual Φ (H (regT n t0) (fun _ => c) (t0 + 2 * π * a / (n + 1)))
      = (c * (n + 1))⁻¹ * dual Φ (sinVec n a) := by
    intro a
    rw [show H (regT n t0) (fun _ => c) (t0 + 2 * π * a / (n + 1))
      = fun j => (c * (n + 1))⁻¹ * sinVec n a j from funext fun j => H_regT t0 c a j]
    exact hΦ.dual_smul (inv_nonneg.2 (mul_pos hc0 hn).le) _
  have hsurj : ∀ θ : ℝ, θ = t0 + 2 * π * ((θ - t0) * (n + 1) / (2 * π)) / (n + 1) := by
    intro θ
    have := Real.pi_pos.ne'
    field_simp
    ring
  apply le_antisymm
  · rw [hsurj θ, key]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (mul_pos hc0 hn).le)
    set a := (θ - t0) * (n + 1) / (2 * π)
    rw [show a = Int.fract a + ⌊a⌋ from (Int.fract_add_floor a).symm,
      dual_sinVec_add_int hΦ hc]
    exact hM.2 ⟨_, ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, rfl⟩
  · obtain ⟨a, _, rfl⟩ := hM.1
    rw [← key]
    exact hθ _

/-- Shifting the labels of the gaps and weights leaves `R_Φ` unchanged. -/
lemma dualH_shift (hΦ : IsAbsNorm Φ) (hc : IsCyclic Φ) {d : Fin (n + 1) → ℝ} (hd : d ∈ gapSet n)
    (lam : Fin (n + 1) → ℝ) (m : Fin (n + 1)) (θ : ℝ) :
    dual Φ (H (tg fun k => d (k + m)) (fun k => lam (k + m)) θ)
      = dual Φ (H (tg d) lam (θ + tg d m)) := by
  set d' : Fin (n + 1) → ℝ := fun k => d (k + m) with hd'
  have hd'm : d' ∈ gapSet n :=
    ⟨fun k => hd.1 _, (Equiv.sum_comp (Equiv.addRight m) d).trans hd.2⟩
  have hpos : ∀ j l, pos d' j l = pos d (j + m) l := by
    intro j l
    refine sum_congr rfl fun k _ => ?_
    rw [hd']; simp only; rw [add_right_comm]
  have htg : ∀ k, ∃ q : ℤ, tg d' k = tg d (k + m) - tg d m + q * (2 * π) := by
    intro k
    have h0 : tg d' k = pos d' 0 k := by
      unfold tg pos; simp only [zero_add]
    have h1 : pos d' 0 k = pos d m k := by rw [hpos, zero_add]
    obtain ⟨q, hq⟩ := pos_modeq hd m k
    exact ⟨q, by rw [h0, h1, hq, add_comm m k]⟩
  have : H (tg d') (fun k => lam (k + m)) θ = fun k => H (tg d) lam (θ + tg d m) (k + m) := by
    funext j
    have habs : absW (tg d') j = absW (tg d) (j + m) := by
      rw [absW_tg hd'm, absW_tg hd]
      simp only [hpos]
    unfold H
    rw [habs]
    obtain ⟨q, hq⟩ := htg j
    congr 1
    have : θ - tg d' j = (θ + tg d m - tg d (j + m)) + (-q : ℤ) * (2 * π) := by
      rw [hq]; push_cast; ring
    rw [this, abs_sin_add_int]
  rw [this]
  exact dual_shift hΦ hc (H (tg d) lam (θ + tg d m)) m

lemma dualH_rotate {t t' : Fin (n + 1) → ℝ} {c : ℝ} (h : ∀ j, t j = c + t' j)
    (lam : Fin (n + 1) → ℝ) (θ : ℝ) : H t lam θ = H t' lam (θ - c) := by
  funext j
  have habs : absW t j = absW t' j := by
    rw [absW_eq, absW_eq]
    refine prod_congr rfl fun k _ => ?_
    rw [h j, h k, add_sub_add_left_eq_sub]
  unfold H
  rw [habs, h j]
  congr 4
  ring

/-- Averaging the cyclic shifts: the core of Theorem 4, in gap coordinates. -/
lemma average_bound (hΦ : IsAbsNorm Φ) (hc : IsCyclic Φ) (hn : n ≠ 0)
    {d ℓ : Fin (n + 1) → ℝ} (hd : d ∈ gapSet n) {R g : ℝ}
    (hg : g = (∑ j, ℓ j) / (n + 1))
    (hR : ∀ θ, dual Φ (H (tg d) (fun k => Real.exp (ℓ k)) θ) ≤ R) {M : ℝ}
    (hM : IsGreatest ((fun a => dual Φ (sinVec n a)) '' Set.Icc 0 1) M) :
    (Real.exp g * (n + 1))⁻¹ * M ≤ R ∧
    (¬((∀ j, d j = 2 * π / (n + 1)) ∧ ∀ j, ℓ j = g) → (Real.exp g * (n + 1))⁻¹ * M < R) := by
  have hN : (0 : ℝ) < n + 1 := by positivity
  set G := Real.exp g with hG
  have hG0 : 0 < G := Real.exp_pos _
  -- a maximizing fraction in `[0, 1)`
  obtain ⟨a, ha, haM⟩ : ∃ a ∈ Set.Ico (0 : ℝ) 1, dual Φ (sinVec n a) = M := by
    obtain ⟨a, ha, e⟩ := hM.1
    rcases ha.2.lt_or_eq with h | h
    · exact ⟨a, ⟨ha.1, h⟩, e⟩
    · refine ⟨0, ⟨le_rfl, zero_lt_one⟩, ?_⟩
      have := dual_sinVec_add_int (n := n) hΦ hc 0 1
      rw [zero_add, Int.cast_one] at this
      rw [← this, ← h]
      exact e
  set D : Fin (n + 1) → Fin (n + 1) → ℝ := fun m k => d (k + m) with hD
  set c : Fin (n + 1) → ℝ := fun _ => ((n : ℝ) + 1)⁻¹ with hc'
  have hsum1 : ∑ m, c m = 1 := by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add_one,
      mul_inv_cancel₀ hN.ne']
  have hDm : ∀ m, D m ∈ gapSet n := fun m =>
    ⟨fun k => hd.1 _, (Equiv.sum_comp (Equiv.addRight m) d).trans hd.2⟩
  have hW : Weights univ c D := ⟨fun _ _ => inv_pos.2 hN, hsum1, fun m _ => hDm m⟩
  have hsumshift : ∀ (f : Fin (n + 1) → ℝ) j, ∑ m, f (j + m) = ∑ k, f k := fun f j =>
    Equiv.sum_comp (Equiv.addLeft j) f
  set u : Fin (n + 1) → ℝ := bary univ c D with hu
  have huval : ∀ k, u k = 2 * π / (n + 1) := by
    intro k
    rw [hu]
    unfold bary
    rw [← mul_sum, hD]
    simp only
    rw [hsumshift d k, hd.2, inv_mul_eq_div]
  have hum : u ∈ gapSet n := hW.bary_mem
  have htgu : tg u = regT n 0 := by
    have h1 := eq_regT_of_gaps (t := tg u) fun j => by rw [nxt_tg hum, huval]
    rwa [tg_zero] at h1
  set h0 := H (tg u) (fun _ => G) (pt u 0 a) with hh0
  set hm : Fin (n + 1) → Fin (n + 1) → ℝ :=
    fun m => H (tg (D m)) (fun k => Real.exp (ℓ (k + m))) (pt (D m) 0 a) with hhm
  have hh0val : h0 = fun j => (G * (n + 1))⁻¹ * sinVec n a j := by
    have hpt : pt u 0 a = 0 + 2 * π * a / (n + 1) := by
      rw [pt, tg_zero, huval]; ring
    funext j
    rw [hh0, hpt, htgu]
    exact H_regT 0 G a j
  have hdual0 : dual Φ h0 = (G * (n + 1))⁻¹ * M := by
    rw [hh0val, hΦ.dual_smul (inv_nonneg.2 (mul_pos hG0 hN).le), haM]
  have hMpos : 0 < M := by
    have h1 : 0 < dual Φ (sinVec n (1 / 2)) := by
      refine hΦ.dual_pos (k := 0) ?_
      refine abs_pos.2 ?_
      rw [Fin.val_zero, Nat.cast_zero, zero_sub, mul_neg, neg_div, Real.sin_neg]
      refine neg_ne_zero.2 (Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_).ne'
      rw [div_lt_iff₀ hN]
      nlinarith [Real.pi_pos, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    exact h1.trans_le (hM.2 ⟨_, ⟨by norm_num, by norm_num⟩, rfl⟩)
  have hhmR : ∀ m, dual Φ (hm m) ≤ R := by
    intro m
    rw [hhm]
    simp only [hD]
    rw [dualH_shift hΦ hc hd (fun k => Real.exp (ℓ k))]
    exact hR _
  have havg : dual Φ (fun j => ∑ m, c m * hm m j) ≤ R := by
    refine (hΦ.dual_sum_le univ c (fun _ _ => (inv_pos.2 hN).le) hm).trans ?_
    refine (sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (hhmR m) (inv_pos.2 hN).le).trans_eq ?_
    rw [← sum_mul, hsum1, one_mul]
  have hh0n : ∀ j, 0 ≤ h0 j := fun j =>
    H_nonneg (fun _ => hG0) (isSorted_tg hum) _ j
  have hhmn : ∀ m j, 0 ≤ hm m j := fun m j =>
    H_nonneg (fun _ => Real.exp_pos _) (isSorted_tg (hDm m)) _ j
  have hℓmean : ∀ j, ∑ m, c m * ℓ (j + m) = g := by
    intro j
    rw [← mul_sum, hsumshift ℓ j, hg, inv_mul_eq_div]
  -- componentwise comparison through exponents
  have comp : ∀ (j : Fin (n + 1)) (k0 : ℝ) (k : Fin (n + 1) → ℝ) (C : ℝ),
      h0 j = Real.exp (-g + C + k0) → (∀ m, hm m j = Real.exp (-ℓ (j + m) + C + k m)) →
      k0 ≤ ∑ m, c m * k m →
      h0 j ≤ ∑ m, c m * hm m j ∧
      (¬((∀ j, d j = 2 * π / (n + 1)) ∧ ∀ j, ℓ j = g) →
        ((∃ x ∈ (univ : Finset (Fin (n + 1))), ∃ y ∈ (univ : Finset (Fin (n + 1))),
          d (j + x) ≠ d (j + y)) → k0 < ∑ m, c m * k m) →
        h0 j < ∑ m, c m * hm m j) := by
    intro j k0 k C e0 em hk
    set q : Fin (n + 1) → ℝ := fun m => -ℓ (j + m) + C + k m with hq
    have hmean : ∑ m, c m * q m = -g + C + ∑ m, c m * k m := by
      simp only [hq, mul_add, sum_add_distrib, mul_neg, sum_neg_distrib, hℓmean]
      rw [← sum_mul, hsum1, one_mul]
    have hJ : Real.exp (∑ m, c m * q m) ≤ ∑ m, c m * hm m j := by
      have := convexOn_exp.map_sum_le (t := univ) (w := c) (p := q)
        (fun _ _ => (inv_pos.2 hN).le) hsum1 fun _ _ => Set.mem_univ _
      simp only [smul_eq_mul] at this
      refine this.trans_eq (sum_congr rfl fun m _ => ?_)
      rw [em]
    have h01 : h0 j ≤ Real.exp (∑ m, c m * q m) := by
      rw [e0, hmean, Real.exp_le_exp]; linarith
    refine ⟨h01.trans hJ, fun hne hstrict => ?_⟩
    by_cases hdu : ∀ x y : Fin (n + 1), d (j + x) = d (j + y)
    · have hduni : ∀ k, d k = 2 * π / (n + 1) := by
        intro k
        have h1 : ∀ x, d x = d j := fun x => by
          have := hdu (x - j) 0
          rwa [add_sub_cancel, add_zero] at this
        have h2 := hd.2
        rw [sum_congr rfl fun x _ => h1 x, sum_const, card_univ, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_add_one] at h2
        rw [h1, eq_div_iff hN.ne', mul_comm]; exact h2
      have hℓne : ∃ x, ℓ x ≠ g := by
        by_contra h
        push Not at h
        exact hne ⟨hduni, h⟩
      have hDc : ∀ m k, D m k = 2 * π / (n + 1) := fun m k => hduni _
      have hDu : ∀ m, D m = u := fun m => funext fun k => (hDc m k).trans (huval k).symm
      have hqm : ∃ x ∈ (univ : Finset (Fin (n + 1))), ∃ y ∈ (univ : Finset (Fin (n + 1))),
          q x ≠ q y := by
        by_contra hcon
        push Not at hcon
        have hkk : ∀ x y, k x = k y := by
          intro x y
          have h1 : hm x j = Real.exp (-ℓ (j + x) + C + k x) := em x
          have h2 : hm y j = Real.exp (-ℓ (j + y) + C + k y) := em y
          have h3 : hm x j * Real.exp (ℓ (j + x)) = hm y j * Real.exp (ℓ (j + y)) := by
            simp only [hhm, hDu]
            unfold H
            simp only
            field_simp
          rw [h1, h2, ← Real.exp_add, ← Real.exp_add] at h3
          have := Real.exp_injective h3
          linarith
        have hℓc : ∀ x, ℓ x = ℓ j := by
          intro x
          have h1 := hcon (x - j) (mem_univ _) 0 (mem_univ _)
          simp only [hq, add_sub_cancel, add_zero, hkk (x - j) 0] at h1
          linarith
        obtain ⟨x, hx⟩ := hℓne
        apply hx
        have h2 : g = ℓ j := by
          rw [hg, sum_congr rfl fun x _ => hℓc x, sum_const, card_univ, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_add_one, mul_div_cancel_left₀ _ hN.ne']
        rw [hℓc x, h2]
      refine h01.trans_lt ?_
      have := strictConvexOn_exp.map_sum_lt (t := univ) (w := c) (p := q)
        (fun _ _ => inv_pos.2 hN) hsum1 (fun _ _ => Set.mem_univ _) hqm
      simp only [smul_eq_mul] at this
      refine this.trans_eq (sum_congr rfl fun m _ => ?_)
      rw [em]
    · push Not at hdu
      obtain ⟨x, y, hxy⟩ := hdu
      have := hstrict ⟨x, mem_univ _, y, mem_univ _, hxy⟩
      refine lt_of_lt_of_le ?_ hJ
      rw [e0, hmean, Real.exp_lt_exp]; linarith
  -- conclude from a componentwise comparison
  have finish : (∀ j, h0 j ≤ ∑ m, c m * hm m j) →
      ((¬((∀ j, d j = 2 * π / (n + 1)) ∧ ∀ j, ℓ j = g)) →
        ∀ j, 0 < h0 j → h0 j < ∑ m, c m * hm m j) →
      (G * (n + 1))⁻¹ * M ≤ R ∧
      (¬((∀ j, d j = 2 * π / (n + 1)) ∧ ∀ j, ℓ j = g) → (G * (n + 1))⁻¹ * M < R) := by
    intro hle hlt
    rw [← hdual0]
    refine ⟨(hΦ.dual_mono hh0n hle).trans havg, fun hne => ?_⟩
    have hd0 : 0 < dual Φ h0 := by
      rw [hdual0]; exact mul_pos (inv_pos.2 (mul_pos hG0 hN)) hMpos
    obtain ⟨δ, hδ0, hδ⟩ : ∃ δ > 0, ∀ j, (1 + δ) * h0 j ≤ ∑ m, c m * hm m j := by
      have hev : ∀ j, ∀ᶠ δ in 𝓝[>] (0 : ℝ), (1 + δ) * h0 j ≤ ∑ m, c m * hm m j := by
        intro j
        rcases (hh0n j).eq_or_lt with h | h
        · refine Eventually.of_forall fun δ => ?_
          rw [← h, mul_zero]
          exact sum_nonneg fun m _ => mul_nonneg (inv_pos.2 hN).le (hhmn m j)
        · have h1 : Tendsto (fun δ : ℝ => (1 + δ) * h0 j) (𝓝[>] 0) (𝓝 (h0 j)) := by
            have : Continuous fun δ : ℝ => (1 + δ) * h0 j := by fun_prop
            have h2 := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
            rwa [add_zero, one_mul] at h2
          exact (h1.eventually_lt_const (hlt hne j h)).mono fun _ h => h.le
      obtain ⟨δ, h1, h2⟩ := ((eventually_all.2 hev).and self_mem_nhdsWithin).exists
      exact ⟨δ, h2, h1⟩
    have h1 : (1 + δ) * dual Φ h0 ≤ R := by
      rw [← hΦ.dual_smul (by linarith)]
      exact (hΦ.dual_mono (fun j => mul_nonneg (by linarith) (hh0n j)) hδ).trans havg
    exact lt_of_lt_of_le (lt_mul_of_one_lt_left hd0 (by linarith)) h1
  rcases ha.1.eq_or_lt with ha0 | ha0
  swap
  · -- interior fraction
    have e0 : ∀ j, h0 j = Real.exp (-g + -(Real.log 2 * n) + K a j (0 - j) u) := by
      intro j
      have := H_pt_exp hum (fun _ => g) 0 j ha0 ha.2
      rw [hh0, hG, this, sub_eq_add_neg (-g)]
    have em : ∀ j m, hm m j
        = Real.exp (-ℓ (j + m) + -(Real.log 2 * n) + K a j (0 - j) (D m)) := by
      intro j m
      have := H_pt_exp (hDm m) (fun k => ℓ (k + m)) 0 j ha0 ha.2
      rw [hhm]
      simp only
      rw [this, sub_eq_add_neg (-ℓ (j + m))]
    have hJ := fun j => jensen_K hn hW ha0 ha.2 j (0 - j)
    refine finish (fun j => ?_) fun hne j _ => ?_
    · exact (comp j _ _ _ (e0 j) (em j) (hJ j).1).1
    · exact (comp j _ _ _ (e0 j) (em j) (hJ j).1).2 hne (hJ j).2
  -- the fraction is zero: the evaluation point is node `0`
  have hzero : ∀ (d' : Fin (n + 1) → ℝ), pt d' 0 a = tg d' 0 := by
    intro d'
    rw [pt, ← ha0, zero_mul, add_zero]
  have hself : ∀ (d' lam' : Fin (n + 1) → ℝ), H (tg d') lam' (pt d' 0 a) 0 = 0 := by
    intro d' lam'
    rw [hzero, H, sub_self, zero_div, Real.sin_zero, abs_zero, zero_div]
  rcases eq_or_ne n 1 with h1 | h1
  · -- two samples
    subst h1
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    have hh00 : h0 0 = 0 := hself _ _
    have hsin : sinVec 1 0 = fun k => e (1 : Fin 2) k := by
      funext k
      fin_cases k
      · simp [sinVec, e]
      · simp only [sinVec, e, Fin.mk_one, Pi.single_eq_same, Nat.cast_one,
          sub_zero, mul_one]
        rw [show π / (1 + 1) = π / 2 by norm_num, Real.sin_pi_div_two, abs_one]
    have hMe : M = dual Φ (e (1 : Fin 2)) := by
      rw [← haM, ← ha0, hsin]
    have he01 : dual Φ (e (0 : Fin 2)) = dual Φ (e (1 : Fin 2)) := by
      have : (e (0 : Fin 2)) = fun j => e (1 : Fin 2) (j + 1) := by
        funext j; fin_cases j <;> simp [e]
      rw [this]
      exact dual_shift hΦ hc _ _
    -- the sample with the smaller weight
    obtain ⟨k, hk⟩ : ∃ k : Fin 2, ∀ j, ℓ k ≤ ℓ j := by
      rcases le_total (ℓ 0) (ℓ 1) with h | h
      · exact ⟨0, fun j => by fin_cases j <;> simp [h]⟩
      · exact ⟨1, fun j => by fin_cases j <;> simp [h]⟩
    have hkg : ℓ k ≤ g := by
      rw [hg, Fin.sum_univ_two, le_div_iff₀ (by positivity)]
      have := hk 0
      have := hk 1
      push_cast
      linarith
    have ht := isSorted_tg hd
    have habs : absW (tg d) k = 2 * Real.sin (d 0 / 2) := by
      have hu1 : univ.erase (0 : Fin 2) = {1} := by decide
      rw [absW_tg hd, hu1, prod_singleton, pos_one d k one_ne_zero]
      have h2 := hd.2
      rw [Fin.sum_univ_two] at h2
      fin_cases k
      · rfl
      · have : d 1 = 2 * π - d 0 := by linarith
        simp only [Fin.mk_one, this]
        rw [show (2 * π - d 0) / 2 = π - d 0 / 2 by ring, Real.sin_pi_sub]
    have hsd : 0 < Real.sin (d 0 / 2) := by
      have h2 := hd.2
      rw [Fin.sum_univ_two] at h2
      exact Real.sin_pos_of_pos_of_lt_pi (by linarith [hd.1 0]) (by linarith [hd.1 1])
    have hHk : H (tg d) (fun j => Real.exp (ℓ j)) (tg d k + π) k
        = (Real.exp (ℓ k) * (2 * Real.sin (d 0 / 2)))⁻¹ := by
      rw [H, show (tg d k + π - tg d k) / 2 = π / 2 by ring, Real.sin_pi_div_two, abs_one, habs,
        one_div]
    have hek : dual Φ (e k) = M := by
      rw [hMe]
      fin_cases k
      · exact he01
      · rfl
    have hlow : (Real.exp (ℓ k) * (2 * Real.sin (d 0 / 2)))⁻¹ * M ≤ R := by
      have := hΦ.le_dual_e (H_nonneg (lam := fun j => Real.exp (ℓ j))
        (fun j => Real.exp_pos (ℓ j)) ht (tg d k + π)) k
      rw [hHk, hek] at this
      exact this.trans (hR _)
    have hN2 : ((1 : ℕ) : ℝ) + 1 = 2 := by norm_num
    have hden : Real.exp (ℓ k) * (2 * Real.sin (d 0 / 2)) ≤ G * (((1 : ℕ) : ℝ) + 1) := by
      rw [hN2]
      refine mul_le_mul (Real.exp_le_exp.2 hkg) ?_ (by positivity) hG0.le
      linarith [Real.sin_le_one (d 0 / 2)]
    have hpos : 0 < Real.exp (ℓ k) * (2 * Real.sin (d 0 / 2)) := by positivity
    refine ⟨le_trans (mul_le_mul_of_nonneg_right (inv_anti₀ hpos hden) hMpos.le) hlow,
      fun hne => lt_of_lt_of_le (mul_lt_mul_of_pos_right (inv_strictAnti₀ hpos ?_) hMpos) hlow⟩
    refine lt_of_le_of_ne hden fun heq => hne ?_
    rw [hN2] at heq
    have h2 : Real.sin (d 0 / 2) = 1 := by
      refine le_antisymm (Real.sin_le_one _) ?_
      by_contra hlt
      have : Real.exp (ℓ k) * (2 * Real.sin (d 0 / 2)) < G * 2 :=
        mul_lt_mul' (Real.exp_le_exp.2 hkg) (by linarith [not_le.1 hlt]) (by positivity) hG0
      exact this.ne heq
    have h3 : ℓ k = g := by
      rw [h2, mul_one] at heq
      exact Real.exp_injective (mul_right_cancel₀ two_ne_zero heq)
    have h4 := hd.2
    rw [Fin.sum_univ_two] at h4
    have h5 : d 0 = π := by
      have h6 : Real.cos (d 0 / 2) = 0 := by
        have := Real.sin_sq_add_cos_sq (d 0 / 2)
        rw [h2] at this
        exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
      have := Real.injOn_cos (x₁ := d 0 / 2) (x₂ := π / 2)
        ⟨by linarith [hd.1 0], by linarith [hd.1 1]⟩ ⟨by positivity, by linarith [Real.pi_pos]⟩
        (by rw [h6, Real.cos_pi_div_two])
      linarith
    refine ⟨fun j => ?_, fun j => ?_⟩
    · have : d j = π := by
        fin_cases j
        · exact h5
        · change d 1 = π
          linarith
      rw [this, hN2]; ring
    · have h7 : ∑ j, ℓ j = 2 * g := by
        rw [hg, hN2]; ring
      rw [Fin.sum_univ_two] at h7
      have a0 := hk 0
      have a1 := hk 1
      fin_cases j
      · change ℓ 0 = g
        linarith
      · change ℓ 1 = g
        linarith
  -- at least three samples
  have hn2 : 2 ≤ n := by omega
  set K0 : Fin (n + 1) → (Fin (n + 1) → ℝ) → ℝ :=
    fun j d' => ∑ m ∈ (univ.erase 0).erase (0 - j), A (pos d' j m / 2) with hK0
  have hrep : ∀ (d' ℓ' : Fin (n + 1) → ℝ), d' ∈ gapSet n → ∀ j : Fin (n + 1), j ≠ 0 →
      H (tg d') (fun k => Real.exp (ℓ' k)) (pt d' 0 a) j
        = Real.exp (-ℓ' j + -(Real.log 2 * n) + K0 j d') := by
    intro d' ℓ' hd' j hj
    have hr : (0 : Fin (n + 1)) - j ≠ 0 := by
      rw [zero_sub]; exact neg_ne_zero.2 hj
    have hmem : (0 : Fin (n + 1)) - j ∈ univ.erase (0 : Fin (n + 1)) :=
      mem_erase.2 ⟨hr, mem_univ _⟩
    have hsinr := sin_half_pos hd' j hr
    rw [H_pt hd' _ _ _ (by rw [← ha0]) ha.2.le, ← ha0, zero_mul, add_zero,
      ← mul_prod_erase _ _ hmem]
    have hprod : ∏ m ∈ (univ.erase (0 : Fin (n + 1))).erase (0 - j), 2 * Real.sin (pos d' j m / 2)
        = Real.exp (Real.log 2 * (n - 1 : ℕ) - K0 j d') := by
      have e' : ∀ m ∈ (univ.erase (0 : Fin (n + 1))).erase (0 - j), 2 * Real.sin (pos d' j m / 2)
          = Real.exp (Real.log 2 - A (pos d' j m / 2)) := by
        intro m hm'
        rw [A, sub_neg_eq_add, Real.exp_add, Real.exp_log two_pos,
          Real.exp_log (sin_half_pos hd' j (mem_erase.1 (mem_erase.1 hm').2).1)]
      rw [prod_congr rfl e', ← Real.exp_sum, sum_sub_distrib, sum_const,
        card_erase_of_mem hmem, card_erase_univ, nsmul_eq_mul, mul_comm]
    have h2n : (2 : ℝ) * Real.exp (Real.log 2 * (n - 1 : ℕ)) = Real.exp (Real.log 2 * n) := by
      have : (n : ℝ) = ((n - 1 : ℕ) : ℝ) + 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; ring
      conv_rhs => rw [this]
      rw [mul_add, Real.exp_add, mul_one, Real.exp_log two_pos, mul_comm]
    rw [hprod, show Real.sin (pos d' j (0 - j) / 2)
        / (Real.exp (ℓ' j) * (2 * Real.sin (pos d' j (0 - j) / 2)
          * Real.exp (Real.log 2 * (n - 1 : ℕ) - K0 j d')))
        = (Real.exp (ℓ' j) * (2 * Real.exp (Real.log 2 * (n - 1 : ℕ) - K0 j d')))⁻¹ by
      field_simp]
    rw [Real.exp_sub, ← mul_div_assoc 2, h2n, ← Real.exp_sub, ← Real.exp_add, ← Real.exp_neg]
    congr 1; ring
  have hpos1 : (1 : Fin (n + 1)) ≠ 0 := by
    intro h; rw [Fin.one_eq_zero_iff] at h; omega
  have hlast0 : Fin.last n ≠ 0 := by
    intro h; rw [Fin.ext_iff] at h; simp at h; omega
  have hJ0 : ∀ j : Fin (n + 1),
      K0 j u ≤ ∑ m, c m * K0 j (D m) ∧
      ((∃ x ∈ (univ : Finset (Fin (n + 1))), ∃ y ∈ (univ : Finset (Fin (n + 1))),
        d (j + x) ≠ d (j + y)) → K0 j u < ∑ m, c m * K0 j (D m)) := by
    intro j
    have hT : ∀ m ∈ (univ.erase (0 : Fin (n + 1))).erase (0 - j), m ≠ 0 := fun m hm' =>
      (mem_erase.1 (mem_erase.1 hm').2).1
    have hch := jensen_chords hW j hT
    refine ⟨hch.1, fun ⟨x, _, y, _, hxy⟩ => ?_⟩
    have hmemT : ∀ m : Fin (n + 1), m ≠ 0 → m ≠ 0 - j →
        m ∈ (univ.erase (0 : Fin (n + 1))).erase (0 - j) := fun m h1 h2 =>
      mem_erase.2 ⟨h2, mem_erase.2 ⟨h1, mem_univ _⟩⟩
    have hp1 : ∀ x, pos (D x) j 1 = d (j + x) := fun x => by
      rw [pos_one _ _ hn]
    by_cases hr : (1 : Fin (n + 1)) = 0 - j
    · have hne' : Fin.last n ≠ 0 - j := by
        rw [← hr]
        intro h
        rw [Fin.ext_iff, Fin.val_last, Fin.val_one'] at h
        rw [Nat.mod_eq_of_lt (by omega)] at h
        omega
      refine hch.2 (Fin.last n) (hmemT _ hlast0 hne') ?_
      -- the other neighbour of node `j`
      have hpl : ∀ x, pos (D x) j (Fin.last n) = 2 * π - d (j + Fin.last n + x) := by
        intro x
        have := pos_last (hDm x) j
        simp only [hD] at this ⊢
        linarith
      have hnc : ¬∀ x y : Fin (n + 1), d (j + Fin.last n + x) = d (j + Fin.last n + y) := by
        intro h
        apply hxy
        have := h (x - Fin.last n) (y - Fin.last n)
        rwa [add_assoc, add_assoc, add_sub_cancel, add_sub_cancel] at this
      push Not at hnc
      obtain ⟨x', y', h'⟩ := hnc
      refine ⟨x', mem_univ _, y', mem_univ _, ?_⟩
      rw [hpl, hpl]
      exact fun h => h' (by linarith)
    · refine hch.2 1 (hmemT _ hpos1 hr) ⟨x, mem_univ _, y, mem_univ _, ?_⟩
      rw [hp1, hp1]; exact hxy
  have hcomp : ∀ j : Fin (n + 1), j ≠ 0 →
      h0 j ≤ ∑ m, c m * hm m j ∧
      (¬((∀ j, d j = 2 * π / (n + 1)) ∧ ∀ j, ℓ j = g) → h0 j < ∑ m, c m * hm m j) := by
    intro j hj
    have e0 : h0 j = Real.exp (-g + -(Real.log 2 * n) + K0 j u) := by
      rw [hh0, hG]
      exact hrep u (fun _ => g) hum j hj
    have em : ∀ m, hm m j = Real.exp (-ℓ (j + m) + -(Real.log 2 * n) + K0 j (D m)) := fun m =>
      hrep (D m) (fun k => ℓ (k + m)) (hDm m) j hj
    have := comp j _ _ _ e0 em (hJ0 j).1
    exact ⟨this.1, fun hne => this.2 hne (hJ0 j).2⟩
  refine finish (fun j => ?_) fun hne j hj0 => ?_
  · rcases eq_or_ne j 0 with rfl | hj
    · rw [show h0 0 = 0 from hself _ _]
      exact sum_nonneg fun m _ => mul_nonneg (inv_pos.2 hN).le (hhmn m 0)
    · exact (hcomp j hj).1
  · rcases eq_or_ne j 0 with rfl | hj
    · rw [show h0 0 = 0 from hself _ _] at hj0
      exact absurd hj0 (lt_irrefl _)
    · exact (hcomp j hj).2 hne

/-- **Theorem 4**: for a cyclically invariant absolute norm the minimum is at most
`G N / max_a Φ*(sinVec a)`, with equality exactly for regular samples and constant weights. -/
theorem theorem_four (hΦ : IsAbsNorm Φ) (hc : IsCyclic Φ) (hn : n ≠ 0)
    (hlam : ∀ j, 0 < lam j) (ht : IsSorted t) {θ : ℝ} (hθ : IsMaxΦ Φ t lam θ) {G M : ℝ}
    (hG : G = (∏ j, lam j) ^ ((n + 1 : ℝ)⁻¹))
    (hM : IsGreatest ((fun a => dual Φ (sinVec n a)) '' Set.Icc 0 1) M) :
    (dual Φ (H t lam θ))⁻¹ ≤ G * (n + 1) / M ∧
    ((dual Φ (H t lam θ))⁻¹ = G * (n + 1) / M ↔
      (∃ t0, t = regT n t0) ∧ ∃ c, ∀ j, lam j = c) := by
  have hN : (0 : ℝ) < n + 1 := by positivity
  set R := dual Φ (H t lam θ) with hR
  have hR0 : 0 < R := dualH_pos hΦ hlam ht hθ
  set ℓ : Fin (n + 1) → ℝ := fun j => Real.log (lam j) with hℓ
  have hexpℓ : (fun k => Real.exp (ℓ k)) = lam := funext fun k => Real.exp_log (hlam k)
  have hG0 : 0 < G := hG ▸ Real.rpow_pos_of_pos (prod_pos fun j _ => hlam j) _
  set g := (∑ j, ℓ j) / (n + 1) with hg
  have hGg : G = Real.exp g := by
    rw [hG, Real.rpow_def_of_pos (prod_pos fun j _ => hlam j),
      Real.log_prod fun j _ => (hlam j).ne', hg, div_eq_mul_inv]
  obtain ⟨hdm, htg⟩ := sorted_eq_tg ht
  set d := fun j => nxt t j - t j with hd
  have hbound : ∀ x, dual Φ (H (tg d) (fun k => Real.exp (ℓ k)) x) ≤ R := by
    intro x
    have := dualH_rotate (t := t) (t' := tg d) (c := t 0) htg lam (x + t 0)
    rw [add_sub_cancel_right] at this
    rw [hexpℓ, ← this]
    exact hθ _
  have havg := average_bound hΦ hc hn hdm hg hbound hM
  rw [← hGg] at havg
  have hM0 : 0 < M := by
    have h1 : 0 < dual Φ (sinVec n (1 / 2)) := by
      refine hΦ.dual_pos (k := 0) ?_
      refine abs_pos.2 ?_
      rw [Fin.val_zero, Nat.cast_zero, zero_sub, mul_neg, neg_div, Real.sin_neg]
      refine neg_ne_zero.2 (Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_).ne'
      rw [div_lt_iff₀ hN]
      nlinarith [Real.pi_pos, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    exact h1.trans_le (hM.2 ⟨_, ⟨by norm_num, by norm_num⟩, rfl⟩)
  have e : G * (n + 1) / M = ((G * (n + 1))⁻¹ * M)⁻¹ := by
    rw [mul_inv, inv_inv, div_eq_mul_inv]
  have hpos : 0 < (G * (n + 1))⁻¹ * M := mul_pos (inv_pos.2 (mul_pos hG0 hN)) hM0
  rw [e]
  refine ⟨inv_anti₀ hpos havg.1, fun heq => ?_, ?_⟩
  · have h1 : (∀ j, d j = 2 * π / (n + 1)) ∧ ∀ j, ℓ j = g := by
      by_contra hne
      exact (havg.2 hne).ne (inv_injective heq).symm
    refine ⟨⟨t 0, eq_regT_of_gaps h1.1⟩, G, fun j => ?_⟩
    rw [hGg, ← h1.2 j, hℓ]
    exact (Real.exp_log (hlam j)).symm
  · rintro ⟨⟨t0, htr⟩, c, hcc⟩
    have hc0 : 0 < c := hcc 0 ▸ hlam 0
    have hlamc : lam = fun _ => c := funext hcc
    have hGc : G = c := by
      rw [hGg, hg]
      simp only [hℓ, hcc]
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add_one,
        mul_div_cancel_left₀ _ hN.ne', Real.exp_log hc0]
    have hθ' : IsMaxΦ Φ (regT n t0) (fun _ => c) θ := by rwa [← htr, ← hlamc]
    have := regular_dual hΦ hc hc0 t0 hM hθ'
    rw [← htr, ← hlamc] at this
    rw [hR, this, hGc]

/-- Theorem 4 with unit weights, for arbitrary samples on the circle and a permutation
invariant absolute norm: the regular designs are exactly the maximizers of the minimum. -/
theorem symmetric_norm_design (hΦ : IsAbsNorm Φ)
    (hperm : ∀ (σ : Equiv.Perm (Fin (n + 1))) (u : Fin (n + 1) → ℝ), Φ (u ∘ σ) = Φ u)
    (hn : n ≠ 0) {M : ℝ} (hM : IsGreatest ((fun a => dual Φ (sinVec n a)) '' Set.Icc 0 1) M)
    (v : Fin (n + 1) → ℂ) (hv : ∀ j, ‖v j‖ = 1) :
    ∃ x : ℝ, IsLeast {y | ∃ P, IsAdm n P ∧ Φ (fun j => ‖P.eval (v j)‖) = y} x ∧
      x ≤ (n + 1) / M ∧ (x = (n + 1) / M ↔ IsRegularDesign v) := by
  have hN : (0 : ℝ) < n + 1 := by positivity
  have hcyc : IsCyclic Φ := fun u => hperm (Equiv.addRight 1) u
  have hM0 : 0 < M := by
    have h1 : 0 < dual Φ (sinVec n (1 / 2)) := by
      refine hΦ.dual_pos (k := 0) ?_
      refine abs_pos.2 ?_
      rw [Fin.val_zero, Nat.cast_zero, zero_sub, mul_neg, neg_div, Real.sin_neg]
      refine neg_ne_zero.2 (Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_).ne'
      rw [div_lt_iff₀ hN]
      nlinarith [Real.pi_pos, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    exact h1.trans_le (hM.2 ⟨_, ⟨by norm_num, by norm_num⟩, rfl⟩)
  have hNM : (0 : ℝ) < (n + 1) / M := div_pos hN hM0
  by_cases hinj : Function.Injective v
  swap
  · refine ⟨0, ⟨?_, ?_⟩, hNM.le, ⟨fun h => absurd h hNM.ne, fun h => absurd h.1 hinj⟩⟩
    · obtain ⟨P, hP, h0⟩ := exists_adm_zero hv hinj
      refine ⟨P, hP, ?_⟩
      have : (fun j => ‖P.eval (v j)‖) = 0 := funext fun j => by rw [h0, norm_zero]; rfl
      rw [this, map_zero]
    · rintro y ⟨P, _, rfl⟩
      exact apply_nonneg _ _
  obtain ⟨σ, t, ht, hw⟩ := exists_sorted v hv hinj
  have hlam : ∀ _j : Fin (n + 1), (0 : ℝ) < 1 := fun _ => one_pos
  obtain ⟨θ, hθ⟩ := hΦ.exists_isMaxΦ t fun _ => 1
  have hset : {y | ∃ P, IsAdm n P ∧ Φ (fun j => ‖P.eval (v j)‖) = y}
      = {y | ∃ P, IsAdm n P ∧ Φ (samp t (fun _ => 1) P) = y} := by
    have : ∀ P : ℂ[X], Φ (fun j => ‖P.eval (v j)‖) = Φ (samp t (fun _ => 1) P) := by
      intro P
      rw [← hperm σ]
      congr 1; funext j
      simp only [Function.comp, samp, one_mul, hw]
    simp only [this]
  have h4 := theorem_four hΦ hcyc hn hlam ht hθ (G := 1) (by rw [prod_const_one, Real.one_rpow]) hM
  rw [one_mul] at h4
  refine ⟨_, hset ▸ (theorem_three hΦ hlam ht hθ).2.1, h4.1, h4.2.trans ⟨?_, ?_⟩⟩
  · rintro ⟨⟨t0, htr⟩, _⟩
    refine ⟨hinj, _, norm_exp_ofReal_mul_I (((n : ℝ) + 1) * t0), fun j => ?_⟩
    obtain ⟨k, rfl⟩ := σ.surjective j
    rw [hw, htr, w_regT_pow]
  · rintro ⟨_, u, _, hu⟩
    have hg := gaps_of_pow ht (u := u) fun j => by rw [← hw]; exact hu _
    exact ⟨⟨_, eq_regT_of_gaps hg⟩, 1, fun _ => rfl⟩

/-! ### Sums of the largest magnitudes -/

/-- The sum of the `k` largest magnitudes. -/
noncomputable def topSum (n k : ℕ) (hk : k ≤ n + 1) : Seminorm ℝ (Fin (n + 1) → ℝ) :=
  Seminorm.of (fun v => (powersetCard k univ).sup'
      (powersetCard_nonempty.2 (by simpa using hk)) fun S => ∑ j ∈ S, |v j|)
    (fun u v => by
      refine sup'_le _ _ fun S hS => ?_
      refine le_trans (sum_le_sum fun j _ => abs_add_le (u j) (v j)) ?_
      rw [sum_add_distrib]
      exact add_le_add (le_sup' (fun S => ∑ j ∈ S, |u j|) hS)
        (le_sup' (fun S => ∑ j ∈ S, |v j|) hS))
    (fun a v => by
      have hm : Monotone fun x : ℝ => ‖a‖ * x := fun x y h =>
        mul_le_mul_of_nonneg_left h (norm_nonneg _)
      rw [show ‖a‖ * _ = _ from apply_sup'_eq_sup'_comp _ (fun x => ‖a‖ * x)
        fun x y => hm.map_max]
      refine sup'_congr (powersetCard_nonempty.2 (by simpa using hk)) rfl fun S _ => ?_
      simp only [Function.comp, mul_sum, Pi.smul_apply, smul_eq_mul, abs_mul, Real.norm_eq_abs])

lemma topSum_isAbsNorm (k : ℕ) (hk : k ≤ n + 1) (hk0 : 1 ≤ k) : IsAbsNorm (topSum n k hk) := by
  refine ⟨fun v hv => ?_, fun u v h => ?_⟩
  · funext j
    obtain ⟨S, hjS, _, hS⟩ := exists_subsuperset_card_eq (s := {j}) (t := univ) (n := k)
      (subset_univ _) (by simpa using hk0) (by simpa using hk)
    have h1 : ∑ i ∈ S, |v i| ≤ topSum n k hk v :=
      le_sup' (fun S => ∑ j ∈ S, |v j|) (mem_powersetCard.2 ⟨subset_univ _, hS⟩)
    rw [hv] at h1
    have h2 : |v j| ≤ ∑ i ∈ S, |v i| :=
      single_le_sum (f := fun i => |v i|) (fun _ _ => abs_nonneg _) (singleton_subset_iff.1 hjS)
    exact abs_nonpos_iff.1 (h2.trans h1)
  · exact sup'_congr (powersetCard_nonempty.2 (by simpa using hk)) rfl
      fun S _ => sum_congr rfl fun j _ => h j

lemma topSum_perm (k : ℕ) (hk : k ≤ n + 1) (σ : Equiv.Perm (Fin (n + 1)))
    (u : Fin (n + 1) → ℝ) : topSum n k hk (u ∘ σ) = topSum n k hk u := by
  have key : ∀ (σ : Equiv.Perm (Fin (n + 1))) (u : Fin (n + 1) → ℝ),
      topSum n k hk (u ∘ σ) ≤ topSum n k hk u := by
    intro σ u
    show (powersetCard k univ).sup' (powersetCard_nonempty.2 (by simpa using hk))
      (fun S => ∑ j ∈ S, |(u ∘ σ) j|) ≤ _
    refine sup'_le _ _ fun S hS => ?_
    have h1 : ∑ j ∈ S, |(u ∘ σ) j| = ∑ j ∈ S.map σ.toEmbedding, |u j| := by
      rw [sum_map]; rfl
    rw [h1]
    refine le_sup' (fun S => ∑ j ∈ S, |u j|) (mem_powersetCard.2 ⟨subset_univ _, ?_⟩)
    rw [card_map]; exact (mem_powersetCard.1 hS).2
  refine le_antisymm (key σ u) ?_
  have := key σ.symm (u ∘ σ)
  have e : (u ∘ σ) ∘ σ.symm = u := by
    funext j; simp
  rwa [e] at this

end ErdosPolynomialSampling
