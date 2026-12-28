import Conjectures.MixingShiftPerturbations.Dynamics
import Conjectures.MixingShiftPerturbations.Stage

/-!
# Fast decay of the left weights gives mixing

`leftThreshold A k w` bounds the weight at `-k`. It is positive and depends only on the bound `A`
and on the weights to the right of `-k` (`leftThreshold_congr`). If all weights are non-zero and of
modulus at most `A`, and if the weights at `-k` stay below the threshold for all large `k`, then
the identity plus the weighted shift is mixing (`isMixing_of_small_left_weights`).

This holds on any normed space with vectors `e j` of norm at most one and dense span on which the
shift acts by `T (e j) = w j • e (j - 1)`. So one weight sequence serves all sequence spaces.
-/

open Finset Filter Topology

namespace MixingShiftPerturbations

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The time `N_k` from which stage `k` works with precision `1 / (k + 1)`; it is at least `k`. -/
noncomputable def coverTime (k : ℕ) (w : ℤ → 𝕜) : ℕ := max k (stageTime k (1 / ((k : ℝ) + 1)) w)

/-- The bound for the weight at `-k`. -/
noncomputable def leftThreshold (A : ℝ) (k : ℕ) (w : ℤ → 𝕜) : ℝ :=
  min 1 (1 / (((k : ℝ) + 1) *
    ((4 * (k - 1) + 4 : ℕ) * ((k - 1 : ℕ) * stageConst (k - 1) w + 1)) *
      (1 + A) ^ coverTime k w))

/-- The threshold for the weight at `-k` depends only on the weights to the right of `-k`. -/
theorem leftThreshold_congr (A : ℝ) {k : ℕ} {w w' : ℤ → 𝕜}
    (h : ∀ j : ℤ, -(k : ℤ) < j → w j = w' j) : leftThreshold A k w = leftThreshold A k w' := by
  have h' : stageConst (k - 1) w = stageConst (k - 1) w' := by
    rcases k with _ | k
    · exact stageConst_congr h
    · exact stageConst_congr fun j hj ↦ h j (by simp at hj; push_cast; omega)
  simp only [leftThreshold, coverTime, stageTime_congr h, h']

theorem leftThreshold_pos {A : ℝ} (hA : 0 ≤ A) (k : ℕ) (w : ℤ → 𝕜) : 0 < leftThreshold A k w := by
  have h := one_le_stageConst (k - 1) w
  unfold leftThreshold
  positivity

/-- Powers of a shift with weights bounded by `A` on a basis vector. -/
lemma norm_shift_pow_le {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] {w : ℤ → 𝕜}
    {e : ℤ → X} {T : X →L[𝕜] X} {A : ℝ} (hA : 0 ≤ A) (hwA : ∀ j, ‖w j‖ ≤ A) (he : ∀ j, ‖e j‖ ≤ 1)
    (hT : ∀ j, T (e j) = w j • e (j - 1)) (i : ℕ) (j : ℤ) : ‖(T ^ i) (e j)‖ ≤ A ^ i := by
  induction i generalizing j with
  | zero => simpa using he j
  | succ i ih =>
    rw [pow_succ, mul_apply_eq_comp, hT, map_smul, norm_smul, pow_succ']
    exact mul_le_mul (hwA j) (ih _) (norm_nonneg _) hA

/-- The estimate for one time `n` with `N_k ≤ n < N_(k+1)`. -/
lemma exists_joining_vector {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] {w : ℤ → 𝕜}
    {e : ℤ → X} {T : X →L[𝕜] X} {A : ℝ} (hA : 1 ≤ A) (hw0 : ∀ j, w j ≠ 0) (hwA : ∀ j, ‖w j‖ ≤ A)
    (he : ∀ j, ‖e j‖ ≤ 1) (hT : ∀ j, T (e j) = w j • e (j - 1)) {k n : ℕ}
    (hk : ‖w (-(k : ℤ))‖ ≤ leftThreshold A k w)
    (hk1 : ‖w (-((k + 1 : ℕ) : ℤ))‖ ≤ leftThreshold A (k + 1) w)
    (hn : coverTime k w ≤ n) (hn1 : n < coverTime (k + 1) w)
    {a b : ℤ → 𝕜} (ha : ∀ j, ‖a j‖ ≤ k) (hb : ∀ j, ‖b j‖ ≤ k) :
    ∃ z : X, ‖z - ∑ j ∈ Icc (-(k : ℤ)) k, a j • e j‖ ≤ 1 / ((k : ℝ) + 1) ∧
      ‖((1 + T) ^ n) z - ∑ j ∈ Icc (-(k : ℤ)) k, b j • e j‖ ≤ 2 / ((k : ℝ) + 1) := by
  have hA0 : 0 ≤ A := zero_le_one.trans hA
  have hk' : ‖w (-(k : ℤ))‖ ≤ 1 := hk.trans (min_le_left _ _)
  set L := ‖w (-((k + 1 : ℕ) : ℤ))‖ with hL
  have hleak : ∀ i, 1 ≤ i → ‖(T ^ i) (stageVector w e k 0)‖ ≤ L * A ^ i := by
    intro i hi
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hi
    rw [pow_succ, mul_apply_eq_comp, stageVector, map_smul, hT, map_smul, map_smul, norm_smul,
      norm_smul, show -(k : ℤ) - 1 = -((k + 1 : ℕ) : ℤ) by push_cast; ring, ← hL]
    have h1 := norm_shift_pow_le hA0 hwA he hT i (-((k + 1 : ℕ) : ℤ) - 1)
    have h2 : A ^ i ≤ A ^ (i + 1) := pow_le_pow_right₀ hA (Nat.le_succ i)
    calc _ ≤ 1 * (L * A ^ (i + 1)) := by gcongr; exact h1.trans h2
      _ = _ := one_mul _
  have hδ : 0 < 1 / ((k : ℝ) + 1) := by positivity
  obtain ⟨γ, h1, h2⟩ := stage_with_leak T he (fun j _ ↦ hw0 j) hk' (fun j _ ↦ hT j)
    (norm_nonneg _) hA hleak hδ ((le_max_right _ _).trans hn) ha hb
  refine ⟨_, h1, h2.trans ?_⟩
  have hK := one_le_stageConst k w
  have hthr : L ≤ 1 / (((k : ℝ) + 1 + 1) * ((4 * k + 4 : ℕ) * (k * stageConst k w + 1)) *
      (1 + A) ^ coverTime (k + 1) w) := by
    have h := hk1.trans (min_le_right _ _)
    simpa only [Nat.add_sub_cancel, Nat.cast_add_one] using h
  have hδ1 : 1 / ((k : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  set B : ℝ := (4 * k + 4 : ℕ) * (k * stageConst k w + 1) with hB
  have hBpos : 0 < B := by positivity
  have hEpos : 0 < (1 + A) ^ coverTime (k + 1) w := by positivity
  have h3 : (4 * k + 4 : ℕ) * (k * stageConst k w + 1 / ((k : ℝ) + 1)) * L * (1 + A) ^ n ≤
      1 / ((k : ℝ) + 1) := by
    calc _ ≤ B * (1 / (((k : ℝ) + 1 + 1) * B * (1 + A) ^ coverTime (k + 1) w)) *
          (1 + A) ^ coverTime (k + 1) w := by
          have h4 : (1 + A) ^ n ≤ (1 + A) ^ coverTime (k + 1) w :=
            pow_le_pow_right₀ (by linarith) hn1.le
          rw [hB]
          gcongr
      _ = 1 / ((k : ℝ) + 1 + 1) := by field_simp
      _ ≤ _ := by gcongr; linarith
  calc _ ≤ 1 / ((k : ℝ) + 1) + 1 / ((k : ℝ) + 1) := by gcongr
    _ = _ := by ring

/-- A vector in the span of the `e j` has, for all large `k`, coordinates in `[-k, k]` of modulus at
most `k`. -/
lemma exists_coordinates {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] {e : ℤ → X} {x : X}
    (hx : x ∈ Submodule.span 𝕜 (Set.range e)) :
    ∃ (a : ℤ → 𝕜) (K : ℕ), ∀ k ≥ K, (∀ j, ‖a j‖ ≤ k) ∧ x = ∑ j ∈ Icc (-(k : ℤ)) k, a j • e j := by
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hx
  obtain ⟨K₁, hK₁⟩ := exists_nat_ge (∑ j ∈ c.support, ‖c j‖)
  refine ⟨c, max K₁ (∑ j ∈ c.support, j.natAbs), fun k hk ↦ ⟨fun j ↦ ?_, ?_⟩⟩
  · by_cases hj : j ∈ c.support
    · refine ((single_le_sum (f := fun j ↦ ‖c j‖) (fun _ _ ↦ norm_nonneg _) hj).trans hK₁).trans ?_
      exact_mod_cast (le_max_left _ _).trans hk
    · rw [Finsupp.notMem_support_iff.1 hj, norm_zero]
      exact Nat.cast_nonneg _
  · refine sum_subset (fun j hj ↦ ?_) fun j _ hj ↦ ?_
    · have h := (single_le_sum (f := fun j : ℤ ↦ j.natAbs) (fun _ _ ↦ Nat.zero_le _) hj).trans
        ((le_max_right _ _).trans hk)
      rw [mem_Icc]
      omega
    · simp only [Finsupp.notMem_support_iff.1 hj, zero_smul]

/-- **Fast decay of the left weights gives mixing** (second remark of the written proof). The
weights are non-zero and bounded by `A`; from some `m` on, the weight at `-k` is below a positive
threshold that depends only on `A` and the weights to the right of `-k`. -/
theorem isMixing_of_small_left_weights {A : ℝ} (hA : 1 ≤ A) {w : ℤ → 𝕜} (hw0 : ∀ j, w j ≠ 0)
    (hwA : ∀ j, ‖w j‖ ≤ A) (m : ℕ) (hm : ∀ k : ℕ, m ≤ k → ‖w (-(k : ℤ))‖ ≤ leftThreshold A k w)
    {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] {e : ℤ → X} (he : ∀ j, ‖e j‖ ≤ 1)
    (hdense : Dense (Submodule.span 𝕜 (Set.range e) : Set X)) {T : X →L[𝕜] X}
    (hT : ∀ j, T (e j) = w j • e (j - 1)) : IsMixing (1 + T) := by
  intro U V hU hU' hV hV'
  obtain ⟨x, hxU, hx⟩ := hdense.inter_open_nonempty U hU hU'
  obtain ⟨y, hyV, hy⟩ := hdense.inter_open_nonempty V hV hV'
  obtain ⟨ε₁, hε₁, hU1⟩ := Metric.isOpen_iff.1 hU x hxU
  obtain ⟨ε₂, hε₂, hV1⟩ := Metric.isOpen_iff.1 hV y hyV
  obtain ⟨a, K₁, ha⟩ := exists_coordinates hx
  obtain ⟨b, K₂, hb⟩ := exists_coordinates hy
  obtain ⟨K₃, hK₃⟩ := exists_nat_gt (2 / min ε₁ ε₂)
  set K := max m (max K₁ (max K₂ K₃)) with hK
  refine (Set.finite_lt_nat (coverTime K w)).subset fun n hn ↦ ?_
  by_contra hlt
  have hKn : coverTime K w ≤ n := not_lt.1 hlt
  -- the stage that covers the time `n`
  set k := Nat.findGreatest (fun k ↦ coverTime k w ≤ n) n with hkdef
  have hKk : K ≤ k := Nat.le_findGreatest ((le_max_left _ _).trans hKn) hKn
  have hk : coverTime k w ≤ n :=
    Nat.findGreatest_spec (P := fun k ↦ coverTime k w ≤ n) ((le_max_left _ _).trans hKn) hKn
  have hk1 : n < coverTime (k + 1) w := by
    by_contra h
    have h1 := not_lt.1 h
    have := Nat.le_findGreatest (P := fun k ↦ coverTime k w ≤ n) ((le_max_left _ _).trans h1) h1
    omega
  obtain ⟨ha1, ha2⟩ := ha k (by omega)
  obtain ⟨hb1, hb2⟩ := hb k (by omega)
  obtain ⟨z, hz1, hz2⟩ := exists_joining_vector hA hw0 hwA he hT (hm k (by omega))
    (hm (k + 1) (by omega)) hk hk1 ha1 hb1
  have hε : 2 / ((k : ℝ) + 1) < min ε₁ ε₂ := by
    have h1 : (K₃ : ℝ) ≤ k := by exact_mod_cast (by omega : K₃ ≤ k)
    rw [div_lt_comm₀ (by positivity) (lt_min hε₁ hε₂)]
    linarith
  have h12 : 1 / ((k : ℝ) + 1) ≤ 2 / ((k : ℝ) + 1) := by gcongr; norm_num
  refine hn ⟨((1 + T) ^ n) z, ⟨z, hU1 ?_, rfl⟩, hV1 ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm, ha2]
    exact (hz1.trans h12).trans_lt (hε.trans_le (min_le_left _ _))
  · rw [Metric.mem_ball, dist_eq_norm, hb2]
    exact hz2.trans_lt (hε.trans_le (min_le_right _ _))

omit [RCLike 𝕜] in
/-- Recursive choice of the weights at `-m, -m-1, …`: the weight at `-k` may be prescribed as a
function of the weights to the right of `-k`. -/
lemma exists_left_extension (r : ℤ → 𝕜) (m : ℕ) (φ : ℕ → (ℤ → 𝕜) → 𝕜)
    (hφ : ∀ (k : ℕ) (w w' : ℤ → 𝕜), (∀ j : ℤ, -(k : ℤ) < j → w j = w' j) → φ k w = φ k w') :
    ∃ w : ℤ → 𝕜, (∀ j : ℤ, -(m : ℤ) < j → w j = r j) ∧
      ∀ k : ℕ, m ≤ k → w (-(k : ℤ)) = φ k w := by
  let W : ℕ → ℤ → 𝕜 := fun s ↦ Nat.rec r
    (fun s W ↦ Function.update W (-((m + s : ℕ) : ℤ)) (φ (m + s) W)) s
  have hWs : ∀ s, W (s + 1) = Function.update (W s) (-((m + s : ℕ) : ℤ)) (φ (m + s) (W s)) :=
    fun _ ↦ rfl
  have hstab : ∀ s t, s ≤ t → ∀ j : ℤ, -((m + s : ℕ) : ℤ) < j → W t j = W s j := by
    intro s t hst j hj
    induction t, hst using Nat.le_induction with
    | base => rfl
    | succ t hst ih => rw [hWs, Function.update_of_ne (by omega), ih]
  let w : ℤ → 𝕜 := fun j ↦ W (-j - m + 1).toNat j
  have hw : ∀ s, ∀ j : ℤ, -((m + s : ℕ) : ℤ) < j → w j = W s j := fun s j hj ↦
    (hstab _ s (by omega) j (by omega)).symm
  refine ⟨w, fun j hj ↦ hw 0 j (by omega), fun k hk ↦ ?_⟩
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [hw (s + 1) _ (by omega), hWs, Function.update_self]
  exact hφ _ _ _ fun j hj ↦ (hw s j hj).symm

end MixingShiftPerturbations
