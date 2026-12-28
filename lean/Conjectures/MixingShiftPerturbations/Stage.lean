import Conjectures.MixingShiftPerturbations.Coefficients
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Data.Int.Interval

/-!
# One stage of the construction

`stageVector w e k m` is the vector `u_m` of the written proof. The shift maps `u_(m+1)` to `u_m`.
Only `u_0` involves the weight `w (-k)`. The waiting time `stageTime k δ w` is defined from
the weights to the right of `-k` only (`stageTime_congr`).
-/

open Finset Filter Topology

namespace MixingShiftPerturbations

variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- The product `w (-k+1) w (-k+2) ⋯ w (-k+m)`. -/
def rightProd (w : ℤ → 𝕜) (k m : ℕ) : 𝕜 := ∏ i ∈ range m, w (-(k : ℤ) + 1 + i)

/-- The chain `u_0 = w (-k) e (-k-1)`, `u_(m+1) = e (-k+m) / (w (-k+1) ⋯ w (-k+m))`. -/
noncomputable def stageVector (w : ℤ → 𝕜) (e : ℤ → X) (k : ℕ) : ℕ → X
  | 0 => w (-(k : ℤ)) • e (-(k : ℤ) - 1)
  | m + 1 => (rightProd w k m)⁻¹ • e (-(k : ℤ) + m)

/-- A bound for the products that occur in stage `k` and for their inverses. -/
noncomputable def stageConst (k : ℕ) (w : ℤ → 𝕜) : ℝ :=
  1 + ∑ m ∈ range (4 * k + 4), (‖rightProd w k m‖ + ‖rightProd w k m‖⁻¹)

/-- The waiting time of stage `k` with precision `δ`. -/
noncomputable def stageTime (k : ℕ) (δ : ℝ) (w : ℤ → 𝕜) : ℕ :=
  if h : 0 < δ / ((4 * k + 4 : ℕ) * stageConst k w) then
    (exists_joining_coeffs (𝕜 := 𝕜) (2 * k + 1) (k * stageConst k w) _ h).choose
  else 0

lemma rightProd_congr {w w' : ℤ → 𝕜} {k : ℕ} (h : ∀ j : ℤ, -(k : ℤ) < j → w j = w' j) (m : ℕ) :
    rightProd w k m = rightProd w' k m :=
  prod_congr rfl fun i _ ↦ h _ (by omega)

lemma stageConst_congr {w w' : ℤ → 𝕜} {k : ℕ} (h : ∀ j : ℤ, -(k : ℤ) < j → w j = w' j) :
    stageConst k w = stageConst k w' := by
  simp only [stageConst, rightProd_congr h]

/-- The waiting time of stage `k` depends only on the weights to the right of `-k`. -/
lemma stageTime_congr {w w' : ℤ → 𝕜} {k : ℕ} (h : ∀ j : ℤ, -(k : ℤ) < j → w j = w' j) (δ : ℝ) :
    stageTime k δ w = stageTime k δ w' := by
  simp only [stageTime, stageConst_congr h]

lemma one_le_stageConst (k : ℕ) (w : ℤ → 𝕜) : 1 ≤ stageConst k w :=
  le_add_of_nonneg_right (sum_nonneg fun _ _ ↦ by positivity)

lemma rightProd_le (k : ℕ) (w : ℤ → 𝕜) {m : ℕ} (hm : m < 4 * k + 4) :
    ‖rightProd w k m‖ ≤ stageConst k w ∧ ‖rightProd w k m‖⁻¹ ≤ stageConst k w := by
  have h := single_le_sum (f := fun m ↦ ‖rightProd w k m‖ + ‖rightProd w k m‖⁻¹)
    (fun _ _ ↦ by positivity) (mem_range.2 hm)
  have h1 := norm_nonneg (rightProd w k m)
  have h2 := inv_nonneg.2 h1
  constructor <;> unfold stageConst <;> linarith

lemma rightProd_ne_zero {w : ℤ → 𝕜} {k : ℕ} (hw : ∀ j : ℤ, -(k : ℤ) < j → w j ≠ 0) (m : ℕ) :
    rightProd w k m ≠ 0 :=
  prod_ne_zero_iff.2 fun _ _ ↦ hw _ (by omega)

lemma norm_stageVector_le {w : ℤ → 𝕜} {e : ℤ → X} {k : ℕ} (he : ∀ j, ‖e j‖ ≤ 1)
    (hk : ‖w (-(k : ℤ))‖ ≤ 1) {m : ℕ} (hm : m < 4 * k + 4) :
    ‖stageVector w e k m‖ ≤ stageConst k w := by
  cases m with
  | zero =>
    rw [stageVector, norm_smul]
    exact (mul_le_mul hk (he _) (norm_nonneg _) zero_le_one).trans
      ((one_mul (1 : ℝ)).le.trans (one_le_stageConst k w))
  | succ m =>
    rw [stageVector, norm_smul, norm_inv]
    exact (mul_le_of_le_one_right (by positivity) (he _)).trans
      (rightProd_le k w (by omega)).2

/-- The shift acts on the chain as a backward shift. -/
lemma shift_stageVector {w : ℤ → 𝕜} {e : ℤ → X} {k : ℕ} (T : X →L[𝕜] X)
    (hw : ∀ j : ℤ, -(k : ℤ) < j → w j ≠ 0)
    (hT : ∀ j : ℤ, -(k : ℤ) ≤ j → T (e j) = w j • e (j - 1)) (m : ℕ) :
    T (stageVector w e k (m + 1)) = stageVector w e k m := by
  cases m with
  | zero => simp [stageVector, rightProd, hT]
  | succ m =>
    rw [stageVector, stageVector, map_smul, hT _ (by omega), smul_smul]
    have h1 := rightProd_ne_zero hw m
    have h2 : w (-(k : ℤ) + 1 + m) ≠ 0 := hw _ (by omega)
    have h3 : rightProd w k (m + 1) = rightProd w k m * w (-(k : ℤ) + 1 + m) := prod_range_succ _ _
    rw [show -(k : ℤ) + ((m + 1 : ℕ) : ℤ) = -(k : ℤ) + 1 + m by push_cast; ring,
      show -(k : ℤ) + 1 + m - 1 = -(k : ℤ) + m by ring, h3]
    congr 1
    field_simp

/-- Powers of the identity plus a shift on a finite combination of a chain. The error term collects
what falls out of the chain; it is controlled by the images `T ^ i u_0`, `i ≥ 1`. -/
lemma norm_pow_chain_sub_le (T : X →L[𝕜] X) (u : ℕ → X) (hu : ∀ m, T (u (m + 1)) = u m)
    (M : ℕ) (γ : ℕ → 𝕜) (hγ : ∀ j, M ≤ j → γ j = 0) (L A : ℝ) (hL : 0 ≤ L) (hA : 1 ≤ A)
    (hleak : ∀ i, 1 ≤ i → ‖(T ^ i) (u 0)‖ ≤ L * A ^ i) (n : ℕ) :
    ‖((1 + T) ^ n) (∑ m ∈ range M, γ m • u m) -
      ∑ j ∈ range M, (∑ i ∈ range (n + 1), (n.choose i : 𝕜) * γ (j + i)) • u j‖ ≤
      (∑ m ∈ range M, ‖γ m‖) * L * (1 + A) ^ n := by
  have hdown : ∀ i j, (T ^ i) (u (i + j)) = u j := by
    intro i
    induction i with
    | zero => intro j; simp
    | succ i ih =>
      intro j
      rw [pow_succ, mul_apply_eq_comp, show i + 1 + j = (i + j) + 1 by omega, hu, ih]
  -- one power of `T`
  have hone : ∀ i, ‖(T ^ i) (∑ m ∈ range M, γ m • u m) - ∑ j ∈ range M, γ (j + i) • u j‖ ≤
      (∑ m ∈ range M, ‖γ m‖) * L * A ^ i := by
    intro i
    have h1 : ∑ m ∈ range M, γ m • u m = ∑ m ∈ range (i + M), γ m • u m := by
      refine sum_subset (range_subset_range.2 (by omega)) fun m _ hm ↦ ?_
      rw [hγ m (by simpa using hm), zero_smul]
    have h2 : (T ^ i) (∑ m ∈ range M, γ m • u m) - ∑ j ∈ range M, γ (j + i) • u j =
        ∑ m ∈ range i, γ m • (T ^ i) (u m) := by
      rw [h1, map_sum, sum_range_add, sub_eq_iff_eq_add]
      congr 1
      · exact sum_congr rfl fun m _ ↦ map_smul _ _ _
      · exact sum_congr rfl fun j _ ↦ by rw [map_smul, hdown, add_comm i j]
    rw [h2]
    have h3 : ∀ m ∈ range i, ‖γ m • (T ^ i) (u m)‖ ≤ ‖γ m‖ * (L * A ^ i) := by
      intro m hm
      rw [norm_smul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      have hmi : m < i := mem_range.1 hm
      have h4 : (T ^ i) (u m) = (T ^ (i - m)) (u 0) := by
        conv_lhs => rw [show i = (i - m) + m by omega, pow_add, mul_apply_eq_comp]
        rw [show (T ^ m) (u m) = u 0 from hdown m 0]
      rw [h4]
      exact (hleak _ (by omega)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hA (by omega)) hL)
    refine (norm_sum_le_of_le _ h3).trans ?_
    rw [← sum_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have h5 : ∑ m ∈ range M, ‖γ m‖ = ∑ m ∈ range (i + M), ‖γ m‖ := by
      refine sum_subset (range_subset_range.2 (by omega)) fun m _ hm ↦ ?_
      rw [hγ m (by simpa using hm), norm_zero]
    rw [h5]
    exact sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega))
      fun _ _ _ ↦ norm_nonneg _
  have hpow : ∀ x : X, ((1 + T) ^ n) x = ∑ i ∈ range (n + 1), (n.choose i : 𝕜) • (T ^ i) x := by
    intro x
    rw [add_comm, (Commute.one_right T).add_pow, _root_.sum_apply]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [one_pow, mul_one, ← nsmul_eq_mul', smul_apply, Nat.cast_smul_eq_nsmul]
  have hswap : ∑ j ∈ range M, (∑ i ∈ range (n + 1), (n.choose i : 𝕜) * γ (j + i)) • u j =
      ∑ i ∈ range (n + 1), (n.choose i : 𝕜) • ∑ j ∈ range M, γ (j + i) • u j := by
    simp only [sum_smul, smul_sum, mul_smul]
    exact sum_comm
  rw [hpow, hswap, ← sum_sub_distrib]
  have hbin : (1 + A) ^ n = ∑ i ∈ range (n + 1), (n.choose i : ℝ) * A ^ i := by
    rw [add_comm, add_pow]
    exact sum_congr rfl fun i _ ↦ by ring
  rw [hbin, mul_sum]
  refine norm_sum_le_of_le _ fun i _ ↦ ?_
  rw [← smul_sub, norm_smul, RCLike.norm_natCast]
  calc (n.choose i : ℝ) * _ ≤ (n.choose i : ℝ) * ((∑ m ∈ range M, ‖γ m‖) * L * A ^ i) :=
        mul_le_mul_of_nonneg_left (hone i) (Nat.cast_nonneg _)
    _ = _ := by ring

/-- The coefficients, in the chain, of the vector with coordinates `a j`, `|j| ≤ k`. -/
def chainCoeff (w a : ℤ → 𝕜) (k : ℕ) : ℕ → 𝕜
  | 0 => 0
  | m + 1 => if m < 2 * k + 1 then a (-(k : ℤ) + m) * rightProd w k m else 0

lemma sum_chainCoeff {w : ℤ → 𝕜} (a : ℤ → 𝕜) (e : ℤ → X) {k : ℕ}
    (hw : ∀ j : ℤ, -(k : ℤ) < j → w j ≠ 0) :
    ∑ m ∈ range (4 * k + 4), chainCoeff w a k m • stageVector w e k m =
      ∑ j ∈ Icc (-(k : ℤ)) k, a j • e j := by
  have h1 : ∑ m ∈ range (4 * k + 4), chainCoeff w a k m • stageVector w e k m =
      ∑ m ∈ range (2 * k + 1), a (-(k : ℤ) + m) • e (-(k : ℤ) + m) := by
    rw [show 4 * k + 4 = (4 * k + 3) + 1 by omega, sum_range_succ', chainCoeff, zero_smul, add_zero]
    symm
    rw [← sum_subset (range_subset_range.2 (show 2 * k + 1 ≤ 4 * k + 3 by omega))]
    · refine sum_congr rfl fun m hm ↦ ?_
      rw [chainCoeff, ite_eq_left (mem_range.1 hm), stageVector, smul_smul,
        mul_inv_cancel_right₀ (rightProd_ne_zero hw m)]
    · intro m _ hm
      rw [chainCoeff, ite_eq_right (by simpa using hm), zero_smul]
  rw [h1]
  refine sum_nbij' (fun m : ℕ ↦ -(k : ℤ) + m) (fun j ↦ (j + k).toNat) ?_ ?_ ?_ ?_ ?_
  · intro m hm; simp only [mem_range] at hm; simp only [mem_Icc]; omega
  · intro j hj; simp only [mem_Icc] at hj; simp only [mem_range]; omega
  · intro m _; simp
  · intro j hj; simp only [mem_Icc] at hj; omega
  · intro m _; rfl

lemma norm_chainCoeff_le {w a : ℤ → 𝕜} {k : ℕ} (ha : ∀ j, ‖a j‖ ≤ k) (m : ℕ) :
    ‖chainCoeff w a k m‖ ≤ k * stageConst k w := by
  have h0 : 0 ≤ (k : ℝ) * stageConst k w :=
    mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans (one_le_stageConst k w))
  cases m with
  | zero => simpa [chainCoeff] using h0
  | succ m =>
    rw [chainCoeff]
    split_ifs with h
    · rw [norm_mul]
      exact mul_le_mul (ha _) (rightProd_le k w (by omega)).1 (norm_nonneg _) (Nat.cast_nonneg _)
    · simpa using h0

/-- One stage, for an operator that may move `u_0` out of the chain. The bound `L * A ^ i` controls
the images of `u_0`. -/
theorem stage_with_leak {w : ℤ → 𝕜} {e : ℤ → X} {k : ℕ} (T : X →L[𝕜] X)
    (he : ∀ j, ‖e j‖ ≤ 1) (hw : ∀ j : ℤ, -(k : ℤ) < j → w j ≠ 0) (hk : ‖w (-(k : ℤ))‖ ≤ 1)
    (hT : ∀ j : ℤ, -(k : ℤ) ≤ j → T (e j) = w j • e (j - 1))
    {L A : ℝ} (hL : 0 ≤ L) (hA : 1 ≤ A)
    (hleak : ∀ i, 1 ≤ i → ‖(T ^ i) (stageVector w e k 0)‖ ≤ L * A ^ i)
    {δ : ℝ} (hδ : 0 < δ) {n : ℕ} (hn : stageTime k δ w ≤ n)
    {a b : ℤ → 𝕜} (ha : ∀ j, ‖a j‖ ≤ k) (hb : ∀ j, ‖b j‖ ≤ k) :
    ∃ γ : ℕ → 𝕜,
      ‖∑ m ∈ range (4 * k + 4), γ m • stageVector w e k m -
        ∑ j ∈ Icc (-(k : ℤ)) k, a j • e j‖ ≤ δ ∧
      ‖((1 + T) ^ n) (∑ m ∈ range (4 * k + 4), γ m • stageVector w e k m) -
        ∑ j ∈ Icc (-(k : ℤ)) k, b j • e j‖ ≤
        δ + (4 * k + 4 : ℕ) * (k * stageConst k w + δ) * L * (1 + A) ^ n := by
  set K := stageConst k w with hK
  set M := 4 * k + 4 with hM
  have hK1 : 1 ≤ K := one_le_stageConst k w
  have hM1 : (1 : ℝ) ≤ (M : ℕ) := by exact_mod_cast (by omega : 1 ≤ M)
  have hMK : 1 ≤ (M : ℝ) * K := one_le_mul_of_one_le_of_one_le hM1 hK1
  have hη : 0 < δ / ((M : ℕ) * K) := div_pos hδ (by linarith)
  have hηδ : δ / ((M : ℕ) * K) ≤ δ := div_le_self hδ.le hMK
  have hn' : (exists_joining_coeffs (𝕜 := 𝕜) (2 * k + 1) (k * K) _ hη).choose ≤ n := by
    rw [stageTime, dite_eq_left hη] at hn
    exact hn
  have hdeg : ∀ (c : ℤ → 𝕜) (m : ℕ), 2 * k + 1 < m → chainCoeff w c k m = 0 := by
    intro c m hm
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    rw [Nat.succ_eq_add_one, chainCoeff, ite_eq_right (by omega)]
  obtain ⟨γ, hγ0, hγ1, hγ2⟩ :=
    (exists_joining_coeffs (𝕜 := 𝕜) (2 * k + 1) (k * K) _ hη).choose_spec n hn'
      (chainCoeff w a k) (chainCoeff w b k) (norm_chainCoeff_le ha) (norm_chainCoeff_le hb)
      (hdeg a) (hdeg b)
  have hγ0' : ∀ j, M ≤ j → γ j = 0 := fun j hj ↦ hγ0 j (by omega)
  have hsum : ∀ c c' : ℕ → 𝕜, (∀ j, ‖c j - c' j‖ ≤ δ / ((M : ℕ) * K)) →
      ‖∑ m ∈ range M, c m • stageVector w e k m - ∑ m ∈ range M, c' m • stageVector w e k m‖ ≤
        δ := by
    intro c c' h
    rw [← sum_sub_distrib]
    have h1 : ∀ m ∈ range M, ‖c m • stageVector w e k m - c' m • stageVector w e k m‖ ≤
        δ / ((M : ℕ) * K) * K := by
      intro m hm
      rw [← sub_smul, norm_smul]
      exact mul_le_mul (h m) (norm_stageVector_le he hk (mem_range.1 hm)) (norm_nonneg _) hη.le
    refine (norm_sum_le_of_le _ h1).trans (le_of_eq ?_)
    rw [sum_const, card_range, nsmul_eq_mul]
    have : (M : ℝ) ≠ 0 := by linarith
    have : K ≠ 0 := by linarith
    field_simp
  refine ⟨γ, ?_, ?_⟩
  · rw [← sum_chainCoeff a e hw]
    exact hsum _ _ hγ1
  · rw [← sum_chainCoeff b e hw]
    have h1 := norm_pow_chain_sub_le T (stageVector w e k) (shift_stageVector T hw hT) M γ hγ0'
      L A hL hA hleak n
    have h2 := hsum _ _ hγ2
    have h3 : ∑ m ∈ range M, ‖γ m‖ ≤ (M : ℕ) * (k * K + δ) := by
      refine (sum_le_card_nsmul _ _ (k * K + δ) fun m _ ↦ ?_).trans
        (by rw [card_range, nsmul_eq_mul])
      have h4 := norm_le_norm_add_norm_sub' (γ m) (chainCoeff w a k m)
      have h5 := norm_chainCoeff_le (w := w) ha m
      linarith [hγ1 m]
    have h6 : (∑ m ∈ range M, ‖γ m‖) * L * (1 + A) ^ n ≤
        (M : ℕ) * (k * K + δ) * L * (1 + A) ^ n := by gcongr
    refine (norm_sub_le_norm_sub_add_norm_sub _ (∑ j ∈ range M,
      (∑ i ∈ range (n + 1), (n.choose i : 𝕜) * γ (j + i)) • stageVector w e k j) _).trans ?_
    linarith

/-- **The Lemma of the written proof, for a bounded operator.** The time `N` depends only on `k`, `δ` and the weights to
the right of `-k`: it is chosen before the space, the weight `c` at `-k`, the operator and the two
target vectors. Here `T` is the truncated shift, which kills `e (-k-1)`. The targets are given by
their coordinates, each of modulus at most `k`. The vector `z` is a combination of
`u_0, …, u_(4k+3)`. -/
theorem one_stage (k : ℕ) (δ : ℝ) (hδ : 0 < δ) (w : ℤ → 𝕜)
    (hw : ∀ j : ℤ, -(k : ℤ) < j → w j ≠ 0) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (X : Type*) [NormedAddCommGroup X] [NormedSpace 𝕜 X] (e : ℤ → X)
      (_ : ∀ j, ‖e j‖ ≤ 1) (c : 𝕜) (_ : ‖c‖ ≤ 1) (T : X →L[𝕜] X)
      (_ : T (e (-(k : ℤ) - 1)) = 0) (_ : T (e (-(k : ℤ))) = c • e (-(k : ℤ) - 1))
      (_ : ∀ j : ℤ, -(k : ℤ) < j → T (e j) = w j • e (j - 1))
      (a b : ℤ → 𝕜) (_ : ∀ j, ‖a j‖ ≤ k) (_ : ∀ j, ‖b j‖ ≤ k),
      ∃ z ∈ Submodule.span 𝕜 (stageVector (Function.update w (-(k : ℤ)) c) e k ''
          Set.Iic (4 * k + 3)),
        ‖z - ∑ j ∈ Icc (-(k : ℤ)) k, a j • e j‖ ≤ δ ∧
        ‖((1 + T) ^ n) z - ∑ j ∈ Icc (-(k : ℤ)) k, b j • e j‖ ≤ δ := by
  refine ⟨stageTime k δ w, fun n hn X _ _ e he c hc T hT0 hT1 hT a b ha hb ↦ ?_⟩
  set w' := Function.update w (-(k : ℤ)) c with hw'
  have hww : ∀ j : ℤ, -(k : ℤ) < j → w j = w' j := fun j hj ↦
    (Function.update_of_ne hj.ne' _ _).symm
  have hwk : w' (-(k : ℤ)) = c := Function.update_self _ _ _
  rw [stageTime_congr hww] at hn
  obtain ⟨γ, h1, h2⟩ := stage_with_leak (w := w') (e := e) (k := k) T he
    (fun j hj ↦ hww j hj ▸ hw j hj) (hwk ▸ hc)
    (fun j hj ↦ by
      rcases hj.eq_or_lt with rfl | hj
      · rw [hwk, hT1]
      · rw [← hww j hj, hT j hj])
    le_rfl le_rfl
    (fun i hi ↦ by
      obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hi
      rw [pow_succ, mul_apply_eq_comp, stageVector, map_smul, hT0]
      simp) hδ hn ha hb
  refine ⟨_, ?_, h1, by simpa using h2⟩
  refine Submodule.sum_mem _ fun m hm ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, ?_, rfl⟩)
  have := mem_range.1 hm
  simp only [Set.mem_Iic]
  omega

end MixingShiftPerturbations
