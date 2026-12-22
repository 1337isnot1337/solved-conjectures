import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

/-!
# The benchmark diameter and radial extension to the ball

The optimal covering values are normalized by the diameter of the ball.
-/

open Set Finset Metric
open scoped RealInnerProductSpace BigOperators

namespace SimplexSphereCover

/-- Ambient Euclidean space `ℝ^n`. -/
abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Lower balanced half `r = ⌊n/2⌋`. -/
def rHalf (n : ℕ) : ℕ := n / 2

/-- Upper balanced half `s = ⌈n/2⌉`. -/
def sHalf (n : ℕ) : ℕ := n - n / 2

lemma rHalf_add_sHalf (n : ℕ) : rHalf n + sHalf n = n := by
  unfold rHalf sHalf; omega

lemma rHalf_pos {n : ℕ} (hn : 2 ≤ n) : 0 < rHalf n := by
  unfold rHalf; omega

lemma sHalf_pos {n : ℕ} (hn : 2 ≤ n) : 0 < sHalf n := by
  unfold sHalf; omega

lemma rHalf_le_sHalf (n : ℕ) : rHalf n ≤ sHalf n := by
  unfold rHalf sHalf; omega

/-- The simplex inner-product parameter `λ_n = √(rs / ((r+1)(s+1)))`. -/
noncomputable def lam (n : ℕ) : ℝ :=
  Real.sqrt (((rHalf n * sHalf n : ℕ) : ℝ) / (((rHalf n + 1) * (sHalf n + 1) : ℕ) : ℝ))

/-- The regular-simplex cell diameter `D_n = √(2 + 2 λ_n)` on the unit sphere `S^{n-1}`. -/
noncomputable def simplexDiam (n : ℕ) : ℝ :=
  Real.sqrt (2 + 2 * lam n)

lemma lam_nonneg (n : ℕ) : 0 ≤ lam n := Real.sqrt_nonneg _

lemma lam_pos {n : ℕ} (hn : 2 ≤ n) : 0 < lam n := by
  unfold lam
  apply Real.sqrt_pos.mpr
  have hr : 0 < rHalf n := rHalf_pos hn
  have hs : 0 < sHalf n := sHalf_pos hn
  positivity

lemma lam_lt_one (n : ℕ) : lam n < 1 := by
  unfold lam
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num
  rw [div_lt_one (by positivity)]
  have hlt : rHalf n * sHalf n < (rHalf n + 1) * (sHalf n + 1) := by nlinarith
  exact_mod_cast hlt

lemma lam_sq (n : ℕ) :
    (lam n) ^ 2 = ((rHalf n * sHalf n : ℕ) : ℝ) / (((rHalf n + 1) * (sHalf n + 1) : ℕ) : ℝ) := by
  unfold lam
  exact Real.sq_sqrt (by positivity)

lemma lam_four : lam 4 = 2 / 3 := by
  unfold lam rHalf sHalf
  norm_num

lemma simplexDiam_four : simplexDiam 4 = Real.sqrt (10 / 3) := by
  unfold simplexDiam
  rw [lam_four]
  norm_num

lemma simplexDiam_pos (n : ℕ) : 0 < simplexDiam n := by
  unfold simplexDiam
  apply Real.sqrt_pos.mpr
  linarith [lam_nonneg n]

lemma simplexDiam_sq (n : ℕ) : (simplexDiam n) ^ 2 = 2 + 2 * lam n := by
  unfold simplexDiam
  exact Real.sq_sqrt (by linarith [lam_nonneg n])

lemma one_le_simplexDiam (n : ℕ) : 1 ≤ simplexDiam n := by
  unfold simplexDiam
  rw [← Real.sqrt_one]
  apply Real.sqrt_le_sqrt
  linarith [lam_nonneg n]

lemma simplexDiam_lt_two (n : ℕ) : simplexDiam n < 2 := by
  unfold simplexDiam
  rw [Real.sqrt_lt' (by norm_num)]
  linarith [lam_lt_one n]

/-- A cover of the unit sphere `S^{n-1} ⊂ ℝ^n` by `k` sets. -/
def IsSphereCover (n k : ℕ) (C : Fin k → Set (Euc n)) : Prop :=
  sphere (0 : Euc n) 1 ⊆ ⋃ i, C i

/-- A cover of the closed unit ball `B^n ⊂ ℝ^n` by `k` sets. -/
def IsBallCover (n k : ℕ) (C : Fin k → Set (Euc n)) : Prop :=
  closedBall (0 : Euc n) 1 ⊆ ⋃ i, C i

/-- Every part of a family has Euclidean diameter at most `d`. -/
def PartsDiamLe {E : Type*} [PseudoMetricSpace E] {ι : Type*} (C : ι → Set E) (d : ℝ) : Prop :=
  ∀ i, ∀ x ∈ C i, ∀ y ∈ C i, dist x y ≤ d

/-- Every part of a family has Euclidean diameter strictly less than `d` (uniformly bounded below `d`). -/
def PartsDiamLt {E : Type*} [PseudoMetricSpace E] {ι : Type*} (C : ι → Set E) (d : ℝ) : Prop :=
  ∃ d' < d, PartsDiamLe C d'

/-- Optimal normalized largest part diameter `u_n` (divided by 2) for covering `S^{n-1}` by `n + 1` sets. -/
noncomputable def uSphere (n : ℕ) : ℝ :=
  sInf {u : ℝ | 0 ≤ u ∧ ∃ C : Fin (n + 1) → Set (Euc n),
    IsSphereCover n (n + 1) C ∧ PartsDiamLe C (2 * u)}

/-- Optimal normalized largest part diameter for covering the closed unit ball `B^n` by `n + 1` sets. -/
noncomputable def uBall (n : ℕ) : ℝ :=
  sInf {u : ℝ | 0 ≤ u ∧ ∃ C : Fin (n + 1) → Set (Euc n),
    IsBallCover n (n + 1) C ∧ PartsDiamLe C (2 * u)}

lemma uSphere_le_uBall (n : ℕ) : uSphere n ≤ uBall n := by
  apply csInf_le_csInf
  · exact ⟨0, fun _ h => h.1⟩
  · refine ⟨1, by norm_num, fun _ => closedBall 0 1, ?_, ?_⟩
    · intro x hx
      exact mem_iUnion.mpr ⟨⟨0, Nat.succ_pos n⟩, hx⟩
    · intro _ x hx y hy
      calc dist x y ≤ dist x 0 + dist 0 y := dist_triangle x 0 y
        _ = dist x 0 + dist y 0 := by rw [dist_comm 0 y]
        _ ≤ 1 + 1 := add_le_add (mem_closedBall.mp hx) (mem_closedBall.mp hy)
        _ = 2 * 1 := by norm_num
  · rintro u ⟨hu, C, hcov, hdiam⟩
    exact ⟨hu, C, (sphere_subset_closedBall.trans hcov), hdiam⟩

/-- Radial coning preserves any diameter bound `d ≥ 1` (`proof.md` §6, `limit.md` §2). -/
lemma cone_dist_le_max_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) {ρ σ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) :
    ‖ρ • x - σ • y‖ ≤ max 1 ‖x - y‖ := by
  have ordered {u v : E} (hu : ‖u‖ = 1) {a b : ℝ} (hb : 0 ≤ b)
      (hba : b ≤ a) (ha : a ≤ 1) :
      ‖a • u - b • v‖ ≤ max 1 ‖u - v‖ := by
    have hM : 0 ≤ max 1 ‖u - v‖ := le_trans zero_le_one (le_max_left _ _)
    rw [show a • u - b • v = (a-b) • u + b • (u-v) by module]
    apply (norm_add_le _ _).trans
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hba), Real.norm_of_nonneg hb, hu]
    linarith only [mul_le_mul_of_nonneg_left (le_max_left 1 ‖u-v‖) (sub_nonneg.mpr hba),
      mul_le_mul_of_nonneg_left (le_max_right 1 ‖u-v‖) hb,
      mul_le_mul_of_nonneg_right ha hM]
  rcases le_total σ ρ with h | h
  · exact ordered hx hσ0 h hρ1
  · rw [norm_sub_rev, norm_sub_rev x y]
    exact ordered hy hρ0 h hσ1

/-- Any cover of `S^{n-1}` by sets of diameter `≤ d` (with `1 ≤ d`) cones radially to a cover of
`B^n` with the same diameter bound `d`. -/
theorem ballCover_of_sphereCover {n k : ℕ} (hk : 0 < k) {C : Fin k → Set (Euc n)} {d : ℝ}
    (hd : 1 ≤ d) (hcov : IsSphereCover n k C) (hdiam : PartsDiamLe C d) :
    ∃ B : Fin k → Set (Euc n), IsBallCover n k B ∧ PartsDiamLe B d := by
  let B : Fin k → Set (Euc n) := fun i =>
    {z | ∃ ρ ∈ Icc (0 : ℝ) 1, ∃ x ∈ C i ∩ sphere (0 : Euc n) 1, z = ρ • x} ∪ {0}
  refine ⟨B, ?_, ?_⟩
  · intro z hz
    by_cases hz0 : z = 0
    · exact mem_iUnion.mpr ⟨⟨0, hk⟩, Or.inr hz0⟩
    · have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      have hz1 : ‖z‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hz
      let x : Euc n := ‖z‖⁻¹ • z
      have hx_sph : x ∈ sphere (0 : Euc n) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_of_nonneg hzn.le,
          inv_mul_cancel₀ hzn.ne']
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov hx_sph)
      refine mem_iUnion.mpr ⟨i, Or.inl ⟨‖z‖, ⟨hzn.le, hz1⟩, x, ⟨hi, hx_sph⟩, ?_⟩⟩
      simp [x, smul_smul, mul_inv_cancel₀ hzn.ne']
  · intro i z₁ hz₁ z₂ hz₂
    rcases hz₁ with ⟨ρ, ⟨hρ0, hρ1⟩, x, ⟨hxC, hxS⟩, rfl⟩ | rfl
    · rcases hz₂ with ⟨σ, ⟨hσ0, hσ1⟩, y, ⟨hyC, hyS⟩, rfl⟩ | rfl
      · rw [dist_eq_norm]
        have hx1 : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hxS
        have hy1 : ‖y‖ = 1 := mem_sphere_zero_iff_norm.mp hyS
        refine (cone_dist_le_max_one hx1 hy1 hρ0 hρ1 hσ0 hσ1).trans ?_
        exact max_le hd (by simpa [dist_eq_norm] using hdiam i x hxC y hyC)
      · rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hρ0,
          mem_sphere_zero_iff_norm.mp hxS, mul_one]
        exact hρ1.trans hd
    · rcases hz₂ with ⟨σ, ⟨hσ0, hσ1⟩, y, ⟨_, hyS⟩, rfl⟩ | rfl
      · rw [dist_zero_left, norm_smul, Real.norm_of_nonneg hσ0,
          mem_sphere_zero_iff_norm.mp hyS, mul_one]
        exact hσ1.trans hd
      · simp only [dist_self]; linarith

end SimplexSphereCover
