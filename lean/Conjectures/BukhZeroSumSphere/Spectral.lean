import Conjectures.BukhZeroSumSphere.Eigen

/-!
# Decomposition by degree

`D j f` is the component of `f` in the orthogonal complement of `V j` in `V (j + 1)`, which
takes the place of the spherical harmonics of degree `j`. The averaging operator acts on it as the scalar
`qev (d - 1) t j`, and the squared norms of the components add up to that of `f`.
-/

noncomputable section

open MeasureTheory Filter Topology Module
open scoped RealInnerProductSpace

namespace BukhZeroSumSphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

instance (j : ℕ) : CompleteSpace (V E j) := (isClosed_V j).completeSpace_coe

/-- The component of degree `j`. -/
def D (j : ℕ) (f : L2 E) : L2 E := (V E (j + 1)).starProjection f - (V E j).starProjection f

theorem D_mem (j : ℕ) (f : L2 E) : D j f ∈ V E (j + 1) :=
  (V E (j + 1)).sub_mem (Submodule.starProjection_apply_mem _ _)
    (V_mono (Nat.le_succ j) (Submodule.starProjection_apply_mem _ _))

theorem inner_D {j : ℕ} {g : L2 E} (hg : g ∈ V E j) (f : L2 E) : ⟪g, D j f⟫ = 0 := by
  have h1 : ⟪g, f - (V E (j + 1)).starProjection f⟫ = 0 :=
    Submodule.inner_right_of_mem_orthogonal (V_mono (Nat.le_succ j) hg)
      (Submodule.sub_starProjection_mem_orthogonal f)
  have h2 : ⟪g, f - (V E j).starProjection f⟫ = 0 :=
    Submodule.inner_right_of_mem_orthogonal hg (Submodule.sub_starProjection_mem_orthogonal f)
  rw [D, show (V E (j + 1)).starProjection f - (V E j).starProjection f =
    (f - (V E j).starProjection f) - (f - (V E (j + 1)).starProjection f) by abel,
    inner_sub_right, h1, h2, sub_zero]

/-- The averaging operator is a scalar in each degree. -/
theorem sop_D (hd : 2 ≤ finrank ℝ E) {t : ℝ} (ht : |t| ≤ 1) (j : ℕ) (f : L2 E) :
    sop t (D j f) = qev (finrank ℝ E - 1) t j • D j f := by
  rw [← sub_eq_zero]
  have h1 := sop_sub_mem_V hd ht (D_mem j f)
  have h2 : ∀ w ∈ V E j, ⟪w, sop t (D j f) - qev (finrank ℝ E - 1) t j • D j f⟫ = 0 := by
    intro w hw
    rw [inner_sub_right, inner_sop_comm, inner_smul_right, inner_D hw,
      inner_D (sop_mem_V hd ht hw), mul_zero, sub_zero]
  exact inner_self_eq_zero.mp (h2 _ h1)

theorem starProjection_sop (hd : 2 ≤ finrank ℝ E) {t : ℝ} (ht : |t| ≤ 1) (j : ℕ) (f : L2 E) :
    (V E j).starProjection (sop t f) = sop t ((V E j).starProjection f) := by
  refine Submodule.eq_starProjection_of_mem_orthogonal
    (sop_mem_V hd ht (Submodule.starProjection_apply_mem _ _)) ?_
  rw [← map_sub, Submodule.mem_orthogonal]
  intro u hu
  rw [inner_sop_comm]
  exact Submodule.inner_right_of_mem_orthogonal (sop_mem_V hd ht hu)
    (Submodule.sub_starProjection_mem_orthogonal f)

theorem D_sop (hd : 2 ≤ finrank ℝ E) {t : ℝ} (ht : |t| ≤ 1) (j : ℕ) (f : L2 E) :
    D j (sop t f) = qev (finrank ℝ E - 1) t j • D j f := by
  rw [← sop_D hd ht, D, starProjection_sop hd ht, starProjection_sop hd ht, ← map_sub, D]

theorem V_zero : V E 0 = ⊥ := by
  rw [eq_bot_iff]
  refine V_le (by simp) fun i hi => ?_
  lia

theorem starProjection_zero (f : L2 E) : (V E 0).starProjection f = 0 :=
  (Submodule.mem_bot ℝ).mp (V_zero.le (Submodule.starProjection_apply_mem (V E 0) f))

theorem sum_inner_D (N : ℕ) (f g : L2 E) : ∑ j ∈ Finset.range N, ⟪D j f, D j g⟫ =
    ⟪(V E N).starProjection f, (V E N).starProjection g⟫ := by
  induction N with
  | zero => simp [starProjection_zero]
  | succ N ih =>
    have h (f : L2 E) : (V E (N + 1)).starProjection f = (V E N).starProjection f + D N f := by
      rw [D]; abel
    rw [Finset.sum_range_succ, ih, h f, h g, inner_add_left, inner_add_right, inner_add_right,
      inner_D (Submodule.starProjection_apply_mem _ _),
      real_inner_comm ((V E N).starProjection g) (D N f),
      inner_D (Submodule.starProjection_apply_mem _ _)]
    ring

/-- The inner product is the sum of the inner products of the components. -/
theorem tendsto_sum_D (f g : L2 E) :
    Tendsto (fun N => ∑ j ∈ Finset.range N, ⟪D j f, D j g⟫) atTop (𝓝 ⟪f, g⟫) := by
  simp only [sum_inner_D]
  exact (Submodule.starProjection_tendsto_self _ V_mono f dense_V).inner
    (Submodule.starProjection_tendsto_self _ V_mono g dense_V)

/-- The bilinear form of the averaging operator in terms of the components. -/
theorem tendsto_sum_sop (hd : 2 ≤ finrank ℝ E) {t : ℝ} (ht : |t| ≤ 1) (f g : L2 E) :
    Tendsto (fun N => ∑ j ∈ Finset.range N, qev (finrank ℝ E - 1) t j * ⟪D j f, D j g⟫) atTop
      (𝓝 ⟪f, sop t g⟫) := by
  have h := tendsto_sum_D f (sop t g)
  simpa only [D_sop hd ht, inner_smul_right] using h

theorem tendsto_sum_sq (f : L2 E) :
    Tendsto (fun N => ∑ j ∈ Finset.range N, ‖D j f‖ ^ 2) atTop (𝓝 (‖f‖ ^ 2)) := by
  have h := tendsto_sum_D f f
  simpa only [real_inner_self_eq_norm_sq] using h

theorem norm_D_le (j : ℕ) (f : L2 E) : ‖D j f‖ ≤ ‖f‖ := by
  have h1 : ‖D j f‖ ^ 2 ≤ ‖f‖ ^ 2 := by
    refine ge_of_tendsto (tendsto_sum_sq f) (eventually_atTop.mpr ⟨j + 1, fun N hN => ?_⟩)
    exact Finset.single_le_sum (f := fun j => ‖D j f‖ ^ 2) (fun i _ => sq_nonneg _)
      (Finset.mem_range.mpr hN)
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h1

variable (E) in
/-- The constant function one. -/
def one : L2 E := cL E 1

theorem coe_one : one E =ᵐ[sph E] fun _ => 1 := coe_cL _

theorem inner_one (f : L2 E) : ⟪one E, f⟫ = ∫ x, f x ∂sph E := by
  rw [L2.inner_def]
  refine integral_congr_ae (coe_one.mono fun x hx => ?_)
  simp [hx]

theorem one_eq (a : E) : one E = cL E (lin a ^ 0) := rfl

/-- The component of degree zero is the mean. -/
theorem D_zero (f : L2 E) : D 0 f = (∫ x, f x ∂sph E) • one E := by
  rw [D, starProjection_zero, sub_zero]
  refine Submodule.eq_starProjection_of_mem_orthogonal
    ((V E 1).smul_mem _ (one_eq (0 : E) ▸ pow_mem_V one_pos 0)) ?_
  rw [Submodule.mem_orthogonal']
  intro u hu
  have hle : V E 1 ≤ (ℝ ∙ (f - (∫ x, f x ∂sph E) • one E))ᗮ := by
    refine V_le (Submodule.isClosed_orthogonal _) fun i hi a => ?_
    obtain rfl : i = 0 := by lia
    rw [← one_eq, Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_right,
      inner_smul_right, inner_one, inner_one, integral_congr_ae coe_one]
    simp
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (hle hu)

theorem qev_neg_one (n j : ℕ) : qev n (-1) j = (-1) ^ j := by
  rw [qev, Finset.sum_eq_single 0]
  · simp [mom]
  · intro i _ hi
    rcases Nat.even_or_odd i with h | h
    · obtain ⟨l, rfl⟩ := h.two_dvd
      have : l ≠ 0 := by lia
      simp [this]
    · rw [mom_odd _ h, mul_zero]
  · simp

/-- An even function has no components of odd degree. -/
theorem D_odd (hd : 2 ≤ finrank ℝ E) {f : E → ℝ} (hf : Bdd f) (he : ∀ x, f (-x) = f x) {j : ℕ}
    (hj : Odd j) : D j hf.toL = 0 := by
  have h1 : sop (-1) hf.toL = hf.toL := by
    rw [hf.sop hd (by simp)]
    refine Lp.ext ((Bdd.coe_toL _).trans (EventuallyEq.trans ?_ hf.coe_toL.symm))
    refine ae_of_all _ fun x => ?_
    simp [avg, tilt, he]
  have h2 := D_sop hd (t := -1) (by simp) j hf.toL
  rw [h1, qev_neg_one, hj.neg_one_pow, neg_one_smul] at h2
  have h3 : (2 : ℝ) • D j hf.toL = 0 := by
    rw [two_smul]; nth_rw 2 [h2]; exact add_neg_cancel _
  exact (smul_eq_zero.mp h3).resolve_left two_ne_zero

end BukhZeroSumSphere
