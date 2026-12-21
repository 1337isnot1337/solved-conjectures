import Conjectures.KMMResolvent

/-!
# Spectrum and spectral projections of unbounded self-adjoint operators

A number `z` is regular for the part of `A` in the range of a projection when
`A-z` maps the vectors of the domain in that range onto the range and is
bounded below there, that is, when it has a bounded everywhere defined inverse.
A spectral projection for a set `S` reduces the operator, and the two parts
have their spectra in `S` and in its complement.
-/

namespace KMM

open Complex ContinuousLinearMap Filter Set
open scoped InnerProductSpace LinearPMap Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- `z` is in the resolvent set of the part of `A` in the range of `P`. -/
def RegularOn (A : H →ₗ.[ℂ] H) (P : H →L[ℂ] H) (z : ℂ) : Prop :=
  (∃ c > 0, ∀ x : A.domain, P x = x → c*‖(x : H)‖ ≤ ‖A x-z • (x : H)‖) ∧
    ∀ y, P y = y → ∃ x : A.domain, P x = x ∧ A x-z • (x : H) = y

/-- The spectrum of the part of `A` in the range of `P`. -/
def partSpectrum (A : H →ₗ.[ℂ] H) (P : H →L[ℂ] H) : Set ℂ := {z | ¬RegularOn A P z}

/-- The spectrum of a possibly unbounded operator. -/
def spec (A : H →ₗ.[ℂ] H) : Set ℂ := partSpectrum A 1

variable [CompleteSpace H]

/-- `P` is the spectral projection of `A` for the set `S`: it reduces `A`, and
the parts of `A` in the ranges of `P` and `1-P` have spectra inside `S` and
outside `S`. -/
structure IsSpectralProjection (A : H →ₗ.[ℂ] H) (S : Set ℝ) (P : H →L[ℂ] H) : Prop where
  proj : IsStarProjection P
  reduces : ∀ x : A.domain, ∃ y : A.domain, (y : H) = P x ∧ A y = P (A x)
  inside : partSpectrum A P ⊆ ofReal '' S
  outside : partSpectrum A (1-P) ⊆ ofReal '' Sᶜ

omit [CompleteSpace H] in
theorem regular_iff {A : H →ₗ.[ℂ] H} {z : ℂ} : z ∉ spec A ↔
    (∃ c > 0, ∀ x : A.domain, c*‖(x : H)‖ ≤ ‖A x-z • (x : H)‖) ∧
      ∀ y, ∃ x : A.domain, A x-z • (x : H) = y := by
  rw [spec, partSpectrum, mem_ofPred_eq, not_not]
  exact ⟨fun ⟨⟨c, hc, h⟩, h'⟩ => ⟨⟨c, hc, fun x => h x rfl⟩, fun y => (h' y rfl).imp fun _ k => k.2⟩,
    fun ⟨⟨c, hc, h⟩, h'⟩ => ⟨⟨c, hc, fun x _ => h x⟩, fun y _ => (h' y).imp fun _ k => ⟨rfl, k⟩⟩⟩

section SelfAdjoint

variable {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
include hA

/-- A self-adjoint operator bounded below at `z` and at its conjugate is
regular at `z`. -/
theorem regular_of_bounds {z : ℂ} {c : ℝ} (hc : 0 < c)
    (h : ∀ x : A.domain, c*‖(x : H)‖ ≤ ‖A x-z • (x : H)‖)
    (h' : ∀ x : A.domain, c*‖(x : H)‖ ≤ ‖A x-(starRingEnd ℂ z) • (x : H)‖) : z ∉ spec A := by
  refine regular_iff.mpr ⟨⟨c, hc, h⟩, ?_⟩
  let T : A.domain →ₗ[ℂ] H := A.toFun-z • A.domain.subtype
  have hT (x : A.domain) : T x = A x-z • (x : H) := rfl
  have closed : IsClosed (T.range : Set H) := by
    refine isClosed_of_closure_subset fun y hy => ?_
    obtain ⟨u, hu, hy⟩ := mem_closure_iff_seq_limit.mp hy
    choose x hx using hu
    have cx : CauchySeq fun n => (x n : H) := by
      have cu : CauchySeq fun n => (c⁻¹ : ℂ) • u n := (hy.const_smul (c⁻¹ : ℂ)).cauchySeq
      refine cauchy_of_dist_le cu fun m n => ?_
      rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, ← hx, ← hx, ← map_sub, norm_inv,
        norm_real, Real.norm_of_nonneg hc.le, le_inv_mul_iff₀ hc]
      exact h (x m-x n)
    obtain ⟨x₀, hx₀⟩ := cauchySeq_tendsto_of_complete cx
    have ha₀ : Tendsto (fun n => A (x n)) atTop (𝓝 (y+z • x₀)) := by
      refine (hy.add (hx₀.const_smul z)).congr fun n => ?_
      rw [← hx, hT, sub_add_cancel]
    obtain ⟨x', h1, h2⟩ := mem_of_adjoint hA (y := x₀) (w := y+z • x₀) fun w =>
      tendsto_nhds_unique (ha₀.inner tendsto_const_nhds)
        (by simpa only [symmetric hA] using hx₀.inner (tendsto_const_nhds (x := A w)))
    exact ⟨x', by rw [hT, h1, h2, add_sub_cancel_right]⟩
  have dense : T.rangeᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro w hw
    obtain ⟨w', h1, h2⟩ := mem_of_adjoint hA (y := w) (w := (starRingEnd ℂ z) • w) fun x => by
      have h := (Submodule.mem_orthogonal' _ _).mp hw (T x) ⟨x, rfl⟩
      rw [hT, inner_sub_right, inner_smul_right, sub_eq_zero] at h
      rw [h, inner_smul_left, conj_conj]
    have h3 := h' w'
    rw [h2, h1, sub_self, norm_zero] at h3
    exact norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right h3 hc)
  have : T.range = ⊤ := by
    rw [← closed.submodule_topologicalClosure_eq,
      Submodule.topologicalClosure_eq_top_iff, dense]
  exact LinearMap.range_eq_top.mp this

/-- The spectrum of a self-adjoint operator is real. -/
theorem spec_real {z : ℂ} (hz : z ∈ spec A) : z.im = 0 := by
  by_contra him
  refine regular_of_bounds hA (z := z) (abs_pos.mpr him) (fun x => ?_) (fun x => ?_) hz
  all_goals
    have key (w : ℂ) : |w.im| * ‖(x : H)‖ ≤ ‖A x-w • (x : H)‖ := by
      have h0 : (⟪A x, (x : H)⟫_ℂ).im = 0 := by
        have h := symmetric hA x x
        have h2 := inner_conj_symm (𝕜 := ℂ) (x : H) (A x)
        rw [← h] at h2
        exact conj_eq_iff_im.mp h2
      have h1 : (⟪A x-w • (x : H), (x : H)⟫_ℂ).im = w.im*‖(x : H)‖^2 := by
        rw [inner_sub_left, inner_smul_left, inner_self_eq_norm_sq_to_K, sub_im, h0]
        simp [← ofReal_pow]
      have h2 := (abs_im_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) (A x-w • (x : H)) (x : H))
      rw [h1, abs_mul, abs_of_nonneg (sq_nonneg ‖(x : H)‖)] at h2
      rcases (norm_nonneg (x : H)).eq_or_lt with h3 | h3
      · rw [← h3, mul_zero]; exact norm_nonneg _
      · exact le_of_mul_le_mul_right (by linarith) h3
  · exact key z
  · simpa using key (starRingEnd ℂ z)

/-- For real points one lower bound is enough. -/
theorem regular_of_bound {z c : ℝ} (hc : 0 < c)
    (h : ∀ x : A.domain, c*‖(x : H)‖ ≤ ‖A x-(z : ℂ) • (x : H)‖) : (z : ℂ) ∉ spec A :=
  regular_of_bounds hA hc h (by simpa using h)

end SelfAdjoint

end KMM
