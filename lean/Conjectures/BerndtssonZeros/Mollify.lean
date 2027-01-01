import Conjectures.BerndtssonZeros.Growth
import Conjectures.BerndtssonZeros.Core
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Smooth approximation

A function of the class `P(K)`, minus a linear function of the real part, is approximated by
smooth functions that are negative and plurisubharmonic in the tube over a smaller cone with
vertex at the origin.
-/

open MeasureTheory Set Filter Metric Topology
open scoped ContDiff

namespace BerndtssonZeros

variable {n : ℕ}

section moll

variable {f ψ Φ : (Fin n → ℂ) → ℝ}

/-- The convolution of `f` and `ψ`. -/
noncomputable def moll (f ψ : (Fin n → ℂ) → ℝ) (z : Fin n → ℂ) : ℝ := ∫ ξ, f ξ * ψ (z - ξ)

lemma moll_eq (f ψ : (Fin n → ℂ) → ℝ) :
    moll f ψ = convolution f ψ (ContinuousLinearMap.mul ℝ ℝ) volume := rfl

lemma contDiff_moll (hf : LocallyIntegrable f) (hψ : ContDiff ℝ 2 ψ) (hc : HasCompactSupport ψ) :
    ContDiff ℝ 2 (moll f ψ) := by
  rw [moll_eq]; exact hc.contDiff_convolution_right _ hf hψ

lemma fderiv_moll (hf : LocallyIntegrable f) (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ)
    (w : Fin n → ℂ) : (fun z => fderiv ℝ (moll f ψ) z w) = moll f fun z => fderiv ℝ ψ z w := by
  ext z
  rw [moll_eq, (hc.hasFDerivAt_convolution_right _ hf hψ z).fderiv,
    convolution_precompR_apply _ hf (hc.fderiv ℝ) (hψ.continuous_fderiv one_ne_zero)]
  rfl

lemma fderiv2_moll (hf : LocallyIntegrable f) (hψ : ContDiff ℝ 2 ψ) (hc : HasCompactSupport ψ)
    (z w : Fin n → ℂ) : fderiv ℝ (fderiv ℝ (moll f ψ)) z w w =
      ∫ ξ, f ξ * fderiv ℝ (fderiv ℝ ψ) (z - ξ) w w := by
  have h1 := fderiv_moll hf (hψ.of_le (by norm_num)) hc w
  have h2 := fderiv_moll hf (contDiff_fderiv_apply hψ w) (HasCompactSupport.intro hc fun x hx => by
    have : x ∉ tsupport (fderiv ℝ ψ) := fun h => hx (tsupport_fderiv_subset ℝ h)
    simp [image_eq_zero_of_notMem_tsupport this]) w
  rw [← fderiv_fderiv_apply (contDiff_moll hf hψ hc), h1, congrFun h2 z, moll]
  simp_rw [fderiv_fderiv_apply hψ]

lemma fderiv2_sub (z ξ w : Fin n → ℂ) (hψ : ContDiff ℝ 2 ψ) :
    fderiv ℝ (fderiv ℝ fun ξ => ψ (z - ξ)) ξ w w = fderiv ℝ (fderiv ℝ ψ) (z - ξ) w w := by
  have h : ContDiff ℝ 2 fun ξ => ψ (z - ξ) := hψ.comp (contDiff_const.sub contDiff_id)
  have e : fderiv ℝ (fderiv ℝ fun ξ => ψ (z + (-1 : ℝ) • ξ)) ξ w w = (-1) ^ 2 *
      fderiv ℝ (fderiv ℝ fun ξ => ψ (z + ξ)) ((-1 : ℝ) • ξ) w w :=
    second_scale (f := fun ξ => ψ (z + ξ)) (hψ.comp (contDiff_const.add contDiff_id)) (-1) ξ w
  have e1 : (fun ξ => ψ (z + (-1 : ℝ) • ξ)) = fun ξ => ψ (z - ξ) := by ext ξ; simp [sub_eq_add_neg]
  rw [e1] at e
  rw [e]
  have e2 : fderiv ℝ (fderiv ℝ fun ξ => ψ (z + ξ)) = fun ξ => fderiv ℝ (fderiv ℝ ψ) (z + ξ) := by
    have : fderiv ℝ (fun ξ => ψ (z + ξ)) = fun ξ => fderiv ℝ ψ (z + ξ) := by
      ext1 ξ; rw [fderiv_comp_add_left]
    rw [this]; ext1 ξ; rw [fderiv_comp_add_left]
  rw [e2]; simp [sub_eq_add_neg]

lemma integrable_fd2_loc (hf : LocallyIntegrable f) (hψ : ContDiff ℝ 2 ψ) (hc : HasCompactSupport ψ)
    (w : Fin n → ℂ) : Integrable fun ξ => f ξ * fderiv ℝ (fderiv ℝ ψ) ξ w w := by
  have h := hf.integrable_smul_left_of_hasCompactSupport (g := fun ξ => fderiv ℝ (fderiv ℝ ψ) ξ w w)
    (by have := continuous_fd2 hψ; fun_prop)
    (HasCompactSupport.intro hc fun x hx => by
      have : x ∉ tsupport (fderiv ℝ (fderiv ℝ ψ)) := fun h =>
        hx (tsupport_fderiv_subset ℝ (tsupport_fderiv_subset ℝ h))
      simp [image_eq_zero_of_notMem_tsupport this])
  simpa [mul_comm] using h

lemma levi_moll (hf : LocallyIntegrable f) (hψ : ContDiff ℝ 2 ψ) (hc : HasCompactSupport ψ)
    (z w : Fin n → ℂ) : levi (moll f ψ) z w = ∫ ξ, f ξ * levi (fun ξ => ψ (z - ξ)) ξ w := by
  have h : ContDiff ℝ 2 fun ξ => ψ (z - ξ) := hψ.comp (contDiff_const.sub contDiff_id)
  have hc' : HasCompactSupport fun ξ => ψ (z - ξ) := hc.comp_homeomorph (Homeomorph.subLeft z)
  simp_rw [levi, mul_add]
  rw [integral_add (integrable_fd2_loc hf h hc' _) (integrable_fd2_loc hf h hc' _),
    fderiv2_moll hf hψ hc, fderiv2_moll hf hψ hc]
  simp_rw [fderiv2_sub _ _ _ hψ]

lemma levi_shift (u : (Fin n → ℂ) → ℝ) (a z w : Fin n → ℂ) :
    levi (fun z => u (z + a)) z w = levi u (z + a) w := by
  have e2 : fderiv ℝ (fderiv ℝ fun ξ => u (ξ + a)) = fun ξ => fderiv ℝ (fderiv ℝ u) (ξ + a) := by
    have : fderiv ℝ (fun ξ => u (ξ + a)) = fun ξ => fderiv ℝ u (ξ + a) := by
      ext1 ξ; rw [fderiv_comp_add_right]
    rw [this]; ext1 ξ; rw [fderiv_comp_add_right]
  rw [levi, levi, e2]

/-- The mollifier can be moved to the test function. -/
lemma integral_moll (hf : LocallyIntegrable f) (hψ : Continuous ψ) (hc : HasCompactSupport ψ)
    (hΦ : Continuous Φ) (hΦc : HasCompactSupport Φ) (p : Fin n → ℂ) :
    ∫ z, moll f ψ (z + p) * Φ z = ∫ ξ, f ξ * ∫ w, ψ w * Φ (w + ξ - p) := by
  obtain ⟨S, hS⟩ := hψ.bounded_above_of_compact_support hc
  obtain ⟨R1, h1⟩ := hc.isBounded.exists_norm_le
  obtain ⟨R2, h2⟩ := hΦc.isBounded.exists_norm_le
  have hS0 : 0 ≤ S := (norm_nonneg _).trans (hS 0)
  set D := closedBall (0 : Fin n → ℂ) (R1 + R2 + ‖p‖) with hD
  have int : Integrable (Function.uncurry fun z ξ : Fin n → ℂ => f ξ * ψ (z + p - ξ) * Φ z)
      (volume.prod volume) := by
    have i1 : Integrable (D.indicator f) := (integrable_indicator_iff
      isClosed_closedBall.measurableSet).2 (hf.integrableOn_isCompact (isCompact_closedBall _ _))
    have i2 : Integrable fun p : (Fin n → ℂ) × (Fin n → ℂ) => (S * Φ p.1) * D.indicator f p.2 :=
      ((hΦ.integrable_of_hasCompactSupport hΦc).const_mul S).mul_prod i1
    refine i2.mono ?_ (Eventually.of_forall fun q => ?_)
    · refine ((hf.aestronglyMeasurable.comp_snd).mul ?_).mul ?_
      · exact (by fun_prop : Continuous fun q : (Fin n → ℂ) × (Fin n → ℂ) =>
          ψ (q.1 + p - q.2)).aestronglyMeasurable
      · exact (by fun_prop : Continuous fun q : (Fin n → ℂ) × (Fin n → ℂ) =>
          Φ q.1).aestronglyMeasurable
    · obtain ⟨z, ξ⟩ := q
      simp only [Function.uncurry, norm_mul]
      by_cases hz : Φ z = 0
      · simp [hz]
      by_cases hw : ψ (z + p - ξ) = 0
      · rw [hw]; simp; positivity
      have hξ : ξ ∈ D := by
        rw [hD, mem_closedBall_zero_iff]
        have a1 := h1 _ (subset_tsupport _ hw)
        have a2 := h2 _ (subset_tsupport _ hz)
        calc ‖ξ‖ = ‖z + p - (z + p - ξ)‖ := by congr 1; abel
          _ ≤ ‖z‖ + ‖p‖ + ‖z + p - ξ‖ := (norm_sub_le _ _).trans (by gcongr; exact norm_add_le _ _)
          _ ≤ _ := by linarith
      rw [indicator_of_mem hξ, Real.norm_of_nonneg hS0]
      have := hS (z + p - ξ)
      calc _ ≤ ‖f ξ‖ * S * ‖Φ z‖ := by gcongr
        _ = _ := by ring
  simp_rw [moll, ← integral_mul_const]
  rw [integral_integral_swap int]
  congr 1; ext ξ
  simp_rw [mul_assoc]
  rw [integral_const_mul]
  congr 1
  rw [← integral_add_right_eq_self _ (ξ - p)]
  congr 1; ext w
  congr 2 <;> abel

end moll

/-- A linear function that norms `x₀`. -/
lemma exists_lam {x₀ : Fin n → ℝ} (h : x₀ ≠ 0) : ∃ l : (Fin n → ℝ) →L[ℝ] ℝ, l x₀ = 1 ∧
    ∀ x, |l x| * ‖x₀‖ ≤ ‖x‖ := by
  obtain ⟨g, h1, h2⟩ := exists_dual_vector ℝ x₀ (norm_ne_zero_iff.2 h)
  have h0 := norm_pos_iff.2 h
  refine ⟨‖x₀‖⁻¹ • g, by simp [h2, h0.ne'], fun x => ?_⟩
  have := g.le_opNorm x
  rw [h1, one_mul, Real.norm_eq_abs] at this
  rw [_root_.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 h0)]
  field_simp; exact this

/-- The data of the localisation: a ball in `K`, a norming functional, and a growth bound. -/
structure Loc (K : Set (Fin n → ℝ)) (u : (Fin n → ℂ) → EReal) (x₀ : Fin n → ℝ) (ρ C : ℝ)
    (l : (Fin n → ℝ) →L[ℝ] ℝ) : Prop where
  cone : IsOpenConvexCone K
  cls : ClassP K u
  pos : 0 < ρ
  le : 16 * ρ ≤ ‖x₀‖
  ball : closedBall x₀ (8 * ρ) ⊆ K
  lam_one : l x₀ = 1
  lam_le : ∀ x, |l x| * ‖x₀‖ ≤ ‖x‖
  C_nonneg : 0 ≤ C
  grow : ∀ z ∈ Tube K, u z ≤ ((C * ‖reV z‖ : ℝ) : EReal)

/-- The function minus a linear function of the real part. -/
noncomputable def UU (u : (Fin n → ℂ) → EReal) (x₀ : Fin n → ℝ) (C : ℝ)
    (l : (Fin n → ℝ) →L[ℝ] ℝ) (z : Fin n → ℂ) : ℝ := (u z).toReal - 2 * C * ‖x₀‖ * l (reV z)

/-- A closed part of the tube over the cone with base `closedBall x₀ (8ρ)`. -/
def TT (x₀ : Fin n → ℝ) (ρ : ℝ) (l : (Fin n → ℝ) →L[ℝ] ℝ) (δ : ℝ) : Set (Fin n → ℂ) :=
  {z | δ ≤ l (reV z) ∧ ‖reV z - l (reV z) • x₀‖ ≤ 8 * ρ * l (reV z)}

/-- The open tube over the cone with base `ball x₀ (8ρ)`. -/
def WW (x₀ : Fin n → ℝ) (ρ : ℝ) (l : (Fin n → ℝ) →L[ℝ] ℝ) : Set (Fin n → ℂ) :=
  {z | 0 < l (reV z) ∧ ‖reV z - l (reV z) • x₀‖ < 8 * ρ * l (reV z)}

variable {K : Set (Fin n → ℝ)} {u : (Fin n → ℂ) → EReal} {x₀ : Fin n → ℝ} {ρ C : ℝ}
  {l : (Fin n → ℝ) →L[ℝ] ℝ}

lemma isClosed_TT (δ : ℝ) : IsClosed (TT x₀ ρ l δ) := by
  have c := continuous_reV (n := n)
  have a1 : IsClosed {z : Fin n → ℂ | δ ≤ l (reV z)} := isClosed_le (by fun_prop) (by fun_prop)
  have a2 : IsClosed {z : Fin n → ℂ | ‖reV z - l (reV z) • x₀‖ ≤ 8 * ρ * l (reV z)} :=
    isClosed_le (by fun_prop) (by fun_prop)
  exact a1.inter a2

lemma isOpen_WW : IsOpen (WW x₀ ρ l) := by
  have c := continuous_reV (n := n)
  have a1 : IsOpen {z : Fin n → ℂ | 0 < l (reV z)} := isOpen_lt (by fun_prop) (by fun_prop)
  have a2 : IsOpen {z : Fin n → ℂ | ‖reV z - l (reV z) • x₀‖ < 8 * ρ * l (reV z)} :=
    isOpen_lt (by fun_prop) (by fun_prop)
  exact a1.inter a2

lemma Loc.x0_pos (h : Loc K u x₀ ρ C l) : 0 < ‖x₀‖ := by linarith [h.pos, h.le]

lemma Loc.mem_cone (h : Loc K u x₀ ρ C l) {x : Fin n → ℝ} (h0 : 0 < l x)
    (h1 : ‖x - l x • x₀‖ ≤ 8 * ρ * l x) : x ∈ K := by
  have : (l x)⁻¹ • x ∈ K := h.ball (by
    have e : (l x)⁻¹ • x - x₀ = (l x)⁻¹ • (x - l x • x₀) := by
      rw [smul_sub, smul_smul, inv_mul_cancel₀ h0.ne', one_smul]
    rw [mem_closedBall, dist_eq_norm, e, norm_smul, norm_inv, Real.norm_of_nonneg h0.le,
      inv_mul_le_iff₀ h0]
    linarith)
  simpa [smul_smul, h0.ne'] using h.cone.smul_mem _ h0 _ this

lemma Loc.TT_subset (h : Loc K u x₀ ρ C l) {δ : ℝ} (hδ : 0 < δ) : TT x₀ ρ l δ ⊆ Tube K :=
  fun _ hz => h.mem_cone (hδ.trans_le hz.1) hz.2

lemma Loc.WW_subset (h : Loc K u x₀ ρ C l) : WW x₀ ρ l ⊆ Tube K :=
  fun _ hz => h.mem_cone hz.1 hz.2.le

lemma Loc.UU_nonpos (h : Loc K u x₀ ρ C l) {δ : ℝ} (hδ : 0 < δ) {z : Fin n → ℂ}
    (hz : z ∈ TT x₀ ρ l δ) : UU u x₀ C l z ≤ 0 := by
  have h0 := hδ.trans_le hz.1
  have hx := h.x0_pos
  have hzK := h.TT_subset hδ hz
  have h1 : ‖reV z‖ ≤ 2 * ‖x₀‖ * l (reV z) := by
    calc ‖reV z‖ = ‖(reV z - l (reV z) • x₀) + l (reV z) • x₀‖ := by simp
      _ ≤ 8 * ρ * l (reV z) + l (reV z) * ‖x₀‖ := by
        refine (norm_add_le _ _).trans (add_le_add hz.2 ?_)
        rw [norm_smul, Real.norm_of_nonneg h0.le]
      _ ≤ _ := by nlinarith [h.le, h.pos]
  have h2 : C * ‖reV z‖ ≤ 2 * C * ‖x₀‖ * l (reV z) := by
    have := mul_le_mul_of_nonneg_left h1 h.C_nonneg; linarith
  rw [UU, sub_nonpos]
  refine le_trans ?_ h2
  by_cases hb : u z = ⊥
  · rw [hb, EReal.toReal_bot]; have := h.C_nonneg; positivity
  have := h.grow z hzK
  rw [← EReal.coe_toReal (h.cls.psh.lt_top _ hzK).ne hb] at this
  exact EReal.coe_le_coe_iff.1 this

lemma Loc.psh_data (h : Loc K u x₀ ρ C l) :
    (∀ᵐ z, z ∈ Tube K → u z ≠ ⊥) ∧ LocallyIntegrableOn (fun z => (u z).toReal) (Tube K) :=
  h.cls.psh.locallyIntegrable (isOpen_tube h.cone.isOpen)
    (convex_tube h.cone.convex).isPreconnected h.cls.ne_bot

lemma Loc.UU_locInt (h : Loc K u x₀ ρ C l) : LocallyIntegrableOn (UU u x₀ C l) (Tube K) := by
  have c := continuous_reV (n := n)
  refine h.psh_data.2.sub ?_
  exact (by fun_prop : Continuous fun z : Fin n → ℂ =>
    2 * C * ‖x₀‖ * l (reV z)).locallyIntegrable.locallyIntegrableOn _

lemma Loc.ind_locInt (h : Loc K u x₀ ρ C l) {δ : ℝ} (hδ : 0 < δ) :
    LocallyIntegrable ((TT x₀ ρ l δ).indicator (UU u x₀ C l)) := by
  refine locallyIntegrable_iff.2 fun L hL => ?_
  have hT := isClosed_TT (x₀ := x₀) (ρ := ρ) (l := l) δ
  rw [IntegrableOn, integrable_indicator_iff hT.measurableSet, IntegrableOn,
    Measure.restrict_restrict hT.measurableSet]
  exact h.UU_locInt.integrableOn_compact_subset (inter_subset_left.trans (h.TT_subset hδ))
    (hL.inter_left hT)

/-- Linear functions of the real part have vanishing Laplacian on complex lines. -/
lemma integral_lin_levi (L : (Fin n → ℝ) →L[ℝ] ℝ) {φ : (Fin n → ℂ) → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hc : HasCompactSupport φ) (w : Fin n → ℂ) : Integrable (fun z => L (reV z) * levi φ z w) ∧
      ∫ z, L (reV z) * levi φ z w = 0 := by
  have hL : ContDiff ℝ 2 fun z : Fin n → ℂ => L (reV z) := L.contDiff.comp (contDiff_reV (m := 2))
  have i := fun w => integrable_fd2 hL.continuous hφ hc w
  have e : ∀ z w, fderiv ℝ (fderiv ℝ fun z : Fin n → ℂ => L (reV z)) z w w = 0 := fun z w => by
    rw [← second_line hL]
    have : (fun t : ℝ => L (reV (z + t • w))) = fun t : ℝ => L (reV z) + t * L (reV w) := by
      ext t
      have : reV (z + t • w) = reV z + t • reV w := by ext i; simp [reV]
      rw [this]; simp
    rw [this]
    have : deriv (fun t : ℝ => L (reV z) + t * L (reV w)) = fun _ => L (reV w) := by
      ext t; simp
    rw [this]; simp
  simp_rw [levi, mul_add]
  refine ⟨(i _).add (i _), ?_⟩
  rw [integral_add (i _) (i _), parts_second hL hφ hc, parts_second hL hφ hc]
  simp [e]

lemma Loc.UU_levi (h : Loc K u x₀ ρ C l) {φ : (Fin n → ℂ) → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Tube K) (w : Fin n → ℂ) :
    Integrable (fun z => (u z).toReal * levi φ z w) ∧
    ∫ z, UU u x₀ C l z * levi φ z w = ∫ z, (u z).toReal * levi φ z w := by
  have i1 : Integrable fun z => (u z).toReal * levi φ z w := by
    have a1 : IntegrableOn (fun z => (u z).toReal * levi φ z w) (tsupport φ) :=
      (h.psh_data.2.integrableOn_compact_subset hs hc).mul_continuousOn
        (continuous_levi hφ w).continuousOn hc
    rwa [integrableOn_iff_integrable_of_support_subset] at a1
    intro z hz
    by_contra h'
    exact hz (by simp [levi_eq_zero h' w])
  refine ⟨i1, ?_⟩
  obtain ⟨i2, e2⟩ := integral_lin_levi l hφ hc w
  simp_rw [UU, sub_mul, mul_assoc]
  rw [integral_sub i1 (by simpa [mul_assoc] using i2.const_mul (2 * (C * ‖x₀‖)))]
  have : ∫ z, 2 * (C * (‖x₀‖ * (l (reV z) * levi φ z w))) = 0 := by
    simp_rw [integral_const_mul, e2]; simp
  rw [this, sub_zero]

/-- The translated mollifier sees only points of `TT`. -/
lemma Loc.reach (h : Loc K u x₀ ρ C l) {δ : ℝ} (hδ : 0 < δ) {z ξ : Fin n → ℂ} {s : ℝ}
    {x : Fin n → ℝ} (hx : x ∈ closedBall x₀ (3 * ρ)) (hs : 0 ≤ s) (hz : reV z = s • x)
    (hξ : ‖z + cm (2 * δ : ℝ) x₀ - ξ‖ ≤ ρ * δ) : ξ ∈ TT x₀ ρ l δ := by
  have hx0 := h.x0_pos; have hρ := h.pos; have hle := h.le
  set e := reV (z + cm (2 * δ : ℝ) x₀ - ξ) with he
  have hen : ‖e‖ ≤ ρ * δ := by
    refine le_trans ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_) hξ
    exact (Complex.abs_re_le_norm _).trans (norm_le_pi_norm _ i)
  have e1 : reV ξ = s • x + (2 * δ) • x₀ - e := by
    rw [he, ← hz]; ext i; simp [reV]
  have hd : ‖x - x₀‖ ≤ 3 * ρ := by rwa [← dist_eq_norm]
  have l1 : |l x - 1| * ‖x₀‖ ≤ 3 * ρ := by
    have := h.lam_le (x - x₀); rw [map_sub, h.lam_one] at this; exact this.trans hd
  have l2 : |l e| * ‖x₀‖ ≤ ρ * δ := (h.lam_le e).trans hen
  have l1' : |l x - 1| ≤ 1 / 4 := by
    by_contra h'; push Not at h'
    nlinarith [mul_lt_mul_of_pos_right h' hx0]
  have l2' : |l e| ≤ δ / 4 := by
    by_contra h'; push Not at h'
    nlinarith [mul_lt_mul_of_pos_right h' hx0]
  have le1 : l (reV ξ) = s * l x + 2 * δ - l e := by rw [e1]; simp [h.lam_one]
  have b1 := abs_le.1 l1'; have b2 := abs_le.1 l2'
  have b3 : s * (3/4) ≤ s * l x := by gcongr; linarith
  have b4 : s * (3/4) + δ ≤ l (reV ξ) := by rw [le1]; linarith
  refine ⟨by nlinarith, ?_⟩
  have e2 : reV ξ - l (reV ξ) • x₀ = s • (x - x₀) - (s * (l x - 1)) • x₀ - e + l e • x₀ := by
    rw [le1, e1]; ext i; simp; ring
  rw [e2]
  calc _ ≤ s * (3 * ρ) + s * (3 * ρ) + ρ * δ + ρ * δ := by
        refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add
          ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) hen)) ?_)
        · rw [norm_smul, Real.norm_of_nonneg hs]; gcongr
        · rw [norm_smul, norm_mul, Real.norm_of_nonneg hs, mul_assoc]
          exact mul_le_mul_of_nonneg_left l1 hs
        · rw [norm_smul]; exact l2
    _ ≤ 8 * ρ * (s * (3/4) + δ) := by nlinarith [mul_pos hρ hδ]
    _ ≤ _ := by gcongr

/-- The mollifier of radius `ρδ`. -/
noncomputable def bump (r : ℝ) (hr : 0 < r) : ContDiffBump (0 : Fin n → ℂ) :=
  ⟨r / 2, r, by positivity, by linarith⟩

/-- The smooth approximation with parameter `δ`. -/
noncomputable def app (u : (Fin n → ℂ) → EReal) (x₀ : Fin n → ℝ) (ρ C : ℝ)
    (l : (Fin n → ℝ) →L[ℝ] ℝ) (δ : ℝ) (hr : 0 < ρ * δ) (z : Fin n → ℂ) : ℝ :=
  moll ((TT x₀ ρ l δ).indicator (UU u x₀ C l)) ((bump (ρ * δ) hr).normed volume)
    (z + cm (2 * δ : ℝ) x₀)

lemma Loc.good (h : Loc K u x₀ ρ C l) {δ : ℝ} (hδ : 0 < δ) (hr : 0 < ρ * δ) :
    Good (app u x₀ ρ C l δ hr) x₀ ρ := by
  set b := bump (n := n) (ρ * δ) hr with hb
  set ψ := b.normed volume with hψ
  have c : ContDiff ℝ 2 ψ := b.contDiff_normed (n := 2)
  have hc : HasCompactSupport ψ := b.hasCompactSupport_normed
  have supp : ∀ w, ψ w ≠ 0 → ‖w‖ ≤ ρ * δ := fun w hw => by
    have := subset_tsupport _ hw
    rw [b.tsupport_normed_eq] at this
    exact mem_closedBall_zero_iff.1 this
  have loc := h.ind_locInt hδ
  refine ⟨(contDiff_moll loc c hc).comp (contDiff_id.add contDiff_const), ?_, ?_⟩
  · intro z s x hx hs hz
    refine integral_nonpos fun ξ => ?_
    by_cases h0 : ψ (z + cm (2 * δ : ℝ) x₀ - ξ) = 0
    · change _ * ψ _ ≤ 0; rw [h0, mul_zero]
    · have hm := h.reach hδ hx hs hz (supp _ h0)
      dsimp only
      rw [indicator_of_mem hm]
      exact mul_nonpos_of_nonpos_of_nonneg (h.UU_nonpos hδ hm) (b.nonneg_normed _)
  · intro z s x hx hs hz w
    have e1 : levi (app u x₀ ρ C l δ hr) z w = levi (moll ((TT x₀ ρ l δ).indicator (UU u x₀ C l)) ψ)
        (z + cm (2 * δ : ℝ) x₀) w := levi_shift _ _ _ _
    set p := z + cm (2 * δ : ℝ) x₀ with hp
    set φ : (Fin n → ℂ) → ℝ := fun ξ => ψ (p - ξ) with hφ
    have cφ : ContDiff ℝ 2 φ := c.comp (contDiff_const.sub contDiff_id)
    have hcφ : HasCompactSupport φ := hc.comp_homeomorph (Homeomorph.subLeft p)
    have hsT : tsupport φ ⊆ TT x₀ ρ l δ := closure_minimal (fun ξ hξ =>
      h.reach hδ hx hs hz (supp _ hξ)) (isClosed_TT δ)
    have hsK := hsT.trans (h.TT_subset hδ)
    rw [e1, levi_moll loc c hc]
    have e2 : ∀ ξ, (TT x₀ ρ l δ).indicator (UU u x₀ C l) ξ * levi φ ξ w =
        UU u x₀ C l ξ * levi φ ξ w := fun ξ => by
      by_cases hξ : ξ ∈ TT x₀ ρ l δ
      · rw [indicator_of_mem hξ]
      · rw [levi_eq_zero (fun h' => hξ (hsT h')), mul_zero, mul_zero]
    change 0 ≤ ∫ ξ, _ * levi φ ξ w
    simp_rw [e2]
    rw [(h.UU_levi cφ hcφ hsK w).2]
    exact h.cls.psh.levi_integral_nonneg (isOpen_tube h.cone.isOpen)
      (convex_tube h.cone.convex).isPreconnected h.cls.ne_bot cφ hcφ hsK
      (fun _ => b.nonneg_normed _) w

/-- The approximations converge weakly. -/
lemma Loc.weak (h : Loc K u x₀ ρ C l) {Φ : (Fin n → ℂ) → ℝ} (hΦ : Continuous Φ)
    (hc : HasCompactSupport Φ) (hs : tsupport Φ ⊆ WW x₀ ρ l) {e : ℝ} (he : 0 < e) :
    ∃ δ₀ > 0, ∀ δ (_ : 0 < δ) (hr : 0 < ρ * δ), δ ≤ δ₀ →
      |(∫ z, app u x₀ ρ C l δ hr z * Φ z) - ∫ z, UU u x₀ C l z * Φ z| ≤ e := by
  have hx0 := h.x0_pos; have hρ := h.pos; have hle := h.le
  obtain ⟨d, hd, hdW⟩ := hc.isCompact.exists_cthickening_subset_open isOpen_WW hs
  set Q := cthickening d (tsupport Φ) with hQ
  have hQc : IsCompact Q := hc.isCompact.cthickening
  have cre := continuous_reV (n := n)
  have hl : ∃ m > 0, ∀ z ∈ Q, m ≤ l (reV z) := by
    rcases Q.eq_empty_or_nonempty with h0 | h0
    · exact ⟨1, one_pos, by simp [h0]⟩
    · obtain ⟨z0, h1, h2⟩ := hQc.exists_isMinOn h0
        (by fun_prop : Continuous fun z : Fin n → ℂ => l (reV z)).continuousOn
      exact ⟨_, (hdW h1).1, h2⟩
  obtain ⟨m, hm, hml⟩ := hl
  have iU : IntegrableOn (UU u x₀ C l) Q :=
    h.UU_locInt.integrableOn_compact_subset (hdW.trans h.WW_subset) hQc
  set I := ∫ z in Q, |UU u x₀ C l z| with hI
  have hI0 : 0 ≤ I := integral_nonneg fun _ => abs_nonneg _
  have uc := hc.uniformContinuous_of_continuous hΦ
  obtain ⟨d', hd', hosc⟩ := Metric.uniformContinuous_iff.1 uc (e / (I + 1)) (by positivity)
  refine ⟨min m (min d (d' / 2) / (3 * ‖x₀‖)), by positivity, fun δ hδ hr hδ0 => ?_⟩
  have hδm : δ ≤ m := hδ0.trans (min_le_left _ _)
  have hδd : 3 * ‖x₀‖ * δ ≤ min d (d' / 2) := by
    have := hδ0.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have hδ1 := hδd.trans (min_le_left _ _)
  have hδ2 := hδd.trans (min_le_right _ _)
  set b := bump (n := n) (ρ * δ) hr with hb
  set ψ := b.normed volume with hψ
  have hψc : HasCompactSupport ψ := b.hasCompactSupport_normed
  have cψ : Continuous ψ := b.continuous_normed
  have supp : ∀ w, ψ w ≠ 0 → ‖w‖ ≤ ρ * δ := fun w hw => by
    have := subset_tsupport _ hw
    rw [b.tsupport_normed_eq] at this
    exact mem_closedBall_zero_iff.1 this
  set p : Fin n → ℂ := cm (2 * δ : ℝ) x₀ with hp
  have hpn : ‖p‖ ≤ 2 * δ * ‖x₀‖ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    rw [hp, cm_apply, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg
      (by positivity)]
    gcongr; exact norm_le_pi_norm _ i
  have hshift : ∀ w ξ, ψ w ≠ 0 → dist (w + ξ - p) ξ ≤ 3 * ‖x₀‖ * δ := fun w ξ hw => by
    rw [dist_eq_norm, show w + ξ - p - ξ = w - p by abel]
    refine (norm_sub_le _ _).trans ?_
    have := supp w hw
    nlinarith
  have e1 : ∫ z, app u x₀ ρ C l δ hr z * Φ z = ∫ ξ, (TT x₀ ρ l δ).indicator (UU u x₀ C l) ξ *
      ∫ w, ψ w * Φ (w + ξ - p) := integral_moll (h.ind_locInt hδ) cψ hψc hΦ hc p
  set G : (Fin n → ℂ) → ℝ := fun ξ => ∫ w, ψ w * Φ (w + ξ - p) with hG
  have hGQ : ∀ ξ, ξ ∉ Q → G ξ = 0 := fun ξ hξ => by
    refine integral_eq_zero_of_ae (Eventually.of_forall fun w => ?_)
    by_contra h0
    have h1 : ψ w ≠ 0 := fun h' => h0 (by simp [h'])
    have h2 : Φ (w + ξ - p) ≠ 0 := fun h' => h0 (by simp [h'])
    refine hξ (mem_cthickening_of_dist_le _ _ _ _ (subset_tsupport _ h2) ?_)
    rw [dist_comm]; exact (hshift w ξ h1).trans hδ1
  have hΦQ : ∀ ξ, ξ ∉ Q → Φ ξ = 0 := fun ξ hξ =>
    image_eq_zero_of_notMem_tsupport fun h' => hξ (self_subset_cthickening _ h')
  have iψ : Integrable ψ := b.integrable_normed
  have hGΦ : ∀ ξ, |G ξ - Φ ξ| ≤ e / (I + 1) := fun ξ => by
    have i1 : Integrable fun w => ψ w * Φ (w + ξ - p) :=
      (by fun_prop : Continuous fun w => ψ w * Φ (w + ξ - p)).integrable_of_hasCompactSupport
        hψc.mul_right
    have e3 : G ξ - Φ ξ = ∫ w, ψ w * (Φ (w + ξ - p) - Φ ξ) := by
      simp_rw [mul_sub]
      rw [integral_sub i1 (iψ.mul_const _), integral_mul_const, b.integral_normed, one_mul]
    rw [e3]
    calc ‖∫ w, ψ w * (Φ (w + ξ - p) - Φ ξ)‖ ≤ ∫ w, ψ w * (e / (I + 1)) := by
          refine norm_integral_le_of_norm_le (iψ.mul_const _) (Eventually.of_forall fun w => ?_)
          rw [norm_mul, Real.norm_of_nonneg (b.nonneg_normed _)]
          by_cases h1 : ψ w = 0
          · have h1' : b.normed volume w = 0 := h1
            simp [hψ, h1']
          refine mul_le_mul_of_nonneg_left ?_ (b.nonneg_normed _)
          rw [← dist_eq_norm]
          exact (hosc ((hshift w ξ h1).trans_lt (by linarith))).le
      _ = _ := by rw [integral_mul_const, b.integral_normed, one_mul]
  have cG : Continuous G := by
    have : G = fun ξ => ∫ w, ψ w * Φ (w + ξ - p) := rfl
    have e4 : G = fun ξ => moll ψ (fun x => Φ (-x)) (p - ξ) := by
      ext ξ; simp only [hG, moll]; congr 1; ext w; congr 2; abel
    rw [e4]
    have : Continuous (moll ψ fun x => Φ (-x)) := by
      rw [moll_eq]
      exact (hc.comp_homeomorph (Homeomorph.neg _)).continuous_convolution_right _
        iψ.locallyIntegrable (hΦ.comp continuous_neg)
    fun_prop
  have toQ : ∀ H : (Fin n → ℂ) → ℝ, (∀ ξ, ξ ∉ Q → H ξ = 0) →
      ∫ ξ, UU u x₀ C l ξ * H ξ = ∫ ξ in Q, UU u x₀ C l ξ * H ξ := fun H hH => by
    rw [← integral_indicator hQc.measurableSet]
    congr 1; ext ξ
    by_cases hξ : ξ ∈ Q
    · rw [indicator_of_mem hξ]
    · rw [indicator_of_notMem hξ, hH ξ hξ, mul_zero]
  have e2 : ∀ ξ, (TT x₀ ρ l δ).indicator (UU u x₀ C l) ξ * G ξ = UU u x₀ C l ξ * G ξ := fun ξ => by
    by_cases hξ : ξ ∈ Q
    · have : ξ ∈ TT x₀ ρ l δ := ⟨hδm.trans (hml ξ hξ), (hdW hξ).2.le⟩
      rw [indicator_of_mem this]
    · rw [hGQ ξ hξ, mul_zero, mul_zero]
  rw [e1]
  change |(∫ ξ, _ * G ξ) - _| ≤ e
  simp_rw [e2]
  rw [toQ G hGQ, toQ Φ hΦQ, ← integral_sub (iU.mul_continuousOn cG.continuousOn hQc)
    (iU.mul_continuousOn hΦ.continuousOn hQc)]
  calc ‖∫ ξ in Q, (UU u x₀ C l ξ * G ξ - UU u x₀ C l ξ * Φ ξ)‖
      ≤ ∫ ξ in Q, |UU u x₀ C l ξ| * (e / (I + 1)) := by
        refine norm_integral_le_of_norm_le (iU.abs.mul_const _) (Eventually.of_forall fun ξ => ?_)
        rw [← mul_sub, norm_mul]
        exact mul_le_mul_of_nonneg_left (hGΦ ξ) (norm_nonneg _)
    _ = I * (e / (I + 1)) := by rw [integral_mul_const]
    _ ≤ e := by rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; nlinarith

end BerndtssonZeros
