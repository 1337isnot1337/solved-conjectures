import Conjectures.KMMLimit
import Conjectures.KMMStrong
import Conjectures.KMMGapPoint

/-!
# Passage to an unbounded operator

If the bounded truncations satisfy the spectral inclusion and the angle bound
with constants independent of the truncation, so does the original operator.
-/

namespace KMM

open Complex ContinuousLinearMap Filter Set
open scoped InnerProductSpace LinearPMap Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A : H →ₗ.[ℂ] H} {V P : H →L[ℂ] H} {S₀ S₁ : Set ℝ} {d l : ℝ}

/-- A bounded self-adjoint operator is bounded below at a point by its distance
from the spectrum. -/
theorem bound_of_far {B : H →L[ℂ] H} (hB : IsSelfAdjoint B) {z c : ℝ} (hc : 0 ≤ c)
    (h : ∀ s ∈ spectrum ℝ B, c ≤ |s-z|) (x : H) : c*‖x‖ ≤ ‖B x-z • x‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [← shift_eq hB, norm_cfc_sq (by fun_prop), mul_pow, ← form_const hB]
  refine form_mono (by fun_prop) (by fun_prop) (fun s hs => ?_) x
  rw [← sq_abs (s-z)]
  exact pow_le_pow_left₀ hc (h s hs) 2

/-- The common data of the approximation. -/
structure Approx (A : H →ₗ.[ℂ] H) (V P : H →L[ℂ] H) (S₀ S₁ : Set ℝ) (d l : ℝ)
    (T : ℕ → H →L[ℂ] H) : Prop where
  selfAdjoint : IsSelfAdjoint A
  perturbation : IsSelfAdjoint V
  closed₀ : IsClosed S₀
  closed₁ : IsClosed S₁
  gap : ∀ s ∈ S₀, ∀ t ∈ S₁, d ≤ |s-t|
  pos : 0 < l
  lt : l < d
  bounded : ∀ n, Gap (T n) S₀ S₁ d ∧ part (T n) S₁ = P
  close : ∀ n, Close (T n) V S₀ S₁ d l
  limit : ∀ x : A.domain, Tendsto (fun n => T n x) atTop (𝓝 (A x))

namespace Approx

variable {T : ℕ → H →L[ℂ] H} (h : Approx A V P S₀ S₁ d l T)
include h

theorem sa_sum (n : ℕ) : IsSelfAdjoint (T n+V) := (h.bounded n).1.selfAdjoint.add h.perturbation

theorem spectrum_near (n : ℕ) :
    spectrum ℝ (T n+V) ⊆ nbhd S₀ (l/2) ∪ nbhd S₁ (l/2) := fun z hz => by
  obtain ⟨s, hs, k⟩ := (h.close n).near z hz
  exact ((h.bounded n).1.cover hs).imp (fun hs => ⟨s, hs, k.le⟩) fun hs => ⟨s, hs, k.le⟩

theorem closed_union : IsClosed (nbhd S₀ (l/2) ∪ nbhd S₁ (l/2)) :=
  (nbhd_closed h.closed₀ (by linarith [h.pos])).union (nbhd_closed h.closed₁ (by linarith [h.pos]))

theorem limit_sum (x : A.domain) :
    Tendsto (fun n => (T n+V) x) atTop (𝓝 (perturb A V x)) :=
  (h.limit x).add tendsto_const_nhds

/-- The spectral inclusion for the unbounded operator. -/
theorem spec_near : spec (perturb A V) ⊆ ofReal '' (nbhd S₀ (l/2) ∪ nbhd S₁ (l/2)) := by
  have hB := perturb_selfAdjoint h.selfAdjoint h.perturbation
  intro z hz
  have hre : ((z.re : ℝ) : ℂ) = z := Complex.ext rfl (spec_real hB hz).symm
  refine ⟨z.re, by_contra fun hn => ?_, hre⟩
  obtain ⟨c, hc, hfar⟩ := far_of_not_mem h.closed_union hn
  refine regular_of_bound hB (z := z.re) hc (fun x => ?_) (hre.symm ▸ hz)
  have h1 := (h.limit_sum x).sub (tendsto_const_nhds (x := z.re • (x : H)))
  rw [Complex.coe_smul]
  exact ge_of_tendsto h1.norm (.of_forall fun n =>
    bound_of_far (h.sa_sum n) hc.le (fun s hs => hfar s (h.spectrum_near n hs)) x)

theorem transfer {m : ℝ} (hm : ∀ s ∈ S₀ ∪ S₁, d/2 ≤ |s-m|) :
    ∃ Q, IsSpectralProjection (perturb A V) (Metric.thickening (d/2) S₁) Q ∧
      (∀ Q', IsSpectralProjection (perturb A V) (Metric.thickening (d/2) S₁) Q' → Q' = Q) ∧
      ‖P-Q‖ ≤ √(1-margin (d/l)^2) := by
  have hB := perturb_selfAdjoint h.selfAdjoint h.perturbation
  have hl := h.lt
  let U₀ := nbhd S₀ (l/2)
  let U₁ := nbhd S₁ (l/2)
  have c₀ : IsClosed U₀ := nbhd_closed h.closed₀ (by linarith [h.pos])
  have c₁ : IsClosed U₁ := nbhd_closed h.closed₁ (by linarith [h.pos])
  have hU : Disjoint U₀ U₁ := nbhd_disjoint h.gap hl
  -- the point `m` stays away from all perturbed spectra
  let e := (d-l)/2
  have he : 0 < e := by change 0 < (d-l)/2; linarith
  have far : ∀ z ∈ U₀ ∪ U₁, e ≤ |z-m| := by
    have key {S : Set ℝ} (hS : S ⊆ S₀ ∪ S₁) {z : ℝ} (hz : z ∈ nbhd S (l/2)) : e ≤ |z-m| := by
      obtain ⟨s, hs, k⟩ := hz
      have h1 := hm s (hS hs)
      have h2 := abs_sub_le s z m
      change (d-l)/2 ≤ _
      linarith
    rintro z (hz | hz)
    · exact key subset_union_left hz
    · exact key subset_union_right hz
  have hmU : m ∉ U₀ ∪ U₁ := fun k => by
    have := far m k
    rw [sub_self, abs_zero] at this; linarith
  have hmB : (m : ℂ) ∉ spec (perturb A V) := fun k => by
    obtain ⟨s, hs, hs'⟩ := h.spec_near k
    exact hmU (ofReal_inj.mp hs' ▸ hs)
  obtain ⟨R, hR⟩ := exists_resolvent hB hmB
  have hsep : Separated (perturb A V) m R U₀ U₁ := ⟨hB, hR, c₀, c₁, hU, h.spec_near⟩
  have i₁ : U₁ ⊆ Metric.thickening (d/2) S₁ := fun z ⟨s, hs, k⟩ => by
    rw [Metric.mem_thickening_iff]
    exact ⟨s, hs, by rw [Real.dist_eq, abs_sub_comm]; linarith⟩
  have i₀ : U₀ ⊆ (Metric.thickening (d/2) S₁)ᶜ := fun z ⟨s, hs, k⟩ hz => by
    rw [Metric.mem_thickening_iff] at hz
    obtain ⟨t, ht, k'⟩ := hz
    rw [Real.dist_eq] at k'
    have h1 := h.gap s hs t ht
    have h2 := abs_sub_le s z t
    linarith
  obtain ⟨Q, hQ⟩ := hsep.exists_projection i₁ i₀ (fun k => hmU (.inl k)) fun k => hmU (.inr k)
  refine ⟨Q, hQ, fun Q' hQ' => hsep.unique i₁ i₀ hQ' hQ, ?_⟩
  -- the bounded resolvents
  let r : ℝ → ℝ := fun z => (z-m)⁻¹
  have hr : ContinuousOn r (U₀ ∪ U₁) := by
    refine (continuousOn_id.sub continuousOn_const).inv₀ fun z hz k => hmU ?_
    have k' : z = m := sub_eq_zero.mp k
    exact k' ▸ hz
  let B := fun n => T n+V
  have hBs (n : ℕ) : IsSelfAdjoint (B n) := h.sa_sum n
  have hsB (n : ℕ) : spectrum ℝ (B n) ⊆ U₀ ∪ U₁ := h.spectrum_near n
  let Rn := fun n => cfc r (B n)
  have hrn (n : ℕ) : ContinuousOn r (spectrum ℝ (B n)) := hr.mono (hsB n)
  have Rinv (n : ℕ) (x : H) : Rn n (B n x-m • x) = x := by
    rw [← shift_eq (hBs n)]
    rw [cfc_apply_mul (hrn n) (by fun_prop)]
    calc
      _ = cfc (fun _ : ℝ => (1:ℝ)) (B n) x := cfc_congr_at (fun z hz => by
        have : z-m ≠ 0 := fun k => hmU (sub_eq_zero.mp k ▸ hsB n hz)
        exact inv_mul_cancel₀ this) x
      _ = x := by rw [cfc_const_one ℝ (B n) (hBs n)]; rfl
  have Rnorm (n : ℕ) (x : H) : ‖Rn n x‖ ≤ e⁻¹*‖x‖ := by
    refine (le_opNorm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    refine norm_cfc_le (by positivity) fun z hz => ?_
    rw [Real.norm_eq_abs, abs_inv]
    exact inv_anti₀ he (far z (hsB n hz))
  have Rlim (u : H) : Tendsto (fun n => Rn n u) atTop (𝓝 (R u)) := by
    obtain ⟨x, hx, hu⟩ := hR.right u
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h1 := (h.limit_sum x).const_sub (perturb A V x)
    rw [sub_self] at h1
    have h2 := h1.norm.const_mul e⁻¹
    rw [norm_zero, mul_zero] at h2
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) h2
    have h3 : Rn n u-R u = Rn n (perturb A V x-B n x) := by
      rw [← hx]
      conv_lhs => rw [← Rinv n x, ← map_sub, ← hu]
      congr 1; abel
    rw [h3]; exact Rnorm n _
  -- the spectral projections converge
  let q := glue U₁ (fun _ => 1) (fun _ => 0)
  have q1 {z : ℝ} (hz : z ∈ U₁) : q z = 1 := glue_mem hz
  have q0 {z : ℝ} (hz : z ∈ U₀) : q z = 0 := glue_not_mem (disjoint_left.mp hU hz)
  have hq : ContinuousOn q (U₀ ∪ U₁) :=
    ((continuousOn_const (c := (0:ℝ))).congr fun _ k => q0 k).union_of_isClosed
      ((continuousOn_const (c := (1:ℝ))).congr fun _ k => q1 k) c₀ c₁
  let Qn := fun n => cfc q (B n)
  have hK : IsCompact (image m (U₀ ∪ U₁)) := image_compact he (c₀.union c₁) far
  have back {z : ℝ} (hz : z ∈ U₀ ∪ U₁) {U : Set ℝ} (hzU : z ∈ U) : r z ∈ image m U := by
    right
    change m+((z-m)⁻¹)⁻¹ ∈ U
    rwa [inv_inv, add_sub_cancel]
  have sRn (n : ℕ) : spectrum ℝ (Rn n) ⊆ image m (U₀ ∪ U₁) := by
    rw [cfc_map_spectrum r (B n) (hBs n) (hrn n)]
    rintro _ ⟨z, hz, rfl⟩
    exact back (hsB n hz) (hsB n hz)
  have hpick := pick_continuous (m := m) c₀ c₁ hU
  have QR (n : ℕ) (x : H) : cfc (pick m U₁) (Rn n) x = Qn n (Rn n x) := by
    have hp : ContinuousOn (pick m U₁) (r '' spectrum ℝ (B n)) := by
      refine hpick.mono ?_
      rintro _ ⟨z, hz, rfl⟩
      exact back (hsB n hz) (hsB n hz)
    rw [← cfc_comp' (pick m U₁) r (B n) hp (hrn n) (hBs n),
      cfc_apply_mul (hq.mono (hsB n)) (hrn n)]
    refine cfc_congr_at (fun z hz => ?_) x
    rcases hsB n hz with k | k
    · rw [pick_other hU (back (hsB n hz) k), q0 k, zero_mul]
    · rw [pick_mem (back (hsB n hz) k), q1 k, one_mul]
  have Qnorm (n : ℕ) (x : H) : ‖Qn n x‖ ≤ ‖x‖ := by
    have : ‖Qn n‖ ≤ 1 := norm_cfc_le zero_le_one fun z hz => by
      rcases hsB n hz with k | k
      · rw [q0 k]; simp
      · rw [q1 k]; simp
    simpa using (le_opNorm (Qn n) x).trans (mul_le_mul_of_nonneg_right this (norm_nonneg _))
  have RQ := hsep.resolvent_mul i₁ i₀ hQ
  have Qcomm := hR.reduces_iff.mp hQ.reduces
  have Qlim (x : H) : Tendsto (fun n => Qn n x) atTop (𝓝 (Q x)) := by
    refine strong_of_dense (hR.denseRange hB.dense_domain) Qnorm (proj_norm hQ.proj) ?_ x
    rintro _ ⟨u, rfl⟩
    have h1 := strong_cfc hK hpick hR.selfAdjoint hsep.spectrum_resolvent (fun n => sa _ _) sRn
      Rlim u
    rw [← RQ, mul_at, ← Qcomm] at h1
    have h2 : Tendsto (fun n => Qn n (Rn n u-R u)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n => Qnorm n _) ?_
      exact tendsto_iff_norm_sub_tendsto_zero.mp (Rlim u)
    have h3 := h1.sub h2
    rw [sub_zero] at h3
    refine h3.congr fun n => ?_
    rw [QR, map_sub, sub_sub_cancel]
  refine opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
  refine le_of_tendsto ((tendsto_const_nhds (x := P x)).sub (Qlim x)).norm (.of_forall fun n => ?_)
  have h1 := (h.close n).angle q (hq.mono (hsB n)) (fun z _ ⟨s, hs, k⟩ => q1 ⟨s, hs, k.le⟩)
    fun z _ ⟨s, hs, k⟩ => q0 ⟨s, hs, k.le⟩
  rw [(h.bounded n).2] at h1
  exact (le_opNorm (P-Qn n) x).trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))

end Approx

end KMM
