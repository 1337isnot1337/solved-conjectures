import Conjectures.KMMTransfer

/-!
# The Kostrykin–Makarov–Motovilov subspace perturbation theorems

Let `A` be self-adjoint, possibly unbounded, with spectrum in two nonempty
closed sets `S₀` and `S₁` at distance `d`. Let `P` be its spectral projection
for `S₁` and `Q` that of `A+V` for the open `d/2`-neighborhood of `S₁`. Then
`‖P-Q‖ < 1` if `‖V‖ < d/2`, and also if `V` is off-diagonal and
`‖V‖ < √3 d/2`. The bound depends only on `‖V‖/d`.
-/

namespace KMM

open Complex ContinuousLinearMap Filter Set
open scoped InnerProductSpace LinearPMap Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A : H →ₗ.[ℂ] H} {V P : H →L[ℂ] H} {S₀ S₁ : Set ℝ} {d : ℝ}

/-- A self-adjoint operator whose spectrum is the union of two nonempty closed
sets at distance at least `d > 0`. -/
structure SplitSpectrum (A : H →ₗ.[ℂ] H) (S₀ S₁ : Set ℝ) (d : ℝ) : Prop where
  selfAdjoint : IsSelfAdjoint A
  spectrum_eq : spec A = ofReal '' (S₀ ∪ S₁)
  closed₀ : IsClosed S₀
  closed₁ : IsClosed S₁
  nonempty₀ : S₀.Nonempty
  nonempty₁ : S₁.Nonempty
  pos : 0 < d
  gap : ∀ s ∈ S₀, ∀ t ∈ S₁, d ≤ |s-t|

/-- `V` has no diagonal blocks with respect to `P`. -/
def IsOffDiagonal (P V : H →L[ℂ] H) : Prop := P*V*P = 0 ∧ (1-P)*V*(1-P) = 0

omit [CompleteSpace H] in
theorem IsOffDiagonal.apply (h : IsOffDiagonal P V) (x : H) : P (V x) = V (x-P x) := by
  have h1 : P (V (P x)) = 0 := congr($(h.1) x)
  have h2 : V (x-P x)-P (V (x-P x)) = 0 := congr($(h.2) x)
  rw [sub_eq_zero.mp h2, map_sub V, map_sub P, h1, sub_zero]

namespace SplitSpectrum

variable (h : SplitSpectrum A S₀ S₁ d)
include h

theorem exists_resolvent_point : ∃ m R, (∀ s ∈ S₀ ∪ S₁, d/2 ≤ |s-m|) ∧ IsResolvent A m R := by
  obtain ⟨m, hm⟩ := gap_point h.closed₀ h.closed₁ h.gap h.nonempty₀ h.nonempty₁
  have hmA : (m : ℂ) ∉ spec A := fun k => by
    rw [h.spectrum_eq] at k
    obtain ⟨s, hs, hs'⟩ := k
    have := hm s hs
    rw [ofReal_inj.mp hs', sub_self, abs_zero] at this
    linarith [h.pos]
  obtain ⟨R, hR⟩ := exists_resolvent h.selfAdjoint hmA
  exact ⟨m, R, hm, hR⟩

/-- The spectral projection of the unperturbed operator exists and is unique. -/
theorem existsUnique_projection : ∃! P, IsSpectralProjection A S₁ P := by
  obtain ⟨m, R, hm, hR⟩ := h.exists_resolvent_point
  have hd : Disjoint S₀ S₁ := disjoint_left.mpr fun s h0 h1 => by
    have := h.gap s h0 s h1
    rw [sub_self, abs_zero] at this; linarith [h.pos]
  have hsep : Separated A m R S₀ S₁ :=
    ⟨h.selfAdjoint, hR, h.closed₀, h.closed₁, hd, h.spectrum_eq.le⟩
  have hmS : m ∉ S₀ ∪ S₁ := fun k => by
    have := hm m k
    rw [sub_self, abs_zero] at this; linarith [h.pos]
  have i₀ : S₀ ⊆ S₁ᶜ := disjoint_left.mp hd
  obtain ⟨P, hP⟩ := hsep.exists_projection subset_rfl i₀ (fun k => hmS (.inl k))
    fun k => hmS (.inr k)
  exact ⟨P, hP, fun Q hQ => hsep.unique subset_rfl i₀ hQ hP⟩

/-- Both theorems follow once the bounded truncations satisfy the bounded
statement at one scale. -/
theorem of_close (hV : IsSelfAdjoint V) (hP : IsSpectralProjection A S₁ P) {l : ℝ} (hl : 0 < l)
    (hld : l < d)
    (hc : ∀ T : H →L[ℂ] H, Gap T S₀ S₁ d → part T S₁ = P → Close T V S₀ S₁ d l) :
    ∃ Q, IsSpectralProjection (perturb A V) (Metric.thickening (d/2) S₁) Q ∧
      (∀ Q', IsSpectralProjection (perturb A V) (Metric.thickening (d/2) S₁) Q' → Q' = Q) ∧
      ‖P-Q‖ ≤ √(1-margin (d/l)^2) := by
  obtain ⟨m, R, hm, hR⟩ := h.exists_resolvent_point
  obtain ⟨T, hT, hlim⟩ := exists_truncations h.selfAdjoint hR hP h.closed₀ h.closed₁ h.pos h.gap
    h.nonempty₀ h.nonempty₁ h.spectrum_eq.le
  exact Approx.transfer (T := T) ⟨h.selfAdjoint, hV, h.closed₀, h.closed₁, h.gap, hl, hld, hT,
    fun n => hc (T n) (hT n).1 (hT n).2, hlim⟩ hm

omit h in
theorem bound_lt_one {l : ℝ} (hl : 0 < l) (hld : l < d) : √(1-margin (d/l)^2) < 1 := by
  have := margin_pos ((one_lt_div hl).mpr hld)
  rw [Real.sqrt_lt' one_pos]
  nlinarith

end SplitSpectrum

/-- **Generic half-gap theorem.** For every bounded self-adjoint perturbation
of norm less than `d/2`, the perturbed spectral projection exists, is unique,
and is at norm distance less than one from the original projection. -/
theorem half_gap (h : SplitSpectrum A S₀ S₁ d) (hV : IsSelfAdjoint V) (hVn : ‖V‖ < d/2)
    (hP : IsSpectralProjection A S₁ P) :
    (∃! Q, IsSpectralProjection (perturb A V) (Metric.thickening (d/2) S₁) Q) ∧
      ∀ Q, IsSpectralProjection (perturb A V) (Metric.thickening (d/2) S₁) Q → ‖P-Q‖ < 1 := by
  obtain ⟨l, h1, h2⟩ := exists_between (show 2*‖V‖ < d by linarith)
  have hl : 0 < l := by linarith [norm_nonneg V]
  obtain ⟨Q, hQ, hu, hb⟩ := h.of_close hV hP hl h2 fun T hT _ =>
    close_generic hT hV h2 (by linarith)
  exact ⟨⟨Q, hQ, hu⟩, fun Q' hQ' => by
    rw [hu Q' hQ']; exact hb.trans_lt (SplitSpectrum.bound_lt_one hl h2)⟩

/-- **Off-diagonal theorem.** For off-diagonal perturbations the same holds up
to norm `√3 d/2`. -/
theorem off_diagonal (h : SplitSpectrum A S₀ S₁ d) (hV : IsSelfAdjoint V)
    (hVn : ‖V‖ < √3*d/2) (hP : IsSpectralProjection A S₁ P) (ho : IsOffDiagonal P V) :
    (∃! Q, IsSpectralProjection (perturb A V) (Metric.thickening (d/2) S₁) Q) ∧
      ∀ Q, IsSpectralProjection (perturb A V) (Metric.thickening (d/2) S₁) Q → ‖P-Q‖ < 1 := by
  have h3 : 0 < √3 := Real.sqrt_pos.mpr (by norm_num)
  obtain ⟨l, h1, h2⟩ := exists_between (show 2*‖V‖/√3 < d by
    rw [div_lt_iff₀ h3]; linarith)
  have hl : 0 < l := lt_of_le_of_lt (by positivity) h1
  rw [div_lt_iff₀ h3] at h1
  obtain ⟨Q, hQ, hu, hb⟩ := h.of_close hV hP hl h2 fun T hT hTP =>
    close_off hT hV (by rw [hTP]; exact ho.apply) hl h2 (by linarith)
  exact ⟨⟨Q, hQ, hu⟩, fun Q' hQ' => by
    rw [hu Q' hQ']; exact hb.trans_lt (SplitSpectrum.bound_lt_one hl h2)⟩

end KMM
