import Conjectures.KMMParts
import Conjectures.KMMIntertwine

/-!
# Existence and uniqueness of spectral projections

Suppose the spectrum lies in two disjoint closed sets away from `m`. The
resolvent at `m` times the spectral projection is a continuous function of the
resolvent. This determines the projection, and the same function constructs it.
-/

namespace KMM

open Complex ContinuousLinearMap Filter Set
open scoped InnerProductSpace LinearPMap Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A : H →ₗ.[ℂ] H} {m : ℝ} {R P : H →L[ℂ] H} {U₀ U₁ S : Set ℝ}

/-- The identity on the points that come from `U`, and zero elsewhere. -/
noncomputable def pick (m : ℝ) (U : Set ℝ) : ℝ → ℝ := glue (image m U) id (fun _ => 0)

theorem pick_mem {w : ℝ} (h : w ∈ image m U₁) : pick m U₁ w = w := glue_mem h

theorem pick_other (hd : Disjoint U₀ U₁) {w : ℝ} (h : w ∈ image m U₀) : pick m U₁ w = 0 := by
  by_cases h1 : w ∈ image m U₁
  · rw [pick_mem h1]
    rcases h with h | h
    · exact h
    · rcases h1 with h1 | h1
      · exact h1
      · exact (disjoint_left.mp hd h h1).elim
  · exact glue_not_mem h1

theorem pick_continuous (h₀ : IsClosed U₀) (h₁ : IsClosed U₁) (hd : Disjoint U₀ U₁) :
    ContinuousOn (pick m U₁) (image m (U₀ ∪ U₁)) := by
  rw [image_union]
  exact ((continuousOn_const (c := (0:ℝ))).congr fun _ h => pick_other hd h).union_of_isClosed
    (continuousOn_id.congr fun _ h => pick_mem h) (image_closed m h₀) (image_closed m h₁)

/-- The data for a separated spectrum and a point outside it. -/
structure Separated (A : H →ₗ.[ℂ] H) (m : ℝ) (R : H →L[ℂ] H) (U₀ U₁ : Set ℝ) : Prop where
  selfAdjoint : IsSelfAdjoint A
  resolvent : IsResolvent A m R
  closed₀ : IsClosed U₀
  closed₁ : IsClosed U₁
  disjoint : Disjoint U₀ U₁
  cover : spec A ⊆ ofReal '' (U₀ ∪ U₁)

namespace Separated

variable (h : Separated A m R U₀ U₁)
include h

theorem spectrum_resolvent : spectrum ℝ R ⊆ image m (U₀ ∪ U₁) := by
  intro w hw
  by_contra hn
  rw [image, mem_ofPred_eq, not_or] at hn
  have hP : IsStarProjection (1 : H →L[ℂ] H) := .one _
  refine part_not_mem h.resolvent hP (fun _ => rfl) hn.1 (regular_part hP (fun x => ⟨x, rfl, rfl⟩)
    fun hz => ?_) (by rwa [mul_one])
  obtain ⟨s, hs, he⟩ := h.cover hz
  rw [ofReal_inj] at he
  exact hn.2 (he ▸ hs)

/-- The product of the resolvent and any spectral projection is the same
continuous function of the resolvent. -/
theorem resolvent_mul (h₁ : U₁ ⊆ S) (h₀ : U₀ ⊆ Sᶜ) (hP : IsSpectralProjection A S P) :
    R*P = cfc (pick m U₁) R := by
  have hc := h.resolvent.reduces_iff.mp hP.reduces
  have hq := hP.proj.one_sub
  have hc' (x : H) : (1-P) (R x) = R ((1-P) x) := by
    simp only [sub_apply, one_at, hc, map_sub]
  have hr' : ∀ x : A.domain, ∃ y : A.domain, (y : H) = (1-P) x ∧ A y = (1-P) (A x) :=
    h.resolvent.reduces_iff.mpr hc'
  -- the spectra of the two parts of the resolvent
  have s₁ : spectrum ℝ (R*P) ⊆ image m U₁ := by
    intro w hw
    by_contra hn
    rw [image, mem_ofPred_eq, not_or] at hn
    refine part_not_mem h.resolvent hP.proj hc hn.1 (by_contra fun hz => ?_) hw
    obtain ⟨s, hs, he⟩ := h.cover (by_contra fun k => hz (regular_part hP.proj hP.reduces k))
    obtain ⟨t, ht, he'⟩ := hP.inside hz
    rw [ofReal_inj] at he he'
    subst he
    subst he'
    exact hs.elim (fun k => h₀ k ht) hn.2
  have s₀ : spectrum ℝ (R*(1-P)) ⊆ image m U₀ := by
    intro w hw
    by_contra hn
    rw [image, mem_ofPred_eq, not_or] at hn
    refine part_not_mem h.resolvent hq hc' hn.1 (by_contra fun hz => ?_) hw
    obtain ⟨s, hs, he⟩ := h.cover (by_contra fun k => hz (regular_part hq hr' k))
    obtain ⟨t, ht, he'⟩ := hP.outside hz
    rw [ofReal_inj] at he he'
    subst he
    subst he'
    exact hs.elim hn.2 fun k => ht (h₁ k)
  have sub₁ : image m U₁ ⊆ image m (U₀ ∪ U₁) := by rw [image_union]; exact subset_union_right
  have sub₀ : image m U₀ ⊆ image m (U₀ ∪ U₁) := by rw [image_union]; exact subset_union_left
  have hg := pick_continuous (m := m) h.closed₀ h.closed₁ h.disjoint
  have hRs := h.resolvent.selfAdjoint
  have sa' {Q : H →L[ℂ] H} (hQ : IsStarProjection Q) (hc : ∀ x, Q (R x) = R (Q x)) :
      IsSelfAdjoint (R*Q) := by
    rw [isSelfAdjoint_iff, star_mul, hQ.isSelfAdjoint.star_eq, hRs.star_eq]
    ext x; exact hc x
  have tw {Q : H →L[ℂ] H} (hQ : IsStarProjection Q) (hc : ∀ x, Q (R x) = R (Q x)) :
      R*Q = Q*(R*Q) := by
    ext x; simp only [mul_at]; rw [hc, proj_idem hQ]
  have e₁ : cfc (pick m U₁) R*P = R*P := by
    rw [cfc_intertwine hRs (sa' hP.proj hc) (tw hP.proj hc)
      (hg.mono (union_subset h.spectrum_resolvent (s₁.trans sub₁))),
      cfc_congr (f := pick m U₁) (g := fun w => w) (a := R*P) fun w hw => pick_mem (s₁ hw),
      cfc_id' ℝ _ (sa' hP.proj hc)]
    exact (tw hP.proj hc).symm
  have e₀ : cfc (pick m U₁) R*(1-P) = 0 := by
    rw [cfc_intertwine hRs (sa' hq hc') (tw hq hc')
      (hg.mono (union_subset h.spectrum_resolvent (s₀.trans sub₀))),
      cfc_congr (f := pick m U₁) (g := fun _ => 0) (a := R*(1-P)) fun w hw =>
        pick_other h.disjoint (s₀ hw), cfc_const_zero,
      mul_zero]
  rw [mul_sub, mul_one, e₁, sub_eq_zero] at e₀
  exact e₀.symm

theorem unique (h₁ : U₁ ⊆ S) (h₀ : U₀ ⊆ Sᶜ) {Q : H →L[ℂ] H} (hP : IsSpectralProjection A S P)
    (hQ : IsSpectralProjection A S Q) : P = Q := by
  ext x
  refine h.resolvent.injective ?_
  exact congr($((h.resolvent_mul h₁ h₀ hP).trans (h.resolvent_mul h₁ h₀ hQ).symm) x)

theorem exists_projection (h₁ : U₁ ⊆ S) (h₀ : U₀ ⊆ Sᶜ) (hm₀ : m ∉ U₀) (hm₁ : m ∉ U₁) :
    ∃ P, IsSpectralProjection A S P := by
  have hRs := h.resolvent.selfAdjoint
  have hsR := h.spectrum_resolvent
  have hg : ContinuousOn (pick m U₁) (spectrum ℝ R) :=
    (pick_continuous h.closed₀ h.closed₁ h.disjoint).mono hsR
  let G := cfc (pick m U₁) R
  have hG : IsSelfAdjoint G := sa _ _
  have id' : cfc (fun w : ℝ => w) R = R := cfc_id' ℝ R hRs
  have RG : ∀ x, R (G x) = G (R x) := fun x => by
    have h1 := cfc_apply_mul (A := R) (f := fun w : ℝ => w) continuousOn_id hg x
    have h2 := cfc_apply_mul (A := R) (g := fun w : ℝ => w) hg continuousOn_id x
    rw [id'] at h1 h2
    rw [h1, h2]
    exact cfc_congr_at (fun w _ => mul_comm _ _) x
  have GG : ∀ x, G (R x) = G (G x) := fun x => by
    have h2 := cfc_apply_mul (A := R) (g := fun w : ℝ => w) hg continuousOn_id x
    rw [id'] at h2
    rw [h2, cfc_apply_mul hg hg]
    refine cfc_congr_at (fun w hw => ?_) x
    have hw := hsR hw
    rw [image_union] at hw
    rcases hw with hw | hw
    · simp only [pick_other h.disjoint hw, zero_mul]
    · simp only [pick_mem hw]
  -- the projection onto the kernel
  let N : Submodule ℂ H := LinearMap.ker (G : H →ₗ[ℂ] H)
  have hNc : IsClosed (N : Set H) := G.isClosed_ker
  let : CompleteSpace N := hNc.completeSpace_coe
  let Q := N.starProjection
  have hQ : IsStarProjection Q := isStarProjection_starProjection
  have hQN (x : H) : Q x ∈ N := N.starProjection_apply_mem x
  have hQf {x : H} (hx : x ∈ N) : Q x = x := Submodule.starProjection_eq_self_iff.mpr hx
  have GQ (x : H) : G (Q x) = 0 := hQN x
  have comm {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) (hTG : ∀ x, T (G x) = G (T x)) (x : H) :
      Q (T x) = T (Q x) := by
    have h1 : Q*T*Q = T*Q := by
      ext x
      refine hQf (x := T (Q x)) ?_
      change G (T (Q x)) = 0
      rw [← hTG, GQ, map_zero]
    have h2 := congr(star $h1)
    simp only [star_mul, hQ.isSelfAdjoint.star_eq, hT.star_eq] at h2
    exact congr($(h2.symm.trans ((mul_assoc _ _ _).symm.trans h1)) x)
  have QR := comm hRs RG
  have QG := comm hG (fun _ => rfl)
  have hP := hQ.one_sub
  have PR (x : H) : (1-Q) (R x) = R ((1-Q) x) := by
    simp only [sub_apply, one_at, QR, map_sub]
  have RP : R*(1-Q) = G := by
    ext x
    let y := R ((1-Q) x)-G ((1-Q) x)
    have h1 : Q y = y := hQf (by change G y = 0; rw [map_sub, GG, sub_self])
    have h2 : Q y = 0 := by
      rw [map_sub, QR, QG]
      simp only [sub_apply, one_at, map_sub, proj_idem hQ, sub_self, map_zero]
    have h3 : y = 0 := h1.symm.trans h2
    change R ((1-Q) x) = G x
    rw [sub_eq_zero.mp h3, sub_apply, one_at, map_sub, GQ, sub_zero]
  have RQ : R*(1-(1-Q)) = cfc (fun w => w-pick m U₁ w) R := by
    rw [cfc_sub (fun w : ℝ => w) _ R continuousOn_id hg, id', mul_sub, mul_one, RP]
  have s₁ : spectrum ℝ (R*(1-Q)) ⊆ image m U₁ := by
    rw [RP, cfc_map_spectrum _ R hRs hg]
    rintro _ ⟨w, hw, rfl⟩
    have hw := hsR hw
    rw [image_union] at hw
    rcases hw with hw | hw
    · exact .inl (pick_other h.disjoint hw)
    · rwa [pick_mem hw]
  have s₀ : spectrum ℝ (R*(1-(1-Q))) ⊆ image m U₀ := by
    rw [RQ, cfc_map_spectrum (fun w => w-pick m U₁ w) R hRs (continuousOn_id.sub hg)]
    rintro _ ⟨w, hw, rfl⟩
    have hw := hsR hw
    rw [image_union] at hw
    rcases hw with hw | hw
    · simpa only [pick_other h.disjoint hw, sub_zero] using hw
    · exact .inl (by simp only [pick_mem hw, sub_self])
  have red : ∀ x : A.domain, ∃ y : A.domain, (y : H) = (1-Q) x ∧ A y = (1-Q) (A x) :=
    h.resolvent.reduces_iff.mpr PR
  have PR' (x : H) : (1-(1-Q)) (R x) = R ((1-(1-Q)) x) := by
    simp only [sub_sub_cancel, QR]
  have red' := h.resolvent.reduces_iff.mpr PR'
  have regular {T : H →L[ℂ] H} (hT : IsStarProjection T) (hc : ∀ x, T (R x) = R (T x))
      {U : Set ℝ} (hU : m ∉ U) (hs : spectrum ℝ (R*T) ⊆ image m U) :
      partSpectrum A T ⊆ ofReal '' U := by
    intro z hz
    have hzA : z ∈ spec A := by_contra fun k =>
      hz (regular_part hT (h.resolvent.reduces_iff.mpr hc) k)
    obtain ⟨s, hs', rfl⟩ := h.cover hzA
    refine ⟨s, by_contra fun hsU => hz ?_, rfl⟩
    have hsm : s-m ≠ 0 := fun k => by
      rw [sub_eq_zero.mp k] at hs'
      exact hs'.elim hm₀ hm₁
    have := part_regular h.resolvent hT hc (inv_ne_zero hsm) fun k => by
      rcases hs k with k | k
      · exact inv_ne_zero hsm k
      · rw [inv_inv, add_sub_cancel] at k; exact hsU k
    rwa [inv_inv, add_sub_cancel] at this
  exact ⟨1-Q, hP, red, (regular hP PR hm₁ s₁).trans (image_mono h₁),
    (regular hP.one_sub PR' hm₀ s₀).trans (image_mono h₀)⟩

end Separated

end KMM
