import Conjectures.KMMTruncate

/-!
# Bounded truncations of a self-adjoint operator

The truncations have the original spectral projection and converge to the
operator on its domain.
-/

namespace KMM

open Complex ContinuousLinearMap Filter Set
open scoped InnerProductSpace LinearPMap Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A : H →ₗ.[ℂ] H} {m : ℝ} {R P : H →L[ℂ] H} {S₀ S₁ : Set ℝ} {d : ℝ}

omit [CompleteSpace H] in
/-- Strong limits of contractions may be checked on a dense set. -/
theorem strong_of_dense {a : ℕ → H →L[ℂ] H} {B : H →L[ℂ] H} {S : Set H} (hS : Dense S)
    (ha : ∀ n x, ‖a n x‖ ≤ ‖x‖) (hB : ∀ x, ‖B x‖ ≤ ‖x‖)
    (h : ∀ x ∈ S, Tendsto (fun n => a n x) atTop (𝓝 (B x))) (x : H) :
    Tendsto (fun n => a n x) atTop (𝓝 (B x)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨y, hy, hxy⟩ := hS.exists_dist_lt x (ε := ε/3) (by positivity)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (h y hy) (ε/3) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have h1 := hN n hn
  rw [dist_eq_norm] at hxy h1 ⊢
  have e : a n x-B x = a n (x-y)+(a n y-B y)-B (x-y) := by
    rw [map_sub, map_sub]; abel
  rw [e]
  calc
    _ ≤ ‖a n (x-y)‖+‖a n y-B y‖+‖B (x-y)‖ :=
      (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ < ε := by linarith [ha n (x-y), hB (x-y)]

/-- The cutoff projections tend to the identity. -/
theorem cutoff_limit (hA : IsSelfAdjoint A) (hR : IsResolvent A m R) {c : ℕ → ℝ}
    {F : ℕ → H →L[ℂ] H} (hc0 : ∀ n, 0 < c n) (hc : Tendsto c atTop (𝓝 0))
    (hF : ∀ n, Cutoff R (c n) (F n)) (x : H) : Tendsto (fun n => F n x) atTop (𝓝 x) := by
  refine strong_of_dense (B := 1) (hR.denseRange hA.dense_domain)
    (fun n => proj_norm (hF n).proj) (fun _ => le_rfl) ?_ x
  rintro _ ⟨y, rfl⟩
  rw [one_at, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (g := fun n => c n*‖y‖) (fun _ => norm_nonneg _) (fun n => ?_) ?_
  · rw [norm_sub_rev, (hF n).comm R hR.selfAdjoint (fun _ => rfl), ← map_sub]
    exact ((hF n).above y).trans
      (mul_le_mul_of_nonneg_left (proj_norm (hF n).proj.one_sub y) (hc0 n).le)
  · simpa using hc.mul_const ‖y‖

/-- The operator is bounded on the range of a cutoff projection. -/
theorem cutoff_inverse (hR : IsResolvent A m R) {c : ℝ} (hc : 0 < c) {F : H →L[ℂ] H}
    (hF : Cutoff R c F) : ∃ B : H →L[ℂ] H, IsSelfAdjoint B ∧ (∀ x, F (B x) = B x) ∧
      ∀ x, R (B x) = F x := by
  have hRs := hR.selfAdjoint
  have FR := hF.comm R hRs fun _ => rfl
  have FF := proj_idem hF.proj
  have hRF : IsSelfAdjoint (R*F) := by
    rw [isSelfAdjoint_iff, star_mul, hF.proj.isSelfAdjoint.star_eq, hRs.star_eq]
    ext x; exact FR x
  let K := R*F+(1-F)
  have hK : IsSelfAdjoint K := hRF.add hF.proj.one_sub.isSelfAdjoint
  have FK (x : H) : F (K x) = R (F x) := by
    change F (R (F x)+(x-F x)) = _
    rw [map_add, map_sub, FF, sub_self, add_zero, FR, FF]
  have h0 : (0:ℝ) ∉ spectrum ℝ K := by
    refine not_mem_of_bound hK (c := (c⁻¹+(1:ℝ)⁻¹)⁻¹) (by positivity) fun x => ?_
    rw [zero_smul, sub_zero]
    refine join_bound hF.proj hc one_pos (by rw [FK]; exact hF.below x) (le_of_eq ?_)
    rw [FK, one_mul]
    change _ = ‖R (F x)+(x-F x)-R (F x)‖
    rw [add_sub_cancel_left]
  rw [spectrum.zero_notMem_iff] at h0
  obtain ⟨u, hu⟩ := h0
  let W : H →L[ℂ] H := ↑u⁻¹
  have KW (x : H) : K (W x) = x := by
    rw [← hu, ← mul_at, u.mul_inv, one_at]
  have hW : IsSelfAdjoint W := by
    have h1 : star u = u := Units.ext (by rw [Units.coe_star, hu, hK.star_eq])
    rw [isSelfAdjoint_iff]
    change star (↑u⁻¹ : H →L[ℂ] H) = _
    rw [← Units.coe_star_inv, h1]
  refine ⟨F*W*F, ?_, fun x => FF _, fun x => ?_⟩
  · rw [isSelfAdjoint_iff, star_mul, star_mul, hF.proj.isSelfAdjoint.star_eq, hW.star_eq, mul_assoc]
  · change R (F (W (F x))) = F x
    rw [← FK, KW, FF]

/-- Bounded self-adjoint operators with the same spectral sets and the same
spectral projection, converging to the operator on its domain. -/
theorem exists_truncations (hA : IsSelfAdjoint A) (hR : IsResolvent A m R)
    (hP : IsSpectralProjection A S₁ P) (h₀ : IsClosed S₀) (h₁ : IsClosed S₁) (hd : 0 < d)
    (gap : ∀ s ∈ S₀, ∀ t ∈ S₁, d ≤ |s-t|) (n₀ : S₀.Nonempty) (n₁ : S₁.Nonempty)
    (cover : spec A ⊆ ofReal '' (S₀ ∪ S₁)) :
    ∃ T : ℕ → H →L[ℂ] H, (∀ n, Gap (T n) S₀ S₁ d ∧ part (T n) S₁ = P) ∧
      ∀ x : A.domain, Tendsto (fun n => T n x) atTop (𝓝 (A x)) := by
  obtain ⟨s₀, hs₀⟩ := n₀
  obtain ⟨s₁, hs₁⟩ := n₁
  have hRs := hR.selfAdjoint
  have PR := hR.reduces_iff.mp hP.reduces
  have PP := proj_idem hP.proj
  let c : ℕ → ℝ := fun n => 1/((n:ℝ)+1)
  have hc0 (n : ℕ) : 0 < c n := by positivity
  choose F hF using fun n => exists_cutoff hRs (hc0 n)
  choose B hB hFB hRB using fun n => cutoff_inverse hR (hc0 n) (hF n)
  have FP (n : ℕ) (x : H) : F n (P x) = P (F n x) :=
    (hF n).comm P hP.proj.isSelfAdjoint PR x
  have FF (n : ℕ) := proj_idem (hF n).proj
  have BP (n : ℕ) (x : H) : P (B n x) = B n (P x) :=
    hR.injective (by rw [← PR, hRB, hRB, FP])
  -- on the range of the cutoff the bounded operator is the original one
  have AF (n : ℕ) (x : H) : ∃ y : A.domain, (y : H) = F n x ∧ A y = B n x+m • F n x := by
    obtain ⟨y, h1, _⟩ := hR.right (B n x)
    exact ⟨y, h1.trans (hRB n x), by rw [hR.apply y _ h1, hRB]⟩
  let T : ℕ → H →L[ℂ] H := fun n =>
    B n+m • F n+s₁ • (P*(1-F n))+s₀ • ((1-P)*(1-F n))
  have hT (n : ℕ) (x : H) : T n x = B n x+m • F n x+s₁ • P (x-F n x)
      +s₀ • (x-F n x-P (x-F n x)) := rfl
  have hTs (n : ℕ) : IsSelfAdjoint (T n) := by
    have hq := (hF n).proj.one_sub.isSelfAdjoint
    have sm {X : H →L[ℂ] H} (t : ℝ) (hX : IsSelfAdjoint X) : IsSelfAdjoint (t • X) :=
      (IsSelfAdjoint.all t).smul hX
    have cm {X : H →L[ℂ] H} (hX : IsSelfAdjoint X) (h : ∀ x, F n (X x) = X (F n x)) :
        IsSelfAdjoint (X*(1-F n)) := by
      rw [isSelfAdjoint_iff, star_mul, hq.star_eq, hX.star_eq]
      ext x
      change X x-F n (X x) = X (x-F n x)
      rw [h, map_sub]
    refine (((hB n).add (sm m (hF n).proj.isSelfAdjoint)).add (sm s₁ (cm hP.proj.isSelfAdjoint
      (FP n)))).add (sm s₀ (cm hP.proj.one_sub.isSelfAdjoint fun x => ?_))
    change F n (x-P x) = F n x-P (F n x)
    rw [map_sub, FP]
  have PT (n : ℕ) (x : H) : P (T n x) = T n (P x) := by
    rw [hT, hT]
    simp only [map_add, map_sub, map_smul_of_tower, BP, FP, PP]
  have FT (n : ℕ) (x : H) : F n (T n x) = B n x+m • F n x := by
    rw [hT]
    have h1 : F n (x-F n x) = 0 := by rw [map_sub, FF, sub_self]
    simp only [map_add, map_sub, map_smul_of_tower, FP, FF, hFB, sub_self, smul_zero, add_zero]
  -- a lower bound on one range
  have bound (n : ℕ) {Q : H →L[ℂ] H} {t z : ℝ} (htz : t ≠ z) (hz : RegularOn A Q (z : ℂ))
      (hQ : ∀ x, Q x = x → Q (F n x) = F n x ∧ T n x = B n x+m • F n x+t • (x-F n x)) :
      ∃ c > 0, ∀ x, Q x = x → c*‖x‖ ≤ ‖T n x-z • x‖ := by
    obtain ⟨⟨a, ha, h⟩, -⟩ := hz
    have hb : 0 < |t-z| := abs_pos.mpr (sub_ne_zero.mpr htz)
    refine ⟨(a⁻¹+|t-z|⁻¹)⁻¹, by positivity, fun x hx => ?_⟩
    obtain ⟨q1, q2⟩ := hQ x hx
    have e1 : F n (T n x-z • x) = B n x+m • F n x-z • F n x := by
      rw [map_sub, FT, map_smul_of_tower]
    refine join_bound (hF n).proj ha hb ?_ (le_of_eq ?_)
    · obtain ⟨y, h1, h2⟩ := AF n x
      have h3 := h y (by rw [h1, q1])
      rwa [h2, h1, Complex.coe_smul, ← e1] at h3
    · rw [e1, q2, ← Real.norm_eq_abs, ← norm_smul, sub_smul, smul_sub z]
      congr 1; abel
  have reg₁ {z : ℝ} (hz : z ∉ S₁) : RegularOn A P (z : ℂ) := by
    by_contra h
    obtain ⟨s, hs, he⟩ := hP.inside h
    exact hz (ofReal_inj.mp he ▸ hs)
  have red' : ∀ x : A.domain, ∃ y : A.domain, (y : H) = (1-P) x ∧ A y = (1-P) (A x) :=
    hR.reduces_iff.mpr fun x => by
      change R x-P (R x) = R (x-P x)
      rw [PR, map_sub]
  have reg₀ {z : ℝ} (hz : z ∉ S₀) : RegularOn A (1-P) (z : ℂ) := by
    by_contra h
    obtain ⟨s, hs, he⟩ := hP.outside h
    have hsz := ofReal_inj.mp he
    subst hsz
    have : (s : ℂ) ∈ spec A := by_contra fun k => h (regular_part hP.proj.one_sub red' k)
    obtain ⟨t, ht, he⟩ := cover this
    rw [ofReal_inj] at he
    subst he
    exact ht.elim hz hs
  refine ⟨T, fun n => part_eq_of_bounds (hTs n) hP.proj (PT n) h₀ h₁ hd gap hs₀ hs₁
    (fun z hz => bound n (fun k => hz (k ▸ hs₁)) (reg₁ hz) fun x hx => ⟨by rw [← FP, hx], ?_⟩)
    (fun z hz => ?_), fun x => ?_⟩
  · rw [hT, map_sub, ← FP, hx, sub_self, smul_zero, add_zero]
  · obtain ⟨a, ha, h⟩ := bound n (Q := 1-P) (t := s₀) (z := z) (fun k => hz (k ▸ hs₀)) (reg₀ hz) fun x hx => by
      have hx' : P x = 0 := by
        have : x-P x = x := hx
        rwa [sub_eq_self] at this
      refine ⟨?_, ?_⟩
      · change F n x-P (F n x) = F n x
        rw [← FP, hx', map_zero, sub_zero]
      · rw [hT, map_sub, ← FP, hx', map_zero, sub_self, smul_zero, add_zero, sub_zero]
    exact ⟨a, ha, fun x hx => h x (by change x-P x = x; rw [hx, sub_zero])⟩
  · have lim := cutoff_limit hA hR hc0 (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) hF
    have e (n : ℕ) : T n x = F n (A x)+s₁ • P (x-F n x)+s₀ • (x-F n x-P (x-F n x)) := by
      obtain ⟨y, h1, h2⟩ := AF n x
      obtain ⟨y', h3, h4⟩ := (hR.reduces_iff (P := F n)).mpr
        (fun y => (hF n).comm R hRs (fun _ => rfl) y) x
      have : y = y' := Subtype.ext (h1.trans h3.symm)
      rw [hT, ← h2, this, h4]
    have h0 : Tendsto (fun n => (x : H)-F n x) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (x : H))).sub (lim x)
    have h1 : Tendsto (fun n => P ((x : H)-F n x)) atTop (𝓝 0) := by
      have := (P.continuous.tendsto 0).comp h0
      rwa [map_zero] at this
    have := ((lim (A x)).add (h1.const_smul s₁)).add ((h0.sub h1).const_smul s₀)
    simp only [smul_zero, add_zero, sub_zero] at this
    exact this.congr fun n => (e n).symm

end KMM
