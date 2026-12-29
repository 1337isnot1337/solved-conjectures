import Conjectures.VolterraValues.Family
import Conjectures.VolterraValues.Interp
import Conjectures.VolterraValues.Small

/-!
# Removing the zeros over the part of a polar set in one disc

The main step in one parameter. Let `P` be a compact polar set and let `B` be a closed disc whose
boundary circle avoids `P`. The logarithm of the family has coefficients `ℓ k`. Hermite
interpolation at the zeros of polynomials that are very small on `P` gives functions `b k`,
holomorphic on the whole domain, which are very close to `ℓ k` on `P ∩ B`, very small on `P \ B`,
and not too large on a given compact set `K`. The new family has the logarithm `∑ (ℓ k - b k) u ^ k`
up to a cut-off.
-/

open Set Metric Filter Topology

namespace VolterraValues

/-- The functions `b k` for the modification. -/
lemma exists_corrections {D : Set ℂ} (hD : IsOpen D) {c : ℂ → ℕ → ℂ} (hc : Fam D c) {P K : Set ℂ}
    (hP : IsCompact P) (hPD : P ⊆ D) (hcap : DiscriminantsAndCapacity.logCapacity P = 0)
    (hPne : P.Nonempty) (hK : IsCompact K) {q : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hQ : closedBall q ρ ⊆ D) (hdisj : Disjoint (sphere q ρ) P) {R₀ R : ℝ} (hR₀ : 0 < R₀)
    (hR : 0 < R) {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h D) (hh0 : ∀ z ∈ closedBall q ρ, h z ≠ 0)
    {C σ : ℝ} (hσ : 0 < σ) (hσR : σ * R₀ < 1)
    (hbd : ∀ k, ∀ ζ ∈ sphere q ρ, ∀ z ∈ K, ‖h z‖ ^ k * ‖logSeq (c ζ) k‖ ≤ C * (σ * ‖h ζ‖) ^ k) :
    ∃ b : ℕ → ℂ → ℂ, (∀ k, DifferentiableOn ℂ (b k) D) ∧
      (∃ C₁ σ₁, 0 ≤ C₁ ∧ 0 < σ₁ ∧ σ₁ * R₀ < 1 ∧ ∀ z ∈ K, ∀ k, ‖b k z‖ ≤ C₁ * σ₁ ^ k) ∧
      ∃ C₂ β, 0 ≤ C₂ ∧ 0 < β ∧ β * R < 1 ∧
        (∀ z ∈ P \ closedBall q ρ, ∀ k, ‖b k z‖ ≤ C₂ * β ^ k) ∧
        ∀ z ∈ P ∩ closedBall q ρ, ∀ k, ‖logSeq (c z) k - b k z‖ ≤ C₂ * β ^ k := by
  have hSc : IsCompact (sphere q ρ) := isCompact_sphere q ρ
  have hSD : sphere q ρ ⊆ D := sphere_subset_closedBall.trans hQ
  have hSne : (sphere q ρ).Nonempty := NormedSpace.sphere_nonempty.2 hρ.le
  -- the distance from the circle to `P`
  obtain ⟨δ, hδ, hδd⟩ : ∃ δ > 0, ∀ ζ ∈ sphere q ρ, ∀ x ∈ P, δ ≤ ‖ζ - x‖ := by
    obtain ⟨δ, hδ, h1⟩ := Metric.exists_pos_forall_lt_edist hSc hP.isClosed hdisj
    refine ⟨δ, by exact_mod_cast hδ, fun ζ hζ x hx => ?_⟩
    have h2 := (h1 ζ hζ x hx).le
    rw [edist_nndist, ENNReal.coe_le_coe] at h2
    rw [← dist_eq_norm, ← coe_nndist]
    exact_mod_cast h2
  -- a large disc
  obtain ⟨L, hL, hKL, hPL⟩ : ∃ L, ρ + 1 ≤ L ∧ K ⊆ closedBall q L ∧ P ⊆ closedBall q L := by
    obtain ⟨L₁, h1⟩ := hK.isBounded.subset_closedBall q
    obtain ⟨L₂, h2⟩ := hP.isBounded.subset_closedBall q
    exact ⟨max (ρ + 1) (max L₁ L₂), le_max_left _ _,
      h1.trans (closedBall_subset_closedBall ((le_max_left _ _).trans (le_max_right _ _))),
      h2.trans (closedBall_subset_closedBall ((le_max_right _ _).trans (le_max_right _ _)))⟩
  have hL0 : 0 < L := by linarith
  -- constants
  obtain ⟨σ₁, hσσ, hσR₁⟩ := exists_rate hR₀.le hσR
  have hσ₁ : 0 < σ₁ := hσ.trans hσσ
  set lam := σ₁ / σ with hlam
  have hlam1 : 1 < lam := (one_lt_div hσ).2 hσσ
  obtain ⟨m', hm'⟩ := pow_unbounded_of_one_lt (2 * L / δ) hlam1
  set m := m' + 1 with hm
  have hmΛ : 2 * L / δ ≤ lam ^ m := hm'.le.trans (pow_le_pow_right₀ hlam1.le (Nat.le_succ _))
  obtain ⟨C₀, κ, hC₀, hκ, -, hlogb⟩ := hc.log_bound hD (hSc.union hP) (union_subset hSD hPD) le_rfl
    fun z _ u hu => by rw [norm_le_zero_iff.1 hu, ev_zero, hc.zero]; exact one_ne_zero
  obtain ⟨hmin, hhm, hhmin⟩ : ∃ t > 0, ∀ ζ ∈ sphere q ρ, t ≤ ‖h ζ‖ := by
    obtain ⟨ζ, hζ, hle⟩ := hSc.exists_isMinOn hSne (hh.continuousOn.mono hSD).norm
    exact ⟨‖h ζ‖, norm_pos_iff.2 (hh0 ζ (sphere_subset_closedBall hζ)), fun x hx => hle hx⟩
  obtain ⟨H', hH'⟩ := hP.exists_bound_of_continuousOn (hh.continuousOn.mono hPD)
  set H := |H'| with hH
  have hHb : ∀ z ∈ P, ‖h z‖ ≤ H := fun z hz => (hH' z hz).trans (le_abs_self _)
  set B := H * κ / hmin + 1 with hB
  have hB0 : 0 < B := by positivity
  set θ := 1 / (4 * (B + 1) * (R + 1)) with hθ
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ ≤ 1 := by
    rw [hθ, div_le_one (by positivity)]
    nlinarith [mul_pos hB0 hR]
  have hβR : B * θ * R < 1 := by
    rw [hθ, mul_one_div, div_mul_eq_mul_div, div_lt_one (by positivity)]
    nlinarith [mul_pos hB0 hR]
  -- the small polynomial
  obtain ⟨N, hN, x, hxP, hx⟩ := exists_small_zeros hP hPne hcap (ε := δ * θ ^ m) (by positivity)
  set W : ℂ → ℝ := fun z => ∏ i, ‖z - x i‖ with hW
  have hW0 : ∀ z, 0 ≤ W z := fun z => Finset.prod_nonneg fun i _ => norm_nonneg _
  set j : ℕ → ℕ := fun k => k / (N * m) with hj
  have hNm : 0 < N * m := Nat.mul_pos hN (Nat.succ_pos _)
  set p : ℕ → Polynomial ℂ := fun k => (∏ i, (Polynomial.X - Polynomial.C (x i))) ^ j k with hp
  have hpe : ∀ k z, ‖(p k).eval z‖ = W z ^ j k := by
    intro k z
    simp only [hp, hW, Polynomial.eval_pow, Polynomial.eval_prod, norm_pow, norm_prod]
    simp
  have hWS : ∀ ζ ∈ sphere q ρ, δ ^ N ≤ W ζ := fun ζ hζ => by
    have := Finset.prod_le_prod₀ (s := (Finset.univ : Finset (Fin N))) (f := fun _ => δ)
      (g := fun i => ‖ζ - x i‖) (fun i _ => hδ.le) fun i _ => hδd ζ hζ _ (hxP i)
    simpa using this
  have hWL : ∀ ζ ∈ sphere q L, W ζ ≤ (2 * L) ^ N := fun ζ hζ => by
    have := Finset.prod_le_prod₀ (s := (Finset.univ : Finset (Fin N)))
      (f := fun i => ‖ζ - x i‖) (g := fun _ => 2 * L) (fun i _ => norm_nonneg _) fun i _ => by
        have h1 : dist ζ q = L := hζ
        have h2 : dist (x i) q ≤ L := hPL (hxP i)
        rw [← dist_eq_norm]
        linarith [dist_triangle_right ζ (x i) q]
    simpa using this
  -- the functions that are interpolated
  set g : ℕ → ℂ → ℂ := fun k ζ => logSeq (c ζ) k / h ζ ^ k with hg
  have hgd : ∀ k, DifferentiableOn ℂ (g k) (closedBall q ρ) := fun k =>
    ((differentiableOn_logSeq hc.diff k).mono hQ).div ((hh.mono hQ).pow k)
      fun z hz => pow_ne_zero _ (hh0 z hz)
  choose ζ₀ hζ₀ hmax using fun k => hSc.exists_isMaxOn hSne
    ((hgd k).continuousOn.mono sphere_subset_closedBall).norm
  set G : ℕ → ℝ := fun k => ‖g k (ζ₀ k)‖ with hG
  have hGle : ∀ k, ∀ ζ ∈ sphere q ρ, ‖g k ζ‖ ≤ G k := fun k ζ hζ => hmax k hζ
  have hhζ : ∀ k, 0 < ‖h (ζ₀ k)‖ := fun k => hhm.trans_le (hhmin _ (hζ₀ k))
  have hGe : ∀ k, G k = ‖logSeq (c (ζ₀ k)) k‖ / ‖h (ζ₀ k)‖ ^ k := fun k => by
    simp [hG, hg, norm_pow]
  choose I hI1 hI2 hI3 using fun k => exists_interp (p k) hρ (hgd k) (hGle k)
    (m₀ := (δ ^ N) ^ j k) (L := L) (M := ((2 * L) ^ N) ^ j k) (by positivity)
    (fun ζ hζ => by rw [hpe]; exact pow_le_pow_left₀ (by positivity) (hWS ζ hζ) _) hL
    (fun ζ hζ => by rw [hpe]; exact pow_le_pow_left₀ (hW0 ζ) (hWL ζ hζ) _)
  -- the growth of the polynomials
  have hgrow : ∀ k, ((2 * L) ^ N) ^ j k / (δ ^ N) ^ j k ≤ lam ^ k := by
    intro k
    rw [← div_pow, ← div_pow, ← pow_mul]
    calc (2 * L / δ) ^ (N * j k) ≤ (lam ^ m) ^ (N * j k) :=
          pow_le_pow_left₀ (by positivity) hmΛ _
      _ = lam ^ (N * m * (k / (N * m))) := by rw [← pow_mul]; congr 1; simp only [hj]; ring
      _ ≤ lam ^ k := pow_le_pow_right₀ hlam1.le (Nat.mul_div_le _ _)
  have hsmall : ∀ k, ∀ z ∈ P, ‖(p k).eval z‖ / (δ ^ N) ^ j k ≤ θ ^ k / θ ^ (N * m) := by
    intro k z hz
    rw [hpe, ← div_pow]
    have h1 : W z / δ ^ N ≤ (θ ^ m) ^ N := by
      rw [div_le_iff₀ (by positivity), ← mul_pow, mul_comm]; exact hx z hz
    rw [le_div_iff₀ (by positivity)]
    calc _ ≤ ((θ ^ m) ^ N) ^ j k * θ ^ (N * m) := by
          refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ?_ h1 _) (by positivity)
          exact div_nonneg (hW0 z) (by positivity)
      _ = θ ^ (N * m * (k / (N * m)) + N * m) := by
          rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; simp only [hj]; ring
      _ ≤ θ ^ k := by
          refine pow_le_pow_of_le_one hθ0.le hθ1 ?_
          have := Nat.div_add_mod k (N * m)
          have := Nat.mod_lt k hNm
          omega
  -- the size of the coefficients on `P`
  have hHG : ∀ k, ∀ z ∈ P, ‖h z‖ ^ k * G k ≤ C₀ * B ^ k := by
    intro k z hz
    rw [hGe]
    have h1 : ‖logSeq (c (ζ₀ k)) k‖ / ‖h (ζ₀ k)‖ ^ k ≤ C₀ * κ ^ k / hmin ^ k :=
      div_le_div₀ (by positivity) (hlogb _ (Or.inl (hζ₀ k)) k) (by positivity)
        (pow_le_pow_left₀ hhm.le (hhmin _ (hζ₀ k)) _)
    calc _ ≤ H ^ k * (C₀ * κ ^ k / hmin ^ k) := mul_le_mul
          (pow_le_pow_left₀ (norm_nonneg _) (hHb z hz) _) h1 (by positivity) (by positivity)
      _ = C₀ * (H * κ / hmin) ^ k := by rw [div_pow, mul_pow]; ring
      _ ≤ C₀ * B ^ k := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
          (by rw [hB]; linarith) _) hC₀
  set C₂ := ρ * C₀ / (θ ^ (N * m) * δ) with hC₂
  have hfinal : ∀ k, ∀ z ∈ P,
      ‖h z‖ ^ k * (ρ * G k * (‖(p k).eval z‖ / (δ ^ N) ^ j k) / δ) ≤ C₂ * (B * θ) ^ k := by
    intro k z hz
    calc _ = ρ / δ * (‖h z‖ ^ k * G k) * (‖(p k).eval z‖ / (δ ^ N) ^ j k) := by ring
      _ ≤ ρ / δ * (C₀ * B ^ k) * (θ ^ k / θ ^ (N * m)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left (hHG k z hz) (by positivity))
            (hsmall k z hz) (by positivity) (by positivity)
      _ = _ := by rw [hC₂, mul_pow]; field_simp
  refine ⟨fun k z => h z ^ k * (I k).eval z, fun k =>
    (hh.pow k).mul (I k).differentiable.differentiableOn, ⟨2 * (ρ * |C|), σ₁, by positivity, hσ₁,
      hσR₁, fun z hz k => ?_⟩, C₂, B * θ, by positivity, by positivity, hβR,
      fun z hz k => ?_, fun z hz k => ?_⟩
  · have h1 := hI3 k z (hKL hz)
    have h2 : ‖h z‖ ^ k * G k ≤ |C| * σ ^ k := by
      rw [hGe, ← mul_div_assoc, div_le_iff₀ (pow_pos (hhζ k) k), mul_assoc, ← mul_pow]
      exact (hbd k _ (hζ₀ k) z hz).trans
        (mul_le_mul_of_nonneg_right (le_abs_self _) (by have := hhζ k; positivity))
    have h3 : 1 + ((2 * L) ^ N) ^ j k / (δ ^ N) ^ j k ≤ 2 * lam ^ k := by
      have := one_le_pow₀ hlam1.le (n := k)
      linarith [hgrow k]
    rw [norm_mul, norm_pow]
    calc _ ≤ ‖h z‖ ^ k * (ρ * G k * (1 + ((2 * L) ^ N) ^ j k / (δ ^ N) ^ j k)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ρ * (‖h z‖ ^ k * G k) * (1 + ((2 * L) ^ N) ^ j k / (δ ^ N) ^ j k) := by ring
      _ ≤ ρ * (|C| * σ ^ k) * (2 * lam ^ k) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h2 hρ.le) h3 (by positivity) (by positivity)
      _ = 2 * (ρ * |C|) * (σ * lam) ^ k := by rw [mul_pow]; ring
      _ = _ := by rw [hlam, mul_div_cancel₀ _ hσ.ne']
  · rw [norm_mul, norm_pow]
    refine le_trans (mul_le_mul_of_nonneg_left (hI2 k z hz.2 δ hδ fun ζ hζ => hδd ζ hζ z hz.1)
      (by positivity)) (hfinal k z hz.1)
  · have hzb : z ∈ ball q ρ := by
      refine lt_of_le_of_ne hz.2 fun h1 => Set.disjoint_left.1 hdisj h1 hz.1
    have h1 : logSeq (c z) k = h z ^ k * g k z := by
      simp only [hg]; rw [mul_div_cancel₀ _ (pow_ne_zero k (hh0 z hz.2))]
    rw [h1, ← mul_sub, norm_mul, norm_pow, norm_sub_rev]
    exact le_trans (mul_le_mul_of_nonneg_left (hI1 k z hzb δ hδ fun ζ hζ => hδd ζ hζ z hz.1)
      (by positivity)) (hfinal k z hz.1)

/-- **The step for one disc.** The new family is close to the old one on `K` for `|u| ≤ R₀` and on
the part of `P` outside the disc for `|u| ≤ R`, and has no zeros with `|u| ≤ R` over the part of
`P` in the disc. -/
theorem disc_step {D : Set ℂ} (hD : IsOpen D) {c : ℂ → ℕ → ℂ} (hc : Fam D c) {P K : Set ℂ}
    (hP : IsCompact P) (hPD : P ⊆ D) (hcap : DiscriminantsAndCapacity.logCapacity P = 0)
    (hK : IsCompact K) (hKD : K ⊆ D) {q : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hQ : closedBall q ρ ⊆ D) (hdisj : Disjoint (sphere q ρ) P) {R₀ R : ℝ} (hR₀ : 0 < R₀)
    (hR : 0 < R) {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h D) (hh0 : ∀ z ∈ closedBall q ρ, h z ≠ 0)
    {C σ : ℝ} (hσ : 0 < σ) (hσR : σ * R₀ < 1)
    (hbd : ∀ k, ∀ ζ ∈ sphere q ρ, ∀ z ∈ K, ‖h z‖ ^ k * ‖logSeq (c ζ) k‖ ≤ C * (σ * ‖h ζ‖) ^ k)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ c' : ℂ → ℕ → ℂ, Fam D c' ∧
      (∀ z ∈ K, ∀ u, ‖u‖ ≤ R₀ → ‖ev (c' z) u - ev (c z) u‖ ≤ ε) ∧
      (∀ z ∈ P \ closedBall q ρ, ∀ u, ‖u‖ ≤ R → ‖ev (c' z) u - ev (c z) u‖ ≤ ε) ∧
      ∀ z ∈ P ∩ closedBall q ρ, ∀ u, ‖u‖ ≤ R → ev (c' z) u ≠ 0 := by
  rcases P.eq_empty_or_nonempty with rfl | hPne
  · exact ⟨c, hc, fun z _ u _ => by simpa using hε.le, fun z hz => absurd hz.1 (by simp),
      fun z hz => absurd hz.1 (by simp)⟩
  obtain ⟨b, hb, ⟨C₁, σ₁, hC₁, hσ₁, hσR₁, h1⟩, C₂, β, hC₂, hβ, hβR, h2, h3⟩ :=
    exists_corrections hD hc hP hPD hcap hPne hK hρ hQ hdisj hR₀ hR hh hh0 hσ hσR hbd
  obtain ⟨m₁, hm₁⟩ := approx_step hc hK hKD le_rfl hC₁ hσ₁ hR₀ hσR₁ h1 hε
  obtain ⟨m₂, hm₂⟩ := approx_step hc hP hPD sdiff_subset hC₂ hβ hR hβR h2 hε
  obtain ⟨T₁, hT₁⟩ := hm₁ (max m₁ m₂) (le_max_left _ _)
  obtain ⟨T₂, hT₂⟩ := hm₂ (max m₁ m₂) (le_max_right _ _)
  obtain ⟨T₃, hT₃⟩ := zero_free_step hc hD hP hPD inter_subset_left hC₂ hβ hR hβR h3 (max m₁ m₂)
  exact ⟨cutSeq c b (max m₁ m₂) (T₁ + T₂ + T₃ + 1), fam_cutSeq hc hb _ (by omega),
    hT₁ _ (by omega), hT₂ _ (by omega), hT₃ _ (by omega)⟩

end VolterraValues
