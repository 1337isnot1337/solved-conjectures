import Conjectures.PointFiniteHilbertBalls.Touching
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# No point-finite cover of an infinite-dimensional Hilbert space by closed balls of positive radius

This file formalizes the written result of `results/point-finite-hilbert-balls/PROOF.md`. It answers
Problem 6.3 of De Bernardi, Russo and Somaglia (arXiv:2505.04267v1).

* `no_pointFinite_closedBall_covering` is Theorem 1: no infinite-dimensional real or complex Hilbert
  space has a point-finite covering by closed balls of positive radius. There is no condition on the
  density of the space or on its universe.
* `no_pointFinite_closedBall_family` is the same for indexed families, in which balls may repeat.
* `no_pointFinite_closedBall_covering_l2` is the case of `ℓ²(Γ)` for every infinite `Γ`, and
  `no_pointFinite_closedBall_covering_l2_continuum` is the case `Γ = ℝ` of Problem 6.3.
* `singletons_pointFinite` shows that positive radii are needed (Remark 3).

The steps of the proof are in four modules:

* `Slices`: Lemma 2, on countably many slices of a sphere.
* `Spheres`: Lemma 3, on balls that meet a sphere in an affine subspace.
* `GoodPairs`: Sections 3 and 4 with Lemmas 4 and 5.
* `Touching`: Lemmas 6 and 7.

This file contains the rest of Section 6 and Section 7.
-/

open Set Filter Topology Metric
open scoped InnerProductSpace

namespace PointFiniteHilbertBalls

section Real

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Statement (10) of Section 6: there is a point `e` of the sphere `E`, arbitrarily close to `z`,
near which all balls outside `𝓓` are small. -/
theorem exists_small_ball_region (hH : ¬ FiniteDimensional ℝ H) {𝓑 : Set (H × ℝ)}
    (hpf : PointFinite 𝓑) {𝓓 : Set (H × ℝ)} {Z : Submodule ℝ H} {o : H} {R : ℝ}
    (hE : SphereData 𝓓 Z o R) {z : H} (hz : z ∈ commonBoundary 𝓓) {δ₁ : ℝ} (hδ₁ : 0 < δ₁)
    (htouch : ∀ B ∈ 𝓑, B ∉ 𝓓 → ∀ x ∈ commonBoundary 𝓓, x ∈ ball z δ₁ → ‖x - B.1‖ ≤ B.2 →
        ∀ y ∈ commonBoundary 𝓓, ‖y - B.1‖ ≤ B.2 → y = x) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) :
    ∃ e ∈ commonBoundary 𝓓, ∃ κ > 0, κ ≤ R ∧ ball e κ ⊆ ball z δ₁ ∧
      ∀ B ∈ 𝓑, B ∉ 𝓓 → ∀ y ∈ ball e κ, ‖y - B.1‖ ≤ B.2 → B.2 < ρ₀ := by
  have hR := hE.pos
  obtain ⟨δ, hδ, hfin⟩ := finite_large_balls hH hpf hE hz hδ₁ htouch hρ₀
  set 𝓖 := {B ∈ 𝓑 | B ∉ 𝓓 ∧ ρ₀ ≤ B.2 ∧ ∃ x ∈ ball z δ, ‖x - B.1‖ ≤ B.2} with h𝓖
  obtain ⟨δ₂, hδ₂, hav⟩ := exists_avoid (𝓖 := {B ∈ 𝓖 | ¬ ‖z - B.1‖ ≤ B.2})
    (hfin.subset fun B hB => hB.1) (z := z) fun B hB => hB.2
  obtain ⟨e, he, hne, hed⟩ := hE.exists_near hH hz (show 0 < min (min δ δ₁) δ₂ by positivity)
  have heG : ∀ B ∈ 𝓖, ¬ ‖e - B.1‖ ≤ B.2 := by
    intro B hB heB
    by_cases hzB : ‖z - B.1‖ ≤ B.2
    · exact hne (htouch B hB.1 hB.2.1 z hz (mem_ball_self hδ₁) hzB e he heB)
    · refine hav B ⟨hB, hzB⟩ e ?_ heB
      rw [mem_ball, dist_eq_norm]; exact hed.trans_le (min_le_right _ _)
  obtain ⟨δ₃, hδ₃, hav'⟩ := exists_avoid hfin heG
  have hgap : 0 < min (min δ δ₁) δ₂ - ‖e - z‖ := sub_pos.2 hed
  set κ := min (min δ₃ R) (min (min δ δ₁) δ₂ - ‖e - z‖) with hκ
  have hκz : ∀ y ∈ ball e κ, ‖y - z‖ < min δ δ₁ := by
    intro y hy
    rw [mem_ball, dist_eq_norm] at hy
    have h1 := norm_sub_le_norm_sub_add_norm_sub y e z
    have h2 := hy.trans_le (min_le_right _ _)
    have h3 : min (min δ δ₁) δ₂ ≤ min δ δ₁ := min_le_left _ _
    linarith
  refine ⟨e, he, κ, by positivity, (min_le_left _ _).trans (min_le_right _ _), fun y hy => ?_,
    fun B hB hBD y hy hyB => ?_⟩
  · rw [mem_ball, dist_eq_norm]; exact (hκz y hy).trans_le (min_le_right _ _)
  · by_contra hρ
    refine hav' B ⟨hB, hBD, not_lt.1 hρ, y, ?_, hyB⟩ y
      (ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hy) hyB
    rw [mem_ball, dist_eq_norm]; exact (hκz y hy).trans_le (min_le_left _ _)

/-- The numerical estimate of Section 7 for the midpoint of a chord. Here `X` is its distance from
the centre of the ball and `g` is its distance from a point of `E`. -/
lemma midpoint_bound {X ρ R κ g : ℝ} (hR : 0 < R) (hρ0 : 0 < ρ) (hκ : 0 < κ) (hg0 : 0 ≤ g)
    (hρ : ρ < R / 4) (hgR : g * R ≤ 3 * κ ^ 2 / 128) (hX : X ^ 2 ≤ ρ ^ 2 - κ ^ 2 / 64) :
    X < ρ - g := by
  have hκ2 : 0 < κ ^ 2 := by positivity
  have h1 : κ ^ 2 ≤ 64 * ρ ^ 2 := by linarith [sq_nonneg X]
  have h2 : ρ ^ 2 ≤ ρ * (R / 4) := by rw [pow_two]; gcongr
  have hgρ : g < ρ := by
    have : g * R < ρ * R := by linarith [mul_pos hρ0 hR]
    exact lt_of_mul_lt_mul_right this hR.le
  have h3 : ρ * g ≤ R / 4 * g := by gcongr
  refine lt_of_pow_lt_pow_left₀ 2 (by linarith) ?_
  have h4 : (ρ - g) ^ 2 = ρ ^ 2 - 2 * (ρ * g) + g ^ 2 := by ring
  rw [h4]
  linarith [sq_nonneg g]

/-- Theorem 1 for real Hilbert spaces and balls given by pairs of a centre and a radius. -/
theorem not_covering_of_pairs [CompleteSpace H] (hH : ¬ FiniteDimensional ℝ H) {𝓑 : Set (H × ℝ)}
    (hpf : PointFinite 𝓑) (hpos : ∀ B ∈ 𝓑, 0 < B.2) (hcov : ∀ x, (ballsAt 𝓑 x).Nonempty) :
    False := by
  -- Section 3
  obtain ⟨ε, hε, x₀, hx₀, η, hη, h4⟩ :=
    exists_large_radius_region hpf hpos (uncovered_nonempty hH hpf hpos hcov)
  -- Sections 4 and 5
  obtain ⟨z, hzV, 𝓓, hgood, δ₀, hδ₀, hfin⟩ := exists_final_good hpf hpos hcov hx₀ hη
  obtain ⟨Z, o, R, hE⟩ := hgood.sphereData hpf hpos
  have hR := hE.pos
  have h𝓓 : 𝓓 ⊆ 𝓑 := fun B hB => (hgood.2.2.1 hB).1
  have hz : z ∈ commonBoundary 𝓓 := fun B hB => norm_eq_of_uncovered hgood.1 (hgood.2.2.1 hB)
  obtain ⟨δ₁, hδ₁, -, htouch⟩ := touch_only hH hpf hpos hE hgood.1 hz hδ₀ hfin
  -- Section 6
  have hzη : 0 < η - ‖z - x₀‖ := by
    rw [mem_ball, dist_eq_norm] at hzV; linarith
  obtain ⟨e, he, κ, hκ, hκR, hκz, h10⟩ := exists_small_ball_region hH hpf hE hz
    (show 0 < min δ₁ (η - ‖z - x₀‖) by positivity)
    (fun B hB hBD x hx hxd => htouch B hB hBD x hx (ball_subset_ball (min_le_left _ _) hxd))
    (show 0 < min ε (R / 4) by positivity)
  have hκV : ball e κ ⊆ ball x₀ η := by
    intro y hy
    have h1 := hκz hy
    rw [mem_ball, dist_eq_norm] at h1 ⊢
    have h2 := norm_sub_le_norm_sub_add_norm_sub y z x₀
    have h3 := h1.trans_le (min_le_right _ _)
    linarith
  have hκ1 : ball e κ ⊆ ball z δ₁ := hκz.trans (ball_subset_ball (min_le_left _ _))
  -- Section 7
  set m := o - e with hm
  have hmR : ‖m‖ = R := hE.norm_sub_eq he
  have hmZ : m ∈ Zᗮ := hE.sub_mem he
  let M := (normalSpace Z m)ᗮ
  have hM : ¬ FiniteDimensional ℝ M := not_finiteDimensional_normalSpace_orthogonal hH hE.finite m
  set d := κ ^ 2 / (128 * R ^ 2) with hd
  have hd0 : 0 < d := by positivity
  have hdR : d * R * R = κ ^ 2 / 128 := by rw [hd]; field_simp
  have hdκ : d * R ≤ κ / 128 := by
    have : d * R * R ≤ κ / 128 * R := by rw [hdR]; nlinarith
    exact le_of_mul_le_mul_right this hR
  let q := e - d • m
  have hr : 0 < κ / 4 := by positivity
  have hnear : ∀ v ∈ M, ‖v‖ = κ / 4 → q + v ∈ ball e κ := by
    intro v _ hvr
    have e1 : q + v - e = v - d • m := by simp only [q]; abel
    rw [mem_ball, dist_eq_norm, e1]
    refine (norm_sub_le _ _).trans_lt ?_
    rw [norm_smul, Real.norm_of_nonneg hd0.le, hmR, hvr]
    linarith
  -- no ball of `𝓓` meets `q + M`
  have hDA : ∀ B ∈ 𝓓, ∀ v ∈ M, ¬ ‖q + v - B.1‖ ≤ B.2 := by
    intro B hB v hv hle
    obtain ⟨hvZ, hvm⟩ := mem_normalSpace_orthogonal hv
    have hc := hE.centre_mem B hB
    have h1 : ⟪v, B.1 - e⟫_ℝ = 0 := by
      have e1 : B.1 - e = (B.1 - o) + m := by rw [hm]; abel
      rw [e1, inner_add_right, hvm, Submodule.inner_left_of_mem_orthogonal hc hvZ, add_zero]
    have h2 : ⟪m, B.1 - e⟫_ℝ = R ^ 2 := by
      have e1 : B.1 - e = (B.1 - o) + m := by rw [hm]; abel
      rw [e1, inner_add_right, real_inner_self_eq_norm_sq, hmR,
        Submodule.inner_left_of_mem_orthogonal hc hmZ, zero_add]
    have h3 := sq_add_sub e (v - d • m) B.1
    have e1 : e + (v - d • m) - B.1 = q + v - B.1 := by simp only [q]; abel
    rw [e1, he B hB, inner_sub_left, real_inner_smul_left, h1, h2] at h3
    have h4 : ‖q + v - B.1‖ ^ 2 ≤ B.2 ^ 2 := by gcongr
    have h5 : 0 < d * R ^ 2 := by positivity
    nlinarith [sq_nonneg ‖v - d • m‖]
  -- no ball that meets the sphere contains `q`
  have hq : ∀ B ∈ 𝓑, (∃ v ∈ M, ‖v‖ = κ / 4 ∧ ‖q + v - B.1‖ ≤ B.2) → ¬ ‖q - B.1‖ ≤ B.2 := by
    rintro B hB ⟨v, hv, hvr, hvB⟩ hqB
    have hBD : B ∉ 𝓓 := fun h => hDA B h v hv hvB
    have hρ0 := hpos B hB
    have hρ : B.2 < R / 4 :=
      (h10 B hB hBD _ (hnear v hv hvr) hvB).trans_le (min_le_right _ _)
    have hhalf : ‖(1 / 2 : ℝ) • v‖ = κ / 8 := by
      rw [norm_smul, hvr, Real.norm_of_nonneg (by norm_num)]; ring
    obtain ⟨s, hs0, hs1, hsE, hs2, -⟩ := hE.exists_point he (y := (1 / 2 : ℝ) • v)
      (M.smul_mem _ hv) (by rw [hhalf]; linarith)
    rw [hhalf] at hs1 hs2
    rw [← hm] at hsE hs2
    -- the midpoint is well inside the ball
    have h1 := sq_add_sub q v B.1
    have h2 := sq_add_sub q ((1 / 2 : ℝ) • v) B.1
    rw [hhalf, real_inner_smul_left] at h2
    rw [hvr] at h1
    have h3 : ‖q + v - B.1‖ ^ 2 ≤ B.2 ^ 2 := by gcongr
    have h4 : ‖q - B.1‖ ^ 2 ≤ B.2 ^ 2 := by gcongr
    have hmid : ‖q + (1 / 2 : ℝ) • v - B.1‖ ^ 2 ≤ B.2 ^ 2 - κ ^ 2 / 64 := by linarith
    -- the point of `E` near the midpoint
    set g := (s + d) * R with hg
    have hg0 : 0 ≤ g := by positivity
    have hsR : s * R * R ≤ κ ^ 2 / 64 := by
      have : s * R ^ 2 ≤ (κ / 8) ^ 2 / R ^ 2 * R ^ 2 := by gcongr
      have e1 : (κ / 8) ^ 2 / R ^ 2 * R ^ 2 = κ ^ 2 / 64 := by field_simp; norm_num
      rw [e1] at this
      linarith
    have hgR : g * R ≤ 3 * κ ^ 2 / 128 := by
      have : g * R = s * R * R + d * R * R := by rw [hg]; ring
      rw [this, hdR]; linarith
    have hmid2 : ‖q + (1 / 2 : ℝ) • v - B.1‖ < B.2 - g :=
      midpoint_bound hR hρ0 hκ hg0 hρ hgR hmid
    have hin : ‖e + ((1 / 2 : ℝ) • v + s • m) - B.1‖ < B.2 := by
      have e1 : e + ((1 / 2 : ℝ) • v + s • m) - B.1
          = (q + (1 / 2 : ℝ) • v - B.1) + (s + d) • m := by
        simp only [q, add_smul]; abel
      rw [e1]
      refine (norm_add_le _ _).trans_lt ?_
      rw [norm_smul, Real.norm_of_nonneg (by linarith), hmR]
      linarith
    have hclose : e + ((1 / 2 : ℝ) • v + s • m) ∈ ball e κ := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, ← sq_lt_sq₀ (norm_nonneg _) hκ.le]
      nlinarith
    obtain ⟨y, hy, hne, hyB⟩ := hE.exists_other hH hsE hin
    exact hne (htouch B hB hBD _ hsE (hκ1 hclose) hin.le y hy hyB.le)
  -- so the sphere contains an uncovered point
  obtain ⟨v, hv, hvr, hvS⟩ : ∃ v ∈ M, ‖v‖ = κ / 4 ∧ q + v ∈ uncovered 𝓑 := by
    by_contra hno
    push Not at hno
    obtain ⟨v, hv, hvr⟩ := exists_norm_eq hM hr
    obtain ⟨B, hB⟩ := hcov (q + v)
    refine balls_miss_sphere hpf hpos (Submodule.isClosed_orthogonal _) hM q hr subset_rfl
      (fun B hB h => power_pos (hpos B hB) (hq B hB h) _) (fun w hw hwr _ => ?_) B hB.1 v hv hvr
      hB.2
    simpa [uncovered] using hno w hw hwr
  -- but nearby uncovered points lie in large balls
  obtain ⟨δ₃, hδ₃, hav⟩ := exists_avoid ((hpf z).subset hgood.2.2.1)
    fun B hB => hDA B hB v hv
  have hve := hnear v hv hvr
  have hgap : 0 < κ - dist (q + v) e := sub_pos.2 hve
  obtain ⟨x', -, hx'd, hx'ε⟩ := h4 (q + v) hvS (hκV hve) (min δ₃ (κ - dist (q + v) e))
    (by positivity)
  obtain ⟨B, hB⟩ := hcov x'
  have hBD : B ∉ 𝓓 := fun h =>
    hav B h x' (ball_subset_ball (min_le_left _ _) hx'd) hB.2
  have hx'e : x' ∈ ball e κ := by
    rw [mem_ball] at hx'd ⊢
    have h1 := dist_triangle x' (q + v) e
    have h2 := hx'd.trans_le (min_le_right _ _)
    linarith
  have h1 := h10 B hB.1 hBD x' hx'e hB.2
  exact absurd (hx'ε B hB) (not_le.2 (h1.trans_le (min_le_left _ _)))

end Real

/-- `𝓑` is a point-finite covering of `X` by closed balls of positive radius. It is a set of
subsets of `X`, so equal balls count once. -/
structure IsPointFiniteBallCovering {X : Type*} [PseudoMetricSpace X] (𝓑 : Set (Set X)) : Prop where
  isBall : ∀ B ∈ 𝓑, ∃ (c : X) (ρ : ℝ), 0 < ρ ∧ B = closedBall c ρ
  cover : ⋃₀ 𝓑 = univ
  pointFinite : ∀ x, {B ∈ 𝓑 | x ∈ B}.Finite

section Main

variable (𝕜 : Type*) [RCLike 𝕜]

/-- **Theorem 1.** No infinite-dimensional real or complex Hilbert space has a point-finite covering
by closed balls of positive radius. -/
theorem no_pointFinite_closedBall_covering {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] (hH : ¬ FiniteDimensional 𝕜 H) :
    ¬ ∃ 𝓑 : Set (Set H), IsPointFiniteBallCovering 𝓑 := by
  rintro ⟨𝓑, h⟩
  let _ : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal 𝕜 H
  have hH' : ¬ FiniteDimensional ℝ H := by
    intro hf
    have : IsScalarTower ℝ 𝕜 H := IsScalarTower.of_algebraMap_smul fun r x => rfl
    exact hH (Module.Finite.of_restrictScalars_finite ℝ 𝕜 H)
  choose! c ρ hρ hB using h.isBall
  have hmem : ∀ B ∈ 𝓑, ∀ x, ‖x - c B‖ ≤ ρ B ↔ x ∈ B := by
    intro B hBB x
    rw [← mem_closedBall_iff_norm, ← hB B hBB]
  refine not_covering_of_pairs hH' (𝓑 := (fun B => (c B, ρ B)) '' 𝓑) ?_ ?_ ?_
  · intro x
    refine ((h.pointFinite x).image fun B => (c B, ρ B)).subset ?_
    rintro _ ⟨⟨B, hBB, rfl⟩, hx⟩
    exact ⟨B, ⟨hBB, (hmem B hBB x).1 hx⟩, rfl⟩
  · rintro _ ⟨B, hBB, rfl⟩
    exact hρ B hBB
  · intro x
    obtain ⟨B, hBB, hx⟩ := mem_sUnion.1 (h.cover ▸ mem_univ x)
    exact ⟨_, ⟨B, hBB, rfl⟩, (hmem B hBB x).2 hx⟩

/-- Theorem 1 for indexed families: a family of closed balls of positive radius that covers an
infinite-dimensional Hilbert space is not point-finite. -/
theorem no_pointFinite_closedBall_family {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] (hH : ¬ FiniteDimensional 𝕜 H) {ι : Type*}
    (c : ι → H) (ρ : ι → ℝ) (hρ : ∀ i, 0 < ρ i) (hcov : ⋃ i, closedBall (c i) (ρ i) = univ) :
    ∃ x, {i | x ∈ closedBall (c i) (ρ i)}.Infinite := by
  by_contra hno
  push Not at hno
  refine no_pointFinite_closedBall_covering 𝕜 hH ⟨range fun i => closedBall (c i) (ρ i), ?_, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact ⟨c i, ρ i, hρ i, rfl⟩
  · rw [sUnion_range, hcov]
  · intro x
    refine ((hno x).image fun i => closedBall (c i) (ρ i)).subset ?_
    rintro _ ⟨⟨i, rfl⟩, hx⟩
    exact ⟨i, hx, rfl⟩

/-- For infinite `Γ` the space `ℓ²(Γ)` has no point-finite covering by closed balls of positive
radius. This is the part of Klee's Question 2.6 about closed balls and `p = 2`. -/
theorem no_pointFinite_closedBall_covering_l2 (Γ : Type*) [Infinite Γ] :
    ¬ ∃ 𝓑 : Set (Set (lp (fun _ : Γ => 𝕜) 2)), IsPointFiniteBallCovering 𝓑 := by
  refine no_pointFinite_closedBall_covering 𝕜 fun h => ?_
  let b : HilbertBasis Γ 𝕜 (lp (fun _ : Γ => 𝕜) 2) := .ofRepr (LinearIsometryEquiv.refl 𝕜 _)
  have := b.orthonormal.linearIndependent.finite
  exact not_finite Γ

/-- Problem 6.3 of De Bernardi, Russo and Somaglia: `ℓ²(𝔠)`, with the real line as index set of
cardinality `𝔠`, has no point-finite covering by closed balls of positive radius. -/
theorem no_pointFinite_closedBall_covering_l2_continuum :
    ¬ ∃ 𝓑 : Set (Set (lp (fun _ : ℝ => ℝ) 2)), IsPointFiniteBallCovering 𝓑 :=
  no_pointFinite_closedBall_covering_l2 ℝ ℝ

end Main

/-- Remark 3: with radius `0` allowed, the set of all single points is a point-finite covering by
closed balls. -/
theorem singletons_pointFinite (X : Type*) [MetricSpace X] :
    let 𝓑 : Set (Set X) := range fun x => {x}
    (∀ B ∈ 𝓑, ∃ c : X, B = closedBall c 0) ∧ ⋃₀ 𝓑 = univ ∧ ∀ x, {B ∈ 𝓑 | x ∈ B}.Finite := by
  refine ⟨?_, ?_, fun x => (finite_singleton ({x} : Set X)).subset ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨x, closedBall_zero.symm⟩
  · rw [sUnion_range, iUnion_of_singleton]
  · rintro _ ⟨⟨y, rfl⟩, hx⟩
    rw [mem_singleton_iff.1 hx]
    exact mem_singleton _

/-- Every finite-dimensional real or complex normed space has a point-finite covering by closed
balls of radius `1`. So the conditions of `IsPointFiniteBallCovering` can be met, and the dimension
hypothesis of Theorem 1 is needed. -/
theorem exists_pointFinite_closedBall_covering_of_finiteDimensional (𝕜 : Type*) [RCLike 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E] :
    ∃ 𝓑 : Set (Set E), IsPointFiniteBallCovering 𝓑 := by
  have : ProperSpace E := FiniteDimensional.proper 𝕜 E
  obtain ⟨N, -, hN⟩ := zorn_subset_nonempty {N : Set E | N.Pairwise fun x y => 1 < dist x y}
    (fun C hC hch _ => ⟨⋃₀ C, (pairwise_sUnion hch.directedOn).2 hC,
      fun s hs => subset_sUnion_of_mem hs⟩) ∅ (by simp)
  refine ⟨(fun c => closedBall c 1) '' N, ?_, ?_, fun x => ?_⟩
  · rintro _ ⟨c, -, rfl⟩
    exact ⟨c, 1, one_pos, rfl⟩
  · refine eq_univ_of_forall fun x => ?_
    by_contra hx
    have hfar : ∀ c ∈ N, 1 < dist x c := by
      intro c hc
      by_contra h
      exact hx ⟨_, ⟨c, hc, rfl⟩, not_lt.1 h⟩
    have hins : (insert x N).Pairwise fun x y => 1 < dist x y :=
      hN.prop.insert fun c hc _ => ⟨hfar c hc, dist_comm x c ▸ hfar c hc⟩
    have hxN : x ∈ N := hN.le_of_ge hins (subset_insert x N) (mem_insert x N)
    have := hfar x hxN
    rw [dist_self] at this
    linarith
  · have hfin : (N ∩ closedBall x 1).Finite := by
      obtain ⟨t, -, htf, ht⟩ :=
        (isCompact_closedBall x 1).finite_cover_balls (show (0 : ℝ) < 1 / 2 by norm_num)
      refine Set.Finite.subset (htf.biUnion (t := fun a => N ∩ ball a (1 / 2)) fun a _ => ?_) ?_
      · refine Set.Subsingleton.finite fun p hp q hq => ?_
        by_contra hne
        have h1 := hN.prop hp.1 hq.1 hne
        have h2 := dist_triangle_right p q a
        have h3 := mem_ball.1 hp.2
        have h4 := mem_ball.1 hq.2
        linarith
      · rintro p ⟨hpN, hp⟩
        obtain ⟨a, ha, hpa⟩ := mem_iUnion₂.1 (ht hp)
        exact mem_iUnion₂.2 ⟨a, ha, hpN, hpa⟩
    refine (hfin.image fun c => closedBall c 1).subset ?_
    rintro _ ⟨⟨c, hc, rfl⟩, hx⟩
    exact ⟨c, ⟨hc, by rw [mem_closedBall, dist_comm]; exact hx⟩, rfl⟩

/-- A real or complex Hilbert space has a point-finite covering by closed balls of positive radius
if and only if its dimension is finite. -/
theorem exists_pointFinite_closedBall_covering_iff (𝕜 : Type*) [RCLike 𝕜] {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] :
    (∃ 𝓑 : Set (Set H), IsPointFiniteBallCovering 𝓑) ↔ FiniteDimensional 𝕜 H := by
  refine ⟨fun h => ?_, fun _ => ?_⟩
  · by_contra hH
    exact no_pointFinite_closedBall_covering 𝕜 hH h
  · exact exists_pointFinite_closedBall_covering_of_finiteDimensional 𝕜

end PointFiniteHilbertBalls
