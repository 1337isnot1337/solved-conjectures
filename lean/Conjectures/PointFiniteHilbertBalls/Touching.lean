import Conjectures.PointFiniteHilbertBalls.GoodPairs

/-!
# Balls near the sphere of a good pair

This file covers Section 5 and the first part of Section 6 of
`results/point-finite-hilbert-balls/PROOF.md`.

* `SphereData.exists_point`: formula (9), which gives points of the sphere `E` near `e ∈ E`.
* `touch_only`: Lemma 6. Near `z` every point of `E` is uncovered, and a ball outside `𝓓` that
  contains a point of `E` near `z` contains no other point of `E`.
* `finite_large_balls`: Lemma 7. For every `ρ₀ > 0` only finitely many balls outside `𝓓` of radius at
  least `ρ₀` meet a small enough ball around `z`.
-/

open Set Filter Topology Metric
open scoped InnerProductSpace

namespace PointFiniteHilbertBalls

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The space `N` of formula (8), spanned by `Z` and `m`. -/
def normalSpace (Z : Submodule ℝ H) (m : H) : Submodule ℝ H := Z ⊔ Submodule.span ℝ {m}

lemma mem_normalSpace_orthogonal {Z : Submodule ℝ H} {m v : H} (hv : v ∈ (normalSpace Z m)ᗮ) :
    v ∈ Zᗮ ∧ ⟪v, m⟫_ℝ = 0 := by
  refine ⟨Submodule.orthogonal_le le_sup_left hv, ?_⟩
  exact Submodule.inner_left_of_mem_orthogonal
    (le_sup_right (a := Z) (Submodule.mem_span_singleton_self m)) hv

lemma finiteDimensional_normalSpace {Z : Submodule ℝ H} (hZ : FiniteDimensional ℝ Z) (m : H) :
    FiniteDimensional ℝ (normalSpace Z m) := by
  unfold normalSpace; infer_instance

lemma not_finiteDimensional_normalSpace_orthogonal (hH : ¬ FiniteDimensional ℝ H)
    {Z : Submodule ℝ H} (hZ : FiniteDimensional ℝ Z) (m : H) :
    ¬ FiniteDimensional ℝ (normalSpace Z m)ᗮ := by
  have := finiteDimensional_normalSpace hZ m
  exact not_finiteDimensional_orthogonal hH _

omit [InnerProductSpace ℝ H] in
/-- Finitely many closed balls that do not contain `z` stay away from a neighbourhood of `z`. -/
lemma exists_avoid {𝓖 : Set (H × ℝ)} (h𝓖 : 𝓖.Finite) {z : H}
    (hz : ∀ B ∈ 𝓖, ¬ ‖z - B.1‖ ≤ B.2) :
    ∃ δ > 0, ∀ B ∈ 𝓖, ∀ y ∈ ball z δ, ¬ ‖y - B.1‖ ≤ B.2 := by
  have : ∀ᶠ y in 𝓝 z, ∀ B ∈ 𝓖, ¬ ‖y - B.1‖ ≤ B.2 := by
    rw [eventually_all_finite h𝓖]
    intro B hB
    have hc : ContinuousAt (fun y : H => ‖y - B.1‖) z := by fun_prop
    filter_upwards [hc.eventually (lt_mem_nhds (not_le.1 (hz B hB)))] with y hy using not_le.2 hy
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff_ball.1 this
  exact ⟨δ, hδ, fun B hB y hy => h y hy B hB⟩

namespace SphereData

variable {𝓓 : Set (H × ℝ)} {Z : Submodule ℝ H} {o : H} {R : ℝ}

lemma norm_sub_eq (hE : SphereData 𝓓 Z o R) {e : H} (he : e ∈ commonBoundary 𝓓) :
    ‖o - e‖ = R := by
  rw [norm_sub_rev]; exact ((hE.mem_iff e).1 he).2

lemma sub_mem (hE : SphereData 𝓓 Z o R) {e : H} (he : e ∈ commonBoundary 𝓓) : o - e ∈ Zᗮ := by
  rw [← neg_sub]; exact Zᗮ.neg_mem ((hE.mem_iff e).1 he).1

/-- Formula (9). -/
lemma exists_point (hE : SphereData 𝓓 Z o R) {e : H} (he : e ∈ commonBoundary 𝓓) {y : H}
    (hy : y ∈ (normalSpace Z (o - e))ᗮ) (hyR : ‖y‖ ≤ R) :
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ ‖y‖ ^ 2 / R ^ 2 ∧ e + (y + s • (o - e)) ∈ commonBoundary 𝓓 ∧
      ‖y + s • (o - e)‖ ^ 2 ≤ 2 * ‖y‖ ^ 2 ∧ ‖y‖ ^ 2 ≤ ‖y + s • (o - e)‖ ^ 2 := by
  have hR := hE.pos
  have hm := hE.norm_sub_eq he
  have hmZ := hE.sub_mem he
  obtain ⟨hyZ, hym⟩ := mem_normalSpace_orthogonal hy
  set m := o - e with hmdef
  have ha0 : 0 ≤ ‖y‖ ^ 2 / R ^ 2 := by positivity
  have ha1 : ‖y‖ ^ 2 / R ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]; gcongr
  have haR : ‖y‖ ^ 2 / R ^ 2 * R ^ 2 = ‖y‖ ^ 2 := by field_simp
  set a := ‖y‖ ^ 2 / R ^ 2 with ha
  have hq0 := Real.sqrt_nonneg (1 - a)
  have hq2 : √(1 - a) ^ 2 = 1 - a := Real.sq_sqrt (by linarith)
  set q := √(1 - a) with hq
  have hq1 : q ≤ 1 := by nlinarith
  have hqa : 1 - a ≤ q := by nlinarith
  have hnorm : ∀ c : ℝ, ‖y + c • m‖ ^ 2 = ‖y‖ ^ 2 + c ^ 2 * R ^ 2 := by
    intro c
    rw [norm_add_sq_real, real_inner_smul_right, hym, norm_smul, mul_pow, Real.norm_eq_abs,
      sq_abs, hm]
    ring
  refine ⟨1 - q, by linarith, by linarith, (hE.mem_iff _).2 ⟨?_, ?_⟩, ?_, ?_⟩
  · have e1 : e + (y + (1 - q) • m) - o = y + (-q) • m := by
      rw [sub_smul, one_smul, neg_smul, hmdef]; abel
    rw [e1]
    exact Zᗮ.add_mem hyZ (Zᗮ.smul_mem _ hmZ)
  · have e1 : e + (y + (1 - q) • m) - o = y + (-q) • m := by
      rw [sub_smul, one_smul, neg_smul, hmdef]; abel
    rw [e1, ← sq_eq_sq₀ (norm_nonneg _) hR.le, hnorm, neg_sq, hq2]
    linarith
  · rw [hnorm]
    have : (1 - q) ^ 2 ≤ a := by nlinarith
    nlinarith [sq_nonneg R]
  · rw [hnorm]
    nlinarith [mul_nonneg (sq_nonneg (1 - q)) (sq_nonneg R)]

/-- No point of `E` is isolated. -/
lemma exists_near (hH : ¬ FiniteDimensional ℝ H) (hE : SphereData 𝓓 Z o R) {e : H}
    (he : e ∈ commonBoundary 𝓓) {ε : ℝ} (hε : 0 < ε) :
    ∃ y ∈ commonBoundary 𝓓, y ≠ e ∧ ‖y - e‖ < ε := by
  have hR := hE.pos
  obtain ⟨v, hv, hvn⟩ := exists_norm_eq
    (not_finiteDimensional_normalSpace_orthogonal hH hE.finite (o - e))
    (show 0 < min R (ε / 2) by positivity)
  obtain ⟨s, -, -, h1, h2, h3⟩ := hE.exists_point he hv (hvn ▸ min_le_left _ _)
  have hpos : 0 < min R (ε / 2) := by positivity
  have hle : min R (ε / 2) ≤ ε / 2 := min_le_right _ _
  rw [hvn] at h2 h3
  refine ⟨_, h1, fun h => ?_, ?_⟩
  · have h0 : v + s • (o - e) = 0 := by simpa using h
    rw [h0, norm_zero] at h3
    nlinarith
  · rw [add_sub_cancel_left, ← sq_lt_sq₀ (norm_nonneg _) hε.le]
    nlinarith

/-- An open ball that contains a point of `E` contains another one. -/
lemma exists_other (hH : ¬ FiniteDimensional ℝ H) (hE : SphereData 𝓓 Z o R) {e : H}
    (he : e ∈ commonBoundary 𝓓) {B : H × ℝ} (hB : ‖e - B.1‖ < B.2) :
    ∃ y ∈ commonBoundary 𝓓, y ≠ e ∧ ‖y - B.1‖ < B.2 := by
  obtain ⟨y, hy, hne, hd⟩ := hE.exists_near hH he (sub_pos.2 hB)
  refine ⟨y, hy, hne, ?_⟩
  have := norm_sub_le_norm_sub_add_norm_sub y e B.1
  linarith

end SphereData

/-- **Lemma 6.** The hypothesis `hfin` is the conclusion of Lemma 5. -/
theorem touch_only [CompleteSpace H] (hH : ¬ FiniteDimensional ℝ H) {𝓑 : Set (H × ℝ)}
    (hpf : PointFinite 𝓑) (hpos : ∀ B ∈ 𝓑, 0 < B.2) {𝓓 : Set (H × ℝ)} {Z : Submodule ℝ H} {o : H}
    {R : ℝ} (hE : SphereData 𝓓 Z o R) {z : H} (hzS : z ∈ uncovered 𝓑)
    (hz : z ∈ commonBoundary 𝓓) {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hfin : ∀ x' ∈ uncovered 𝓑, x' ∈ commonBoundary 𝓓 → x' ∈ ball z δ₀ → ∀ B ∈ ballsAt 𝓑 x',
      B ∉ 𝓓 → ∀ y ∈ commonBoundary 𝓓, ‖y - B.1‖ ≤ B.2 → y = x') :
    ∃ δ₁ > 0, (∀ x ∈ commonBoundary 𝓓, x ∈ ball z δ₁ → x ∈ uncovered 𝓑) ∧
      ∀ B ∈ 𝓑, B ∉ 𝓓 → ∀ x ∈ commonBoundary 𝓓, x ∈ ball z δ₁ → ‖x - B.1‖ ≤ B.2 →
        ∀ y ∈ commonBoundary 𝓓, ‖y - B.1‖ ≤ B.2 → y = x := by
  have hR := hE.pos
  let 𝓒 : Set (H × ℝ) := {B ∈ 𝓑 | B ∉ 𝓓 ∧ ∃ x ∈ commonBoundary 𝓓, ∃ y ∈ commonBoundary 𝓓,
    x ≠ y ∧ ‖x - B.1‖ ≤ B.2 ∧ ‖y - B.1‖ ≤ B.2}
  -- statement (7)
  have h7 : ∀ B ∈ 𝓒, ∀ x ∈ uncovered 𝓑, x ∈ commonBoundary 𝓓 → x ∈ ball z δ₀ →
      ¬ ‖x - B.1‖ ≤ B.2 := by
    rintro B ⟨hB, hBD, x₁, hx₁, x₂, hx₂, hne, hB₁, hB₂⟩ x hxS hxE hxd hxB
    have h := hfin x hxS hxE hxd B ⟨hB, hxB⟩ hBD
    exact hne ((h x₁ hx₁ hB₁).trans (h x₂ hx₂ hB₂).symm)
  have hzC : ∀ B ∈ 𝓒, ¬ ‖z - B.1‖ ≤ B.2 := fun B hB => h7 B hB z hzS hz (mem_ball_self hδ₀)
  -- a point of `E` in the interior of some ball lies in the interior of a ball of `𝓒`
  have hint : ∀ x ∈ commonBoundary 𝓓, x ∉ uncovered 𝓑 → ∃ B ∈ 𝓒, ‖x - B.1‖ < B.2 := by
    intro x hx hxS
    simp only [uncovered, mem_ofPred_eq, not_forall, not_le] at hxS
    obtain ⟨B, hB, hxB⟩ := hxS
    obtain ⟨y, hy, hne, hyB⟩ := hE.exists_other hH hx hxB
    exact ⟨B, ⟨hB, fun hBD => hxB.ne (hx B hBD), y, hy, x, hx, hne, hyB.le, hxB.le⟩, hxB⟩
  set m := o - z with hm
  have hmR : ‖m‖ = R := hE.norm_sub_eq hz
  have hmZ : m ∈ Zᗮ := hE.sub_mem hz
  -- balls that contain the opposite point stay away from `z`
  obtain ⟨δ₂, hδ₂, hopp⟩ := exists_avoid (𝓖 := {B ∈ 𝓒 | ‖z + (2 : ℝ) • m - B.1‖ ≤ B.2})
    ((hpf (z + (2 : ℝ) • m)).subset fun B hB => ⟨hB.1.1, hB.2⟩) (z := z) fun B hB => hzC B hB.1
  have key : ∀ B ∈ 𝓒, ∀ x ∈ commonBoundary 𝓓, x ∈ ball z (min (min δ₀ δ₂) R) →
      ¬ ‖x - B.1‖ ≤ B.2 := by
    intro B hB x hx hxd hxB
    have hxd' : ‖x - z‖ < min (min δ₀ δ₂) R := by rwa [mem_ball, dist_eq_norm] at hxd
    have hx0 : x ≠ z := by rintro rfl; exact hzC B hB hxB
    set t := ‖x - z‖ with ht
    have ht0 : 0 < t := norm_pos_iff.2 (sub_ne_zero.2 hx0)
    have htR : t < R := hxd'.trans_le (min_le_right _ _)
    set s := t ^ 2 / (2 * R ^ 2) with hs
    have hsR : 2 * s * R ^ 2 = t ^ 2 := by rw [hs]; field_simp
    have hs0 : 0 < s := by positivity
    have hs1 : s < 1 / 2 := by
      rw [hs, div_lt_iff₀ (by positivity)]
      have : t ^ 2 < R ^ 2 := by gcongr
      linarith
    let M := (normalSpace Z m)ᗮ
    have hr2 : 0 < 2 * s * R ^ 2 - s ^ 2 * R ^ 2 := by
      have : 2 * s * R ^ 2 - s ^ 2 * R ^ 2 = s * (2 - s) * R ^ 2 := by ring
      rw [this]
      have : 0 < 2 - s := by linarith
      positivity
    set r := √(2 * s * R ^ 2 - s ^ 2 * R ^ 2) with hr
    have hr0 : 0 < r := Real.sqrt_pos.2 hr2
    have hrr : r ^ 2 = 2 * s * R ^ 2 - s ^ 2 * R ^ 2 := Real.sq_sqrt hr2.le
    let q := z + s • m
    -- the points `q + v` lie on `E` at distance `t` from `z`
    have onE : ∀ v ∈ M, ‖v‖ = r → q + v ∈ commonBoundary 𝓓 ∧ q + v ∈ ball z (min (min δ₀ δ₂) R) := by
      intro v hv hvr
      obtain ⟨hvZ, hvm⟩ := mem_normalSpace_orthogonal hv
      have e1 : q + v - o = v + (s - 1) • m := by
        simp only [q, sub_smul, one_smul, hm]; abel
      have hn : ∀ c : ℝ, ‖v + c • m‖ ^ 2 = r ^ 2 + c ^ 2 * R ^ 2 := by
        intro c
        rw [norm_add_sq_real, real_inner_smul_right, hvm, norm_smul, mul_pow, Real.norm_eq_abs,
          sq_abs, hmR, hvr]
        ring
      refine ⟨(hE.mem_iff _).2 ⟨?_, ?_⟩, ?_⟩
      · rw [e1]; exact Zᗮ.add_mem hvZ (Zᗮ.smul_mem _ hmZ)
      · rw [e1, ← sq_eq_sq₀ (norm_nonneg _) hR.le, hn, hrr]; ring
      · have e2 : q + v - z = v + s • m := by simp only [q]; abel
        have h3 : ‖q + v - z‖ = t := by
          rw [e2, ← sq_eq_sq₀ (norm_nonneg _) ht0.le, hn, hrr]; linarith
        rw [mem_ball, dist_eq_norm, h3]; exact hxd'
    -- the point `x` has this form
    have hxv : x - q ∈ M ∧ ‖x - q‖ = r := by
      obtain ⟨h1, h2⟩ := (hE.mem_iff x).1 hx
      have h3 : ⟪x - z, m⟫_ℝ = s * R ^ 2 := by
        have e : x - o = (x - z) - m := by rw [hm]; abel
        rw [e] at h2
        have h4 : ‖x - z - m‖ ^ 2 = R ^ 2 := by rw [h2]
        rw [norm_sub_sq_real, hmR, ← ht] at h4
        linarith
      have h5 : ⟪x - q, m⟫_ℝ = 0 := by
        have e : x - q = (x - z) - s • m := by simp only [q]; abel
        rw [e, inner_sub_left, h3, real_inner_smul_left, real_inner_self_eq_norm_sq, hmR, sub_self]
      constructor
      · have h6 : x - q ∈ Zᗮ := by
          have e : x - q = (x - o) + (1 - s) • m := by
            simp only [q, sub_smul, one_smul, hm]; abel
          rw [e]; exact Zᗮ.add_mem h1 (Zᗮ.smul_mem _ hmZ)
        rw [Submodule.mem_orthogonal]
        intro w hw
        obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hw
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hb
        rw [inner_add_left, real_inner_smul_left, real_inner_comm _ m, h5,
          Submodule.inner_right_of_mem_orthogonal ha h6]
        ring
      · rw [← sq_eq_sq₀ (norm_nonneg _) hr0.le, hrr]
        have e : x - q = (x - z) - s • m := by simp only [q]; abel
        rw [e, norm_sub_sq_real, real_inner_smul_right, h3, norm_smul, mul_pow, Real.norm_eq_abs,
          sq_abs, hmR, ← ht]
        linarith
    refine balls_miss_sphere hpf hpos (M := M) (Submodule.isClosed_orthogonal _)
      (not_finiteDimensional_normalSpace_orthogonal hH hE.finite m) q hr0 (𝓒 := 𝓒)
      (fun B hB => hB.1) ?_ ?_ B hB (x - q) hxv.1 hxv.2 (by rwa [add_sub_cancel])
    · -- condition (i)
      rintro A hA ⟨v, hv, hvr, hvA⟩
      have hAρ := hpos A hA.1
      have g1 : A.2 ^ 2 < ‖z - A.1‖ ^ 2 := by
        have := not_le.1 (hzC A hA); gcongr
      have g2 : A.2 ^ 2 < ‖z + (2 : ℝ) • m - A.1‖ ^ 2 := by
        have h1 : ¬ ‖z + (2 : ℝ) • m - A.1‖ ≤ A.2 := fun h =>
          hopp A ⟨hA, h⟩ (q + v)
            (ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) (onE v hv hvr).2) hvA
        have := not_le.1 h1; gcongr
      have e : ∀ c : ℝ, ‖z + c • m - A.1‖ ^ 2
          = ‖z - A.1‖ ^ 2 + c ^ 2 * R ^ 2 - 2 * (c * ⟪m, A.1 - z⟫_ℝ) := by
        intro c
        rw [sq_add_sub, real_inner_smul_left, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hmR]
      rw [e] at g2
      rw [hrr, e]
      nlinarith
    · -- condition (ii)
      rintro v hv hvr ⟨A, hA, hvA⟩
      obtain ⟨h1, h2⟩ := onE v hv hvr
      refine hint _ h1 fun hS => h7 A hA _ hS h1 ?_ hvA
      exact ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) h2
  refine ⟨min (min δ₀ δ₂) R, by positivity, fun x hx hxd => ?_, fun B hB hBD x hx hxd hxB y hy hyB => ?_⟩
  · by_contra hS
    obtain ⟨B, hB, hxB⟩ := hint x hx hS
    exact key B hB x hx hxd hxB.le
  · by_contra hne
    exact key B ⟨hB, hBD, x, hx, y, hy, Ne.symm hne, hxB, hyB⟩ x hx hxd hxB

/-- **Lemma 7.** The hypothesis `htouch` is the conclusion of Lemma 6. -/
theorem finite_large_balls (hH : ¬ FiniteDimensional ℝ H) {𝓑 : Set (H × ℝ)}
    (hpf : PointFinite 𝓑) {𝓓 : Set (H × ℝ)} {Z : Submodule ℝ H} {o : H} {R : ℝ}
    (hE : SphereData 𝓓 Z o R) {z : H} (hz : z ∈ commonBoundary 𝓓) {δ₁ : ℝ} (hδ₁ : 0 < δ₁)
    (htouch : ∀ B ∈ 𝓑, B ∉ 𝓓 → ∀ x ∈ commonBoundary 𝓓, x ∈ ball z δ₁ → ‖x - B.1‖ ≤ B.2 →
        ∀ y ∈ commonBoundary 𝓓, ‖y - B.1‖ ≤ B.2 → y = x) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) :
    ∃ δ > 0, {B ∈ 𝓑 | B ∉ 𝓓 ∧ ρ₀ ≤ B.2 ∧ ∃ x ∈ ball z δ, ‖x - B.1‖ ≤ B.2}.Finite := by
  have hR := hE.pos
  set m := o - z with hm
  have hmR : ‖m‖ = R := hE.norm_sub_eq hz
  let N := normalSpace Z m
  have hN : FiniteDimensional ℝ N := finiteDimensional_normalSpace hE.finite m
  -- the parameters
  obtain ⟨t, ht0, htR, htδ, htρ⟩ : ∃ t : ℝ, 0 < t ∧ t ≤ R ∧ 2 * t < δ₁ ∧
      t * (2 + 4 * ρ₀ / R) ≤ ρ₀ / 4 := by
    refine ⟨min (min R (δ₁ / 4)) (ρ₀ / 4 / (2 + 4 * ρ₀ / R)), by positivity,
      (min_le_left _ _).trans (min_le_left _ _), ?_, ?_⟩
    · have : min (min R (δ₁ / 4)) (ρ₀ / 4 / (2 + 4 * ρ₀ / R)) ≤ δ₁ / 4 :=
        (min_le_left _ _).trans (min_le_right _ _)
      linarith
    · rw [← le_div_iff₀ (by positivity)]; exact min_le_right _ _
  obtain ⟨δ, hδ0, hδρ, hδt⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ ρ₀ ∧ (ρ₀ + δ) ^ 2 < ρ₀ ^ 2 + t * (ρ₀ / 4) := by
    refine ⟨min ρ₀ (t / 16), by positivity, min_le_left _ _, ?_⟩
    have h1 : min ρ₀ (t / 16) ≤ ρ₀ := min_le_left _ _
    have h2 : min ρ₀ (t / 16) ≤ t / 16 := min_le_right _ _
    have h3 : 0 < min ρ₀ (t / 16) := by positivity
    nlinarith
  refine ⟨δ, hδ0, ?_⟩
  -- a ball of radius `ρ₀` inside each large ball
  have inner_ball : ∀ B : H × ℝ, ρ₀ ≤ B.2 → (∃ x ∈ ball z δ, ‖x - B.1‖ ≤ B.2) →
      ∃ y : H, ‖y - z‖ ≤ ρ₀ + δ ∧ ∀ w, ‖w - y‖ ≤ ρ₀ → ‖w - B.1‖ ≤ B.2 ∧
        (‖w - y‖ < ρ₀ → ‖w - B.1‖ < B.2) := by
    rintro B hB ⟨x, hx, hxB⟩
    rw [mem_ball, dist_eq_norm] at hx
    by_cases hc : ‖x - B.1‖ ≤ ρ₀
    · refine ⟨B.1, ?_, fun w hw => ⟨hw.trans hB, fun h => h.trans_le hB⟩⟩
      have := norm_sub_le_norm_sub_add_norm_sub B.1 x z
      rw [norm_sub_rev B.1 x] at this
      linarith
    · have hc' := not_le.1 hc
      have hp : 0 < ‖x - B.1‖ := hρ₀.trans hc'
      set c := ρ₀ / ‖x - B.1‖ with hcdef
      have hc1 : c ≤ 1 := (div_le_one hp).2 hc'.le
      have hc0 : 0 < c := by positivity
      have hcn : c * ‖x - B.1‖ = ρ₀ := by rw [hcdef]; field_simp
      let y := x - c • (x - B.1)
      have h1 : ‖y - x‖ = ρ₀ := by
        have e : y - x = -(c • (x - B.1)) := by simp only [y]; abel
        rw [e, norm_neg, norm_smul, Real.norm_of_nonneg hc0.le, hcn]
      have h2 : ‖y - B.1‖ ≤ B.2 - ρ₀ := by
        have e : y - B.1 = (1 - c) • (x - B.1) := by
          simp only [y, sub_smul, one_smul]; abel
        rw [e, norm_smul, Real.norm_of_nonneg (by linarith), sub_mul, hcn]
        linarith
      refine ⟨y, ?_, fun w hw => ?_⟩
      · have := norm_sub_le_norm_sub_add_norm_sub y x z
        linarith
      · have := norm_sub_le_norm_sub_add_norm_sub w y B.1
        exact ⟨by linarith, fun h => by linarith⟩
  -- the component orthogonal to `N` is small
  have claim : ∀ B ∈ 𝓑, B ∉ 𝓓 → ∀ y : H, ‖y - z‖ ≤ ρ₀ + δ →
      (∀ w, ‖w - y‖ < ρ₀ → ‖w - B.1‖ < B.2) →
      ‖(y - z) - N.starProjection (y - z)‖ ≤ ρ₀ / 4 := by
    intro B hB hBD y hy hyB
    by_contra hcon
    have hcon := not_le.1 hcon
    set d := y - z with hd
    set v := d - N.starProjection d with hv
    have hvN : v ∈ Nᗮ := N.sub_starProjection_mem_orthogonal _
    have hv0 : 0 < ‖v‖ := by linarith
    have hvd : ⟪v, d⟫_ℝ = ‖v‖ ^ 2 := by
      have e : d = v + N.starProjection d := by rw [hv]; abel
      have h1 : ⟪v, v + N.starProjection d⟫_ℝ = ‖v‖ ^ 2 := by
        rw [inner_add_right, real_inner_self_eq_norm_sq,
          Submodule.inner_left_of_mem_orthogonal (N.starProjection_apply_mem _) hvN, add_zero]
      rwa [← e] at h1
    have hyn : ‖(t / ‖v‖) • v‖ = t := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]; field_simp
    obtain ⟨s, hs0, hs1, hsE, hs2, -⟩ := hE.exists_point hz (y := (t / ‖v‖) • v)
      (Nᗮ.smul_mem _ hvN) (by rw [hyn]; exact htR)
    rw [hyn] at hs1 hs2
    rw [← hm] at hsE hs2
    set h := (t / ‖v‖) • v + s • m with hh
    have hmd : -(R * (2 * ρ₀)) ≤ ⟪m, d⟫_ℝ := by
      have h1 := neg_le_of_abs_le (abs_real_inner_le_norm m d)
      rw [hmR] at h1
      have : R * ‖d‖ ≤ R * (2 * ρ₀) := by gcongr; linarith
      linarith
    have hhd : t * (ρ₀ / 4) - 2 * ρ₀ / R * t ^ 2 ≤ ⟪h, d⟫_ℝ := by
      rw [hh, inner_add_left, real_inner_smul_left, real_inner_smul_left, hvd]
      have h1 : t / ‖v‖ * ‖v‖ ^ 2 = t * ‖v‖ := by field_simp
      have h2 : s * (R * (2 * ρ₀)) ≤ t ^ 2 / R ^ 2 * (R * (2 * ρ₀)) := by gcongr
      have h3 : t ^ 2 / R ^ 2 * (R * (2 * ρ₀)) = 2 * ρ₀ / R * t ^ 2 := by field_simp
      rw [h1]
      nlinarith [mul_le_mul_of_nonneg_left hmd hs0, mul_lt_mul_of_pos_left hcon ht0]
    have hdist : ‖z + h - y‖ < ρ₀ := by
      rw [← sq_lt_sq₀ (norm_nonneg _) hρ₀.le]
      have e : z + h - y = h - d := by rw [hd]; abel
      rw [e, norm_sub_sq_real]
      have h1 : ‖d‖ ^ 2 ≤ (ρ₀ + δ) ^ 2 := by gcongr
      have h2 : t * (t * (2 + 4 * ρ₀ / R)) ≤ t * (ρ₀ / 4) := by gcongr
      have h3 : t * (t * (2 + 4 * ρ₀ / R)) = 2 * t ^ 2 + 2 * (2 * ρ₀ / R * t ^ 2) := by ring
      linarith
    have hin := hyB _ hdist
    have hnear : z + h ∈ ball z δ₁ := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, ← sq_lt_sq₀ (norm_nonneg _) hδ₁.le]
      nlinarith
    obtain ⟨y', hy', hne, hy'B⟩ := hE.exists_other hH hsE hin
    exact hne (htouch B hB hBD _ hsE hnear hin.le y' hy' hy'B.le)
  -- compactness in the finite-dimensional space `N`
  have : ProperSpace N := FiniteDimensional.proper_real N
  obtain ⟨T, -, hT, hcov⟩ := (isCompact_closedBall (0 : N) (2 * ρ₀)).finite_cover_balls
    (show 0 < ρ₀ / 2 by positivity)
  refine (hT.biUnion (t := fun p : N => ballsAt 𝓑 (z + p)) fun p _ => hpf _).subset ?_
  rintro B ⟨hB, hBD, hBρ, hBz⟩
  obtain ⟨y, hyz, hy⟩ := inner_ball B hBρ hBz
  have hc := claim B hB hBD y hyz fun w hw => (hy w hw.le).2 hw
  have hpm : (⟨N.starProjection (y - z), N.starProjection_apply_mem _⟩ : N)
      ∈ closedBall (0 : N) (2 * ρ₀) := by
    rw [mem_closedBall_zero_iff]
    have h1 : ‖N.starProjection (y - z)‖ ≤ ‖y - z‖ := N.norm_starProjection_apply_le _
    change ‖N.starProjection (y - z)‖ ≤ _
    linarith
  obtain ⟨p, hpT, hp⟩ := mem_iUnion₂.1 (hcov hpm)
  refine mem_biUnion hpT ⟨hB, (hy _ ?_).1⟩
  rw [mem_ball, dist_eq_norm] at hp
  have hp' : ‖N.starProjection (y - z) - (p : H)‖ < ρ₀ / 2 := hp
  have e : z + p - y = -((N.starProjection (y - z) - p) + ((y - z) - N.starProjection (y - z))) := by
    abel
  rw [e, norm_neg]
  have := norm_add_le (N.starProjection (y - z) - (p : H)) ((y - z) - N.starProjection (y - z))
  linarith

end PointFiniteHilbertBalls
