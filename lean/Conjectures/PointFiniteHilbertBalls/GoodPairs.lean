import Conjectures.PointFiniteHilbertBalls.Spheres
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Uncovered points and good pairs

This file covers Sections 3 and 4 of `results/point-finite-hilbert-balls/PROOF.md`.

* `uncovered_nonempty` and `exists_large_radius_region`: Section 3.
* `exists_good`, `Good.sphereData` and `good_contact`: good pairs, formula (6) and Lemma 4.
* `exists_final_good`: Lemma 5.
-/

open Set Filter Topology Metric
open scoped InnerProductSpace

namespace PointFiniteHilbertBalls

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The uncovered set `S`: the points that lie in the interior of no ball. -/
def uncovered (𝓑 : Set (H × ℝ)) : Set H := {x | ∀ B ∈ 𝓑, B.2 ≤ ‖x - B.1‖}

/-- The intersection `E` of the boundaries of the balls of `𝓓`. -/
def commonBoundary (𝓓 : Set (H × ℝ)) : Set H := {x | ∀ B ∈ 𝓓, ‖x - B.1‖ = B.2}

/-- The pair `(x, 𝓓)` is good. -/
def Good (𝓑 : Set (H × ℝ)) (x : H) (𝓓 : Set (H × ℝ)) : Prop :=
  x ∈ uncovered 𝓑 ∧ 𝓓.Nonempty ∧ 𝓓 ⊆ ballsAt 𝓑 x ∧
    ∃ u : H, (∀ B ∈ 𝓓, ⟪u, B.1 - x⟫_ℝ = 1) ∧ ∀ B ∈ ballsAt 𝓑 x, B ∉ 𝓓 → ⟪u, B.1 - x⟫_ℝ < 1

/-- The statement of formula (6): `E` is the sphere with centre `o` and radius `R` in the affine
subspace `o + Zᗮ`, and the centres of the balls lie in `o + Z`. -/
structure SphereData (𝓓 : Set (H × ℝ)) (Z : Submodule ℝ H) (o : H) (R : ℝ) : Prop where
  finite : FiniteDimensional ℝ Z
  pos : 0 < R
  centre_mem : ∀ B ∈ 𝓓, B.1 - o ∈ Z
  mem_iff : ∀ y, y ∈ commonBoundary 𝓓 ↔ y - o ∈ Zᗮ ∧ ‖y - o‖ = R

omit [InnerProductSpace ℝ H] in
lemma isClosed_uncovered (𝓑 : Set (H × ℝ)) : IsClosed (uncovered 𝓑) := by
  have : uncovered 𝓑 = ⋂ B ∈ 𝓑, {x | B.2 ≤ ‖x - B.1‖} := by ext; simp [uncovered]
  rw [this]
  exact isClosed_biInter fun B _ => isClosed_le continuous_const (by fun_prop)

omit [InnerProductSpace ℝ H] in
lemma norm_eq_of_uncovered {𝓑 : Set (H × ℝ)} {x : H} (hx : x ∈ uncovered 𝓑) {B : H × ℝ}
    (hB : B ∈ ballsAt 𝓑 x) : ‖x - B.1‖ = B.2 :=
  le_antisymm hB.2 (hx B hB.1)

/-- Formula (5), written with squares. -/
lemma sq_add_sub (x h c : H) :
    ‖x + h - c‖ ^ 2 = ‖x - c‖ ^ 2 + ‖h‖ ^ 2 - 2 * ⟪h, c - x⟫_ℝ := by
  have e : x + h - c = h - (c - x) := by abel
  rw [e, norm_sub_sq_real, norm_sub_rev c x]; ring

/-- Section 3: the uncovered set of a point-finite covering is not empty. -/
theorem uncovered_nonempty [CompleteSpace H] (hH : ¬ FiniteDimensional ℝ H) {𝓑 : Set (H × ℝ)}
    (hpf : PointFinite 𝓑) (hpos : ∀ B ∈ 𝓑, 0 < B.2) (hcov : ∀ x, (ballsAt 𝓑 x).Nonempty) :
    (uncovered 𝓑).Nonempty := by
  by_contra hS
  rw [not_nonempty_iff_eq_empty] at hS
  obtain ⟨C, hC⟩ := ((hpf 0).image fun B => B.2).bddAbove
  have hr : 0 < 2 * |C| + 1 := by positivity
  have hT : ¬ FiniteDimensional ℝ (⊤ : Submodule ℝ H) := fun h =>
    hH (Module.finite_def.2 (Module.Finite.iff_fg.1 h))
  obtain ⟨v, _, hv⟩ := exists_norm_eq hT hr
  obtain ⟨B, hB⟩ := hcov (0 + v)
  refine balls_miss_sphere hpf hpos (M := ⊤) isClosed_univ hT 0 hr subset_rfl ?_ ?_ B hB.1 v
    trivial hv hB.2
  · rintro B hB ⟨v, _, hv, hvB⟩
    refine power_pos (hpos B hB) (fun h0 => ?_) _
    have h1 : B.2 ≤ C := hC ⟨B, ⟨hB, h0⟩, rfl⟩
    have h2 : ‖v‖ ≤ ‖0 + v - B.1‖ + ‖(0 : H) - B.1‖ := by
      calc ‖v‖ = ‖(0 + v - B.1) - (0 - B.1)‖ := by congr 1; abel
        _ ≤ _ := norm_sub_le _ _
    linarith [le_abs_self C]
  · intro v _ _ _
    have : 0 + v ∉ uncovered 𝓑 := by rw [hS]; simp
    simpa [uncovered] using this

omit [InnerProductSpace ℝ H] in
/-- Section 3, statement (4): near some uncovered point, a dense set of uncovered points lies only
in balls of radius at least `ε`. -/
theorem exists_large_radius_region [CompleteSpace H] {𝓑 : Set (H × ℝ)} (hpf : PointFinite 𝓑)
    (hpos : ∀ B ∈ 𝓑, 0 < B.2) (hS : (uncovered 𝓑).Nonempty) :
    ∃ ε > 0, ∃ x₀ ∈ uncovered 𝓑, ∃ η > 0, ∀ y ∈ uncovered 𝓑, y ∈ ball x₀ η → ∀ δ > 0,
      ∃ x' ∈ uncovered 𝓑, x' ∈ ball y δ ∧ ∀ B ∈ ballsAt 𝓑 x', ε ≤ B.2 := by
  let X := uncovered 𝓑
  have : CompleteSpace X := (isClosed_uncovered 𝓑).completeSpace_coe
  have : Nonempty X := hS.to_subtype
  let T : ℕ → Set X := fun j => {x | ∀ B ∈ ballsAt 𝓑 x.1, 1 / ((j : ℝ) + 1) ≤ B.2}
  obtain ⟨j, x₀, hx₀⟩ := nonempty_interior_of_iUnion_of_closed (f := fun j => closure (T j))
    (fun _ => isClosed_closure) (by
      refine eq_univ_of_forall fun x => mem_iUnion.2 ?_
      have : ∀ᶠ j : ℕ in atTop, ∀ B ∈ ballsAt 𝓑 x.1, 1 / ((j : ℝ) + 1) ≤ B.2 := by
        rw [eventually_all_finite (hpf x.1)]
        intro B hB
        filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually
          (gt_mem_nhds (hpos B hB.1))] with j hj using le_of_lt hj
      obtain ⟨j, hj⟩ := this.exists
      exact ⟨j, subset_closure hj⟩)
  obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hx₀)
  refine ⟨1 / ((j : ℝ) + 1), by positivity, x₀, x₀.2, η, hη, fun y hy hyη δ hδ => ?_⟩
  obtain ⟨x', hx', hd⟩ := Metric.mem_closure_iff.1 (hball (a := ⟨y, hy⟩) hyη) δ hδ
  exact ⟨x', x'.2, by rw [mem_ball, dist_comm]; exact hd, hx'⟩

/-- Every uncovered point belongs to a good pair. -/
theorem exists_good {𝓑 : Set (H × ℝ)} (hpf : PointFinite 𝓑) (hpos : ∀ B ∈ 𝓑, 0 < B.2)
    (hcov : ∀ x, (ballsAt 𝓑 x).Nonempty) {x : H} (hx : x ∈ uncovered 𝓑) :
    ∃ 𝓓, Good 𝓑 x 𝓓 := by
  obtain ⟨A, hA, hmax⟩ := exists_max_image _ (fun B : H × ℝ => B.2) (hpf x) (hcov x)
  have hAρ := hpos A hA.1
  have hn : ∀ B ∈ ballsAt 𝓑 x, ‖B.1 - x‖ = B.2 := fun B hB => by
    rw [norm_sub_rev, norm_eq_of_uncovered hx hB]
  refine ⟨{A}, hx, singleton_nonempty _, singleton_subset_iff.2 hA, (1 / A.2 ^ 2) • (A.1 - x),
    ?_, ?_⟩
  · rintro B rfl
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hn _ hA]
    field_simp
  · intro B hB hne
    have hsub : A.1 - x - (B.1 - x) ≠ 0 := by
      intro h
      have h1 : A.1 = B.1 := by simpa [sub_eq_zero] using h
      apply hne
      refine Prod.ext h1.symm ?_
      rw [← hn A hA, ← hn B hB, h1]
    have hp : 0 < ‖A.1 - x - (B.1 - x)‖ ^ 2 := by
      have := norm_pos_iff.2 hsub; positivity
    rw [norm_sub_sq_real, hn A hA, hn B hB] at hp
    have h1 : B.2 ^ 2 ≤ A.2 ^ 2 := by
      have := hmax B hB; have := hpos B hB.1; gcongr
    rw [real_inner_smul_left, one_div_mul_eq_div, div_lt_one (by positivity)]
    linarith

/-- Formula (6): the sphere of a good pair. -/
theorem Good.sphereData {𝓑 : Set (H × ℝ)} (hpf : PointFinite 𝓑) (hpos : ∀ B ∈ 𝓑, 0 < B.2)
    {x : H} {𝓓 : Set (H × ℝ)} (h : Good 𝓑 x 𝓓) :
    ∃ (Z : Submodule ℝ H) (o : H) (R : ℝ), SphereData 𝓓 Z o R := by
  obtain ⟨hx, ⟨B₀, hB₀⟩, h𝓓, u, hu, -⟩ := h
  have hfin : 𝓓.Finite := (hpf x).subset h𝓓
  let Z := Submodule.span ℝ ((fun p : (H × ℝ) × (H × ℝ) => p.1.1 - p.2.1) '' (𝓓 ×ˢ 𝓓))
  have hZfin : FiniteDimensional ℝ Z := FiniteDimensional.span_of_finite ℝ ((hfin.prod hfin).image _)
  have hZ : ∀ B ∈ 𝓓, ∀ B' ∈ 𝓓, B.1 - B'.1 ∈ Z := fun B hB B' hB' =>
    Submodule.subset_span ⟨(B, B'), ⟨hB, hB'⟩, rfl⟩
  have hZo : ∀ w : H, (∀ B ∈ 𝓓, ∀ B' ∈ 𝓓, ⟪B.1 - B'.1, w⟫_ℝ = 0) → w ∈ Zᗮ := by
    intro w hw
    rw [Submodule.mem_orthogonal]
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz => obtain ⟨p, hp, rfl⟩ := hz; exact hw _ hp.1 _ hp.2
    | zero => simp
    | add a b _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
    | smul c a _ ha => rw [real_inner_smul_left, ha, mul_zero]
  let p := Z.starProjection (B₀.1 - x)
  have hp : p ∈ Z := Z.starProjection_apply_mem _
  let m := B₀.1 - x - p
  have hm : m ∈ Zᗮ := Z.sub_starProjection_mem_orthogonal _
  have huZ : u ∈ Zᗮ := hZo u fun B hB B' hB' => by
    have e : B.1 - B'.1 = (B.1 - x) - (B'.1 - x) := by abel
    rw [e, real_inner_comm, inner_sub_right, hu B hB, hu B' hB', sub_self]
  have hm0 : m ≠ 0 := by
    intro h0
    have h1 : ⟪u, m⟫_ℝ = 1 := by
      rw [inner_sub_right, hu B₀ hB₀, Submodule.inner_left_of_mem_orthogonal hp huZ, sub_zero]
    rw [h0, inner_zero_right] at h1
    exact zero_ne_one h1
  have hcm : ∀ B ∈ 𝓓, B.1 - (x + m) ∈ Z := by
    intro B hB
    have e : B.1 - (x + m) = (B.1 - B₀.1) + p := by simp only [m]; abel
    rw [e]; exact Z.add_mem (hZ B hB B₀ hB₀) hp
  have pyth : ∀ y, y - (x + m) ∈ Zᗮ → ∀ B ∈ 𝓓,
      ‖y - B.1‖ ^ 2 = ‖y - (x + m)‖ ^ 2 + ‖B.1 - (x + m)‖ ^ 2 := by
    intro y hy B hB
    have e : y - B.1 = (y - (x + m)) - (B.1 - (x + m)) := by abel
    rw [e, norm_sub_sq_real, Submodule.inner_left_of_mem_orthogonal (hcm B hB) hy]; ring
  have hxm : x - (x + m) = -m := by abel
  have hxB : ∀ B ∈ 𝓓, ‖x - B.1‖ = B.2 := fun B hB => norm_eq_of_uncovered hx (h𝓓 hB)
  have hRB : ∀ B ∈ 𝓓, B.2 ^ 2 = ‖m‖ ^ 2 + ‖B.1 - (x + m)‖ ^ 2 := by
    intro B hB
    have := pyth x (by rw [hxm]; exact Zᗮ.neg_mem hm) B hB
    rwa [hxB B hB, hxm, norm_neg] at this
  refine ⟨Z, x + m, ‖m‖, hZfin, norm_pos_iff.2 hm0, hcm, fun y => ⟨fun hy => ?_, ?_⟩⟩
  · have h1 : ∀ B ∈ 𝓓, ‖y - x‖ ^ 2 = 2 * ⟪y - x, B.1 - x⟫_ℝ := by
      intro B hB
      have := sq_add_sub x (y - x) B.1
      rw [add_sub_cancel, hy B hB, hxB B hB] at this
      linarith
    have h2 : y - x ∈ Zᗮ := hZo _ fun B hB B' hB' => by
      have e : B.1 - B'.1 = (B.1 - x) - (B'.1 - x) := by abel
      rw [e, real_inner_comm, inner_sub_right]
      linarith [h1 B hB, h1 B' hB']
    have h3 : y - (x + m) ∈ Zᗮ := by
      rw [← sub_sub]; exact Zᗮ.sub_mem h2 hm
    refine ⟨h3, ?_⟩
    have := pyth y h3 B₀ hB₀
    rw [hy B₀ hB₀, hRB B₀ hB₀] at this
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    linarith
  · rintro ⟨h1, h2⟩ B hB
    have := pyth y h1 B hB
    rw [h2, ← hRB B hB] at this
    exact (sq_eq_sq₀ (norm_nonneg _) (hpos B (h𝓓 hB).1).le).1 this

omit [InnerProductSpace ℝ H] in
/-- The first claim of **Lemma 4**. -/
lemma subset_ballsAt {𝓑 𝓓 : Set (H × ℝ)} (h : 𝓓 ⊆ 𝓑) {x' : H} (hx' : x' ∈ commonBoundary 𝓓) :
    𝓓 ⊆ ballsAt 𝓑 x' := fun B hB => ⟨h hB, (hx' B hB).le⟩

/-- **Lemma 4(a).** -/
theorem good_transfer {𝓑 : Set (H × ℝ)} {x : H} {𝓓 : Set (H × ℝ)} (h : Good 𝓑 x 𝓓)
    {x' : H} (hx' : x' ∈ uncovered 𝓑) (hE : x' ∈ commonBoundary 𝓓) :
    ∃ u' : H, (∀ B ∈ ballsAt 𝓑 x', ⟪u', B.1 - x'⟫_ℝ ≤ 1) ∧ ∀ B ∈ 𝓓, ⟪u', B.1 - x'⟫_ℝ = 1 := by
  obtain ⟨hx, -, h𝓓, u, hu, hu'⟩ := h
  by_cases hxx : x' = x
  · subst hxx
    refine ⟨u, fun B hB => ?_, hu⟩
    by_cases hBD : B ∈ 𝓓
    · exact (hu B hBD).le
    · exact (hu' B hB hBD).le
  · have hp : 0 < ‖x - x'‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hxx))
    refine ⟨(2 / ‖x - x'‖ ^ 2) • (x - x'), fun B hB => ?_, fun B hB => ?_⟩
    · have h1 := sq_add_sub x' (x - x') B.1
      rw [add_sub_cancel, norm_eq_of_uncovered hx' hB] at h1
      have h2 : B.2 ^ 2 ≤ ‖x - B.1‖ ^ 2 := by
        have h3 := hx B hB.1
        have h4 : 0 ≤ B.2 := (norm_nonneg _).trans hB.2
        gcongr
      rw [real_inner_smul_left, div_mul_eq_mul_div, div_le_one (by positivity)]
      linarith
    · have h1 := sq_add_sub x' (x - x') B.1
      rw [add_sub_cancel, hE B hB, norm_eq_of_uncovered hx (h𝓓 hB)] at h1
      rw [real_inner_smul_left, div_mul_eq_mul_div, div_eq_one_iff_eq (by positivity)]
      linarith

/-- **Lemma 4(b).** If `(x', 𝓓)` cannot be enlarged to a good pair at `x'`, then every other ball
that contains `x'` meets the sphere `E` only in `x'`. -/
theorem good_contact {𝓑 : Set (H × ℝ)} (hpf : PointFinite 𝓑) {x : H} {𝓓 : Set (H × ℝ)}
    (h : Good 𝓑 x 𝓓) {x' : H} (hx' : x' ∈ uncovered 𝓑) (hE : x' ∈ commonBoundary 𝓓)
    (hmax : ¬ ∃ 𝓓', 𝓓 ⊂ 𝓓' ∧ Good 𝓑 x' 𝓓') {B : H × ℝ} (hB : B ∈ ballsAt 𝓑 x') (hBD : B ∉ 𝓓) :
    ∀ y ∈ commonBoundary 𝓓, ‖y - B.1‖ ≤ B.2 → y = x' := by
  obtain ⟨u, hu1, hu⟩ := good_transfer h hx' hE
  have hD := subset_ballsAt (fun B hB => (h.2.2.1 hB).1) hE
  -- the balls with equality for an admissible functional form a good pair
  have good : ∀ w : H, (∀ B ∈ ballsAt 𝓑 x', ⟪w, B.1 - x'⟫_ℝ ≤ 1) →
      (∀ B ∈ 𝓓, ⟪w, B.1 - x'⟫_ℝ = 1) → ∀ B ∈ ballsAt 𝓑 x', B ∉ 𝓓 → ⟪w, B.1 - x'⟫_ℝ < 1 := by
    intro w hw1 hw B hB hBD
    refine lt_of_le_of_ne (hw1 B hB) fun he => hmax ?_
    refine ⟨{B ∈ ballsAt 𝓑 x' | ⟪w, B.1 - x'⟫_ℝ = 1},
      ⟨fun A hA => ⟨hD hA, hw A hA⟩, fun hs => hBD (hs ⟨hB, he⟩)⟩, hx', ⟨B, hB, he⟩,
      fun A hA => hA.1, w, fun A hA => hA.2, fun A hA hne => ?_⟩
    exact lt_of_le_of_ne (hw1 A hA) fun h => hne ⟨hA, h⟩
  intro y hy hyB
  by_contra hne
  let k := y - x'
  have hk : 0 < ‖k‖ ^ 2 := by
    have := norm_pos_iff.2 (sub_ne_zero.2 hne); positivity
  let w := (2 : ℝ) • k - ‖k‖ ^ 2 • u
  have hw : ∀ a, ⟪w, a⟫_ℝ = 2 * ⟪k, a⟫_ℝ - ‖k‖ ^ 2 * ⟪u, a⟫_ℝ := by
    intro a; rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left]
  have hwD : ∀ A ∈ 𝓓, ⟪w, A.1 - x'⟫_ℝ = 0 := by
    intro A hA
    have h1 := sq_add_sub x' (y - x') A.1
    rw [add_sub_cancel, hy A hA, hE A hA] at h1
    rw [hw, hu A hA]; linarith
  have hwB : 0 < ⟪w, B.1 - x'⟫_ℝ := by
    have h1 := sq_add_sub x' (y - x') B.1
    rw [add_sub_cancel, norm_eq_of_uncovered hx' hB] at h1
    have h2 : ‖y - B.1‖ ^ 2 ≤ B.2 ^ 2 := by gcongr
    have h3 := good u hu1 hu B hB hBD
    rw [hw]
    nlinarith
  -- move from `u` in the direction `w` as far as possible
  obtain ⟨A, ⟨hA, hAw⟩, hAmin⟩ := exists_min_image {A ∈ ballsAt 𝓑 x' | 0 < ⟪w, A.1 - x'⟫_ℝ}
    (fun A => (1 - ⟪u, A.1 - x'⟫_ℝ) / ⟪w, A.1 - x'⟫_ℝ) ((hpf x').subset fun _ h => h.1)
    ⟨B, hB, hwB⟩
  set t := (1 - ⟪u, A.1 - x'⟫_ℝ) / ⟪w, A.1 - x'⟫_ℝ with ht
  have ht0 : 0 ≤ t := div_nonneg (by linarith [hu1 A hA]) hAw.le
  have hin : ∀ a, ⟪u + t • w, a⟫_ℝ = ⟪u, a⟫_ℝ + t * ⟪w, a⟫_ℝ := by
    intro a; rw [inner_add_left, real_inner_smul_left]
  have hlt := good (u + t • w) (fun A' hA' => by
      rw [hin]
      by_cases hp : 0 < ⟪w, A'.1 - x'⟫_ℝ
      · have := hAmin A' ⟨hA', hp⟩
        rw [le_div_iff₀ hp] at this
        linarith
      · nlinarith [hu1 A' hA'])
    (fun A' hA' => by rw [hin, hu A' hA', hwD A' hA']; ring) A hA
    (fun hAD => hAw.ne' (hwD A hAD))
  rw [hin, ht, div_mul_cancel₀ _ hAw.ne'] at hlt
  linarith

/-- **Lemma 5.** The open set `V` is the ball around the uncovered point `x₀` with radius `η`. -/
theorem exists_final_good [CompleteSpace H] {𝓑 : Set (H × ℝ)} (hpf : PointFinite 𝓑)
    (hpos : ∀ B ∈ 𝓑, 0 < B.2) (hcov : ∀ x, (ballsAt 𝓑 x).Nonempty) {x₀ : H}
    (hx₀ : x₀ ∈ uncovered 𝓑) {η : ℝ} (hη : 0 < η) :
    ∃ z ∈ ball x₀ η, ∃ 𝓓, Good 𝓑 z 𝓓 ∧ ∃ δ₀ > 0, ∀ x' ∈ uncovered 𝓑, x' ∈ commonBoundary 𝓓 →
      x' ∈ ball z δ₀ → ∀ B ∈ ballsAt 𝓑 x', B ∉ 𝓓 →
        ∀ y ∈ commonBoundary 𝓓, ‖y - B.1‖ ≤ B.2 → y = x' := by
  by_contra hcon
  -- from every good pair in `V` one can pass to a larger one nearby
  have step : ∀ p : H × Set (H × ℝ), Good 𝓑 p.1 p.2 → p.1 ∈ ball x₀ η → ∀ δ > 0,
      ∃ p' : H × Set (H × ℝ), Good 𝓑 p'.1 p'.2 ∧ dist p'.1 p.1 < δ ∧ p.2 ⊂ p'.2 := by
    intro p hp hpV δ hδ
    by_contra hno
    refine hcon ⟨p.1, hpV, p.2, hp, δ, hδ, fun x' hx' hE hd B hB hBD => ?_⟩
    exact good_contact hpf hp hx' hE
      (fun ⟨𝓓', h1, h2⟩ => hno ⟨(x', 𝓓'), h2, hd, h1⟩) hB hBD
  let P : ℕ → H × Set (H × ℝ) → Prop := fun n p =>
    Good 𝓑 p.1 p.2 ∧ dist p.1 x₀ ≤ (1 - 1 / 2 ^ n) * η
  have hPV : ∀ n p, P n p → p.1 ∈ ball x₀ η := by
    intro n p hp
    have : (0 : ℝ) < 1 / 2 ^ n := by positivity
    exact lt_of_le_of_lt hp.2 (by nlinarith)
  have step' : ∀ n (p : {p // P n p}), ∃ p' : {p // P (n + 1) p},
      dist p'.1.1 p.1.1 < η / 2 / 2 ^ n ∧ p.1.2 ⊂ p'.1.2 := by
    rintro n ⟨p, hp⟩
    obtain ⟨p', h1, h2, h3⟩ := step p hp.1 (hPV n p hp) (η / 2 / 2 ^ n) (by positivity)
    refine ⟨⟨p', h1, ?_⟩, h2, h3⟩
    have h4 := dist_triangle p'.1 p.1 x₀
    have h5 := hp.2
    have e : (1 - 1 / 2 ^ (n + 1)) * η = (1 - 1 / 2 ^ n) * η + η / 2 / 2 ^ n := by
      rw [pow_succ]; field_simp; ring
    rw [e]; linarith
  choose next hnext1 hnext2 using step'
  obtain ⟨𝓓₀, h𝓓₀⟩ := exists_good hpf hpos hcov hx₀
  let s : (n : ℕ) → {p // P n p} := fun n => Nat.rec ⟨(x₀, 𝓓₀), h𝓓₀, by simp⟩ (fun n p => next n p) n
  have hs1 : ∀ n, dist (s n).1.1 (s (n + 1)).1.1 ≤ η / 2 / 2 ^ n := fun n => by
    rw [dist_comm]; exact (hnext1 n (s n)).le
  have hs2 : ∀ n, (s n).1.2 ⊂ (s (n + 1)).1.2 := fun n => hnext2 n (s n)
  have hmono : StrictMono fun n => (s n).1.2 := strictMono_nat_of_lt_succ hs2
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric_two hs1)
  have hsub : ∀ n, (s n).1.2 ⊆ ballsAt 𝓑 a := by
    intro n B hB
    have hB𝓑 : B ∈ 𝓑 := ((s n).2.1.2.2.1 hB).1
    refine ⟨hB𝓑, ?_⟩
    have hc : Tendsto (fun k => ‖(s k).1.1 - B.1‖) atTop (𝓝 ‖a - B.1‖) :=
      (ha.sub_const _).norm
    refine le_of_tendsto hc ?_
    filter_upwards [eventually_ge_atTop n] with k hk
    exact ((s k).2.1.2.2.1 (hmono.monotone hk hB)).2
  have hcard : ∀ n, n ≤ (s n).1.2.ncard := by
    intro n
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      exact Nat.succ_le_of_lt (ih.trans_lt
        (ncard_lt_ncard (hs2 n) ((hpf a).subset (hsub (n + 1)))))
  have h1 := hcard ((ballsAt 𝓑 a).ncard + 1)
  have h2 := ncard_le_ncard (hsub ((ballsAt 𝓑 a).ncard + 1)) (hpf a)
  omega

end PointFiniteHilbertBalls
