import Conjectures.ErdosPurdyStrausAreas.Affine
import Conjectures.ErdosPurdyStrausAreas.Sas
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.LinearAlgebra.Determinant
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Group.Prod

/-!
# Six points in general position

Six points with no three on a line have area ratio greater than `2`. Take a largest triangle
as the standard one. Two of the other points cannot lie beyond the same side, so there is one
beyond each side, and the four disjoint triangles are too large for Blaschke's bound.
-/

namespace ErdosPurdyStrausAreas

open MeasureTheory Set Real

/-- Some affine equivalence sends a given triangle to `(0,0)`, `(1,0)`, `(0,1)`. -/
lemma exists_normalize {a b c : Pt} (h : det2 a b c ≠ 0) :
    ∃ f : Pt ≃ᵃ[ℝ] Pt, f a = (0, 0) ∧ f b = (1, 0) ∧ f c = (0, 1) := by
  set D := det2 a b c with hD
  set b1 := b.1 - a.1 with hb1
  set b2 := b.2 - a.2 with hb2
  set c1 := c.1 - a.1 with hc1
  set c2 := c.2 - a.2 with hc2
  have hDe : D = b1 * c2 - b2 * c1 := by rw [hD]; rfl
  have hdet : c2 / D * (b1 / D) - (-c1 / D) * (-b2 / D) ≠ 0 := by
    have e : c2 / D * (b1 / D) - (-c1 / D) * (-b2 / D) = D⁻¹ := by
      field_simp
      rw [hDe]; ring
    rw [e]; exact inv_ne_zero h
  set f := mkAff (c2 / D) (-c1 / D) (-b2 / D) (b1 / D)
    (-(c2 / D * a.1 + -c1 / D * a.2)) (-(-b2 / D * a.1 + b1 / D * a.2)) hdet with hf
  have fapp : ∀ x : Pt, f x = ((c2 * (x.1 - a.1) - c1 * (x.2 - a.2)) / D,
      (b1 * (x.2 - a.2) - b2 * (x.1 - a.1)) / D) := by
    intro x
    rw [hf, mkAff_apply]
    ext <;> simp only <;> ring
  refine ⟨f, ?_, ?_, ?_⟩
  · rw [fapp]; simp
  · rw [fapp, ← hb1, ← hb2]
    ext
    · simp only
      rw [div_eq_iff h, hDe]; ring
    · simp only
      rw [div_eq_iff h]; ring
  · rw [fapp, ← hc1, ← hc2]
    ext
    · simp only
      rw [div_eq_iff h]; ring
    · simp only
      rw [div_eq_iff h, hDe]; ring

private lemma volume_line (α β γ : ℝ) (h : β = 1 ∨ (β = 0 ∧ α = 1)) :
    volume {p : Pt | α * p.1 + β * p.2 = γ} = 0 := by
  rcases h with rfl | ⟨rfl, rfl⟩
  · have m : MeasurableSet {p : Pt | α * p.1 + 1 * p.2 = γ} :=
      (isClosed_eq (by fun_prop) continuous_const).measurableSet
    rw [Measure.volume_eq_prod, Measure.prod_apply m]
    have e : ∀ x : ℝ, Prod.mk x ⁻¹' {p : Pt | α * p.1 + 1 * p.2 = γ} = {γ - α * x} := by
      intro x; ext y
      simp only [mem_preimage, mem_ofPred_eq, mem_singleton_iff, one_mul]
      constructor <;> intro h <;> linarith
    change ∫⁻ x, volume (Prod.mk x ⁻¹' {p : Pt | α * p.1 + 1 * p.2 = γ}) = 0
    simp only [e, Real.volume_singleton, lintegral_zero]
  · refine measure_mono_null (t := ({γ} : Set ℝ) ×ˢ (univ : Set ℝ)) (fun p hp => ?_) ?_
    · exact ⟨by simpa using hp, mem_univ _⟩
    · rw [Measure.volume_eq_prod, Measure.prod_prod]; simp

/-- The standard triangle. -/
private def std : Set Pt := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1}

private lemma volume_std : volume std = ENNReal.ofReal (1 / 2) := by
  have m : MeasurableSet std :=
    ((isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_const continuous_snd).inter
        (isClosed_le (continuous_fst.add continuous_snd) continuous_const))).measurableSet
  have e : volume std = ∫⁻ x in Icc (0 : ℝ) 1, ENNReal.ofReal (1 - x) := by
    rw [Measure.volume_eq_prod, Measure.prod_apply m, ← lintegral_indicator measurableSet_Icc]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ Icc (0 : ℝ) 1
    · have : Prod.mk x ⁻¹' std = Icc 0 (1 - x) := by
        ext y
        simp only [std, mem_preimage, mem_ofPred_eq, mem_Icc]
        constructor
        · rintro ⟨_, h1, h2⟩; exact ⟨h1, by linarith⟩
        · rintro ⟨h1, h2⟩; exact ⟨hx.1, h1, by linarith⟩
      rw [indicator_of_mem hx, this, Real.volume_Icc, sub_zero]
    · have : Prod.mk x ⁻¹' std = ∅ := by
        refine eq_empty_of_forall_notMem fun y hy => hx ?_
        obtain ⟨h1, h2, h3⟩ := hy
        change (0 : ℝ) ≤ x at h1
        change (0 : ℝ) ≤ y at h2
        change x + y ≤ 1 at h3
        exact ⟨h1, by linarith⟩
      rw [indicator_of_notMem hx, this, measure_empty]
  have hi : IntegrableOn (fun x : ℝ => 1 - x) (Icc 0 1) :=
    (by fun_prop : Continuous fun x : ℝ => 1 - x).integrableOn_Icc
  have nn : 0 ≤ᵐ[volume.restrict (Icc (0 : ℝ) 1)] fun x => 1 - x :=
    (ae_restrict_mem measurableSet_Icc).mono fun x hx => sub_nonneg.2 hx.2
  rw [e, ← ofReal_integral_eq_lintegral_ofReal hi nn, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_sub intervalIntegrable_const intervalIntegral.intervalIntegrable_id,
    intervalIntegral.integral_const, integral_id]
  norm_num

/-- A triangle has at least the area given by its determinant. -/
lemma le_volume_triangle (p q s : Pt) :
    ENNReal.ofReal (|det2 p q s| / 2) ≤ volume (convexHull ℝ ({p, q, s} : Set Pt)) := by
  set M : Matrix (Fin 2) (Fin 2) ℝ := !![q.1 - p.1, s.1 - p.1; q.2 - p.2, s.2 - p.2] with hM
  set L : Pt →ₗ[ℝ] Pt := Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ) M
    with hL
  have Lapp : ∀ x : Pt, L x = x.1 • (q - p) + x.2 • (s - p) := by
    intro x
    rw [hL, hM, Matrix.toLin_finTwoProd_apply]
    ext <;> simp [mul_comm]
  have detL : LinearMap.det L = det2 p q s := by
    rw [hL, LinearMap.det_toLin, hM, Matrix.det_fin_two_of, det2]; ring
  have sub : (fun x => p + x) '' (L '' std) ⊆ convexHull ℝ ({p, q, s} : Set Pt) := by
    rintro _ ⟨_, ⟨x, ⟨h1, h2, h3⟩, rfl⟩, rfl⟩
    have key := (convex_convexHull ℝ ({p, q, s} : Set Pt)).sum_mem (t := Finset.univ)
      (w := ![1 - x.1 - x.2, x.1, x.2]) (z := ![p, q, s])
      (by
        intro i _
        fin_cases i
        · change 0 ≤ 1 - x.1 - x.2; linarith
        · exact h1
        · exact h2)
      (by simp [Fin.sum_univ_three]; ring)
      (by
        intro i _
        apply subset_convexHull
        fin_cases i <;> simp)
    have e : (fun y => p + y) (L x) = ∑ i : Fin 3, ![1 - x.1 - x.2, x.1, x.2] i • ![p, q, s] i := by
      simp only [Fin.sum_univ_three, Lapp]
      change p + (x.1 • (q - p) + x.2 • (s - p)) =
        (1 - x.1 - x.2) • p + x.1 • q + x.2 • s
      module
    rw [e]; exact key
  refine le_trans (le_of_eq ?_) (measure_mono sub)
  have : (volume : Measure Pt).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  rw [image_add_left, measure_preimage_add, Measure.addHaar_image_linearMap, detL, volume_std,
    ← ENNReal.ofReal_mul (abs_nonneg _)]
  congr 1; ring

private lemma same_side {p q p' q' : ℝ} (hp : p ≤ 1) (hq : q ≤ 1) (hp' : p' ≤ 1) (hq' : q' ≤ 1)
    (h : 3 / 2 ≤ p + q) (h' : 3 / 2 ≤ p' + q')
    (m1 : 1 / 2 ≤ |(1 - p) * q' - (1 - p') * q|)
    (m2 : 1 / 2 ≤ |p * (1 - q') - p' * (1 - q)|) : False := by
  have key : ∀ p q p' q' : ℝ, p ≤ 1 → q ≤ 1 → p' ≤ 1 → q' ≤ 1 → 3 / 2 ≤ p + q →
      3 / 2 ≤ p' + q' → 1 / 2 ≤ (1 - p') * q - (1 - p) * q' →
      p * (1 - q') - p' * (1 - q) = 0 := by
    intro p q p' q' hp hq hp' hq' h h' m
    have a1 : (1 - p') * q ≤ (1 - p') * 1 := mul_le_mul_of_nonneg_left hq (by linarith)
    have a2 : 0 ≤ (1 - p) * q' := mul_nonneg (by linarith) (by linarith)
    have e1 : p' = 1 / 2 := by linarith
    have e2 : q' = 1 := by linarith
    subst e1 e2
    have e3 : p = 1 := by linarith
    have e4 : q = 1 := by linarith
    subst e3 e4
    norm_num
  rcases le_abs.1 m1 with m | m
  · have := key p' q' p q hp' hq' hp hq h' h (by linarith)
    have e : p * (1 - q') - p' * (1 - q) = 0 := by linarith
    rw [e, abs_zero] at m2; linarith
  · rw [key p q p' q' hp hq hp' hq' h h' (by linarith), abs_zero] at m2
    linarith

/-- Six points with no three on a line have area ratio greater than `2`. -/
theorem two_lt_of_six_general {S : Finset Pt} (hS : S.card = 6)
    (hgen : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c → det2 a b c ≠ 0)
    {r : ℝ} (h : HasAreaRatio S r) : 2 < r := by
  by_contra hr
  push Not at hr
  obtain ⟨u, hu, _, hlow, hhigh, a, ha, b, hb, c, hc, hmax⟩ := h.exists_unit
  have hr0 : 0 < r := by
    obtain ⟨_, _, ⟨x, hx, y, hy, z, hz, hm⟩, _, hh, _⟩ := h.exists_unit
    have := hh x hx y hy z hz
    rw [hm] at this
    by_contra hn
    push Not at hn
    nlinarith
  have habc : det2 a b c ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hmax
    exact (mul_pos hr0 hu).ne hmax
  obtain ⟨f, fa, fb, fc⟩ := exists_normalize habc
  have hA : |affDet f| = (r * u)⁻¹ := by
    have e := det2_map f a b c
    rw [fa, fb, fc] at e
    have : affDet f * det2 a b c = 1 := by rw [← e]; norm_num [det2]
    have := congrArg abs this
    rw [abs_mul, hmax, abs_one] at this
    exact eq_inv_of_mul_eq_one_left this
  set S' := S.image f with hS'
  have hS'card : S'.card = 6 := by rw [hS', Finset.card_image_of_injective _ f.injective, hS]
  have bounds : ∀ x ∈ S', ∀ y ∈ S', ∀ z ∈ S', |det2 x y z| ≤ 1 ∧
      (x ≠ y → x ≠ z → y ≠ z → 1 / 2 ≤ |det2 x y z|) := by
    simp only [hS', Finset.forall_mem_image]
    intro x hx y hy z hz
    rw [det2_map, abs_mul, hA]
    have hru := mul_pos hr0 hu
    refine ⟨?_, fun h1 h2 h3 => ?_⟩
    · rw [inv_mul_le_iff₀ hru, mul_one]; exact hhigh x hx y hy z hz
    · have := hlow x hx y hy z hz
        (hgen x hx y hy z hz (fun e => h1 (e ▸ rfl)) (fun e => h2 (e ▸ rfl))
          (fun e => h3 (e ▸ rfl)))
      rw [le_inv_mul_iff₀ hru]
      nlinarith
  have A0 : ((0 : ℝ), (0 : ℝ)) ∈ S' := fa ▸ Finset.mem_image_of_mem _ ha
  have B0 : ((1 : ℝ), (0 : ℝ)) ∈ S' := fb ▸ Finset.mem_image_of_mem _ hb
  have C0 : ((0 : ℝ), (1 : ℝ)) ∈ S' := fc ▸ Finset.mem_image_of_mem _ hc
  set base : Finset Pt := {(0, 0), (1, 0), (0, 1)} with hbase
  have basecard : base.card = 3 := by
    rw [hbase, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_singleton] <;> simp
  have baseS : base ⊆ S' := by
    intro x hx
    simp only [hbase, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    exacts [A0, B0, C0]
  set O := S' \ base with hO
  have Ocard : O.card = 3 := by rw [hO, Finset.card_sdiff_of_subset baseS, hS'card, basecard]
  -- the barycentric coordinates of a further point
  have coords : ∀ d ∈ O, (1 / 2 ≤ |d.1| ∧ |d.1| ≤ 1) ∧ (1 / 2 ≤ |d.2| ∧ |d.2| ≤ 1) ∧
      (1 / 2 ≤ |1 - d.1 - d.2| ∧ |1 - d.1 - d.2| ≤ 1) := by
    intro d hd
    obtain ⟨hdS, hdb⟩ := Finset.mem_sdiff.1 hd
    simp only [hbase, Finset.mem_insert, Finset.mem_singleton, not_or] at hdb
    obtain ⟨d0, d1, d2⟩ := hdb
    have h1 := bounds _ A0 _ hdS _ C0
    have h2 := bounds _ A0 _ B0 _ hdS
    have h3 := bounds _ B0 _ C0 _ hdS
    have e1 : det2 (0, 0) d (0, 1) = d.1 := by simp [det2]
    have e2 : det2 (0, 0) (1, 0) d = d.2 := by simp [det2]
    have e3 : det2 (1, 0) (0, 1) d = 1 - d.1 - d.2 := by simp [det2]; ring
    rw [e1] at h1; rw [e2] at h2; rw [e3] at h3
    exact ⟨⟨h1.2 (Ne.symm d0) (by simp) d2, h1.1⟩,
      ⟨h2.2 (by simp) (Ne.symm d0) (Ne.symm d1), h2.1⟩,
      ⟨h3.2 (by simp) (Ne.symm d1) (Ne.symm d2), h3.1⟩⟩
  have types : ∀ d ∈ O,
      (d.1 + d.2 - 1 ≥ 1 / 2 ∧ 1 / 2 ≤ d.1 ∧ d.1 ≤ 1 ∧ 1 / 2 ≤ d.2 ∧ d.2 ≤ 1) ∨
      (d.1 ≤ -(1 / 2) ∧ 1 / 2 ≤ d.2 ∧ d.2 ≤ 1 ∧ 1 / 2 ≤ 1 - d.1 - d.2 ∧ 1 - d.1 - d.2 ≤ 1) ∨
      (d.2 ≤ -(1 / 2) ∧ 1 / 2 ≤ d.1 ∧ d.1 ≤ 1 ∧ 1 / 2 ≤ 1 - d.1 - d.2 ∧ 1 - d.1 - d.2 ≤ 1) := by
    intro d hd
    obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩⟩ := coords d hd
    rw [abs_le] at a2 b2 c2
    rcases le_abs.1 a1 with p | p <;> rcases le_abs.1 b1 with q | q <;>
      rcases le_abs.1 c1 with s | s
    all_goals first
      | (exfalso; linarith [a2.1, a2.2, b2.1, b2.2, c2.1, c2.2])
      | (left; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith [a2.1, a2.2, b2.1, b2.2, c2.1, c2.2])
      | (right; left; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
          linarith [a2.1, a2.2, b2.1, b2.2, c2.1, c2.2])
      | (right; right; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
          linarith [a2.1, a2.2, b2.1, b2.2, c2.1, c2.2])
  have OS : ∀ d ∈ O, d ∈ S' := fun d hd => (Finset.mem_sdiff.1 hd).1
  have two : ∀ d ∈ O, ∀ g ∈ O, d ≠ g → ∀ v ∈ base, 1 / 2 ≤ |det2 v d g| := by
    intro d hd g hg hne v hv
    exact (bounds v (baseS hv) d (OS d hd) g (OS g hg)).2
      (fun e => (Finset.mem_sdiff.1 hd).2 (e ▸ hv))
      (fun e => (Finset.mem_sdiff.1 hg).2 (e ▸ hv)) hne
  have vA : ((0 : ℝ), (0 : ℝ)) ∈ base := by simp [hbase]
  have vB : ((1 : ℝ), (0 : ℝ)) ∈ base := by simp [hbase]
  have vC : ((0 : ℝ), (1 : ℝ)) ∈ base := by simp [hbase]
  have eA : ∀ d g : Pt, det2 (0, 0) d g = d.1 * g.2 - d.2 * g.1 := by
    intro d g; simp [det2]
  have eB : ∀ d g : Pt, det2 (1, 0) d g = (d.1 - 1) * g.2 - d.2 * (g.1 - 1) := by
    intro d g; simp [det2]
  have eC : ∀ d g : Pt, det2 (0, 1) d g = d.1 * (g.2 - 1) - (d.2 - 1) * g.1 := by
    intro d g; simp [det2]
  -- there is a point beyond each side
  have exist : (∃ d ∈ O, d.1 + d.2 - 1 ≥ 1 / 2 ∧ 1 / 2 ≤ d.1 ∧ d.1 ≤ 1 ∧ 1 / 2 ≤ d.2 ∧
        d.2 ≤ 1) ∧
      (∃ e ∈ O, e.1 ≤ -(1 / 2) ∧ 1 / 2 ≤ e.2 ∧ e.2 ≤ 1 ∧ 1 / 2 ≤ 1 - e.1 - e.2 ∧
        1 - e.1 - e.2 ≤ 1) ∧
      (∃ g ∈ O, g.2 ≤ -(1 / 2) ∧ 1 / 2 ≤ g.1 ∧ g.1 ≤ 1 ∧ 1 / 2 ≤ 1 - g.1 - g.2 ∧
        1 - g.1 - g.2 ≤ 1) := by
    set side : Pt → Fin 3 := fun d => if d.1 < 0 then 1 else if d.2 < 0 then 2 else 0
      with hside
    have spec : ∀ d ∈ O,
        (side d = 0 → d.1 + d.2 - 1 ≥ 1 / 2 ∧ 1 / 2 ≤ d.1 ∧ d.1 ≤ 1 ∧ 1 / 2 ≤ d.2 ∧ d.2 ≤ 1) ∧
        (side d = 1 → d.1 ≤ -(1 / 2) ∧ 1 / 2 ≤ d.2 ∧ d.2 ≤ 1 ∧ 1 / 2 ≤ 1 - d.1 - d.2 ∧
          1 - d.1 - d.2 ≤ 1) ∧
        (side d = 2 → d.2 ≤ -(1 / 2) ∧ 1 / 2 ≤ d.1 ∧ d.1 ≤ 1 ∧ 1 / 2 ≤ 1 - d.1 - d.2 ∧
          1 - d.1 - d.2 ≤ 1) := by
      intro d hd
      rcases types d hd with t | t | t
      · have : side d = 0 := by
          simp only [hside]
          rw [ite_eq_right (by linarith [t.2.1]), ite_eq_right (by linarith [t.2.2.2.1])]
        rw [this]
        exact ⟨fun _ => t, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
      · have : side d = 1 := by
          simp only [hside]
          rw [ite_eq_left (by linarith [t.1])]
        rw [this]
        exact ⟨fun h => absurd h (by decide), fun _ => t, fun h => absurd h (by decide)⟩
      · have : side d = 2 := by
          simp only [hside]
          rw [ite_eq_right (by linarith [t.2.1]), ite_eq_left (by linarith [t.1])]
        rw [this]
        exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => t⟩
    have inj : Set.InjOn side O := by
      intro d hd g hg e
      by_contra hne
      have nA := two d hd g hg hne _ vA
      have nB := two d hd g hg hne _ vB
      have nC := two d hd g hg hne _ vC
      rw [eA] at nA; rw [eB] at nB; rw [eC] at nC
      have key : side d = 0 ∨ side d = 1 ∨ side d = 2 := by
        generalize side d = i
        revert i; decide
      rcases key with k | k | k
      · obtain ⟨t1, t2, t3, t4, t5⟩ := (spec d hd).1 k
        obtain ⟨s1, s2, s3, s4, s5⟩ := (spec g hg).1 (e ▸ k)
        refine same_side (p := d.1) (q := d.2) (p' := g.1) (q' := g.2) t3 t5 s3 s5
          (by linarith) (by linarith) ?_ ?_
        · rw [← abs_neg] at nB; convert nB using 2; ring
        · rw [← abs_neg] at nC; convert nC using 2; ring
      · obtain ⟨t1, t2, t3, t4, t5⟩ := (spec d hd).2.1 k
        obtain ⟨s1, s2, s3, s4, s5⟩ := (spec g hg).2.1 (e ▸ k)
        refine same_side (p := d.2) (q := 1 - d.1 - d.2) (p' := g.2) (q' := 1 - g.1 - g.2)
          t3 t5 s3 s5 (by linarith) (by linarith) ?_ ?_
        · rw [← abs_neg] at nC; convert nC using 2; ring
        · rw [← abs_neg] at nA; convert nA using 2; ring
      · obtain ⟨t1, t2, t3, t4, t5⟩ := (spec d hd).2.2 k
        obtain ⟨s1, s2, s3, s4, s5⟩ := (spec g hg).2.2 (e ▸ k)
        refine same_side (p := 1 - d.1 - d.2) (q := d.1) (p' := 1 - g.1 - g.2) (q' := g.1)
          t5 t3 s5 s3 (by linarith) (by linarith) ?_ ?_
        · rw [← abs_neg] at nA; convert nA using 2; ring
        · rw [← abs_neg] at nB; convert nB using 2; ring
    have img : O.image side = Finset.univ := by
      refine Finset.eq_univ_of_card _ ?_
      rw [Finset.card_image_of_injOn inj, Ocard, Fintype.card_fin]
    have get : ∀ i : Fin 3, ∃ d ∈ O, side d = i := fun i =>
      Finset.mem_image.1 (img ▸ Finset.mem_univ i)
    obtain ⟨d, hd, d0⟩ := get 0
    obtain ⟨e, he, e1⟩ := get 1
    obtain ⟨g, hg, g2⟩ := get 2
    exact ⟨⟨d, hd, (spec d hd).1 d0⟩, ⟨e, he, (spec e he).2.1 e1⟩,
      ⟨g, hg, (spec g hg).2.2 g2⟩⟩
  obtain ⟨⟨d, hd, d1, d2, d3, d4, d5⟩, ⟨e, he, e1, e2, e3, e4, e5⟩,
    ⟨g, hg, g1, g2, g3, g4, g5⟩⟩ := exist
  set K0 := convexHull ℝ ({(0, 0), (1, 0), (0, 1)} : Set Pt) with hK0
  set K1 := convexHull ℝ ({(1, 0), d, (0, 1)} : Set Pt) with hK1
  set K2 := convexHull ℝ ({(0, 1), e, (0, 0)} : Set Pt) with hK2
  set K3 := convexHull ℝ ({(0, 0), g, (1, 0)} : Set Pt) with hK3
  have half : ∀ (p q s : Pt) (α β γ : ℝ), α * p.1 + β * p.2 ≤ γ → α * q.1 + β * q.2 ≤ γ →
      α * s.1 + β * s.2 ≤ γ →
      ∀ x ∈ convexHull ℝ ({p, q, s} : Set Pt), α * x.1 + β * x.2 ≤ γ := by
    intro p q s α β γ hp hq hs x hx
    have cv : Convex ℝ {x : Pt | α * x.1 + β * x.2 ≤ γ} := by
      have := convex_halfSpace_le (𝕜 := ℝ) (f := fun x : Pt => α * x.1 + β * x.2)
        ⟨fun x y => by simp only [Prod.fst_add, Prod.snd_add]; ring,
          fun c x => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring⟩ γ
      exact this
    refine convexHull_min ?_ cv hx
    intro y hy
    rcases hy with rfl | rfl | rfl
    exacts [hp, hq, hs]
  have sep : ∀ (A B : Set Pt) (α β γ : ℝ), (β = 1 ∨ (β = 0 ∧ α = 1)) →
      (∀ x ∈ A, α * x.1 + β * x.2 ≤ γ) → (∀ x ∈ B, -α * x.1 + -β * x.2 ≤ -γ) →
      AEDisjoint volume A B := by
    intro A B α β γ hl h1 h2
    refine measure_mono_null (fun x hx => ?_) (volume_line α β γ hl)
    have a1 := h1 x hx.1
    have a2 := h2 x hx.2
    change α * x.1 + β * x.2 = γ
    linarith
  have s01 : AEDisjoint volume K0 K1 := sep _ _ 1 1 1 (Or.inl rfl)
    (half _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num))
    (half _ _ _ _ _ _ (by norm_num) (by linarith) (by norm_num))
  have s02 : AEDisjoint volume K2 K0 := sep _ _ 1 0 0 (Or.inr ⟨rfl, rfl⟩)
    (half _ _ _ _ _ _ (by norm_num) (by linarith) (by norm_num))
    (half _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num))
  have s03 : AEDisjoint volume K3 K0 := sep _ _ 0 1 0 (Or.inl rfl)
    (half _ _ _ _ _ _ (by norm_num) (by linarith) (by norm_num))
    (half _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num))
  have s12 : AEDisjoint volume K2 K1 := sep _ _ 1 0 0 (Or.inr ⟨rfl, rfl⟩)
    (half _ _ _ _ _ _ (by norm_num) (by linarith) (by norm_num))
    (half _ _ _ _ _ _ (by norm_num) (by linarith) (by norm_num))
  have s13 : AEDisjoint volume K3 K1 := sep _ _ 0 1 0 (Or.inl rfl)
    (half _ _ _ _ _ _ (by norm_num) (by linarith) (by norm_num))
    (half _ _ _ _ _ _ (by norm_num) (by linarith) (by norm_num))
  have s23 : AEDisjoint volume K2 K3 := sep _ _ 1 0 0 (Or.inr ⟨rfl, rfl⟩)
    (half _ _ _ _ _ _ (by norm_num) (by linarith) (by norm_num))
    (half _ _ _ _ _ _ (by norm_num) (by linarith) (by norm_num))
  have nm : ∀ p q s : Pt, NullMeasurableSet (convexHull ℝ ({p, q, s} : Set Pt)) volume :=
    fun p q s => ((Set.toFinite _).isCompact_convexHull (𝕜 := ℝ)).measurableSet.nullMeasurableSet
  have un : volume (K0 ∪ K1 ∪ K2 ∪ K3) = volume K0 + volume K1 + volume K2 + volume K3 := by
    rw [measure_union₀ (nm _ _ _), measure_union₀ (nm _ _ _), measure_union₀ (nm _ _ _) s01]
    · exact AEDisjoint.union_left s02.symm s12.symm
    · exact AEDisjoint.union_left (AEDisjoint.union_left s03.symm s13.symm) s23
  have inS : ∀ p q s : Pt, p ∈ S' → q ∈ S' → s ∈ S' →
      convexHull ℝ ({p, q, s} : Set Pt) ⊆ convexHull ℝ (S' : Set Pt) := by
    intro p q s hp hq hs
    refine convexHull_mono ?_
    rintro x (rfl | rfl | rfl)
    exacts [hp, hq, hs]
  have sub : K0 ∪ K1 ∪ K2 ∪ K3 ⊆ convexHull ℝ (S' : Set Pt) :=
    union_subset (union_subset (union_subset (inS _ _ _ A0 B0 C0) (inS _ _ _ B0 (OS d hd) C0))
      (inS _ _ _ C0 (OS e he) A0)) (inS _ _ _ A0 (OS g hg) B0)
  have big : ∀ (p q s : Pt) (w : ℝ), w ≤ |det2 p q s| →
      ENNReal.ofReal (w / 2) ≤ volume (convexHull ℝ ({p, q, s} : Set Pt)) := fun p q s w h =>
    (ENNReal.ofReal_le_ofReal (by linarith)).trans (le_volume_triangle p q s)
  have v0 := big (0, 0) (1, 0) (0, 1) 1 (by norm_num [det2])
  have v1 := big (1, 0) d (0, 1) (1 / 2) (le_abs.2 (Or.inl (by
    simp only [det2]; linarith)))
  have v2 := big (0, 1) e (0, 0) (1 / 2) (le_abs.2 (Or.inl (by
    simp only [det2]; linarith)))
  have v3 := big (0, 0) g (1, 0) (1 / 2) (le_abs.2 (Or.inl (by
    simp only [det2]; linarith)))
  have low : ENNReal.ofReal (5 / 4) ≤ volume (convexHull ℝ (S' : Set Pt)) := by
    refine le_trans ?_ (measure_mono sub)
    rw [un]
    refine le_trans (le_of_eq ?_) (add_le_add (add_le_add (add_le_add v0 v1) v2) v3)
    rw [← ENNReal.ofReal_add, ← ENNReal.ofReal_add, ← ENNReal.ofReal_add] <;> norm_num
  have up := area_convexHull_le (S := S') (T := 1 / 2) (by norm_num) (fun x hx y hy z hz => by
    have := (bounds x hx y hy z hz).1
    unfold triangleArea; linarith)
  have fin : volume (convexHull ℝ (S' : Set Pt)) ≠ ⊤ :=
    (S'.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).measure_lt_top.ne
  have low' := (ENNReal.ofReal_le_iff_le_toReal fin).1 low
  rw [← measureReal_def] at low'
  have h3 : 0 < √3 := by positivity
  have := low'.trans up
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at this
  have s3 : (1.7 : ℝ) < √3 := by
    rw [lt_sqrt (by norm_num)]; norm_num
  have := pi_lt_d2
  linarith

end ErdosPurdyStrausAreas
