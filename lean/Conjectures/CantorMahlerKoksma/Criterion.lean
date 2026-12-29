import Conjectures.CantorMahlerKoksma.Exponents
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The exact exponents in one degree

A sequence of marked algebraic approximations of degree `m`, together with a lower bound for all
other irreducible polynomials of that degree, determines both exponents in degree exactly `m`.
-/

namespace CantorMahlerKoksma

open Polynomial Set Filter Topology

noncomputable section

theorem eventually_sqrt {ε : ℝ} (hε : 0 < ε) (C : ℝ) : ∀ᶠ x : ℝ in atTop, √x + C ≤ ε * x := by
  filter_upwards [eventually_ge_atTop ((2 / ε) ^ 2), eventually_ge_atTop (2 * |C| / ε),
    eventually_ge_atTop 0] with x h1 h2 h3
  have h4 : 2 / ε ≤ √x := Real.le_sqrt_of_sq_le h1
  have h5 : 2 ≤ ε * √x := by rwa [div_le_iff₀ hε, mul_comm] at h4
  have h6 : 2 * |C| ≤ ε * x := by rw [div_le_iff₀ hε] at h2; linarith
  have h7 := Real.mul_self_sqrt h3
  have h8 := Real.sqrt_nonneg x
  nlinarith [le_abs_self C]

theorem eventually_linear {ε : ℝ} (hε : 0 < ε) (C : ℝ) : ∀ᶠ x : ℝ in atTop, C < ε * x := by
  filter_upwards [eventually_gt_atTop (C / ε)] with x h
  rwa [div_lt_iff₀ hε, mul_comm] at h

/-- Comparison with a power of the height, in logarithmic form. -/
theorem le_rpow_iff {b y H w : ℝ} (hb : 1 < b) (hy : 0 < y) (hH : 0 < H) :
    y ≤ H ^ w ↔ Real.logb b y ≤ w * Real.logb b H := by
  rw [← Real.logb_rpow_eq_mul_logb_of_pos hH, Real.logb_le_logb hb hy (by positivity)]

/-- A marked approximation: the polynomial `F` with root `α`, seen from `ξ`, at scale `b^x`. -/
structure Marked (b : ℝ) (m : ℕ) (A V Δ κ ξ x α : ℝ) (F : ℤ[X]) : Prop where
  irr : Irreducible F
  deg : F.natDegree = m
  root : aeval α F = 0
  height_ge : b ^ (A * x - κ) ≤ height F
  height_le : (height F : ℝ) ≤ b ^ (A * x + κ)
  dist_ge : b ^ (-(A * (V + 1)) * x - κ) ≤ |ξ - α|
  dist_le : |ξ - α| ≤ b ^ (-(A * (V + 1)) * x + √x + κ)
  val_ge : b ^ ((A - A * Δ) * x - κ) * |ξ - α| ≤ |aeval ξ F|
  val_le : |aeval ξ F| ≤ b ^ ((A - A * Δ) * x + κ) * |ξ - α|
  other : ∀ γ : ℝ, aeval γ F = 0 → γ ≠ α → |ξ - α| ≤ |ξ - γ|

theorem exact_degree {b : ℝ} (hb : 1 < b) {m : ℕ} (hm : m ≠ 0) {A V Δ κ ξ : ℝ} (hA : 0 < A)
    (hΔ : 0 ≤ Δ) {J : Set ℕ} (hJ : J.Infinite) {x : ℕ → ℕ} (hx : Tendsto x atTop atTop)
    {α : ℕ → ℝ} {F : ℕ → ℤ[X]} (h : ∀ j ∈ J, Marked b m A V Δ κ ξ (x j) (α j) (F j))
    (hc : ∃ B : ℝ, ∀ G : ℤ[X], Irreducible G → G.natDegree = m → B ≤ height G →
      (∀ j ∈ J, G ≠ F j ∧ G ≠ -F j) → (height G : ℝ) ^ (-V) ≤ |aeval ξ G| ∧
        ∀ γ : ℝ, aeval γ G = 0 → (height G : ℝ) ^ (-V - 1) ≤ |ξ - γ|) :
    PolyUpper m (V + Δ) ξ ∧ PolyLower m (V + Δ) ξ ∧ RootUpper m V ξ ∧ RootLower m V ξ := by
  have hb0 : (0 : ℝ) < b := by linarith
  have hxR : Tendsto (fun j => (x j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hx
  -- logarithmic form of the data
  have hlog : ∀ j ∈ J, 0 < |ξ - α j| ∧ 0 < |aeval ξ (F j)| ∧ (0 : ℝ) < height (F j) ∧
      A * x j - κ ≤ Real.logb b (height (F j)) ∧ Real.logb b (height (F j)) ≤ A * x j + κ ∧
      -(A * (V + 1)) * x j - κ ≤ Real.logb b |ξ - α j| ∧
      Real.logb b |ξ - α j| ≤ -(A * (V + 1)) * x j + √(x j) + κ ∧
      (A - A * Δ) * x j - κ + Real.logb b |ξ - α j| ≤ Real.logb b |aeval ξ (F j)| ∧
      Real.logb b |aeval ξ (F j)| ≤ (A - A * Δ) * x j + κ + Real.logb b |ξ - α j| := by
    intro j hj
    have M := h j hj
    have p1 : 0 < |ξ - α j| := lt_of_lt_of_le (by positivity) M.dist_ge
    have p2 : 0 < |aeval ξ (F j)| := lt_of_lt_of_le (by positivity) M.val_ge
    have p3 : (0 : ℝ) < height (F j) := lt_of_lt_of_le (by positivity) M.height_ge
    refine ⟨p1, p2, p3, (Real.le_logb_iff_rpow_le hb p3).2 M.height_ge,
      (Real.logb_le_iff_le_rpow hb p3).2 M.height_le, (Real.le_logb_iff_rpow_le hb p1).2 M.dist_ge,
      (Real.logb_le_iff_le_rpow hb p1).2 M.dist_le, ?_, ?_⟩
    · rw [Real.le_logb_iff_rpow_le hb p2, Real.rpow_add hb0, Real.rpow_logb hb0 hb.ne' p1]
      exact M.val_ge
    · rw [Real.logb_le_iff_le_rpow hb p2, Real.rpow_add hb0, Real.rpow_logb hb0 hb.ne' p1]
      exact M.val_le
  -- heights tend to infinity along the marked stages
  have hHinf : ∀ B : ℝ, ∀ᶠ j in atTop, j ∈ J → B < height (F j) := by
    intro B
    filter_upwards [hxR.eventually (eventually_linear hA (κ + Real.logb b (max B 1)))] with j hj hjJ
    obtain ⟨-, -, p3, h1, -⟩ := hlog j hjJ
    have : Real.logb b (max B 1) < Real.logb b (height (F j)) := by linarith
    exact (le_max_left _ _).trans_lt
      ((Real.logb_lt_logb_iff hb (by positivity) p3).1 this)
  have hroot := fun j hj => of_root (h j hj).irr (by rw [(h j hj).deg]; exact hm) (h j hj).root
  obtain ⟨B, hB⟩ := hc
  have hB1 : ∀ {H : ℝ}, max B 2 ≤ H → B ≤ H ∧ 1 < H := fun h =>
    ⟨(le_max_left _ _).trans h, by linarith [(le_max_right B 2).trans h]⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro w hw
    have hev : ∀ᶠ j in atTop, j ∈ J → (height (F j) : ℝ) ^ (-w) < |aeval ξ (F j)| := by
      filter_upwards [hxR.eventually (eventually_linear (ε := A * (w - (V + Δ)))
        (mul_pos hA (by linarith)) ((2 + |w|) * κ)), hxR.eventually (eventually_linear hA (|κ|))]
        with j hj1 hj2 hjJ
      obtain ⟨p1, p2, p3, h1, h2, h3, h4, h5, h6⟩ := hlog j hjJ
      rw [← not_le, le_rpow_iff hb p2 p3, not_le]
      have : -w * Real.logb b (height (F j)) ≤ -w * (A * x j) + |w| * κ := by
        rcases le_or_gt 0 w with h0 | h0
        · rw [abs_of_nonneg h0]; nlinarith
        · rw [abs_of_neg h0]; nlinarith
      nlinarith
    obtain ⟨N, hN⟩ := eventually_atTop.1 hev
    refine ((finite_of_height_le (S := {P : ℤ[X] | P.natDegree ≤ m ∧ (height P : ℝ) ≤ max B 2})
      fun P hP => hP).union (((finite_Iio N).image F).union
        ((finite_Iio N).image fun j => -F j))).subset ?_
    rintro G ⟨g1, g2, g3⟩
    by_cases hG : (height G : ℝ) ≤ max B 2
    · exact Or.inl ⟨g2.le, hG⟩
    right
    obtain ⟨b1, b2⟩ := hB1 (not_le.1 hG).le
    by_cases hF : ∀ j ∈ J, G ≠ F j ∧ G ≠ -F j
    · exfalso
      have h1 := (hB G g1 g2 b1 hF).1.trans g3
      rw [Real.rpow_le_rpow_left_iff b2] at h1
      linarith
    · push Not at hF
      obtain ⟨j, hj, hj'⟩ := hF
      by_cases hGF : G = F j
      · left
        refine ⟨j, ?_, hGF.symm⟩
        by_contra hjN
        exact absurd (hN j (not_lt.1 hjN) hj) (not_lt.2 (hGF ▸ g3))
      · right
        have hGF := hj' hGF
        refine ⟨j, ?_, hGF.symm⟩
        by_contra hjN
        rw [hGF, height_neg, map_neg, abs_neg] at g3
        exact absurd (hN j (not_lt.1 hjN) hj) (not_lt.2 g3)
  · intro w hw hfin
    have hev : ∀ᶠ j in atTop, j ∈ J → |aeval ξ (F j)| ≤ (height (F j) : ℝ) ^ (-w) := by
      filter_upwards [hxR.eventually (eventually_sqrt (ε := A * (V + Δ - w))
        (mul_pos hA (by linarith)) ((2 + |w|) * κ)), hxR.eventually (eventually_linear hA (|κ|))]
        with j hj1 hj2 hjJ
      obtain ⟨p1, p2, p3, h1, h2, h3, h4, h5, h6⟩ := hlog j hjJ
      rw [le_rpow_iff hb p2 p3]
      have : -w * (A * x j) - |w| * κ ≤ -w * Real.logb b (height (F j)) := by
        rcases le_or_gt 0 w with h0 | h0
        · rw [abs_of_nonneg h0]; nlinarith
        · rw [abs_of_neg h0]; nlinarith
      nlinarith
    obtain ⟨B', hB'⟩ := (hfin.image fun P => (height P : ℝ)).bddAbove
    obtain ⟨j, ⟨j1, j2⟩, hj⟩ := ((hev.and (hHinf B')).and_frequently
      (Nat.frequently_atTop_iff_infinite.2 hJ)).exists
    have := hB' (mem_image_of_mem _ ⟨(h j hj).irr, (h j hj).deg, j1 hj⟩)
    linarith [j2 hj]
  · intro v hv
    have hev : ∀ᶠ j in atTop, j ∈ J → (height (F j) : ℝ) ^ (-v - 1) < |ξ - α j| := by
      filter_upwards [hxR.eventually (eventually_linear (ε := A * (v - V))
        (mul_pos hA (by linarith)) ((1 + |v + 1|) * κ)), hxR.eventually (eventually_linear hA (|κ|))]
        with j hj1 hj2 hjJ
      obtain ⟨p1, p2, p3, h1, h2, h3, h4, h5, h6⟩ := hlog j hjJ
      rw [← not_le, le_rpow_iff hb p1 p3, not_le]
      have : (-v - 1) * Real.logb b (height (F j)) ≤ (-v - 1) * (A * x j) + |v + 1| * κ := by
        rcases le_or_gt 0 (v + 1) with h0 | h0
        · rw [abs_of_nonneg h0]; nlinarith
        · rw [abs_of_neg h0]; nlinarith
      nlinarith
    obtain ⟨N, hN⟩ := eventually_atTop.1 hev
    refine ((finite_algebraic (S := {β : ℝ | IsAlgebraic ℚ β ∧ algDegree β ≤ m ∧
      (algHeight β : ℝ) ≤ max B 2}) fun P hP => hP).union
        ((finite_Iio N).biUnion fun j _ => (F j).rootSet_finite ℝ)).subset ?_
    rintro β ⟨g1, g2, g3⟩
    obtain ⟨-, i1, i2, i3⟩ := intMinpoly_spec g1
    by_cases hG : (algHeight β : ℝ) ≤ max B 2
    · exact Or.inl ⟨g1, g2.le, hG⟩
    right
    obtain ⟨b1, b2⟩ := hB1 (not_le.1 hG).le
    by_cases hF : ∀ j ∈ J, intMinpoly β ≠ F j ∧ intMinpoly β ≠ -F j
    · exfalso
      have h1 := ((hB _ i1 (i2.trans g2) b1 hF).2 β i3).trans g3
      change (algHeight β : ℝ) ^ _ ≤ (algHeight β : ℝ) ^ _ at h1
      rw [Real.rpow_le_rpow_left_iff b2] at h1
      linarith
    · push Not at hF
      obtain ⟨j, hj, hj'⟩ := hF
      have hβ : aeval β (F j) = 0 := by
        by_cases hGF : intMinpoly β = F j
        · rwa [hGF] at i3
        · rw [hj' hGF, map_neg, neg_eq_zero] at i3; exact i3
      refine mem_biUnion (x := j) ?_ (mem_rootSet.2 ⟨(h j hj).irr.ne_zero, hβ⟩)
      by_contra hjN
      have h1 := hN j (not_lt.1 hjN) hj
      have h2 : algHeight β = height (F j) :=
        (of_root (h j hj).irr (by rw [(h j hj).deg]; exact hm) hβ).2.2
      rw [h2] at g3
      have h3 : |ξ - α j| ≤ |ξ - β| := by
        by_cases he : β = α j
        · rw [he]
        · exact (h j hj).other β hβ he
      linarith
  · intro v hv hfin
    have hev : ∀ᶠ j in atTop, j ∈ J → |ξ - α j| ≤ (height (F j) : ℝ) ^ (-v - 1) := by
      filter_upwards [hxR.eventually (eventually_sqrt (ε := A * (V - v))
        (mul_pos hA (by linarith)) ((1 + |v + 1|) * κ)), hxR.eventually (eventually_linear hA (|κ|))]
        with j hj1 hj2 hjJ
      obtain ⟨p1, p2, p3, h1, h2, h3, h4, h5, h6⟩ := hlog j hjJ
      rw [le_rpow_iff hb p1 p3]
      have : (-v - 1) * (A * x j) - |v + 1| * κ ≤ (-v - 1) * Real.logb b (height (F j)) := by
        rcases le_or_gt 0 (v + 1) with h0 | h0
        · rw [abs_of_nonneg h0]; nlinarith
        · rw [abs_of_neg h0]; nlinarith
      nlinarith
    obtain ⟨B', hB'⟩ := (hfin.image fun P => (algHeight P : ℝ)).bddAbove
    obtain ⟨j, ⟨j1, j2⟩, hj⟩ := ((hev.and (hHinf B')).and_frequently
      (Nat.frequently_atTop_iff_infinite.2 hJ)).exists
    obtain ⟨r1, r2, r3⟩ := hroot j hj
    have := hB' (mem_image_of_mem _ ⟨r1, r2.trans (h j hj).deg, by rw [r3]; exact j1 hj⟩)
    simp only [r3] at this
    linarith [j2 hj]

end

end CantorMahlerKoksma
