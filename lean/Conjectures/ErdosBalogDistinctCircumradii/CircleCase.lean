import Conjectures.ErdosBalogDistinctCircumradii.RichCurve
import Conjectures.ErdosBalogDistinctCircumradii.EllipseGrowth

/-!
# Many points on a circle

If a positive proportion of a set with `O(n)` radii lies on one circle, then every point of the
set off that circle is its center.
-/

namespace ErdosBalogDistinctCircumradii

open Finset Real

noncomputable section

theorem exists_half_param {x y : ℝ} (h : x ^ 2 + y ^ 2 = 1) :
    ∃ t ∈ Set.Ico 0 π, cos (2 * t) = x ∧ sin (2 * t) = y := by
  have hz : ‖(⟨x, y⟩ : ℂ)‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_mk]
    linear_combination h
  have h0 : (⟨x, y⟩ : ℂ) ≠ 0 := by intro h0; rw [h0] at hz; simp at hz
  have hc := Complex.cos_arg h0
  have hs := Complex.sin_arg (⟨x, y⟩ : ℂ)
  rw [hz, div_one] at hc hs
  have h1 := Complex.neg_pi_lt_arg (⟨x, y⟩ : ℂ)
  have h2 := Complex.arg_le_pi (⟨x, y⟩ : ℂ)
  have hπ := pi_pos
  by_cases hn : Complex.arg ⟨x, y⟩ < 0
  · refine ⟨Complex.arg ⟨x, y⟩ / 2 + π, ⟨by linarith, by linarith⟩, ?_, ?_⟩
    · rw [show 2 * (Complex.arg ⟨x, y⟩ / 2 + π) = Complex.arg ⟨x, y⟩ + 2 * π by ring,
        cos_add_two_pi]; exact hc
    · rw [show 2 * (Complex.arg ⟨x, y⟩ / 2 + π) = Complex.arg ⟨x, y⟩ + 2 * π by ring,
        sin_add_two_pi]; exact hs
  · push Not at hn
    refine ⟨Complex.arg ⟨x, y⟩ / 2, ⟨by linarith, by linarith⟩, ?_, ?_⟩
    · rw [show 2 * (Complex.arg ⟨x, y⟩ / 2) = Complex.arg ⟨x, y⟩ by ring]; exact hc
    · rw [show 2 * (Complex.arg ⟨x, y⟩ / 2) = Complex.arg ⟨x, y⟩ by ring]; exact hs

/-- Let `y` be a point of the circle with center `D` and radius `ρ`, where `D ^ 2 ≠ ρ ^ 2`. Inversion
in the unit circle takes `y` to the point `(D + ρ * exp (2 * t * I)) / (D ^ 2 - ρ ^ 2)` for some
`t ∈ [0, π)`. The statement is in coordinates. -/
theorem exists_circle_param {D ρ : ℝ} (hρ : 0 < ρ) {y : ℂ}
    (hy : dist y D = ρ) (hne : D ^ 2 - ρ ^ 2 ≠ 0) :
    ∃ t ∈ Set.Ico 0 π, 0 < y.re ^ 2 + y.im ^ 2 ∧
      (D ^ 2 - ρ ^ 2) * y.re = (D + ρ * cos (2 * t)) * (y.re ^ 2 + y.im ^ 2) ∧
      (D ^ 2 - ρ ^ 2) * y.im = ρ * sin (2 * t) * (y.re ^ 2 + y.im ^ 2) := by
  rw [dist_eq_iff _ _ hρ.le] at hy
  simp only [Complex.ofReal_re, Complex.ofReal_im, sub_zero] at hy
  set N := y.re ^ 2 + y.im ^ 2 with hN
  have hN0 : N ≠ 0 := by
    intro h
    have h1 : y.re = 0 := by nlinarith [sq_nonneg y.re, sq_nonneg y.im]
    have h2 : y.im = 0 := by nlinarith [sq_nonneg y.re, sq_nonneg y.im]
    rw [h1, h2] at hy; apply hne; linear_combination hy
  have hNpos : 0 < N := lt_of_le_of_ne (by positivity) hN0.symm
  set κ := D ^ 2 - ρ ^ 2 with hκ
  have hrel : N - 2 * D * y.re + κ = 0 := by rw [hN, hκ]; linear_combination hy
  obtain ⟨t, ht, hc, hs⟩ := exists_half_param (x := (κ * y.re / N - D) / ρ)
    (y := (κ * y.im / N) / ρ) (by
      field_simp
      rw [hN] at hrel ⊢
      have e : (y.re * κ - (y.re ^ 2 + y.im ^ 2) * D) ^ 2 + (y.im * κ) ^ 2 -
          (y.re ^ 2 + y.im ^ 2) ^ 2 * ρ ^ 2 = 0 := by
        rw [hκ] at hrel ⊢
        linear_combination (y.re ^ 2 + y.im ^ 2) * (D ^ 2 - ρ ^ 2) * hrel
      linear_combination e)
  refine ⟨t, ht, hNpos, ?_, ?_⟩
  · rw [hc]; field_simp; ring
  · rw [hs]; field_simp

/-- The radius of the circle through the origin and two points of the circle. -/
theorem circle_pair_radius {D ρ : ℝ} {P : Finset ℂ} (h0 : (0 : ℂ) ∈ P)
    (hne : D ^ 2 - ρ ^ 2 ≠ 0) {y y' : ℂ} (hy : y ∈ P) (hy' : y' ∈ P) (hyy : y ≠ y') {u t : ℝ}
    (hN : 0 < y.re ^ 2 + y.im ^ 2) (hN' : 0 < y'.re ^ 2 + y'.im ^ 2)
    (h1 : (D ^ 2 - ρ ^ 2) * y.re = (D + ρ * cos (2 * u)) * (y.re ^ 2 + y.im ^ 2))
    (h2 : (D ^ 2 - ρ ^ 2) * y.im = ρ * sin (2 * u) * (y.re ^ 2 + y.im ^ 2))
    (h1' : (D ^ 2 - ρ ^ 2) * y'.re = (D + ρ * cos (2 * t)) * (y'.re ^ 2 + y'.im ^ 2))
    (h2' : (D ^ 2 - ρ ^ 2) * y'.im = ρ * sin (2 * t) * (y'.re ^ 2 + y'.im ^ 2))
    (hF : bil (D + ρ) (ρ - D) u t ≠ 0) :
    |D ^ 2 - ρ ^ 2| / (2 * |bil (D + ρ) (ρ - D) u t|) ∈ radii P := by
  set κ := D ^ 2 - ρ ^ 2 with hκ
  set F := bil (D + ρ) (ρ - D) u t with hFdef
  set r := |κ| / (2 * |F|) with hr
  have hr0 : 0 < r := div_pos (abs_pos.mpr hne) (mul_pos two_pos (abs_pos.mpr hF))
  have hr2 : r ^ 2 = (κ / (2 * F)) ^ 2 := by
    rw [hr, div_pow, div_pow, mul_pow, mul_pow, sq_abs, sq_abs]
  let c : ℂ := ⟨κ / (2 * F) * cos (u + t), κ / (2 * F) * sin (u + t)⟩
  have hcs := sin_sq_add_cos_sq (u + t)
  have hFe : F = D * cos (u + t) + ρ * cos (u - t) := by
    rw [hFdef, cos_add, cos_sub]; unfold bil; ring
  -- a point whose inverse has the right offset lies on the circle
  have key : ∀ (w : ℂ) (v : ℝ), 0 < w.re ^ 2 + w.im ^ 2 →
      κ * w.re = (D + ρ * cos (2 * v)) * (w.re ^ 2 + w.im ^ 2) →
      κ * w.im = ρ * sin (2 * v) * (w.re ^ 2 + w.im ^ 2) →
      D * cos (u + t) + ρ * cos (2 * v - (u + t)) = F → dist w c = r := by
    intro w v hw e1 e2 e3
    rw [dist_eq_iff _ _ hr0.le, hr2]
    simp only [c]
    rw [cos_sub] at e3
    have e4 : κ * (w.re * cos (u + t) + w.im * sin (u + t)) = F * (w.re ^ 2 + w.im ^ 2) := by
      linear_combination cos (u + t) * e1 + sin (u + t) * e2 + (w.re ^ 2 + w.im ^ 2) * e3
    have e5 : κ / (2 * F) * (w.re * cos (u + t) + w.im * sin (u + t)) =
        (w.re ^ 2 + w.im ^ 2) / 2 := by
      field_simp; linear_combination e4
    linear_combination -2 * e5 + (κ / (2 * F)) ^ 2 * hcs
  have d0 : dist (0 : ℂ) c = r := by
    rw [dist_eq_iff _ _ hr0.le, hr2]
    simp only [c, Complex.zero_re, Complex.zero_im]
    linear_combination (κ / (2 * F)) ^ 2 * hcs
  have d1 : dist y c = r := key y u hN h1 h2 (by
    rw [hFe, show 2 * u - (u + t) = u - t by ring])
  have d2 : dist y' c = r := key y' t hN' h1' h2' (by
    rw [hFe, show 2 * t - (u + t) = -(u - t) by ring, cos_neg])
  refine mem_radii_of_dist hr0 h0 hy hy' d0 d1 d2 ?_ ?_ hyy
  · rintro rfl; simp at hN
  · rintro rfl; simp at hN'

/-- The normalized form, with the exceptional point at the origin. -/
theorem circle_case_normal {P S : Finset ℂ} (h0 : (0 : ℂ) ∈ P) {D ρ : ℝ} (hD : 0 < D) (hρ : 0 < ρ)
    (hne : D ≠ ρ) (hSP : S ⊆ P) (hS : ∀ y ∈ S, dist y D = ρ) {m : ℕ} (hm : 1 ≤ m)
    (hs : 40 ≤ S.card) (hR : 2 * radiusCount P + 1 ≤ m * S.card) :
    S.card ≤ 36799488 * m ^ 6 := by
  classical
  have hκ : D ^ 2 - ρ ^ 2 ≠ 0 := by
    intro h
    have : (D - ρ) * (D + ρ) = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h | h
    · exact hne (by linarith)
    · linarith
  have hpar : ∀ y ∈ S, ∃ t ∈ Set.Ico 0 π, 0 < y.re ^ 2 + y.im ^ 2 ∧
      (D ^ 2 - ρ ^ 2) * y.re = (D + ρ * cos (2 * t)) * (y.re ^ 2 + y.im ^ 2) ∧
      (D ^ 2 - ρ ^ 2) * y.im = ρ * sin (2 * t) * (y.re ^ 2 + y.im ^ 2) :=
    fun y hy => exists_circle_param hρ (hS y hy) hκ
  choose! t ht1 ht2 ht3 ht4 using hpar
  have hinj : Set.InjOn t (S : Set ℂ) := by
    intro y hy y' hy' h
    have a1 := ht3 y hy; have a2 := ht4 y hy; have b1 := ht3 y' hy'; have b2 := ht4 y' hy'
    have hN := ht2 y hy; have hN' := ht2 y' hy'
    rw [← h] at b1 b2
    set κ := D ^ 2 - ρ ^ 2
    set N := y.re ^ 2 + y.im ^ 2 with hNd
    set N' := y'.re ^ 2 + y'.im ^ 2 with hNd'
    have e1 : κ * (y.re * N' - y'.re * N) = 0 := by linear_combination N' * a1 - N * b1
    have e2 : κ * (y.im * N' - y'.im * N) = 0 := by linear_combination N' * a2 - N * b2
    have e1 := (mul_eq_zero.mp e1).resolve_left hκ
    have e2 := (mul_eq_zero.mp e2).resolve_left hκ
    have e3 : N * N' * (N' - N) = 0 := by
      have : (y.re * N') ^ 2 + (y.im * N') ^ 2 = (y'.re * N) ^ 2 + (y'.im * N) ^ 2 := by
        rw [show y.re * N' = y'.re * N by linarith, show y.im * N' = y'.im * N by linarith]
      rw [mul_pow, mul_pow, mul_pow, mul_pow, ← add_mul, ← add_mul, ← hNd, ← hNd'] at this
      linear_combination this
    have e4 : N' = N := by
      linarith [(mul_eq_zero.mp e3).resolve_left (mul_pos hN hN').ne']
    rw [e4] at e1 e2
    refine Complex.ext (mul_right_cancel₀ hN.ne' ?_) (mul_right_cancel₀ hN.ne' ?_) <;> linarith
  let κ := D ^ 2 - ρ ^ 2
  let 𝓡 := (radii_finite P).toFinset
  have hRc : 𝓡.card = radiusCount P := (Set.ncard_eq_toFinset_card _ (radii_finite P)).symm
  let X : Finset ℝ := insert 0 ((𝓡.image fun R => κ / (2 * R)) ∪ 𝓡.image fun R => -(κ / (2 * R)))
  have hX : X.card ≤ m * S.card := by
    refine le_trans ((card_insert_le _ _).trans (Nat.add_le_add_right
      ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)) 1)) ?_
    rw [hRc]; omega
  have hT : (S.image t).card = S.card := card_image_of_injOn hinj
  have h := bil_growth (a := D + ρ) (b := ρ - D) (T := S.image t) (X := X) (K := m * S.card)
    (by positivity) (sub_ne_zero.mpr hne.symm) (by
      intro h
      have : D * ρ = 0 := by linear_combination (1 / 4) * h
      exact (mul_pos hD hρ).ne' this) hX ?_ ?_ (by rw [hT]; exact hs) (by rw [hT]; nlinarith)
  · rw [hT] at h
    have hs0 : 0 < S.card ^ 6 := pow_pos (by omega) 6
    refine Nat.le_of_mul_le_mul_right ?_ hs0
    calc S.card * S.card ^ 6 = S.card ^ 7 := by ring
      _ ≤ _ := h
      _ = _ := by ring
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    exact ht1 y hy
  · intro u hu v hv huv
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hu
    obtain ⟨y', hy', rfl⟩ := mem_image.mp hv
    by_cases hF : bil (D + ρ) (ρ - D) (t y) (t y') = 0
    · rw [hF]; exact mem_insert_self _ _
    · have hr := circle_pair_radius h0 hκ (hSP hy) (hSP hy') (fun h => huv (by rw [h]))
        (ht2 y hy) (ht2 y' hy') (ht3 y hy) (ht4 y hy) (ht3 y' hy') (ht4 y' hy') hF
      set F := bil (D + ρ) (ρ - D) (t y) (t y')
      have hr' : |κ| / (2 * |F|) ∈ 𝓡 := (Set.Finite.mem_toFinset _).mpr hr
      have hκ' : |κ| ≠ 0 := abs_ne_zero.mpr hκ
      have hF' : |F| ≠ 0 := abs_ne_zero.mpr hF
      have hval : κ / (2 * (|κ| / (2 * |F|))) = F ∨ -(κ / (2 * (|κ| / (2 * |F|)))) = F := by
        have e : κ / (2 * (|κ| / (2 * |F|))) = κ / |κ| * |F| := by field_simp
        rw [e]
        rcases abs_cases κ with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rcases abs_cases F with ⟨h2, -⟩ | ⟨h2, -⟩ <;>
          rw [h1, h2] <;> have hκ'' : κ ≠ 0 := hκ
        · left; field_simp
        · right; field_simp
        · right; field_simp
        · left; field_simp
      refine mem_insert_of_mem (mem_union.mpr ?_)
      rcases hval with h | h
      · exact Or.inl (mem_image.mpr ⟨_, hr', h⟩)
      · exact Or.inr (mem_image.mpr ⟨_, hr', h⟩)

/-- Section 5 of the source. If a large part `S` of `P` lies on a circle and `P` has few radii,
every point of `P` off the circle is its center. -/
theorem circle_case {P S : Finset ℂ} {c : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hSP : S ⊆ P)
    (hS : ∀ y ∈ S, dist y c = ρ) {m : ℕ} (hm : 1 ≤ m) (hs : 40 ≤ S.card)
    (hR : 2 * radiusCount P + 1 ≤ m * S.card) (hbig : 36799488 * m ^ 6 < S.card) {z : ℂ}
    (hz : z ∈ P) (hzc : dist z c ≠ ρ) : z = c := by
  classical
  by_contra hne
  apply absurd hbig
  rw [not_lt]
  have hw : c - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  set D := ‖c - z‖ with hD
  have hD0 : 0 < D := norm_pos_iff.mpr hw
  have hDC : (D : ℂ) ≠ 0 := by exact_mod_cast hD0.ne'
  set e : ℂ := (starRingEnd ℂ) (c - z) / D with he
  have he1 : ‖e‖ = 1 := by
    rw [he, norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg hD0.le, ← hD,
      div_self hD0.ne']
  have hce : (c - z) * e = D := by
    rw [he, mul_div_assoc', Complex.mul_conj', ← hD]; field_simp
  have hinj : Function.Injective fun w => (w - z) * e := by
    intro a b hab
    have : e ≠ 0 := by rintro h; rw [h] at he1; simp at he1
    exact sub_left_injective (mul_right_cancel₀ this hab)
  have hc : (S.image fun w => (w - z) * e).card = S.card := card_image_of_injective _ hinj
  have hrc : radiusCount (P.image fun w => (w - z) * e) = radiusCount P := by
    unfold radiusCount; rw [radii_image P z e he1]
  rw [← hc]
  refine circle_case_normal (P := P.image fun w => (w - z) * e) ?_ hD0 hρ ?_
    (image_subset_image hSP) ?_ hm (by rw [hc]; exact hs) (by rw [hc, hrc]; exact hR)
  · exact mem_image.mpr ⟨z, hz, by simp⟩
  · rw [hD, ← Complex.dist_eq, dist_comm]; exact hzc
  · intro y hy
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hy
    rw [← hce, Complex.dist_eq, ← sub_mul, sub_sub_sub_cancel_right, norm_mul, he1, mul_one,
      ← Complex.dist_eq]
    exact hS w hw

end

end ErdosBalogDistinctCircumradii
