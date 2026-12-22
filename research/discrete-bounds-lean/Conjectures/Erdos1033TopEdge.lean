import Conjectures.Erdos1033Defs

/-!
# Adjacent extrema, regularity and the two barycentric certificates
-/

namespace Erdos1033

noncomputable section

/-- Algebraic identity for the mean degree `m = r - (r - u)^2 / (r - b)` under the
two-measure decomposition `u = (1 - τ) r + τ b`, `m = (1 - τ) r + τ u`. -/
lemma regularity_mean_identity {r u b τ : ℝ} (hrb : r - b ≠ 0) (hτ : τ = (r - u) / (r - b)) :
    (1 - τ) * r + τ * u = r - (r - u) ^ 2 / (r - b) := by
  rw [hτ]
  field_simp [hrb]
  ring

/-- The order u < m is needed here. In the application the high and low parts
of the regularization have different average degrees. -/
lemma regularity_b_lt {u b m τ : ℝ}
    (hm : 1 / 2 < m) (hτ0 : 0 < τ) (hτ1 : τ < 1 / 2) (hum : u < m)
    (hrel : m - u = τ * (u - b)) :
    b < 3 * u - 1 := by
  have : 2 * (m - u) < u - b := by nlinarith
  linarith

/-- Adjacent-maximizer algebraic reduction from `regularization.md` (eq. (4)). -/
theorem adjacent_maximizer_bound {a M s b : ℝ}
    (hMantel : a * M ≤ a ^ 2 / 2 + s * (3 * b - 2 * M) + (1 - a - s) * (a - s))
    (hs_lo : 2 * M - 1 ≤ s) (hs_hi : s ≤ 2 - 3 * b) :
    (2 * M - 1) * (2 - 3 * b) ≤ (1 - M) ^ 2 / 2 := by
  have h1 : (1 - M) ^ 2 / 2 - (a * (1 - M) - a ^ 2 / 2) = (1 - M - a) ^ 2 / 2 := by ring
  have h2 : a * (1 - M) - a ^ 2 / 2 - s * (1 - 3 * b + 2 * M - s) =
      (a ^ 2 / 2 + s * (3 * b - 2 * M) + (1 - a - s) * (a - s)) - a * M := by ring
  have h3 : s * (1 - 3 * b + 2 * M - s) - (2 * M - 1) * (2 - 3 * b) =
      (s - (2 * M - 1)) * (2 - 3 * b - s) := by ring
  have hsq : 0 ≤ (1 - M - a) ^ 2 / 2 := by positivity
  have hprod : 0 ≤ (s - (2 * M - 1)) * (2 - 3 * b - s) :=
    mul_nonneg (sub_nonneg.mpr hs_lo) (sub_nonneg.mpr hs_hi)
  linarith

/-- Corollary: for `b < 0.464`, any adjacent-maximizer configuration satisfies `M < 0.575`. -/
theorem adjacent_maximizer_M_lt {M b : ℝ}
    (hb : b < 464 / 1000) (hM1 : M ≤ 1)
    (hbound : (2 * M - 1) * (2 - 3 * b) ≤ (1 - M) ^ 2 / 2) :
    M < 575 / 1000 := by
  by_contra h
  push Not at h
  have h1 : (2 * (575 / 1000 : ℝ) - 1) * (2 - 3 * (464 / 1000 : ℝ)) ≤ (2 * M - 1) * (2 - 3 * b) := by
    nlinarith
  have h2 : (1 - M) ^ 2 / 2 ≤ (1 - (575 / 1000 : ℝ)) ^ 2 / 2 := by
    nlinarith
  norm_num at h1 h2
  linarith

/-- Exact barycentric cubic positivity certificate (5) of `top-edge.md` (`check_top_edge.py`):
for `(a, δ)` in the parameter triangle `0.024 ≤ δ ≤ min(2a - 1/3, 1/3 - a)`, the
`λ ≤ 1.2` top-edge expression is strictly positive. -/
theorem top_edge_small_cubic_pos {a δ : ℝ}
    (hδ_lo : 3 / 125 ≤ δ) (hδ_left : δ ≤ 2 * a - 1 / 3) (hδ_right : δ ≤ 1 / 3 - a) :
    0 < (a + δ) * (608 / 1000 + 2 * δ - (a + 1 / 3)) +
          (3 / 125) * ((a + 1 / 3) - δ / 2) -
          (3 / 10) * δ * (1 + (1 / 3 - 3 / 125) / a) := by
  have ha_pos : 0 < a := by linarith
  -- Express `(a, δ)` in barycentric coordinates `(h, i, j)` of the triangle vertices
  -- `((1/3 + 3/125)/2, 3/125)`, `(1/3 - 3/125, 3/125)`, `(2/9, 1/9)`.
  set c : ℝ := 3 / 125
  set j : ℝ := (δ - c) / (1 / 9 - c)
  set i : ℝ := (2 * a - 1 / 3 - δ) / (1 / 3 - 3 * c)
  set h : ℝ := 1 - i - j
  have hj0 : 0 ≤ j := div_nonneg (by linarith) (by norm_num [c])
  have hi0 : 0 ≤ i := div_nonneg (by linarith) (by norm_num [c])
  have hh0 : 0 ≤ h := by
    have : i + j ≤ 1 := by
      have he : i + j = (750*a + 750*δ - 152) / 98 := by
        dsimp only [i, j, c]
        ring
      rw [he]
      linarith
    linarith
  have ha_bary : a = h * ((1 / 3 + c) / 2) + i * (1 / 3 - c) + j * (2 / 9) := by
    dsimp only [h, i, j, c]; ring
  have hδ_bary : δ = h * c + i * c + j * (1 / 9) := by
    dsimp only [h, i, j, c]; ring
  have hsum : h + i + j = 1 := by dsimp only [h]; ring
  -- Multiply by `a > 0` and rewrite as a homogeneous cubic in `(h, i, j)` with all 10 coefficients > 0.
  suffices hnum :
      0 < a * ((a + δ) * (608 / 1000 + 2 * δ - (a + 1 / 3)) +
            (3 / 125) * ((a + 1 / 3) - δ / 2)) -
          (3 / 10) * δ * (a + (1 / 3 - 3 / 125)) by
    have hdiv :
        (a + δ) * (608 / 1000 + 2 * δ - (a + 1 / 3)) +
            (3 / 125) * ((a + 1 / 3) - δ / 2) -
            (3 / 10) * δ * (1 + (1 / 3 - 3 / 125) / a) =
        (a * ((a + δ) * (608 / 1000 + 2 * δ - (a + 1 / 3)) +
              (3 / 125) * ((a + 1 / 3) - δ / 2)) -
            (3 / 10) * δ * (a + (1 / 3 - 3 / 125))) / a := by
      field_simp [ne_of_gt ha_pos]
    rw [hdiv]
    exact div_pos hnum ha_pos
  have hexpand' :
      a * ((a + δ) * (608 / 1000 + 2 * δ - (a + 1 / 3)) +
            (3 / 125) * ((a + 1 / 3) - δ / 2)) -
          (3 / 10) * δ * (a + (1 / 3 - 3 / 125)) =
      (7509 / 1953125) * h ^ 3 + (799721 / 52734375) * h ^ 2 * i +
      (440551 / 52734375) * h ^ 2 * j + (799133 / 52734375) * h * i ^ 2 +
      (831442 / 31640625) * h * i * j + (57331 / 6328125) * h * j ^ 2 +
      (84506 / 52734375) * i ^ 3 + (2141668 / 158203125) * i ^ 2 * j +
      (1346 / 78125) * i * j ^ 2 + (268 / 50625) * j ^ 3 := by
    rw [ha_bary, hδ_bary]
    dsimp only [h, c]
    ring
  rw [hexpand']
  have hpos_cube : 0 < h ^ 3 + i ^ 3 + j ^ 3 := by
    by_cases hh : 0 < h
    · positivity
    by_cases hi : 0 < i
    · positivity
    have hj : 0 < j := by linarith
    positivity
  have hmin :
      (84506 / 52734375 : ℝ) * (h ^ 3 + i ^ 3 + j ^ 3) ≤
      (7509 / 1953125) * h ^ 3 + (799721 / 52734375) * h ^ 2 * i +
      (440551 / 52734375) * h ^ 2 * j + (799133 / 52734375) * h * i ^ 2 +
      (831442 / 31640625) * h * i * j + (57331 / 6328125) * h * j ^ 2 +
      (84506 / 52734375) * i ^ 3 + (2141668 / 158203125) * i ^ 2 * j +
      (1346 / 78125) * i * j ^ 2 + (268 / 50625) * j ^ 3 := by
    have h01 : 0 ≤ h ^ 2 * i := by positivity
    have h02 : 0 ≤ h ^ 2 * j := by positivity
    have h03 : 0 ≤ h * i ^ 2 := by positivity
    have h04 : 0 ≤ h * i * j := by positivity
    have h05 : 0 ≤ h * j ^ 2 := by positivity
    have h06 : 0 ≤ i ^ 2 * j := by positivity
    have h07 : 0 ≤ i * j ^ 2 := by positivity
    have hh3 : 0 ≤ h ^ 3 := by positivity
    have hj3 : 0 ≤ j ^ 3 := by positivity
    linarith
  nlinarith

/-- Exact barycentric cubic positivity certificate (6) of `top-edge.md` (`check_top_edge.py`):
for `(a, δ)` in the parameter triangle `0.024 ≤ δ ≤ min(2a - 1/3, 1/3 - a)`, the
`λ ≥ 1.2` top-edge expression is strictly positive. -/
theorem top_edge_big_cubic_pos {a δ : ℝ}
    (hδ_lo : 3 / 125 ≤ δ) (hδ_left : δ ≤ 2 * a - 1 / 3) (hδ_right : δ ≤ 1 / 3 - a) :
    0 < (a + δ) * (6152 / 10000 + δ - (a + 1 / 3)) +
          (3 / 125) * (1 + δ - (a + 1 / 3)) -
          δ * ((1 / 3 - 3 / 125) / a) * (6152 / 10000 - a) := by
  have ha_pos : 0 < a := by linarith
  set c : ℝ := 3 / 125
  set j : ℝ := (δ - c) / (1 / 9 - c)
  set i : ℝ := (2 * a - 1 / 3 - δ) / (1 / 3 - 3 * c)
  set h : ℝ := 1 - i - j
  have hj0 : 0 ≤ j := div_nonneg (by linarith) (by norm_num [c])
  have hi0 : 0 ≤ i := div_nonneg (by linarith) (by norm_num [c])
  have hh0 : 0 ≤ h := by
    have : i + j ≤ 1 := by
      have he : i + j = (750*a + 750*δ - 152) / 98 := by
        dsimp only [i, j, c]
        ring
      rw [he]
      linarith
    linarith
  have ha_bary : a = h * ((1 / 3 + c) / 2) + i * (1 / 3 - c) + j * (2 / 9) := by
    dsimp only [h, i, j, c]; ring
  have hδ_bary : δ = h * c + i * c + j * (1 / 9) := by
    dsimp only [h, i, j, c]; ring
  have hsum : h + i + j = 1 := by dsimp only [h]; ring
  suffices hnum :
      0 < a * ((a + δ) * (6152 / 10000 + δ - (a + 1 / 3)) +
            (3 / 125) * (1 + δ - (a + 1 / 3))) -
          δ * (1 / 3 - 3 / 125) * (6152 / 10000 - a) by
    have hdiv :
        (a + δ) * (6152 / 10000 + δ - (a + 1 / 3)) +
            (3 / 125) * (1 + δ - (a + 1 / 3)) -
            δ * ((1 / 3 - 3 / 125) / a) * (6152 / 10000 - a) =
        (a * ((a + δ) * (6152 / 10000 + δ - (a + 1 / 3)) +
              (3 / 125) * (1 + δ - (a + 1 / 3))) -
            δ * (1 / 3 - 3 / 125) * (6152 / 10000 - a)) / a := by
      field_simp [ne_of_gt ha_pos]
    rw [hdiv]
    exact div_pos hnum ha_pos
  have hexpand :
      a * ((a + δ) * (6152 / 10000 + δ - (a + 1 / 3)) +
            (3 / 125) * (1 + δ - (a + 1 / 3))) -
          δ * (1 / 3 - 3 / 125) * (6152 / 10000 - a) =
      (104312 / 29296875) * h ^ 3 + (7542917 / 527343750) * h ^ 2 * i +
      (8912279 / 1582031250) * h ^ 2 * j + (6948743 / 527343750) * h * i ^ 2 +
      (402434 / 17578125) * h * i * j + (18651053 / 4746093750) * h * j ^ 2 +
      (53476 / 263671875) * i ^ 3 + (8132291 / 791015625) * i ^ 2 * j +
      (3212246 / 263671875) * i * j ^ 2 + (13319 / 6328125) * j ^ 3 := by
    rw [ha_bary, hδ_bary]
    dsimp only [h, c]
    ring
  rw [hexpand]
  have hpos_cube : 0 < h ^ 3 + i ^ 3 + j ^ 3 := by
    by_cases hh : 0 < h
    · positivity
    by_cases hi : 0 < i
    · positivity
    have hj : 0 < j := by linarith
    positivity
  have hmin :
      (53476 / 263671875 : ℝ) * (h ^ 3 + i ^ 3 + j ^ 3) ≤
      (104312 / 29296875) * h ^ 3 + (7542917 / 527343750) * h ^ 2 * i +
      (8912279 / 1582031250) * h ^ 2 * j + (6948743 / 527343750) * h * i ^ 2 +
      (402434 / 17578125) * h * i * j + (18651053 / 4746093750) * h * j ^ 2 +
      (53476 / 263671875) * i ^ 3 + (8132291 / 791015625) * i ^ 2 * j +
      (3212246 / 263671875) * i * j ^ 2 + (13319 / 6328125) * j ^ 3 := by
    have h01 : 0 ≤ h ^ 2 * i := by positivity
    have h02 : 0 ≤ h ^ 2 * j := by positivity
    have h03 : 0 ≤ h * i ^ 2 := by positivity
    have h04 : 0 ≤ h * i * j := by positivity
    have h05 : 0 ≤ h * j ^ 2 := by positivity
    have h06 : 0 ≤ i ^ 2 * j := by positivity
    have h07 : 0 ≤ i * j ^ 2 := by positivity
    have hh3 : 0 ≤ h ^ 3 := by positivity
    have hj3 : 0 ≤ j ^ 3 := by positivity
    linarith
  nlinarith

end

end Erdos1033
