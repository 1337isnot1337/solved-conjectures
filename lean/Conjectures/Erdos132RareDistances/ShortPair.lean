import Conjectures.Erdos132RareDistances.Angular

/-!
# Every angular collision forces a shorter pair

Two neighbours `y, z` of `x` at distance `d` on one side of a farthest direction satisfy `dist y z < d`.
The inner one has a single neighbour at the second-largest distance.
-/

namespace Erdos132RareDistances

open Finset

noncomputable section
open Classical

private theorem eta_ge {d e u q η T : ℝ} (hd : 0 < d) (hd1 : d < 1) (hde : d ≤ e) (hu : d / 2 < u)
    (hu2 : u ^ 2 = d ^ 2 - e ^ 2 / 4) (hT : 1 ≤ T) (hq : 0 < q) (hqη : q ^ 2 + η ^ 2 = T ^ 2)
    (hz : T * (d * (d - 1 / 2)) ≤ -(q * (e / 2)) + η * u) : T * u ≤ η := by
  by_contra hn
  push Not at hn
  have hT0 : 0 < T := by linarith
  have hu0 : 0 < u := by linarith
  have he2 : d ^ 2 ≤ e ^ 2 := pow_le_pow_left₀ hd.le hde 2
  have h2 : q * (d / 2) ≤ q * (e / 2) := mul_le_mul_of_nonneg_left (by linarith) hq.le
  rcases lt_or_ge η 0 with h | h
  · have h3 : η * u ≤ η * (d / 2) := mul_le_mul_of_nonpos_left hu.le h.le
    have h4 : T ≤ q - η := by
      refine le_of_sq_le_sq ?_ (by linarith)
      nlinarith [mul_pos hq (neg_pos.2 h)]
    have h5 := mul_le_mul_of_nonneg_right h4 hd.le
    have h6 : 0 < T * (d * d) := by positivity
    linarith
  · have hu3 : T * u ^ 2 ≤ T * (3 / 4 * d ^ 2) := mul_le_mul_of_nonneg_left (by linarith) hT0.le
    have h1 : η * u < T * u * u := mul_lt_mul_of_pos_right hn hu0
    have h4 : d * q < d * (T * (1 - d / 2)) := by linarith
    have h5 : q < T * (1 - d / 2) := lt_of_mul_lt_mul_left h4 hd.le
    have h6 : q ^ 2 < (T * (1 - d / 2)) ^ 2 := pow_lt_pow_left₀ h5 hq.le two_ne_zero
    have h7 : η ^ 2 < (T * u) ^ 2 := pow_lt_pow_left₀ hn h two_ne_zero
    have h8 : (T * u) ^ 2 ≤ T ^ 2 * (3 / 4 * d ^ 2) := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h9 : 0 < T ^ 2 * (d * (1 - d)) := mul_pos (by positivity) (mul_pos hd (by linarith))
    linarith

private theorem height_pos {d e k u v G : ℝ} (hd : 0 < d) (hd1 : d < 1) (hJ : G ≤ d * (1 - d))
    (he3 : e ^ 2 < 3 * d ^ 2) (he : 0 < e) (hk0 : 0 < k) (hk1 : k ≤ (1 - d) / 2) (hu : d / 2 < u)
    (hsum : k ^ 2 + u ^ 2 + v ^ 2 = 1 + G / 2 + d ^ 2 - e ^ 2 / 2)
    (hv2 : v ^ 2 = 1 - (e / 2 - k) ^ 2) (hxw : k ^ 2 + (u - v) ^ 2 ≤ 1 + G) : 0 < v := by
  have hek : (e / 2 - k) ^ 2 < 3 / 4 := by
    rcases le_total k (e / 2) with h | h
    · have h1 : (e / 2 - k) ^ 2 ≤ (e / 2) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
      have h2 : d ^ 2 < 1 := pow_lt_one₀ hd.le hd1 two_ne_zero
      linarith
    · have h1 : (k - e / 2) ^ 2 ≤ (1 / 2) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
      linarith
  have hv1 : 1 / 4 < v ^ 2 := by linarith
  by_contra hn
  push Not at hn
  have h1 : 1 / 2 < -v := lt_of_pow_lt_pow_left₀ 2 (by linarith) (by rw [neg_sq]; linarith)
  have h2 : d / 2 * (1 / 2) < u * -v := mul_lt_mul'' hu h1 (by linarith) (by norm_num)
  linarith

private theorem height_gt {d k u v G : ℝ} (hd : 0 < d) (hG : 0 < G) (hk0 : 0 < k)
    (hk1 : k ≤ (1 - d) / 2) (hv : 0 < v) (hdiff : v ^ 2 - u ^ 2 = 1 - k ^ 2 + G / 2 - d ^ 2) : 0 < v - u := by
  have h1 : k ^ 2 ≤ ((1 - d) / 2) ^ 2 := pow_le_pow_left₀ hk0.le hk1 2
  have h3 : 0 < (1 - d) * (3 + 5 * d) := mul_pos (by linarith) (by linarith)
  have h2 : u ^ 2 < v ^ 2 := by linarith
  have := lt_of_pow_lt_pow_left₀ 2 hv.le h2
  linarith

private theorem pair_short {d e k u v q η T G : ℝ} (hd : 0 < d) (hd1 : d < 1) (hG : 0 < G) (hJ : G ≤ d * (1 - d))
    (hde : d ≤ e) (he3 : e ^ 2 < 3 * d ^ 2) (hu0 : 0 ≤ u) (hu2 : u ^ 2 = d ^ 2 - e ^ 2 / 4) (hk : 2 * (e * k) = G)
    (hv2 : v ^ 2 = 1 - (e / 2 - k) ^ 2) (hxw : k ^ 2 + (u - v) ^ 2 ≤ 1 + G) (hT : 1 ≤ T) (hq : 0 < q)
    (hqη : q ^ 2 + η ^ 2 = T ^ 2) (hz : T * (d * (d - 1 / 2)) ≤ -(q * (e / 2)) + η * u)
    (hwt : (q - k) ^ 2 + (v - u + η) ^ 2 ≤ 1 + G) : False := by
  have he : 0 < e := by linarith
  have hk0 : 0 < k := pos_of_mul_pos_right (by linarith : 0 < e * k) he.le
  have hk1 : k ≤ (1 - d) / 2 := by
    refine le_of_mul_le_mul_left ?_ he
    have := mul_le_mul_of_nonneg_right hde (by linarith : 0 ≤ 1 - d)
    linarith
  have hu : d / 2 < u := lt_of_pow_lt_pow_left₀ 2 hu0 (by rw [hu2]; linarith)
  have hv := height_pos hd hd1 hJ he3 he hk0 hk1 hu (by rw [hu2, hv2, ← hk]; ring) hv2 hxw
  have hdiff : v ^ 2 - u ^ 2 = 1 - k ^ 2 + G / 2 - d ^ 2 := by rw [hu2, hv2, ← hk]; ring
  have hvu := height_gt hd hG hk0 hk1 hv hdiff
  have hη := eta_ge hd hd1 hde hu hu2 hT hq hqη hz
  have hη' : u ≤ η := (le_mul_of_one_le_left hu0 hT).trans hη
  have hqT : q ≤ T := le_of_sq_le_sq (by linarith [sq_nonneg η]) (by linarith)
  have h1 : (v - u) * u ≤ (v - u) * η := mul_le_mul_of_nonneg_left hη' hvu.le
  have h2 : k * q ≤ k * T := mul_le_mul_of_nonneg_left hqT hk0.le
  have h3 : 0 ≤ (T - 1) * (T + 1 - 2 * k) := mul_nonneg (by linarith) (by linarith)
  have h4 : (q - k) ^ 2 + (v - u + η) ^ 2 = T ^ 2 - 2 * (k * q) + k ^ 2 + (v - u) ^ 2 + 2 * ((v - u) * η) := by
    rw [← hqη]; ring
  linarith

/-- Distances in an orthonormal frame with origin `o` and first axis `u`. -/
theorem frame_dist {u : ℂ} (hu : u.re ^ 2 + u.im ^ 2 = 1) (o : ℂ) {ε : ℝ} (hε : ε ^ 2 = 1) (a b : ℂ) :
    dist a b ^ 2 = (dt u (a - o) - dt u (b - o)) ^ 2 + (ε * wd u (a - o) - ε * wd u (b - o)) ^ 2 := by
  have : (ε * wd u (a - o) - ε * wd u (b - o)) ^ 2 = ε ^ 2 * (wd u (a - o) - wd u (b - o)) ^ 2 := by ring
  rw [this, hε, dist_sq]; simp only [dt, wd, Complex.sub_re, Complex.sub_im]
  linear_combination (-((a.re - b.re) ^ 2 + (a.im - b.im) ^ 2)) * hu

/-- The midpoint. -/
def mid (y z : ℂ) : ℂ := ⟨(y.re + z.re) / 2, (y.im + z.im) / 2⟩

theorem frame_mid {y z : ℂ} (h : y ≠ z) : dt (dir y z) (y - mid y z) = -(dist y z / 2) ∧
    dt (dir y z) (z - mid y z) = dist y z / 2 ∧ wd (dir y z) (y - mid y z) = 0 ∧ wd (dir y z) (z - mid y z) = 0 := by
  have h1 := dir_re h; have h2 := dir_im h; have h3 := dir_sq h
  set u := dir y z; set e := dist y z
  have a1 : (y - mid y z).re = -(e * u.re) / 2 := by rw [h1]; simp [mid]; ring
  have a2 : (y - mid y z).im = -(e * u.im) / 2 := by rw [h2]; simp [mid]; ring
  have a3 : (z - mid y z).re = e * u.re / 2 := by rw [h1]; simp [mid]; ring
  have a4 : (z - mid y z).im = e * u.im / 2 := by rw [h2]; simp [mid]; ring
  simp only [dt, wd, a1, a2, a3, a4]
  refine ⟨by linear_combination (-(e / 2)) * h3, by linear_combination (e / 2) * h3, by ring, by ring⟩

theorem dt_sub (x t p : ℂ) : dt (t - x) (p - x) = (dist x t ^ 2 + dist x p ^ 2 - dist p t ^ 2) / 2 := by
  rw [dist_sq, dist_sq, dist_sq]; simp only [dt, Complex.sub_re, Complex.sub_im]; ring

private theorem outer_dt {x t z : ℂ} {Δ d : ℝ} (hΔ : 1 < Δ) (hT : 1 ≤ dist x t)
    (hJ : Δ ^ 2 - 1 ≤ d * (1 - d)) (hxz : dist x z = d) (hzt : dist z t ≤ Δ) :
    dist x t * (d * (d - 1 / 2)) ≤ dt (t - x) (z - x) := by
  have q2 := pow_le_pow_left₀ dist_nonneg hzt 2
  have hΔ2 : 1 < Δ ^ 2 := one_lt_pow₀ hΔ two_ne_zero
  rw [dt_sub, hxz]
  have h1 : 0 ≤ (dist x t - 1) * (dist x t + 1 - (d ^ 2 - (Δ ^ 2 - 1))) := by
    refine mul_nonneg (by linarith) ?_
    linarith [sq_nonneg (d - 1)]
  have h2 : dist x t * (Δ ^ 2 - 1) ≤ dist x t * (d * (1 - d)) := mul_le_mul_of_nonneg_left hJ (by linarith)
  linarith

private theorem angle_lt {x t y z : ℂ} {d : ℝ} (hT : 1 ≤ dist x t) (hd : 0 < d)
    (hxy : dist x y = d) (hxz : dist x z = d) (hside : SameSide x t y z)
    (hord : dt (t - x) (z - x) < dt (t - x) (y - x)) (hdz : dist x t * (d * (d - 1 / 2)) ≤ dt (t - x) (z - x)) :
    dist y z ^ 2 < 3 * d ^ 2 := by
  have hT0 : 0 < dist x t := by linarith
  have h1 : dist x t ^ 2 * dt (y - x) (z - x) = dt (t - x) (y - x) * dt (t - x) (z - x) + cr x t y * cr x t z := by
    rw [dist_sq]; simp only [dt, cr, Complex.sub_re, Complex.sub_im]; ring
  have h2 : 0 ≤ cr x t y * cr x t z := by
    rcases hside with ⟨g1, g2⟩ | ⟨g1, g2⟩
    · exact mul_nonneg g1 g2
    · exact (mul_pos_of_neg_of_neg g1 g2).le
  have h3 : dt (t - x) (y - x) ≤ dist x t * d := by
    have := (abs_le.1 (abs_dt_le (t - x) (y - x))).2
    rwa [norm_sub_rev', norm_sub_rev', hxy] at this
  have h4 : -(dist x t * d / 2) < dt (t - x) (z - x) := by
    have : 0 < dist x t * (d * d) := by positivity
    linarith
  have h5 : -(dist x t ^ 2 * d ^ 2 / 2) < dt (t - x) (y - x) * dt (t - x) (z - x) := by
    have hTd : 0 < dist x t * d := mul_pos hT0 hd
    rcases le_or_gt 0 (dt (t - x) (z - x)) with h | h
    · have := mul_nonneg (h.trans hord.le) h
      have : 0 < (dist x t * d) ^ 2 := by positivity
      linarith
    · have h6 : dist x t * d * dt (t - x) (z - x) ≤ dt (t - x) (y - x) * dt (t - x) (z - x) :=
        mul_le_mul_of_nonpos_right h3 h.le
      have h7 := mul_lt_mul_of_pos_left h4 hTd
      linarith
  have h8 : dist x t ^ 2 * (-(d ^ 2 / 2)) < dist x t ^ 2 * dt (y - x) (z - x) := by linarith
  have h9 := lt_of_mul_lt_mul_left h8 (by positivity)
  have h10 : dist y z ^ 2 = d ^ 2 + d ^ 2 - 2 * dt (y - x) (z - x) := by
    nth_rw 1 [← hxy]; rw [← hxz, dist_sq, dist_sq, dist_sq]
    simp only [dt, Complex.sub_re, Complex.sub_im]; ring
  linarith

/-- The pair of neighbours is shorter than their common distance to `x`. -/
theorem short_of_collision {x t y z w : ℂ} {Δ d : ℝ} (hΔ : 1 < Δ) (hT : 1 ≤ dist x t) (hd : 0 < d)
    (hJ : Δ ^ 2 - 1 ≤ d * (1 - d)) (hxy : dist x y = d) (hxz : dist x z = d) (hside : SameSide x t y z)
    (hord : dt (t - x) (z - x) < dt (t - x) (y - x)) (hzt : dist z t ≤ Δ)
    (hwt : dist w t ≤ Δ) (hxw : dist x w ≤ Δ) (hwy : dist w y = 1) (hwz : dist w z = Δ) : dist y z < d := by
  by_contra hn
  push Not at hn
  have hyz : y ≠ z := dist_pos.1 (hd.trans_le hn)
  have hG : 0 < Δ ^ 2 - 1 := sub_pos.2 (one_lt_pow₀ hΔ two_ne_zero)
  have hd1 : d < 1 := by
    by_contra h
    have := mul_nonneg hd.le (sub_nonneg.2 (not_lt.1 h)); linarith
  set n := dir y z with hndef
  have hn1 : n.re ^ 2 + n.im ^ 2 = 1 := dir_sq hyz
  set e := dist y z with he
  obtain ⟨m1, m2, m3, m4⟩ := frame_mid hyz
  set M := mid y z
  obtain ⟨ε, hε, hu0⟩ : ∃ ε : ℝ, ε ^ 2 = 1 ∧ 0 ≤ ε * wd n (x - M) := by
    rcases le_total 0 (wd n (x - M)) with h | h
    · exact ⟨1, by norm_num, by linarith⟩
    · exact ⟨-1, by norm_num, by linarith⟩
  have F := fun a b => frame_dist hn1 M hε a b
  have Fxy := F x y; have Fxz := F x z; have Fwy := F w y; have Fwz := F w z; have Fxw := F x w
  have Fxt := F x t; have Fzt := F z t; have Fwt := F w t
  rw [m1, m3] at Fxy Fwy
  rw [m2, m4] at Fxz Fwz Fzt
  rw [hxy] at Fxy; rw [hxz] at Fxz; rw [hwy] at Fwy; rw [hwz] at Fwz
  set X := dt n (x - M); set u := ε * wd n (x - M)
  set a := dt n (w - M); set v := ε * wd n (w - M)
  set b := dt n (t - M); set c := ε * wd n (t - M)
  have he0 : 0 < e := hd.trans_le hn
  have hX : X = 0 := by
    have : e * X = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left he0.ne'
  rw [hX] at Fxy Fxz Fxw Fxt
  have q1 := pow_le_pow_left₀ dist_nonneg hxw 2
  have q2 := pow_le_pow_left₀ dist_nonneg hzt 2
  have q3 := pow_le_pow_left₀ dist_nonneg hwt 2
  rw [Fxw] at q1; rw [Fzt] at q2; rw [Fwt] at q3
  -- the order of the two neighbours
  have Fyt := F y t
  rw [m1, m3] at Fyt
  have hb : b < 0 := by
    rw [dt_sub, dt_sub, hxy, hxz, Fzt, Fyt] at hord
    have : e * b < 0 := by linarith
    exact neg_of_mul_neg_right this he0.le
  have hdz := outer_dt hΔ hT hJ hxz hzt
  have he3 := angle_lt hT hd hxy hxz hside hord hdz
  have ha : 2 * (e * -a) = Δ ^ 2 - 1 := by linarith
  refine pair_short (d := d) (e := e) (k := -a) (u := u) (v := v) (q := -b) (η := -(c - u)) (T := dist x t)
    (G := Δ ^ 2 - 1) hd hd1 hG hJ hn he3 hu0 (by linarith) ha (by linarith) (by linarith) hT (by linarith)
    (by rw [Fxt]; ring) ?_ ?_
  · refine hdz.trans (le_of_eq ?_)
    rw [dt_sub, hxz, Fxt, Fzt]; linarith
  · linarith

/-- A point at distance one from `y` and `Δ` from `z` is unique within the configuration. -/
theorem far_unique {x y z w w' : ℂ} {Δ d : ℝ} (hΔ : 1 < Δ) (hxy : dist x y = d) (hxz : dist x z = d)
    (hyz : y ≠ z) (hshort : dist y z < d) (h1 : dist w y = 1) (h2 : dist w z = Δ) (h1' : dist w' y = 1)
    (h2' : dist w' z = Δ) (hw : dist x w = Δ ∨ dist x w ≤ 1) (hw' : dist x w' = Δ ∨ dist x w' ≤ 1) : w = w' := by
  by_contra hne
  have hn1 := dir_sq hyz
  obtain ⟨m1, m2, m3, m4⟩ := frame_mid hyz
  set n := dir y z; set e := dist y z; set M := mid y z
  have F := fun a b => frame_dist hn1 M (one_pow 2) a b
  have Fxy := F x y; have Fxz := F x z; have Fwy := F w y; have Fwz := F w z; have Fxw := F x w
  have Fwy' := F w' y; have Fwz' := F w' z; have Fxw' := F x w'; have Fww := F w w'
  rw [m1, m3] at Fxy Fwy Fwy'
  rw [m2, m4] at Fxz Fwz Fwz'
  rw [hxy] at Fxy; rw [hxz] at Fxz; rw [h1] at Fwy; rw [h2] at Fwz; rw [h1'] at Fwy'; rw [h2'] at Fwz'
  simp only [one_mul] at *
  set X := dt n (x - M); set u := wd n (x - M)
  set a := dt n (w - M); set v := wd n (w - M)
  set a' := dt n (w' - M); set v' := wd n (w' - M)
  have he0 : 0 < e := dist_pos.2 hyz
  have hX : X = 0 := by
    have : e * X = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left he0.ne'
  have haa : a = a' := by
    have : e * (a - a') = 0 := by linarith
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left he0.ne')
  have hvv : (v - v') * (v + v') = 0 := by rw [← haa] at Fwy'; linarith
  have hpos : 0 < dist w w' ^ 2 := pow_pos (dist_pos.2 hne) 2
  have hv0 : v - v' ≠ 0 := by
    intro h0; rw [Fww, haa, h0] at hpos; simp at hpos
  have hv' : v' = -v := by linarith [(mul_eq_zero.1 hvv).resolve_left hv0]
  have hu : u ≠ 0 := by
    intro h0
    rw [hX, h0] at Fxy
    have : e ^ 2 < d ^ 2 := pow_lt_pow_left₀ hshort he0.le two_ne_zero
    linarith [pow_pos he0 2]
  rw [hX] at Fxy Fxw Fxw'
  rw [← haa, hv'] at Fxw'
  have he2 : e ^ 2 < d ^ 2 := pow_lt_pow_left₀ hshort he0.le two_ne_zero
  have hsum : 2 + (Δ ^ 2 - 1) < dist x w ^ 2 + dist x w' ^ 2 := by linarith [sq_nonneg e]
  have big : ∀ r s : ℝ, 0 ≤ r → (r = Δ ∨ r ≤ 1) → (s = Δ ∨ s ≤ 1) → 0 ≤ s → 2 + (Δ ^ 2 - 1) < r ^ 2 + s ^ 2 → r = Δ := by
    intro r s hr h3 h4 hs h5
    refine h3.resolve_right fun h6 => ?_
    have h7 : r ^ 2 ≤ 1 := pow_le_one₀ hr h6
    rcases h4 with h4 | h4
    · rw [h4] at h5; linarith
    · have : s ^ 2 ≤ 1 := pow_le_one₀ hs h4
      have : 1 < Δ ^ 2 := one_lt_pow₀ hΔ two_ne_zero
      linarith
  have g1 := big _ _ dist_nonneg hw hw' dist_nonneg hsum
  have g2 := big _ _ dist_nonneg hw' hw dist_nonneg (by linarith)
  rw [g1] at Fxw; rw [g2] at Fxw'
  have : u * v = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h
  · exact hu h
  · rw [hv', h] at hv0; simp at hv0

end

end Erdos132RareDistances
