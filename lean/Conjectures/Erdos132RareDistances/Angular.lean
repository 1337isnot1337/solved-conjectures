import Conjectures.Erdos132RareDistances.Pentagon

/-!
# Two neighbours on one side of a farthest direction

The second-largest distance is normalized to one and the diameter is `Δ`.  For a length `d` with
`d (1 - d) ≥ Δ ^ 2 - 1`, two neighbours of `x` at distance `d` on the same side of a farthest
direction consist of a unit leaf `y` and a diameter endpoint `z`, and they are closer than `d`.
-/

namespace Erdos132RareDistances

open Finset

noncomputable section
open Classical

/-- The two largest distances of `P` are `1 < Δ`. -/
structure TwoTop {α : Type*} [MetricSpace α] (P : Finset α) (Δ : ℝ) : Prop where
  one_lt : 1 < Δ
  top_mem : Δ ∈ distances P
  one_mem : 1 ∈ distances P
  le_or : ∀ d ∈ distances P, d = Δ ∨ d ≤ 1

private theorem frame_neg {T d G c s C S w1 w2 r : ℝ} (hT : 1 ≤ T) (hd : 0 < d) (hJ : G ≤ d * (1 - d))
    (hcs : c ^ 2 + s ^ 2 = 1) (hs : 0 < s) (hr : 1 - d ≤ r) (hd1 : d < 1) (hr0 : 0 < r)
    (hr2 : r ^ 2 = w1 ^ 2 + w2 ^ 2) (hwt : T ^ 2 + r ^ 2 - 2 * T * w1 ≤ 1 + G) (hν : 0 ≤ -s * w1 + c * w2)
    (hlt : c * C - s * S < c) (hzt : T ^ 2 + d ^ 2 - 2 * T * (d * (c * C - s * S)) ≤ 1 + G) (hw : w2 ≤ 0) : False := by
  have hq : r * c ≤ -w1 := by
    rcases le_or_gt 0 c with h | h
    · have h1 : c * w2 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h hw
      have h2 : 0 ≤ -w1 := by
        refine nonneg_of_mul_nonneg_right (by linarith : 0 ≤ s * -w1) hs
      refine le_of_sq_le_sq ?_ h2
      have h3 : (c * w2) ^ 2 ≤ (s * w1) ^ 2 := by
        have := mul_nonneg (by linarith : 0 ≤ -(c * w2)) (by linarith : 0 ≤ -s * w1 + c * w2)
        nlinarith
      rw [mul_pow, hr2]; nlinarith
    · rcases le_or_gt 0 (-w1) with h2 | h2
      · exact (mul_nonpos_of_nonneg_of_nonpos hr0.le h.le).trans h2
      · have h3 : w1 ^ 2 ≤ (r * -c) ^ 2 := by
          have h4 : 0 < s * w1 := mul_pos hs (by linarith)
          have h5 : (s * w1) ^ 2 ≤ (c * w2) ^ 2 := pow_le_pow_left₀ h4.le (by linarith) 2
          rw [mul_pow, hr2]; nlinarith
        have := le_of_sq_le_sq h3 (mul_nonneg hr0.le (by linarith))
        linarith
  have h1 : r * (d * (c * C - s * S)) < r * (d * c) := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hlt hd) hr0
  have h2 : d * (r * c) ≤ d * -w1 := mul_le_mul_of_nonneg_left hq hd.le
  have h3 : r * (T ^ 2 + d ^ 2 - 1 - G) ≤ r * (2 * T * (d * (c * C - s * S))) := mul_le_mul_of_nonneg_left (by linarith) hr0.le
  have h4 : 2 * T * (r * (d * (c * C - s * S))) < 2 * T * (d * -w1) := mul_lt_mul_of_pos_left (by linarith) (by linarith)
  have h5 : d * (T ^ 2 + r ^ 2 - 2 * T * w1) ≤ d * (1 + G) := mul_le_mul_of_nonneg_left hwt hd.le
  have h6 : 1 ≤ T ^ 2 := one_le_pow₀ hT
  have h7 : d * 1 ≤ d * T ^ 2 := mul_le_mul_of_nonneg_left h6 hd.le
  have h8 : r * (d ^ 2 - G) ≤ r * (T ^ 2 + d ^ 2 - 1 - G) := mul_le_mul_of_nonneg_left (by linarith) hr0.le
  have h9 : 0 ≤ (r - (1 - d)) * (d * (r + (1 - d)) + (d ^ 2 - G)) := by
    refine mul_nonneg (by linarith) ?_
    have := mul_nonneg hd.le hr0.le
    linarith [sq_nonneg d]
  have h10 : d * G ≤ d * (1 - d) ^ 2 + (1 - d) * (d ^ 2 - G) := by linarith
  linarith

private theorem frame_pos {T d G c s C S w1 w2 r : ℝ} (hT : 1 ≤ T) (hd : 0 < d) (hG : 0 < G) (hJ : G ≤ d * (1 - d))
    (hcs : c ^ 2 + s ^ 2 = 1) (hCS : C ^ 2 + S ^ 2 = 1) (hs : 0 < s) (hd1 : d < 1) (hsS : S ≤ s) (hcC : c ≤ C)
    (hTG : T ^ 2 ≤ 1 + G) (hrT : r ^ 2 ≤ T ^ 2) (hwt : T ^ 2 + r ^ 2 - 2 * T * w1 ≤ 1 + G)
    (hwy : 1 ≤ r ^ 2 + d ^ 2 - 2 * (w1 * (d * (c * C + s * S)) + w2 * (d * (s * C - c * S))))
    (hν : 0 ≤ -s * w1 + c * w2) (hw : 0 ≤ w2) : False := by
  have hb : d * w1 ≤ w1 * (d * (c * C + s * S)) + w2 * (d * (s * C - c * S)) := by
    have e : w1 * (d * (c * C + s * S)) + w2 * (d * (s * C - c * S)) - d * w1 =
        d * ((c * w1 + s * w2) * (C - c) + (-s * w1 + c * w2) * (s - S)) := by
      linear_combination (d * w1) * hcs
    have h1 : 0 ≤ (c * w1 + s * w2) * (C - c) + (-s * w1 + c * w2) * (s - S) := by
      rcases le_or_gt 0 (c * w1 + s * w2) with h | h
      · exact add_nonneg (mul_nonneg h (by linarith [hcC])) (mul_nonneg hν (by linarith))
      · have e2 : w2 = s * (c * w1 + s * w2) + c * (-s * w1 + c * w2) := by linear_combination (-w2) * hcs
        have h2 : 0 < c * (-s * w1 + c * w2) := by
          have := mul_neg_of_pos_of_neg hs h; linarith
        have hc : 0 < c := pos_of_mul_pos_left h2 hν
        refine nonneg_of_mul_nonneg_right ?_ hc
        have h3 : -(s * (c * w1 + s * w2)) * (s - S) ≤ c * (-s * w1 + c * w2) * (s - S) :=
          mul_le_mul_of_nonneg_right (by linarith) (by linarith)
        have h4 : 0 ≤ -(c * w1 + s * w2) * (1 - s * S - c * C) := by
          refine mul_nonneg (by linarith) ?_
          nlinarith [sq_nonneg (s - S), sq_nonneg (c - C)]
        have h5 : -(c * w1 + s * w2) * (1 - s * S - c * C)
            = c * (c * w1 + s * w2) * (C - c) + -(s * (c * w1 + s * w2)) * (s - S) := by
          linear_combination (c * w1 + s * w2) * hcs
        linarith
    have := mul_nonneg hd.le h1
    linarith
  have hT0 : 0 < T := by linarith
  have h1 : 1 ≤ r ^ 2 + d ^ 2 - 2 * (d * w1) := by linarith
  have h2 := mul_le_mul_of_nonneg_left h1 hT0.le
  have h3 := mul_le_mul_of_nonneg_left hwt hd.le
  rcases eq_or_lt_of_le hT with h | h
  · rw [← h] at h2 h3 hrT
    nlinarith
  · have h4 := mul_lt_mul_of_pos_left h hd
    have h5 : (T - d) * r ^ 2 ≤ (T - d) * (1 + G) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h6 : T * (d ^ 2 + G) ≤ T * d := mul_le_mul_of_nonneg_left (by linarith) hT0.le
    nlinarith

private theorem frame_aux {T d G c s C S w1 w2 r : ℝ} (hT : 1 ≤ T) (hTG : T ^ 2 ≤ 1 + G) (hd : 0 < d) (hG : 0 < G)
    (hJ : G ≤ d * (1 - d)) (hcs : c ^ 2 + s ^ 2 = 1) (hCS : C ^ 2 + S ^ 2 = 1) (hS : 0 < S) (hs : 0 < s)
    (hy : 0 ≤ s * C - c * S) (hz : 0 ≤ s * C + c * S)
    (hzt : T ^ 2 + d ^ 2 - 2 * T * (d * (c * C - s * S)) ≤ 1 + G) (hr : 1 - d ≤ r) (hr2 : r ^ 2 = w1 ^ 2 + w2 ^ 2)
    (hrT : r ^ 2 ≤ T ^ 2) (hwt : T ^ 2 + r ^ 2 - 2 * T * w1 ≤ 1 + G)
    (hwy : 1 ≤ r ^ 2 + d ^ 2 - 2 * (w1 * (d * (c * C + s * S)) + w2 * (d * (s * C - c * S))))
    (hν : 0 ≤ -s * w1 + c * w2) : False := by
  have hd1 : d < 1 := by
    by_contra h
    have := mul_nonneg hd.le (sub_nonneg.2 (not_lt.1 h)); linarith
  have hr0 : 0 < r := by linarith
  have hC : 0 ≤ C := nonneg_of_mul_nonneg_right (by linarith : 0 ≤ s * C) hs
  have hsS2 : S ^ 2 ≤ s ^ 2 := by nlinarith [mul_nonneg hy hz]
  have hsS : S ≤ s := le_of_sq_le_sq hsS2 hs.le
  have hcC2 : c ^ 2 ≤ C ^ 2 := by linarith
  have hcC := abs_le_of_sq_le_sq' hcC2 hC
  have hC1 : C < 1 := by nlinarith [mul_pos hS hS]
  have hlt : c * C - s * S < c := by
    have h1 : S * S ≤ s * S := mul_le_mul_of_nonneg_right hsS hS.le
    have h2 : -(c * (1 - C)) ≤ C * (1 - C) := by
      have := mul_le_mul_of_nonneg_right (by linarith [hcC.1] : -c ≤ C) (sub_nonneg.2 hC1.le); linarith
    nlinarith
  rcases le_total w2 0 with hw | hw
  · exact frame_neg hT hd hJ hcs hs hr hd1 hr0 hr2 hwt hν hlt hzt hw
  · exact frame_pos hT hd hG hJ hcs hCS hs hd1 hsS hcC.2 hTG hrT hwt hwy hν hw

/-- The comparison in coordinates with the farthest direction on the first axis. -/
theorem frame_far {T d G y1 y2 z1 z2 w1 w2 r : ℝ} (hT : 1 ≤ T) (hTG : T ^ 2 ≤ 1 + G) (hd : 0 < d) (hG : 0 < G)
    (hJ : G ≤ d * (1 - d)) (hyn : y1 ^ 2 + y2 ^ 2 = d ^ 2) (hzn : z1 ^ 2 + z2 ^ 2 = d ^ 2) (hyz : z1 < y1)
    (hy : 0 ≤ y2) (hz : 0 ≤ z2) (hzt : T ^ 2 + d ^ 2 - 2 * T * z1 ≤ 1 + G) (hr : 1 - d ≤ r)
    (hr2 : r ^ 2 = w1 ^ 2 + w2 ^ 2) (hrT : r ^ 2 ≤ T ^ 2) (hwt : T ^ 2 + r ^ 2 - 2 * T * w1 ≤ 1 + G)
    (hwy : 1 ≤ r ^ 2 + d ^ 2 - 2 * (w1 * y1 + w2 * y2)) : w1 * (z1 - y1) + w2 * (z2 - y2) < 0 := by
  by_contra hn
  push Not at hn
  set e := √((z1 - y1) ^ 2 + (z2 - y2) ^ 2) with he
  have h12 : z1 - y1 < 0 := by linarith
  have hpos : 0 < (z1 - y1) ^ 2 + (z2 - y2) ^ 2 := by have := pow_pos (neg_pos.2 h12) 2; nlinarith [sq_nonneg (z2 - y2)]
  have he2 : e ^ 2 = (z1 - y1) ^ 2 + (z2 - y2) ^ 2 := Real.sq_sqrt hpos.le
  have he0 : 0 < e := Real.sqrt_pos.2 hpos
  set s := -(z1 - y1) / e with hs
  set c := (z2 - y2) / e with hc
  have hse : e * s = -(z1 - y1) := mul_div_cancel₀ _ he0.ne'
  have hce : e * c = z2 - y2 := mul_div_cancel₀ _ he0.ne'
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    refine mul_left_cancel₀ (pow_pos he0 2).ne' ?_
    have : e ^ 2 * (c ^ 2 + s ^ 2) = (e * c) ^ 2 + (e * s) ^ 2 := by ring
    rw [this, hse, hce, he2]; ring
  set S := e / (2 * d) with hS
  set C := (c * (y1 + z1) + s * (y2 + z2)) / (2 * d) with hC
  have hSd : d * S = e / 2 := by rw [hS]; field_simp
  have hCd : d * C = (c * (y1 + z1) + s * (y2 + z2)) / 2 := by rw [hC]; field_simp
  have horth : -s * (y1 + z1) + c * (y2 + z2) = 0 := by
    refine mul_left_cancel₀ he0.ne' ?_
    have : e * (-s * (y1 + z1) + c * (y2 + z2)) = -(e * s) * (y1 + z1) + e * c * (y2 + z2) := by ring
    rw [this, hse, hce]; linear_combination hzn - hyn
  have m1 : c * (d * C) = (y1 + z1) / 2 := by
    rw [hCd]; linear_combination ((y1 + z1) / 2) * hcs + (s / 2) * horth
  have m2 : s * (d * C) = (y2 + z2) / 2 := by
    rw [hCd]; linear_combination ((y2 + z2) / 2) * hcs - (c / 2) * horth
  have s1 : s * (d * S) = -(z1 - y1) / 2 := by rw [hSd]; linear_combination hse / 2
  have s2 : c * (d * S) = (z2 - y2) / 2 := by rw [hSd]; linear_combination hce / 2
  have ey1 : d * (c * C + s * S) = y1 := by linear_combination m1 + s1
  have ey2 : d * (s * C - c * S) = y2 := by linear_combination m2 - s2
  have ez1 : d * (c * C - s * S) = z1 := by linear_combination m1 - s1
  have ez2 : d * (s * C + c * S) = z2 := by linear_combination m2 + s2
  have hCS : C ^ 2 + S ^ 2 = 1 := by
    refine mul_left_cancel₀ (pow_pos hd 2).ne' ?_
    have : d ^ 2 * (C ^ 2 + S ^ 2) = (d * (c * C + s * S)) ^ 2 + (d * (s * C - c * S)) ^ 2 := by
      linear_combination (-(d ^ 2 * (C ^ 2 + S ^ 2))) * hcs
    rw [this, ey1, ey2, hyn]; ring
  refine frame_aux (c := c) (s := s) (C := C) (S := S) hT hTG hd hG hJ hcs hCS (by positivity)
    (div_pos (by linarith) he0) ?_ ?_ (by rw [ez1]; exact hzt) hr hr2 hrT hwt (by rw [ey1, ey2]; exact hwy) ?_
  · exact nonneg_of_mul_nonneg_right (by rw [ey2]; exact hy) hd
  · exact nonneg_of_mul_nonneg_right (by rw [ez2]; exact hz) hd
  · refine nonneg_of_mul_nonneg_right ?_ he0
    have : e * (-s * w1 + c * w2) = -(e * s) * w1 + e * c * w2 := by ring
    rw [this, hse, hce]; linarith

/-- Same side of the line through `x` and `t`, the line itself counted with the left side. -/
def SameSide (x t y z : ℂ) : Prop := (0 ≤ cr x t y ∧ 0 ≤ cr x t z) ∨ (cr x t y < 0 ∧ cr x t z < 0)

/-- The comparison for points of the plane. -/
theorem far_lt {x t y z w : ℂ} {Δ d : ℝ} (hΔ : 1 < Δ) (hT : 1 ≤ dist x t) (hd : 0 < d)
    (hJ : Δ ^ 2 - 1 ≤ d * (1 - d)) (hxy : dist x y = d) (hxz : dist x z = d) (hside : SameSide x t y z)
    (hord : dt (t - x) (z - x) < dt (t - x) (y - x)) (hzt : dist z t ≤ Δ) (hwx : dist x w ≤ dist x t)
    (hwt : dist w t ≤ Δ) (hxt : dist x t ≤ Δ) (hwy : 1 ≤ dist w y) : dist w y < dist w z := by
  have hT0 : 0 < dist x t := by linarith
  have hxt0 : x ≠ t := dist_pos.1 hT0
  set T := dist x t with hTd
  set u := dir x t with hu
  have hun : u.re ^ 2 + u.im ^ 2 = 1 := dir_sq hxt0
  have htu : t - x = (T : ℂ) * u := sub_eq_dir hxt0
  -- coordinates
  have hdt : ∀ v, dt (t - x) v = T * dt u v := fun v => by rw [htu]; simp [dt]; ring
  have hcr : ∀ v, cr x t v = T * wd u (v - x) := fun v => by
    have : cr x t v = wd (t - x) (v - x) := by simp [cr, wd]
    rw [this, htu]; simp [wd]; ring
  have hdist : ∀ a b : ℂ, ∀ ε : ℝ, ε ^ 2 = 1 → dist a b ^ 2 =
      (dt u (a - x) - dt u (b - x)) ^ 2 + (ε * wd u (a - x) - ε * wd u (b - x)) ^ 2 := by
    intro a b ε hε
    have : (ε * wd u (a - x) - ε * wd u (b - x)) ^ 2 = ε ^ 2 * (wd u (a - x) - wd u (b - x)) ^ 2 := by ring
    rw [this, hε, dist_sq]; simp only [dt, wd, Complex.sub_re, Complex.sub_im]
    linear_combination (-((a.re - b.re) ^ 2 + (a.im - b.im) ^ 2)) * hun
  obtain ⟨ε, hε, h1, h2⟩ : ∃ ε : ℝ, ε ^ 2 = 1 ∧ 0 ≤ ε * wd u (y - x) ∧ 0 ≤ ε * wd u (z - x) := by
    unfold SameSide at hside
    rw [hcr, hcr] at hside
    rcases hside with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨1, by norm_num, by rw [one_mul]; exact nonneg_of_mul_nonneg_right h1 hT0,
        by rw [one_mul]; exact nonneg_of_mul_nonneg_right h2 hT0⟩
    · exact ⟨-1, by norm_num, by linarith [neg_of_mul_neg_right h1 hT0.le], by linarith [neg_of_mul_neg_right h2 hT0.le]⟩
  have hx0 : ∀ a : ℂ, dist x a ^ 2 = dt u (a - x) ^ 2 + (ε * wd u (a - x)) ^ 2 := by
    intro a; rw [hdist x a ε hε]; simp [dt, wd]; ring
  have t1 : dt u (t - x) = T := by rw [htu]; simp only [dt, Complex.re_ofReal_mul, Complex.im_ofReal_mul]; linear_combination T * hun
  have t2 : wd u (t - x) = 0 := by rw [htu]; simp only [wd, Complex.re_ofReal_mul, Complex.im_ofReal_mul]; ring
  have hyn := hx0 y; have hzn := hx0 z; have hwn := hx0 w
  rw [hxy] at hyn; rw [hxz] at hzn
  have hTΔ : T ^ 2 ≤ Δ ^ 2 := pow_le_pow_left₀ hT0.le hxt 2
  have l1 := pow_le_pow_left₀ dist_nonneg hzt 2
  have l2 := pow_le_pow_left₀ dist_nonneg hwt 2
  have l3 := pow_le_pow_left₀ zero_le_one hwy 2
  have l4 := pow_le_pow_left₀ dist_nonneg hwx 2
  rw [hdist _ _ ε hε, t1, t2] at l1 l2
  rw [hdist _ _ ε hε] at l3
  have key := frame_far (T := T) (d := d) (G := Δ ^ 2 - 1) (y1 := dt u (y - x)) (y2 := ε * wd u (y - x))
    (z1 := dt u (z - x)) (z2 := ε * wd u (z - x)) (w1 := dt u (w - x)) (w2 := ε * wd u (w - x)) (r := dist x w)
    hT (by linarith) hd (by nlinarith) hJ hyn.symm hzn.symm
    (by rw [hdt, hdt] at hord; exact lt_of_mul_lt_mul_left hord hT0.le) h1 h2 (by linarith)
    (by have := dist_triangle_left w y x; rw [hxy] at this; linarith) hwn l4 (by linarith) (by linarith)
  refine (sq_lt_sq₀ dist_nonneg dist_nonneg).1 ?_
  rw [hdist w y ε hε, hdist w z ε hε]
  linarith

end

end Erdos132RareDistances
