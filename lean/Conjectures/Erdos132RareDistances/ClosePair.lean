import Conjectures.Erdos132RareDistances.Excess

/-!
# The close-pair estimate and the upper threshold

For `Δ ^ 2 - 1 ≤ 3 / 16` and `7 / 20 ≤ d ≤ 7 / 10` a colliding pair is closer than `4 (Δ ^ 2 - 1)`.
Hence a counterexample with every point active has a distance below `4 (Δ ^ 2 - 1)`.
-/

namespace Erdos132RareDistances

open Finset

noncomputable section
open Classical

private theorem rise_ge {d k u v G : ℝ} (hd0 : 0 < d) (hd : d ≤ 7 / 10) (hG : 0 < G) (hk0 : 0 < k) (hk : k ≤ 1 / 8)
    (hu : 0 < u) (hv : 0 < v) (hud : u ≤ d) (hv1 : v ≤ 1) (hdiff : v ^ 2 - u ^ 2 = 1 - d ^ 2 - k ^ 2 + G / 2) :
    63 / 64 - d ≤ v - u := by
  have hk2 : k ^ 2 ≤ 1 / 64 := by
    have := pow_le_pow_left₀ hk0.le hk 2; linarith
  by_contra hn
  push Not at hn
  have h1 : (v - u) * (v + u) ≤ (63 / 64 - d) * (v + u) := mul_le_mul_of_nonneg_right hn.le (by linarith)
  have h2 : (63 / 64 - d) * (v + u) ≤ (63 / 64 - d) * (1 + d) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  linarith

private theorem far_pair_aux {d e k p q η T G : ℝ} (hd1 : 7 / 20 ≤ d) (hd2 : d ≤ 7 / 10) (hG : 0 < G) (hG2 : G ≤ 3 / 16)
    (he : 4 * G ≤ e) (hk : k ≤ 1 / 8) (hk0 : 0 < k) (hp : 63 / 64 - d ≤ p) (hT : 1 ≤ T) (hq : 0 < q) (hqT : q ≤ T)
    (hη : d ^ 2 - G + e * q ≤ 2 * (d * η)) (hwt : T ^ 2 + k ^ 2 - 2 * (k * q) + p ^ 2 + 2 * (p * η) ≤ 1 + G) : False := by
  have hp0 : 0 < p := by linarith
  have h1 := mul_le_mul_of_nonneg_left hη hp0.le
  have h2 := mul_le_mul_of_nonneg_left hwt (by linarith : 0 ≤ d)
  have h3 : (63 / 64 - d) * (d * (63 / 64 - d)) ≤ p * (d * p) :=
    mul_le_mul hp (mul_le_mul_of_nonneg_left hp (by linarith)) (mul_nonneg (by linarith) (by linarith)) hp0.le
  rcases le_total (2 * (k * d)) (p * e) with h | h
  · have h4 := mul_le_mul_of_nonneg_right h hq.le
    have h5 : d * 1 ≤ d * T ^ 2 := mul_le_mul_of_nonneg_left (one_le_pow₀ hT) (by linarith)
    have h6 : 0 < d * k ^ 2 := by positivity
    have h9 : (63 / 64 - d) * (d * (63 / 64) - G) ≤ p * (d * p + d ^ 2 - G) := by
      have i1 : d * (63 / 64) - G ≤ d * p + d ^ 2 - G := by
        have := mul_le_mul_of_nonneg_left hp (by linarith : 0 ≤ d); linarith
      exact mul_le_mul hp i1 (by linarith) hp0.le
    have h11 := mul_nonneg (by linarith : 0 ≤ d - 7 / 20) (by linarith : 0 ≤ 7 / 10 - d)
    linarith
  · have h4 : (2 * (k * d) - p * e) * q ≤ (2 * (k * d) - p * e) * T := mul_le_mul_of_nonneg_left hqT (by linarith)
    have h5 : 0 ≤ (T - 1) * (T + 1 - 2 * k) := mul_nonneg (by linarith) (by linarith)
    have h6 := mul_nonneg (by linarith : 0 ≤ d) h5
    have h7 : p * (4 * G) ≤ p * e * T := by
      have i1 := mul_le_mul_of_nonneg_left he hp0.le
      have i2 : p * e * 1 ≤ p * e * T := mul_le_mul_of_nonneg_left hT (mul_nonneg hp0.le (by linarith))
      linarith
    have h8 : d * (49 / 64) ≤ d * (1 - k) ^ 2 := by
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      have := pow_le_pow_left₀ (by norm_num) (by linarith : 7 / 8 ≤ 1 - k) 2
      linarith
    have h9 : (63 / 64 - d) * (d ^ 2 + 3 * G) ≤ p * (d ^ 2 + 3 * G) := mul_le_mul_of_nonneg_right hp (by positivity)
    have h10 : G * d ≤ G * (7 / 10) := mul_le_mul_of_nonneg_left hd2 hG.le
    have h11 : 0 ≤ d * (7 / 10 - d) := mul_nonneg (by linarith) (by linarith)
    linarith

/-- The close-pair estimate. -/
theorem Collides.close {P : Finset ℂ} {Δ d : ℝ} {t : ℂ → ℂ} {x y z w : ℂ} (h : TwoTop P Δ) (ht : IsFar P Δ t)
    (hx : x ∈ active P Δ) (hG : Δ ^ 2 - 1 ≤ 3 / 16) (hd1 : 7 / 20 ≤ d) (hd2 : d ≤ 7 / 10) (hGd : Δ ^ 2 - 1 ≤ d ^ 2)
    (hc : Collides P Δ t d x y z) (hw : w ∈ P) (hwy : dist w y = 1) (hwz : dist w z = Δ) :
    dist y z < 4 * (Δ ^ 2 - 1) := by
  by_contra hn
  push Not at hn
  have hd : 0 < d := by linarith
  have hJ : Δ ^ 2 - 1 ≤ d * (1 - d) := by
    have := mul_nonneg (by linarith : 0 ≤ d - 7 / 20) (by linarith : 0 ≤ 7 / 10 - d); linarith
  have hG0 : 0 < Δ ^ 2 - 1 := sub_pos.2 (one_lt_pow₀ h.one_lt two_ne_zero)
  have hyz := hc.ne
  have hxyz := hc.left.trans hc.right.symm
  have hpos := hc.heights h ht hx hd hJ hGd hw hwy hwz
  obtain ⟨htP, hmax, hT⟩ := ht x hx
  have hn1 := dir_sq hyz
  obtain ⟨m1, m2, m3, m4⟩ := frame_mid hyz
  have hX := bisector_dt hyz hxyz
  obtain ⟨ε, hε, hu0⟩ : ∃ ε : ℝ, ε ^ 2 = 1 ∧ 0 < ε * height y z x := by
    have h0 : height y z x ≠ 0 := by intro h0; rw [h0, zero_mul] at hpos; exact lt_irrefl _ hpos
    rcases lt_or_gt_of_ne h0 with h1 | h1
    · exact ⟨-1, by norm_num, by linarith⟩
    · exact ⟨1, by norm_num, by linarith⟩
  have hv0 : 0 < ε * height y z w := by
    have : ε * height y z x * (ε * height y z w) = ε ^ 2 * (height y z x * height y z w) := by ring
    refine pos_of_mul_pos_right (a := ε * height y z x) ?_ hu0.le
    rw [this, hε, one_mul]; exact hpos
  unfold height at hu0 hv0
  have F := fun a b => frame_dist hn1 (mid y z) hε a b
  have Fxy := F x y; have Fwy := F w y; have Fwz := F w z
  have Fxt := F x (t x); have Fzt := F z (t x); have Fwt := F w (t x); have Fyt := F y (t x)
  rw [m1, m3] at Fxy Fwy Fyt
  rw [m2, m4] at Fwz Fzt
  rw [hc.left] at Fxy; rw [hwy] at Fwy; rw [hwz] at Fwz
  rw [hX] at Fxy Fxt
  have q2 := pow_le_pow_left₀ dist_nonneg (h.dist_le_top (active_subset _ _ hc.right_mem) htP) 2
  have q3 := pow_le_pow_left₀ dist_nonneg (h.dist_le_top hw htP) 2
  have hord := hc.lt
  rw [dt_sub, dt_sub, hc.left, hc.right, Fzt, Fyt] at hord
  rw [Fzt] at q2; rw [Fwt] at q3
  set e := dist y z
  set u := ε * wd (dir y z) (x - mid y z)
  set a := dt (dir y z) (w - mid y z); set v := ε * wd (dir y z) (w - mid y z)
  set b := dt (dir y z) (t x - mid y z); set c := ε * wd (dir y z) (t x - mid y z)
  set T := dist x (t x)
  have he0 : 0 < e := dist_pos.2 hyz
  have hq : 0 < -b := by
    have : e * b < 0 := by linarith
    linarith [neg_of_mul_neg_right this he0.le]
  have hk : 2 * (e * -a) = Δ ^ 2 - 1 := by linarith
  have hk0 : 0 < -a := pos_of_mul_pos_right (by linarith : 0 < e * -a) he0.le
  have hk1 : -a ≤ 1 / 8 := by
    have := mul_le_mul_of_nonneg_right hn hk0.le
    refine le_of_mul_le_mul_left ?_ (by linarith : 0 < 4 * (Δ ^ 2 - 1)); linarith
  have hud : u ≤ d := le_of_sq_le_sq (by linarith [sq_nonneg e]) hd.le
  have hv1 : v ≤ 1 := le_of_sq_le_sq (by linarith [sq_nonneg (a - -(e / 2))]) zero_le_one
  have hp := rise_ge (d := d) (k := -a) (G := Δ ^ 2 - 1) hd hd2 hG0 hk0 hk1 hu0 hv0 hud hv1 (by linarith)
  have hqT : -b ≤ T := le_of_sq_le_sq (by linarith [sq_nonneg (u - c)]) (by linarith)
  have hT2 : 1 ≤ T ^ 2 := one_le_pow₀ hT
  have hη : d ^ 2 - (Δ ^ 2 - 1) + e * -b ≤ 2 * (u * (u - c)) := by linarith
  have hη0 : 0 < u - c := by
    refine pos_of_mul_pos_right (a := u) ?_ hu0.le
    have := mul_pos he0 hq; linarith
  refine far_pair_aux (d := d) (e := e) (k := -a) (p := v - u) (q := -b) (η := u - c) (T := T) (G := Δ ^ 2 - 1)
    hd1 hd2 hG0 hG hn hk1 hk0 hp hT hq hqT ?_ (by linarith)
  have := mul_le_mul_of_nonneg_right hud hη0.le
  linarith

/-- The upper threshold for the smallest distance of a counterexample. -/
theorem shortest_lt_four {P : Finset ℂ} {Δ a : ℝ} (h : TwoTop P Δ) (hP : 5 ≤ P.card) (hact : active P Δ = P)
    (ha : a ∈ distances P) (hmin : ∀ d ∈ distances P, a ≤ d) (hc : (rare P).card < 2) : a < 4 * (Δ ^ 2 - 1) := by
  by_contra hn
  push Not at hn
  have hG0 : 0 < Δ ^ 2 - 1 := sub_pos.2 (one_lt_pow₀ h.one_lt two_ne_zero)
  have ha0 := distances_pos ha
  have hφ := golden_ratio_le hP ha0 hmin fun d hd => (h.le_or d hd).elim le_of_eq fun h1 => h1.trans h.one_lt.le
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h52 : 11 / 5 < √5 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hφ2 : (13 / 5) * a ^ 2 ≤ Δ ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) hφ 2
    have h2 : ((1 + √5) / 2 * a) ^ 2 = (3 + √5) / 2 * a ^ 2 := by
      rw [mul_pow]; congr 1; linear_combination h5 / 4
    rw [h2] at h1
    have := mul_le_mul_of_nonneg_right (by linarith : 13 / 5 ≤ (3 + √5) / 2) (sq_nonneg a)
    linarith
  have h3 := pow_le_pow_left₀ (by linarith) hn 2
  have hG : Δ ^ 2 - 1 ≤ 3 / 16 := by
    by_contra h4
    push Not at h4
    have := mul_lt_mul_of_pos_right h4 hG0
    linarith
  have ha7 : a < 7 / 10 := lt_of_pow_lt_pow_left₀ 2 (by norm_num) (by linarith)
  have fin : ∀ c ∈ rare P, c < Δ → False := fun c h1 h2 => absurd (two_le_rare h h1 h2) (not_le.2 hc)
  by_cases hex : ∃ d ∈ distances P, 7 / 20 ≤ d ∧ d ≤ 7 / 10
  · obtain ⟨d, hd, hd1, hd2⟩ := hex
    have hGd : Δ ^ 2 - 1 ≤ d ^ 2 := by
      rcases le_total (Δ ^ 2 - 1) (49 / 400) with h4 | h4
      · have := pow_le_pow_left₀ (by norm_num) hd1 2; linarith
      · have h6 := hmin d hd
        have := pow_le_pow_left₀ (by norm_num) (by linarith : 49 / 100 ≤ d) 2; linarith
    have hJ : Δ ^ 2 - 1 ≤ d * (1 - d) := by
      have := mul_nonneg (by linarith : 0 ≤ d - 7 / 20) (by linarith : 0 ≤ 7 / 10 - d); linarith
    obtain ⟨t, ht⟩ := exists_isFar h
    have h6 := pairCount_le_of_no_collision ht (distances_pos hd) fun x hx y z hcol => by
      obtain ⟨-, -, -, w, hw, hw1, hw2⟩ := hcol.leaf h ht hx (distances_pos hd) hJ
      have hwy : dist w y = 1 := by
        have : w ∈ nbr P 1 y := by rw [hw1]; exact mem_singleton_self _
        rw [dist_comm]; exact (mem_nbr.1 this).2
      have h7 := hcol.close h ht hx hG hd1 hd2 hGd hw hwy (mem_nbr.1 hw2).2
      have h8 := hmin _ (dist_mem_distances (active_subset _ _ hcol.left_mem) (active_subset _ _ hcol.right_mem) hcol.ne)
      linarith
    rw [hact] at h6
    exact fin d (mem_filter.2 ⟨hd, h6⟩) (by linarith [h.one_lt])
  · push Not at hex
    obtain ⟨c, hc1, hc2⟩ := exists_rare_below (P := P) (l := 7 / 20) (u := 7 / 10) (by norm_num)
      (fun d hd hdb => absurd hdb.2 (not_le.2 (hex d hd hdb.1)))
      ⟨a, ha, by by_contra h4; exact absurd ha7.le (not_le.2 (hex a ha (not_lt.1 h4)))⟩
    exact fin c hc1 (by linarith [h.one_lt])

end

end Erdos132RareDistances
