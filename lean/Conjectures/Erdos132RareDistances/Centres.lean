import Conjectures.Erdos132RareDistances.Middle

/-!
# The number of centres of a colliding pair

Four centres are possible in general, and only two when the length `d` satisfies `d ^ 2 ≥ Δ ^ 2 - 1`.
-/

namespace Erdos132RareDistances

open Finset

noncomputable section
open Classical

theorem Collides.ne {P : Finset ℂ} {Δ d : ℝ} {t : ℂ → ℂ} {x y z : ℂ} (h : Collides P Δ t d x y z) : y ≠ z := by
  rintro rfl; exact lt_irrefl _ h.lt

theorem bisector_dt {x y z : ℂ} (hyz : y ≠ z) (h : dist x y = dist x z) : dt (dir y z) (x - mid y z) = 0 := by
  have hn1 := dir_sq hyz
  obtain ⟨m1, m2, m3, m4⟩ := frame_mid hyz
  have F1 := frame_dist hn1 (mid y z) (one_pow 2) x y
  have F2 := frame_dist hn1 (mid y z) (one_pow 2) x z
  rw [m1, m3] at F1; rw [m2, m4, ← h, F1] at F2
  have : dist y z * dt (dir y z) (x - mid y z) = 0 := by linarith
  exact (mul_eq_zero.1 this).resolve_left (dist_pos.2 hyz).ne'

/-- The height of a point over the line `y z`. -/
def height (y z x : ℂ) : ℝ := wd (dir y z) (x - mid y z)

theorem height_dist {x y z : ℂ} (hyz : y ≠ z) (h : dist x y = dist x z) (p : ℂ) :
    dist x p ^ 2 = dt (dir y z) (p - mid y z) ^ 2 + (height y z x - height y z p) ^ 2 := by
  have F := frame_dist (dir_sq hyz) (mid y z) (one_pow 2) x p
  rw [bisector_dt hyz h] at F
  unfold height; rw [F]; ring

theorem height_sq {x y z : ℂ} (hyz : y ≠ z) (h : dist x y = dist x z) :
    height y z x ^ 2 = dist x y ^ 2 - dist y z ^ 2 / 4 := by
  obtain ⟨m1, m2, m3, m4⟩ := frame_mid hyz
  have F := height_dist hyz h y
  unfold height at F ⊢
  rw [m1, m3] at F; linarith

theorem height_inj {x x' y z : ℂ} (hyz : y ≠ z) (h : dist x y = dist x z) (h' : dist x' y = dist x' z)
    (he : height y z x = height y z x') : x = x' := by
  have F := height_dist hyz h x'
  rw [bisector_dt hyz h', he] at F
  have : dist x x' ^ 2 = 0 := by rw [F]; ring
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)

private theorem middle_sq {a b c π : ℝ} (h1 : a < c) (h2 : c < b) (h3 : (a - π) ^ 2 ≤ (c - π) ^ 2)
    (h4 : (b - π) ^ 2 ≤ (c - π) ^ 2) : False := by
  rcases le_total π c with h | h
  · have : (c - π) ^ 2 < (b - π) ^ 2 := pow_lt_pow_left₀ (by linarith) (by linarith) two_ne_zero
    linarith
  · have : (π - c) ^ 2 < (π - a) ^ 2 := pow_lt_pow_left₀ (by linarith) (by linarith) two_ne_zero
    linarith

/-- On a line at most two points have a given largest distance to the configuration. -/
theorem card_level_le {P S : Finset ℂ} {y z : ℂ} {t : ℂ → ℂ} {T : ℝ} (hyz : y ≠ z)
    (hS : ∀ x ∈ S, dist x y = dist x z) (ht : ∀ x ∈ S, t x ∈ P ∧ (∀ p ∈ P, dist x p ≤ dist x (t x)) ∧ dist x (t x) = T) :
    S.card ≤ 2 := by
  by_contra hlt
  have hne : S.Nonempty := card_pos.1 (by omega)
  obtain ⟨a, ha, hmin⟩ := exists_min_image S (height y z) hne
  obtain ⟨b, hb, hmax⟩ := exists_max_image S (height y z) hne
  obtain ⟨c, hc⟩ : ((S.erase a).erase b).Nonempty := card_pos.1 (by
    have h1 := pred_card_le_card_erase (s := S) (a := a)
    have h2 := pred_card_le_card_erase (s := S.erase a) (a := b); omega)
  obtain ⟨hcb, hc⟩ := mem_erase.1 hc
  obtain ⟨hca, hc⟩ := mem_erase.1 hc
  have h1 : height y z a < height y z c := lt_of_le_of_ne (hmin c hc) fun h =>
    hca (height_inj hyz (hS a ha) (hS c hc) h).symm
  have h2 : height y z c < height y z b := lt_of_le_of_ne (hmax c hc) fun h =>
    hcb (height_inj hyz (hS c hc) (hS b hb) h)
  obtain ⟨htc, -, hcT⟩ := ht c hc
  have h3 : dist a (t c) ≤ dist c (t c) := by rw [hcT, ← (ht a ha).2.2]; exact (ht a ha).2.1 _ htc
  have h4 : dist b (t c) ≤ dist c (t c) := by rw [hcT, ← (ht b hb).2.2]; exact (ht b hb).2.1 _ htc
  have h5 := pow_le_pow_left₀ dist_nonneg h3 2
  have h6 := pow_le_pow_left₀ dist_nonneg h4 2
  rw [height_dist hyz (hS a ha), height_dist hyz (hS c hc)] at h5
  rw [height_dist hyz (hS b hb), height_dist hyz (hS c hc)] at h6
  exact middle_sq h1 h2 (by linarith) (by linarith)

theorem far_values {P : Finset ℂ} {Δ : ℝ} {t : ℂ → ℂ} (h : TwoTop P Δ) (ht : IsFar P Δ t) {x : ℂ}
    (hx : x ∈ active P Δ) : dist x (t x) = Δ ∨ dist x (t x) = 1 :=
  (h.dist_le (active_subset _ _ hx) (ht x hx).1).imp_right fun h1 => le_antisymm h1 (ht x hx).2.2

theorem card_centres_le_four {P : Finset ℂ} {Δ : ℝ} {t : ℂ → ℂ} (h : TwoTop P Δ) (ht : IsFar P Δ t) (D : Finset ℝ)
    (y z : ℂ) : ((active P Δ).filter fun x => ∃ d ∈ D, Collides P Δ t d x y z).card ≤ 4 := by
  set S := (active P Δ).filter fun x => ∃ d ∈ D, Collides P Δ t d x y z
  have hS : ∀ x ∈ S, x ∈ active P Δ ∧ y ≠ z ∧ dist x y = dist x z := fun x hx => by
    obtain ⟨h1, d, -, h2⟩ := mem_filter.1 hx
    exact ⟨h1, h2.ne, h2.left.trans h2.right.symm⟩
  have lev : ∀ T : ℝ, (S.filter fun x => dist x (t x) = T).card ≤ 2 := by
    intro T
    rcases (S.filter fun x => dist x (t x) = T).eq_empty_or_nonempty with h0 | ⟨x, hx⟩
    · rw [h0]; simp
    refine card_level_le (P := P) (t := t) (T := T) (hS x (mem_filter.1 hx).1).2.1
      (fun x hx => (hS x (mem_filter.1 hx).1).2.2) fun x hx => ?_
    obtain ⟨h1, h2⟩ := mem_filter.1 hx
    have := ht x (hS x h1).1
    exact ⟨this.1, this.2.1, h2⟩
  have hsub : S ⊆ (S.filter fun x => dist x (t x) = Δ) ∪ S.filter fun x => dist x (t x) = 1 := by
    intro x hx
    rcases far_values h ht (hS x hx).1 with h1 | h1
    · exact mem_union_left _ (mem_filter.2 ⟨hx, h1⟩)
    · exact mem_union_right _ (mem_filter.2 ⟨hx, h1⟩)
  exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add (lev Δ) (lev 1)))

private theorem heights_aux {d e a u v G : ℝ} (hd1 : d < 1) (hG : 0 < G) (hGd : G ≤ d ^ 2)
    (he0 : 0 < e) (he2 : e ^ 2 ≤ 2 * d ^ 2) (hu : u ^ 2 = d ^ 2 - e ^ 2 / 4) (ha : 2 * (e * a) = -G)
    (hv : 1 = (a + e / 2) ^ 2 + v ^ 2) (hxw : a ^ 2 + (u - v) ^ 2 ≤ 1 + G) (hd : 0 < d) : 0 < u * v := by
  by_contra hn
  push Not at hn
  have h1 : 2 * -(u * v) ≤ G / 2 - d ^ 2 + e ^ 2 / 2 := by linarith
  have h2 : 2 * -(u * v) ≤ G / 2 := by linarith
  have h3 : G ≤ e ^ 2 := by linarith
  have ha2 : a ^ 2 ≤ G / 4 := by
    refine le_of_mul_le_mul_left ?_ (pow_pos he0 2)
    have e1 : e ^ 2 * a ^ 2 = G * G / 4 := by
      have : e ^ 2 * a ^ 2 = (2 * (e * a)) ^ 2 / 4 := by ring
      rw [this, ha]; ring
    rw [e1]
    have := mul_le_mul_of_nonneg_right h3 hG.le
    linarith
  have hu2 : d ^ 2 / 2 ≤ u ^ 2 := by linarith
  have hv2 : 1 - d ^ 2 / 2 ≤ v ^ 2 := by linarith
  have hd2 : d ^ 2 < 1 := pow_lt_one₀ hd.le hd1 two_ne_zero
  have h4 : d ^ 2 / 2 * (1 - d ^ 2 / 2) ≤ u ^ 2 * v ^ 2 := mul_le_mul hu2 hv2 (by linarith) (by positivity)
  have h5 : (2 * -(u * v)) ^ 2 ≤ (G / 2) ^ 2 := pow_le_pow_left₀ (by linarith) h2 2
  have h6 : G * (2 - G) ≤ d ^ 2 * (2 - d ^ 2) := by
    have := mul_nonneg (sub_nonneg.2 hGd) (by linarith : 0 ≤ 2 - G - d ^ 2)
    linarith
  have h7 : 0 < G * (1 - G) := mul_pos hG (by linarith)
  have h8 : 0 < G ^ 2 := by positivity
  linarith

/-- Colliding neighbours at distance `d ≥ √(Δ ^ 2 - 1)` are seen under at most a right angle. -/
theorem Collides.sq_le {P : Finset ℂ} {Δ d : ℝ} {t : ℂ → ℂ} {x y z : ℂ} (h : TwoTop P Δ) (ht : IsFar P Δ t)
    (hx : x ∈ active P Δ) (hGd : Δ ^ 2 - 1 ≤ d ^ 2) (hc : Collides P Δ t d x y z) : dist y z ^ 2 ≤ 2 * d ^ 2 := by
  obtain ⟨htP, hmax, hT⟩ := ht x hx
  have hT0 : 0 < dist x (t x) := by linarith
  have hz : 0 ≤ dt (t x - x) (z - x) := by
    have q2 := pow_le_pow_left₀ dist_nonneg (h.dist_le_top (active_subset _ _ hc.right_mem) htP) 2
    have q3 : 1 ≤ dist x (t x) ^ 2 := one_le_pow₀ hT
    rw [dt_sub, hc.right]; linarith
  have h1 : dist x (t x) ^ 2 * dt (y - x) (z - x) = dt (t x - x) (y - x) * dt (t x - x) (z - x)
      + cr x (t x) y * cr x (t x) z := by
    rw [dist_sq]; simp only [dt, cr, Complex.sub_re, Complex.sub_im]; ring
  have h2 : 0 ≤ cr x (t x) y * cr x (t x) z := by
    rcases hc.side with ⟨g1, g2⟩ | ⟨g1, g2⟩
    · exact mul_nonneg g1 g2
    · exact (mul_pos_of_neg_of_neg g1 g2).le
  have h3 : 0 ≤ dt (y - x) (z - x) := by
    refine nonneg_of_mul_nonneg_right ?_ (pow_pos hT0 2)
    rw [h1]; exact add_nonneg (mul_nonneg (hz.trans hc.lt.le) hz) h2
  have h10 : dist y z ^ 2 = dist x y ^ 2 + dist x z ^ 2 - 2 * dt (y - x) (z - x) := by
    rw [dist_sq, dist_sq, dist_sq]; simp only [dt, Complex.sub_re, Complex.sub_im]; ring
  rw [hc.left, hc.right] at h10; linarith

/-- The centre and the unit neighbour of the leaf lie strictly on the same side of the pair. -/
theorem Collides.heights {P : Finset ℂ} {Δ d : ℝ} {t : ℂ → ℂ} {x y z w : ℂ} (h : TwoTop P Δ) (ht : IsFar P Δ t)
    (hx : x ∈ active P Δ) (hd : 0 < d) (hJ : Δ ^ 2 - 1 ≤ d * (1 - d)) (hGd : Δ ^ 2 - 1 ≤ d ^ 2)
    (hc : Collides P Δ t d x y z) (hw : w ∈ P) (hwy : dist w y = 1) (hwz : dist w z = Δ) :
    0 < height y z x * height y z w := by
  have hyz := hc.ne
  have hxyz := hc.left.trans hc.right.symm
  have hG : 0 < Δ ^ 2 - 1 := sub_pos.2 (one_lt_pow₀ h.one_lt two_ne_zero)
  have hd1 : d < 1 := by
    by_contra h'
    have := mul_nonneg hd.le (sub_nonneg.2 (not_lt.1 h')); linarith
  obtain ⟨m1, m2, m3, m4⟩ := frame_mid hyz
  have F1 := frame_dist (dir_sq hyz) (mid y z) (one_pow 2) w y
  have F2 := frame_dist (dir_sq hyz) (mid y z) (one_pow 2) w z
  rw [m1, m3, hwy] at F1; rw [m2, m4, hwz] at F2
  have F3 := height_dist hyz hxyz w
  have q := pow_le_pow_left₀ dist_nonneg (h.dist_le_top (active_subset _ _ hx) hw) 2
  have hu := height_sq hyz hxyz
  rw [hc.left] at hu
  unfold height at *
  refine heights_aux (a := dt (dir y z) (w - mid y z)) hd1 hG hGd (dist_pos.2 hyz) (hc.sq_le h ht hx hGd) hu
    (by linarith) (by linarith) (by linarith) hd

private theorem farther_aux {b τ u u' e d G T : ℝ} (hT : 1 ≤ T) (hTeq : T ^ 2 = b ^ 2 + (u - τ) ^ 2)
    (havg : b ^ 2 + τ ^ 2 + e ^ 2 / 4 ≤ 1 + G) (hu : u ^ 2 = d ^ 2 - e ^ 2 / 4) (hGd : G ≤ d ^ 2)
    (hs : 0 < u * u') (hlt : u ^ 2 < u' ^ 2) : T ^ 2 < b ^ 2 + (u' - τ) ^ 2 := by
  have h1 : 1 ≤ T ^ 2 := one_le_pow₀ hT
  have h2 : u * (τ - u) ≤ 0 := by linarith
  have hu0 : 0 < u ^ 2 := by
    have : u ≠ 0 := by rintro rfl; simp at hs
    positivity
  have h3 : u ^ 2 < u * u' := by
    refine lt_of_pow_lt_pow_left₀ 2 hs.le ?_
    have := mul_lt_mul_of_pos_left hlt hu0
    calc (u ^ 2) ^ 2 = u ^ 2 * u ^ 2 := by ring
      _ < u ^ 2 * u' ^ 2 := this
      _ = (u * u') ^ 2 := by ring
  have h4 : (u' - u) * (τ - u) ≤ 0 := by
    have e1 : u ^ 2 * ((u' - u) * (τ - u)) = (u * u' - u ^ 2) * (u * (τ - u)) := by ring
    have e2 : u ^ 2 * ((u' - u) * (τ - u)) ≤ 0 := by
      rw [e1]; exact mul_nonpos_of_nonneg_of_nonpos (by linarith) h2
    by_contra h5
    exact absurd (mul_pos hu0 (not_le.1 h5)) (not_lt.2 e2)
  have h5 : 0 < (u' - u) ^ 2 := by
    have : u' - u ≠ 0 := by
      intro h0; rw [sub_eq_zero.1 h0] at hlt; exact lt_irrefl _ hlt
    positivity
  rw [hTeq]; linarith

/-- A colliding pair has at most two centres at distances `d ≥ √(Δ ^ 2 - 1)`. -/
theorem card_centres_le_two {P : Finset ℂ} {Δ : ℝ} {t : ℂ → ℂ} (h : TwoTop P Δ) (ht : IsFar P Δ t) (D : Finset ℝ)
    (hD : ∀ d ∈ D, 0 < d ∧ Δ ^ 2 - 1 ≤ d * (1 - d) ∧ Δ ^ 2 - 1 ≤ d ^ 2) (y z : ℂ) :
    ((active P Δ).filter fun x => ∃ d ∈ D, Collides P Δ t d x y z).card ≤ 2 := by
  set S := (active P Δ).filter fun x => ∃ d ∈ D, Collides P Δ t d x y z
  rcases S.eq_empty_or_nonempty with h0 | ⟨x₀, hx₀⟩
  · rw [h0]; simp
  obtain ⟨hx₀, d₀, hd₀, hc₀⟩ := mem_filter.1 hx₀
  obtain ⟨-, -, -, w, hw, hwu, hwz⟩ := hc₀.leaf h ht hx₀ (hD _ hd₀).1 (hD _ hd₀).2.1
  have hwy : dist w y = 1 := by
    have : w ∈ nbr P 1 y := by rw [hwu]; exact mem_singleton_self _
    rw [dist_comm]; exact (mem_nbr.1 this).2
  have hyz := hc₀.ne
  have hlt : ∀ x ∈ S, ∀ x' ∈ S, height y z x ^ 2 < height y z x' ^ 2 → dist x (t x) < dist x' (t x') := by
    intro x hx x' hx' hlt
    obtain ⟨hx, d, hd, hc⟩ := mem_filter.1 hx
    obtain ⟨hx', d', hd', hc'⟩ := mem_filter.1 hx'
    have e1 := hc.left.trans hc.right.symm
    have e2 := hc'.left.trans hc'.right.symm
    have s1 := hc.heights h ht hx (hD _ hd).1 (hD _ hd).2.1 (hD _ hd).2.2 hw hwy (mem_nbr.1 hwz).2
    have s2 := hc'.heights h ht hx' (hD _ hd').1 (hD _ hd').2.1 (hD _ hd').2.2 hw hwy (mem_nbr.1 hwz).2
    obtain ⟨htP, hmax, hT⟩ := ht x hx
    have hu := height_sq hyz e1
    rw [hc.left] at hu
    obtain ⟨m1, m2, m3, m4⟩ := frame_mid hyz
    have F1 := frame_dist (dir_sq hyz) (mid y z) (one_pow 2) y (t x)
    have F2 := frame_dist (dir_sq hyz) (mid y z) (one_pow 2) z (t x)
    rw [m1, m3] at F1; rw [m2, m4] at F2
    have q1 := pow_le_pow_left₀ dist_nonneg (h.dist_le_top (active_subset _ _ hc.left_mem) htP) 2
    have q2 := pow_le_pow_left₀ dist_nonneg (h.dist_le_top (active_subset _ _ hc.right_mem) htP) 2
    have hs : 0 < height y z x * height y z x' := by
      have := mul_pos s1 s2
      have e : height y z x * height y z w * (height y z x' * height y z w) =
        height y z w ^ 2 * (height y z x * height y z x') := by ring
      rw [e] at this
      exact pos_of_mul_pos_right this (sq_nonneg _)
    have key := farther_aux (G := Δ ^ 2 - 1) hT (height_dist hyz e1 (t x))
      (by unfold height; linarith) hu (hD _ hd).2.2 hs hlt
    rw [← height_dist hyz e2] at key
    exact (lt_of_pow_lt_pow_left₀ 2 dist_nonneg key).trans_le ((ht x' hx').2.1 _ htP)
  have : S.card ≤ ({Δ, 1} : Finset ℝ).card := by
    refine card_le_card_of_injOn (fun x => dist x (t x)) (fun x hx => ?_) fun x hx x' hx' hxx => ?_
    · have := far_values h ht (mem_filter.1 (mem_coe.1 hx)).1
      simpa using this
    · have hx := mem_coe.1 hx; have hx' := mem_coe.1 hx'
      obtain ⟨hx1, d, hd, hc⟩ := mem_filter.1 hx
      obtain ⟨hx1', d', hd', hc'⟩ := mem_filter.1 hx'
      rcases lt_trichotomy (height y z x ^ 2) (height y z x' ^ 2) with h1 | h1 | h1
      · exact absurd hxx (hlt x hx x' hx' h1).ne
      · refine height_inj hyz (hc.left.trans hc.right.symm) (hc'.left.trans hc'.right.symm) ?_
        have s1 := hc.heights h ht hx1 (hD _ hd).1 (hD _ hd).2.1 (hD _ hd).2.2 hw hwy (mem_nbr.1 hwz).2
        have s2 := hc'.heights h ht hx1' (hD _ hd').1 (hD _ hd').2.1 (hD _ hd').2.2 hw hwy (mem_nbr.1 hwz).2
        refine (sq_eq_sq_iff_eq_or_eq_neg.1 h1).resolve_right fun h2 => ?_
        rw [h2] at s1; linarith
      · exact absurd hxx (hlt x' hx' x hx h1).ne'
  exact this.trans (card_le_two)

end

end Erdos132RareDistances
