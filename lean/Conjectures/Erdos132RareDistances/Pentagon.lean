import Conjectures.Erdos132RareDistances.Diameter
import Conjectures.Erdos132RareDistances.Contacts
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Large angles among five points

Five points of the plane contain an angle of at least `108` degrees.  Consequently the largest of their
distances is at least `(1 + √5) / 2` times the smallest.
-/

namespace Erdos132RareDistances

open Finset

noncomputable section
open Classical

private theorem gram_aux {p q m : ℝ} (h : p ^ 2 + q ^ 2 + m ^ 2 - 2 * (p * q * m) = 1) (hpq : p + q ≤ 0)
    (hp : m ≤ p) (hq : m ≤ q) (hm : -(1 / 2) < m) : False := by
  have b1 : |p| < 1 / 2 := abs_lt.2 ⟨by linarith, by linarith⟩
  have b2 : |q| < 1 / 2 := abs_lt.2 ⟨by linarith, by linarith⟩
  have b3 : |m| < 1 / 2 := abs_lt.2 ⟨by linarith, by linarith⟩
  have c1 : p ^ 2 < 1 / 4 := by rw [← sq_abs]; nlinarith [abs_nonneg p]
  have c2 : q ^ 2 < 1 / 4 := by rw [← sq_abs]; nlinarith [abs_nonneg q]
  have c3 : m ^ 2 < 1 / 4 := by rw [← sq_abs]; nlinarith [abs_nonneg m]
  have c4 : |p| * |q| ≤ 1 / 4 := by nlinarith [abs_nonneg p, abs_nonneg q]
  have c5 : |p * q * m| ≤ 1 / 8 := by
    rw [abs_mul, abs_mul]; nlinarith [abs_nonneg m, mul_nonneg (abs_nonneg p) (abs_nonneg q)]
  linarith [(abs_le.1 c5).1]

theorem dt_gram {u v w : ℂ} (hu : u.re ^ 2 + u.im ^ 2 = 1) (hv : v.re ^ 2 + v.im ^ 2 = 1)
    (hw : w.re ^ 2 + w.im ^ 2 = 1) :
    dt u v ^ 2 + dt u w ^ 2 + dt v w ^ 2 - 2 * (dt u v * dt u w * dt v w) = 1 := by
  have h : (1 - dt v w ^ 2) * (1 - dt u w ^ 2) - (dt u v - dt v w * dt u w) ^ 2 = 0 := by
    have e1 : 1 - dt v w ^ 2 = wd v w ^ 2 := by unfold dt wd; linear_combination (-1 : ℝ) * hv - (v.re ^ 2 + v.im ^ 2) * hw
    have e2 : 1 - dt u w ^ 2 = wd u w ^ 2 := by unfold dt wd; linear_combination (-1 : ℝ) * hu - (u.re ^ 2 + u.im ^ 2) * hw
    have e3 : dt u v - dt v w * dt u w = wd v w * wd u w := by
      unfold dt wd; linear_combination (-(u.re * v.re + u.im * v.im)) * hw
    rw [e1, e2, e3]; ring
  linarith

/-- Strict exposure of `x` in `S`. -/
def ExposedAt (S : Finset ℂ) (x ν : ℂ) : Prop := ∀ z ∈ S, z ≠ x → dt ν (z - x) < 0

theorem dt_dir {x z : ℂ} (h : x ≠ z) (ν : ℂ) : dt ν (z - x) = dist x z * dt ν (dir x z) := by
  rw [sub_eq_dir h]; simp [dt]; ring

/-- A point seeing no angle of `120` degrees or more is exposed. -/
theorem exists_exposing {S : Finset ℂ} {x : ℂ}
    (h : ∀ y ∈ S, ∀ z ∈ S, y ≠ x → z ≠ x → -(1 / 2) < dt (dir x y) (dir x z)) : ∃ ν, ExposedAt S x ν := by
  rcases (S.erase x).eq_empty_or_nonempty with h0 | hne
  · exact ⟨0, fun z hz hzx => absurd (mem_erase.2 ⟨hzx, hz⟩) (by rw [h0]; simp)⟩
  obtain ⟨⟨a, b⟩, hab, hmin⟩ := exists_min_image (S.erase x ×ˢ S.erase x) (fun t => dt (dir x t.1) (dir x t.2))
    (hne.product hne)
  obtain ⟨ha, hb⟩ := mem_product.1 hab
  obtain ⟨ha1, ha2⟩ := mem_erase.1 ha; obtain ⟨hb1, hb2⟩ := mem_erase.1 hb
  refine ⟨-(dir x a + dir x b), fun z hz hzx => ?_⟩
  have hz' := mem_erase.2 ⟨hzx, hz⟩
  have hd := dist_pos.2 hzx.symm
  rw [dt_dir hzx.symm]
  refine mul_neg_of_pos_of_neg hd ?_
  by_contra hn
  have e : dt (-(dir x a + dir x b)) (dir x z) = -(dt (dir x z) (dir x a) + dt (dir x z) (dir x b)) := by
    simp [dt]; ring
  rw [e] at hn
  have h1 := hmin (z, a) (mem_product.2 ⟨hz', ha⟩)
  have h2 := hmin (z, b) (mem_product.2 ⟨hz', hb⟩)
  exact gram_aux (dt_gram (dir_sq hzx.symm) (dir_sq ha1.symm) (dir_sq hb1.symm)) (by linarith) h1 h2
    (h a ha2 b hb2 ha1 hb1)

/-- The two extreme directions at an exposed point. -/
theorem exists_extremes {S : Finset ℂ} {y ν : ℂ} (h : ExposedAt S y ν) (hne : (S.erase y).Nonempty) :
    ∃ a ∈ S, ∃ b ∈ S, a ≠ y ∧ b ≠ y ∧
      (∀ ν', dt ν' (a - y) < 0 → dt ν' (b - y) < 0 → ExposedAt S y ν') ∧
      ∀ z ∈ S, 0 ≤ wd (a - y) (z - y) := by
  let t : ℂ → ℝ := fun z => wd ν (z - y) / -dt ν (z - y)
  obtain ⟨a, ha, hmax⟩ := exists_max_image (S.erase y) t hne
  obtain ⟨b, hb, hmin⟩ := exists_min_image (S.erase y) t hne
  obtain ⟨ha1, ha2⟩ := mem_erase.1 ha; obtain ⟨hb1, hb2⟩ := mem_erase.1 hb
  have hp : ∀ z ∈ S.erase y, 0 < -dt ν (z - y) := fun z hz => by
    have := h z (mem_erase.1 hz).2 (mem_erase.1 hz).1; linarith
  have ht : ∀ z ∈ S.erase y, wd ν (z - y) = t z * -dt ν (z - y) := fun z hz => (div_mul_cancel₀ _ (hp z hz).ne').symm
  have hν : 0 < ν.re ^ 2 + ν.im ^ 2 := by
    by_contra hn
    have h1 := hp a ha
    have h2 : ν.re = 0 := by nlinarith [sq_nonneg ν.re, sq_nonneg ν.im]
    have h3 : ν.im = 0 := by nlinarith [sq_nonneg ν.re, sq_nonneg ν.im]
    unfold dt at h1; rw [h2, h3] at h1; simp at h1
  refine ⟨a, ha2, b, hb2, ha1, hb1, fun ν' h1 h2 z hz hzy => ?_, fun z hz => ?_⟩
  · have hz := mem_erase.2 ⟨hzy, hz⟩
    have key : ∀ w ∈ S.erase y, (ν.re ^ 2 + ν.im ^ 2) * dt ν' (w - y) = -dt ν (w - y) * (-dt ν ν' + wd ν ν' * t w) := by
      intro w hw
      have h3 : -dt ν (w - y) * (-dt ν ν' + wd ν ν' * t w) = dt ν (w - y) * dt ν ν' + wd ν ν' * (t w * -dt ν (w - y)) := by ring
      rw [h3, ← ht w hw]; unfold dt wd; ring
    have neg : ∀ w ∈ S.erase y, dt ν' (w - y) < 0 → -dt ν ν' + wd ν ν' * t w < 0 := by
      intro w hw h3
      have := mul_neg_of_pos_of_neg hν h3
      rw [key w hw] at this
      exact neg_of_mul_neg_right this (hp w hw).le
    have g1 := neg a ha h1; have g2 := neg b hb h2
    have g3 : -dt ν ν' + wd ν ν' * t z < 0 := by
      rcases le_total 0 (wd ν ν') with h3 | h3
      · exact (add_le_add_right (mul_le_mul_of_nonneg_left (hmax z hz) h3) _).trans_lt g1
      · exact (add_le_add_right (mul_le_mul_of_nonpos_left (hmin z hz) h3) _).trans_lt g2
    have := mul_neg_of_pos_of_neg (hp z hz) g3
    rw [← key z hz] at this
    exact neg_of_mul_neg_right this hν.le
  · by_cases hzy : z = y
    · rw [hzy]; simp [wd]
    have hz := mem_erase.2 ⟨hzy, hz⟩
    have e : (ν.re ^ 2 + ν.im ^ 2) * wd (a - y) (z - y) = -dt ν (a - y) * -dt ν (z - y) * (t a - t z) := by
      have : -dt ν (a - y) * -dt ν (z - y) * (t a - t z) = (t a * -dt ν (a - y)) * -dt ν (z - y)
        - (t z * -dt ν (z - y)) * -dt ν (a - y) := by ring
      rw [this, ← ht a ha, ← ht z hz]; unfold dt wd; ring
    refine nonneg_of_mul_nonneg_right ?_ hν
    rw [e]
    exact mul_nonneg (mul_pos (hp a ha) (hp z hz)).le (sub_nonneg.2 (hmax z hz))

/-- Five equally spaced angles. -/
def ang5 : Fin 5 → ℝ := ![0, 2 * Real.pi / 5, 4 * Real.pi / 5, -(4 * Real.pi / 5), -(2 * Real.pi / 5)]

theorem exists_cos5 {φ : ℝ} (h1 : -Real.pi < φ) (h2 : φ ≤ Real.pi) :
    ∃ k, (1 + √5) / 4 ≤ Real.cos (φ - ang5 k) := by
  have hpi := Real.pi_pos
  have key : ∀ x : ℝ, |x| ≤ Real.pi / 5 → (1 + √5) / 4 ≤ Real.cos x := by
    intro x hx
    rw [← Real.cos_pi_div_five, ← Real.cos_abs x]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) hx
  rcases le_or_gt φ (-(3 * Real.pi / 5)) with h | h
  · exact ⟨3, key _ (abs_le.2 (by simp [ang5]; constructor <;> linarith))⟩
  rcases le_or_gt φ (-(Real.pi / 5)) with h' | h'
  · exact ⟨4, key _ (abs_le.2 (by simp [ang5]; constructor <;> linarith))⟩
  rcases le_or_gt φ (Real.pi / 5) with h3 | h3
  · exact ⟨0, key _ (abs_le.2 (by simp [ang5]; constructor <;> linarith))⟩
  rcases le_or_gt φ (3 * Real.pi / 5) with h4 | h4
  · exact ⟨1, key _ (abs_le.2 (by simp [ang5]; constructor <;> linarith))⟩
  · exact ⟨2, key _ (abs_le.2 (by simp [ang5]; constructor <;> linarith))⟩

/-- The five rotations of a unit vector by multiples of `72` degrees. -/
def rot5 (s : ℂ) (k : Fin 5) : ℂ := s * ⟨Real.cos (ang5 k), Real.sin (ang5 k)⟩

theorem rot5_zero (s : ℂ) : rot5 s 0 = s := by
  simp only [rot5, ang5, Matrix.cons_val_zero, Real.cos_zero, Real.sin_zero]
  exact mul_one s

theorem rot5_sq {s : ℂ} (hs : s.re ^ 2 + s.im ^ 2 = 1) (k : Fin 5) : (rot5 s k).re ^ 2 + (rot5 s k).im ^ 2 = 1 := by
  simp only [rot5, Complex.mul_re, Complex.mul_im]
  linear_combination (Real.cos (ang5 k) ^ 2 + Real.sin (ang5 k) ^ 2) * hs + Real.sin_sq_add_cos_sq (ang5 k)

theorem exists_rot5 {s β : ℂ} (hs : s.re ^ 2 + s.im ^ 2 = 1) (hβ : β.re ^ 2 + β.im ^ 2 = 1) :
    ∃ k, (1 + √5) / 4 ≤ dt (rot5 s k) β := by
  set z : ℂ := ⟨dt s β, wd s β⟩ with hz
  have hzn : ‖z‖ = 1 := by
    have h1 : ‖s‖ = 1 := norm_eq_one_of_sq hs
    have h2 : ‖β‖ = 1 := norm_eq_one_of_sq hβ
    have := dt_sq_add_wd_sq s β
    rw [h1, h2] at this
    exact norm_eq_one_of_sq (by rw [hz]; simpa using this)
  have hz0 : z ≠ 0 := by rintro h; rw [h] at hzn; simp at hzn
  obtain ⟨k, hk⟩ := exists_cos5 (Complex.neg_pi_lt_arg z) (Complex.arg_le_pi z)
  refine ⟨k, hk.trans (le_of_eq ?_)⟩
  rw [Real.cos_sub, Complex.cos_arg hz0, Complex.sin_arg, hzn, div_one, div_one]
  simp only [hz, dt, wd, rot5, Complex.mul_re, Complex.mul_im]; ring

/-- A cone of angle less than `108` degrees is exposed by one of five equally spaced directions. -/
theorem exists_rot5_neg {s u v : ℂ} (hs : s.re ^ 2 + s.im ^ 2 = 1) (hu : u.re ^ 2 + u.im ^ 2 = 1)
    (hv : v.re ^ 2 + v.im ^ 2 = 1) (huv : -((√5 - 1) / 4) < dt u v) :
    ∃ k, dt (rot5 s k) u < 0 ∧ dt (rot5 s k) v < 0 := by
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h50 := Real.sqrt_nonneg 5
  have h52 : 2 < √5 := by nlinarith
  have h53 : √5 < 3 := by nlinarith
  set N := √(2 + 2 * dt u v) with hN
  have hpos : 0 < 2 + 2 * dt u v := by linarith
  have hN2 : N ^ 2 = 2 + 2 * dt u v := Real.sq_sqrt hpos.le
  have hN0 : 0 < N := Real.sqrt_pos.2 hpos
  let β : ℂ := ⟨-(u.re + v.re) / N, -(u.im + v.im) / N⟩
  have b1 : N * β.re = -(u.re + v.re) := mul_div_cancel₀ _ hN0.ne'
  have b2 : N * β.im = -(u.im + v.im) := mul_div_cancel₀ _ hN0.ne'
  have hβ : β.re ^ 2 + β.im ^ 2 = 1 := by
    have h : N ^ 2 * (β.re ^ 2 + β.im ^ 2) = N ^ 2 * 1 := by
      have : N ^ 2 * (β.re ^ 2 + β.im ^ 2) = (N * β.re) ^ 2 + (N * β.im) ^ 2 := by ring
      rw [this, b1, b2, hN2]; unfold dt; linear_combination hu + hv
    exact mul_left_cancel₀ (by positivity) h
  obtain ⟨k, hk⟩ := exists_rot5 hs hβ
  set e := rot5 s k with he
  have hen : e.re ^ 2 + e.im ^ 2 = 1 := rot5_sq hs k
  have fin : ∀ w : ℂ, w.re ^ 2 + w.im ^ 2 = 1 → N * dt w β = -(1 + dt u v) → dt e w < 0 := by
    intro w hw h1
    have h2 : N * dt w β = -(N ^ 2 / 2) := by rw [h1, hN2]; ring
    have h3 : dt w β = -(N / 2) := by
      refine mul_left_cancel₀ hN0.ne' ?_; rw [h2]; ring
    set C := (1 + √5) / 4 with hC
    have hC0 : 0 < C := by rw [hC]; linarith
    have hC2 : C ^ 2 = (3 + √5) / 8 := by rw [hC]; nlinarith
    have i1 : dt e w = dt e β * dt w β + wd e β * wd w β := by
      unfold dt wd; linear_combination (-(e.re * w.re + e.im * w.im)) * hβ
    have i2 : dt e β ^ 2 + wd e β ^ 2 = 1 := by
      unfold dt wd; linear_combination (β.re ^ 2 + β.im ^ 2) * hen + hβ
    have i3 : dt w β ^ 2 + wd w β ^ 2 = 1 := by
      unfold dt wd; linear_combination (β.re ^ 2 + β.im ^ 2) * hw + hβ
    have i4 : 1 - C ^ 2 < (N / 2) ^ 2 := by rw [div_pow N, hN2, hC2]; linarith
    have i5 : wd w β ^ 2 < C ^ 2 := by rw [h3, neg_sq] at i3; linarith
    have i6 : C ^ 2 ≤ dt e β ^ 2 := pow_le_pow_left₀ hC0.le hk 2
    have i7 : wd e β ^ 2 < (N / 2) ^ 2 := by linarith
    have i8 : |wd e β| < N / 2 := abs_lt_of_sq_lt_sq i7 (by positivity)
    have i9 : |wd w β| < C := abs_lt_of_sq_lt_sq i5 hC0.le
    have i10 : |wd e β * wd w β| < C * (N / 2) := by
      rw [abs_mul, mul_comm C]
      exact mul_lt_mul'' i8 i9 (abs_nonneg _) (abs_nonneg _)
    have i11 : C * (N / 2) ≤ dt e β * (N / 2) := mul_le_mul_of_nonneg_right hk (by positivity)
    rw [i1, h3]
    linarith [(abs_lt.1 i10).2]
  refine ⟨k, fin u hu ?_, fin v hv ?_⟩
  · have : N * dt u β = u.re * (N * β.re) + u.im * (N * β.im) := by unfold dt; ring
    rw [this, b1, b2]; unfold dt; linear_combination (-1 : ℝ) * hu
  · have : N * dt v β = v.re * (N * β.re) + v.im * (N * β.im) := by unfold dt; ring
    rw [this, b1, b2]; unfold dt; linear_combination (-1 : ℝ) * hv

/-- Any five points contain an angle of at least `108` degrees. -/
theorem exists_large_angle {S : Finset ℂ} (hS : 5 ≤ S.card) : ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, y ≠ x ∧ z ≠ x ∧
    dt (dir x y) (dir x z) ≤ -((√5 - 1) / 4) := by
  by_contra hc
  push Not at hc
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h53 : √5 < 3 := by nlinarith [Real.sqrt_nonneg 5]
  have hexp : ∀ x ∈ S, ∃ ν, ExposedAt S x ν := fun x hx => exists_exposing fun y hy z hz h1 h2 => by
    have := hc x hx y hy z hz h1 h2; linarith
  have hne : ∀ x, (S.erase x).Nonempty := fun x => card_pos.1 (by have := pred_card_le_card_erase (s := S) (a := x); omega)
  obtain ⟨y₀, hy₀⟩ : S.Nonempty := card_pos.1 (by omega)
  obtain ⟨ν₀, hν₀⟩ := hexp y₀ hy₀
  obtain ⟨a, ha, -, -, hay, -, -, hside⟩ := exists_extremes hν₀ (hne y₀)
  set s : ℂ := ⟨(dir y₀ a).im, -(dir y₀ a).re⟩ with hs
  have hs1 : s.re ^ 2 + s.im ^ 2 = 1 := by have := dir_sq hay.symm; simp only [hs]; linarith
  have hsd : ∀ w, dist y₀ a * dt s w = -wd (a - y₀) w := by
    intro w
    have h1 := dir_re hay.symm; have h2 := dir_im hay.symm
    simp only [dt, wd, hs, Complex.sub_re, Complex.sub_im]
    rw [← h1, ← h2]; ring
  have hd0 := dist_pos.2 hay.symm
  have hk : ∀ y ∈ S, ∃ k, ExposedAt S y (rot5 s k) := by
    intro y hy
    obtain ⟨ν, hν⟩ := hexp y hy
    obtain ⟨a, ha, b, hb, hay, hby, hall, -⟩ := exists_extremes hν (hne y)
    obtain ⟨k, h1, h2⟩ := exists_rot5_neg hs1 (dir_sq hay.symm) (dir_sq hby.symm) (hc y hy a ha b hb hay hby)
    refine ⟨k, hall _ ?_ ?_⟩
    · rw [dt_dir hay.symm]; exact mul_neg_of_pos_of_neg (dist_pos.2 hay.symm) h1
    · rw [dt_dir hby.symm]; exact mul_neg_of_pos_of_neg (dist_pos.2 hby.symm) h2
  choose! k hk using hk
  have hk0 : ∀ y ∈ S, k y ∈ (univ : Finset (Fin 5)).erase 0 := by
    intro y hy
    refine mem_erase.2 ⟨fun h0 => ?_, mem_univ _⟩
    have h1 := hk y hy
    rw [h0, rot5_zero] at h1
    by_cases hyy : y = y₀
    · have h2 := h1 a ha (by rw [hyy]; exact hay)
      have h3 := hsd (a - y)
      rw [hyy] at h2 h3
      have : wd (a - y₀) (a - y₀) = 0 := by unfold wd; ring
      rw [this] at h3
      have := mul_neg_of_pos_of_neg hd0 h2
      linarith
    · have h2 := h1 y₀ hy₀ (Ne.symm hyy)
      have h3 := hside y hy
      have h4 := hsd (y₀ - y)
      have h5 : wd (a - y₀) (y₀ - y) = -wd (a - y₀) (y - y₀) := by simp [wd]; ring
      have := mul_neg_of_pos_of_neg hd0 h2
      rw [h4, h5] at this; linarith
  obtain ⟨x, hx, y, hy, hxy, he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (show ((univ : Finset (Fin 5)).erase 0).card < S.card by rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]; omega) hk0
  have h1 := hk x hx y hy hxy.symm
  have h2 := hk y hy x hx hxy
  rw [he] at h1
  have : dt (rot5 s (k y)) (y - x) = -dt (rot5 s (k y)) (x - y) := by simp [dt]; ring
  rw [this] at h1; linarith

theorem dist_sq_dir {x y z : ℂ} (hy : y ≠ x) (hz : z ≠ x) :
    dist y z ^ 2 = dist x y ^ 2 + dist x z ^ 2 - 2 * (dist x y * dist x z * dt (dir x y) (dir x z)) := by
  have h1 := dir_re hy.symm; have h2 := dir_im hy.symm
  have h3 := dir_re hz.symm; have h4 := dir_im hz.symm
  have : dist x y * dist x z * dt (dir x y) (dir x z) = (y.re - x.re) * (z.re - x.re) + (y.im - x.im) * (z.im - x.im) := by
    rw [← h1, ← h2, ← h3, ← h4]; unfold dt; ring
  rw [this, dist_sq, dist_sq, dist_sq]; ring

/-- The ratio of the largest to the smallest distance of five points is at least the golden ratio. -/
theorem golden_ratio_le {P : Finset ℂ} (hP : 5 ≤ P.card) {a D : ℝ} (ha : 0 < a) (hlo : ∀ d ∈ distances P, a ≤ d)
    (hhi : ∀ d ∈ distances P, d ≤ D) : (1 + √5) / 2 * a ≤ D := by
  obtain ⟨x, hx, y, hy, z, hz, hyx, hzx, h⟩ := exists_large_angle hP
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h52 : 2 < √5 := by nlinarith [Real.sqrt_nonneg 5]
  have h1 := hlo _ (dist_mem_distances hx hy hyx.symm)
  have h2 := hlo _ (dist_mem_distances hx hz hzx.symm)
  have h3 := dist_sq_dir hyx hzx
  have h4 : a * a ≤ dist x y * dist x z := mul_le_mul h1 h2 ha.le (ha.le.trans h1)
  have h6 : a * a * ((√5 - 1) / 4) ≤ dist x y * dist x z * -dt (dir x y) (dir x z) :=
    mul_le_mul h4 (by linarith) (by linarith) (by positivity)
  have h7 : ((1 + √5) / 2 * a) ^ 2 ≤ dist y z ^ 2 := by
    rw [h3, mul_pow]
    have : ((1 + √5) / 2) ^ 2 = 2 + 2 * ((√5 - 1) / 4) := by nlinarith
    rw [this]; nlinarith [pow_le_pow_left₀ ha.le h1 2, pow_le_pow_left₀ ha.le h2 2]
  have h8 : (1 + √5) / 2 * a ≤ dist y z := (sq_le_sq₀ (by positivity) dist_nonneg).1 h7
  have hyz : y ≠ z := by
    rintro h0; rw [h0, dist_self] at h8
    have : 0 < (1 + √5) / 2 * a := by positivity
    linarith
  exact h8.trans (hhi _ (dist_mem_distances hy hz hyz))

private theorem gram_aux2 {p q m : ℝ} (h : p ^ 2 + q ^ 2 + m ^ 2 - 2 * (p * q * m) = 1) (hp : -(1 / 2) < p)
    (hq : -(1 / 2) < q) (hm : -(1 / 2) < m) (hp' : p ≤ 1 / 2) (hq' : q ≤ 1 / 2) (hm' : m ≤ 1 / 2) : False := by
  have e : (1 - m ^ 2) * (1 - q ^ 2) = (p - q * m) ^ 2 := by linear_combination (-1 : ℝ) * h
  have a1 : m ^ 2 ≤ 1 / 4 := by nlinarith
  have a2 : q ^ 2 ≤ 1 / 4 := by nlinarith
  have a3 : 9 / 16 ≤ (1 - m ^ 2) * (1 - q ^ 2) := by nlinarith
  have b1 : -(1 / 4) < q * m := by
    nlinarith [mul_pos (by linarith : 0 < 1 / 2 + q) (by linarith : 0 < 1 / 2 + m),
      mul_nonneg (by linarith : 0 ≤ 1 / 2 - q) (by linarith : 0 ≤ 1 / 2 - m)]
  have b2 : q * m ≤ 1 / 4 := by nlinarith [sq_nonneg (q - m)]
  have c : |p - q * m| < 3 / 4 := abs_lt.2 ⟨by linarith, by linarith⟩
  have := pow_lt_pow_left₀ c (abs_nonneg _) two_ne_zero
  rw [sq_abs] at this; linarith

/-- If the ratio of the largest to the smallest distance is below `√3`, the smallest distance is rare. -/
theorem min_rare_of_ratio {P : Finset ℂ} {a D : ℝ} (ha : a ∈ distances P) (hlo : ∀ d ∈ distances P, a ≤ d)
    (hhi : ∀ d ∈ distances P, d ≤ D) (hD : D ^ 2 < 3 * a ^ 2) : a ∈ rare P := by
  have ha0 := distances_pos ha
  refine mem_rare.2 ⟨ha, ?_⟩
  rw [card_opairs, mul_comm, ← smul_eq_mul, ← sum_const]
  refine sum_le_sum fun x hx => ?_
  by_contra hlt
  obtain ⟨u, v, w, hu, hv, hw, huv, huw, hvw⟩ := two_lt_card_iff.1 (not_le.1 hlt)
  have key : ∀ y ∈ nbr P a x, ∀ z ∈ nbr P a x, y ≠ z → y ≠ x ∧ -(1 / 2) < dt (dir x y) (dir x z) ∧
      dt (dir x y) (dir x z) ≤ 1 / 2 := by
    intro y hy z hz hyz
    obtain ⟨hyP, hyd⟩ := mem_filter.1 hy; obtain ⟨hzP, hzd⟩ := mem_filter.1 hz
    have hyx : y ≠ x := (dist_pos.1 (by rw [hyd]; exact ha0)).symm
    have hzx : z ≠ x := (dist_pos.1 (by rw [hzd]; exact ha0)).symm
    have h1 := dist_sq_dir hyx hzx
    rw [hyd, hzd] at h1
    have hm := dist_mem_distances hyP hzP hyz
    have h2 := pow_le_pow_left₀ ha0.le (hlo _ hm) 2
    have h3 := pow_le_pow_left₀ dist_nonneg (hhi _ hm) 2
    have ha2 : 0 < a ^ 2 := by positivity
    refine ⟨hyx, ?_, ?_⟩
    · refine lt_of_mul_lt_mul_left ?_ ha2.le; linarith
    · refine le_of_mul_le_mul_left ?_ ha2; linarith
  obtain ⟨k1, k2, k3⟩ := key u hu v hv huv
  obtain ⟨-, k4, k5⟩ := key u hu w hw huw
  obtain ⟨k6, k7, k8⟩ := key v hv w hw hvw
  have k9 := (key w hw u hu huw.symm).1
  exact gram_aux2 (dt_gram (dir_sq k1.symm) (dir_sq k6.symm) (dir_sq k9.symm)) k2 k4 k7 k3 k5 k8

end

end Erdos132RareDistances
