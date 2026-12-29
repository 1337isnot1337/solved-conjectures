import Conjectures.Erdos954RosenSequence.Growth
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Tactic.LinearCombination

/-!
# The weighted lower bound for the earlier terms

`J s` is the sum of `√s - √a` over the positive terms `a ≤ s`. Integrating the pair count gives a
lower bound for `J s` from an upper bound `A t ≤ β √t` for `t ≤ s`; see `J_lower`. The factor
`β = 2` is the elementary bound. The proof of the theorem uses `β = 193 / 100`.
-/

namespace Erdos954RosenSequence

open Finset MeasureTheory intervalIntegral

/-- The weighted sum of the earlier terms. -/
noncomputable def J (s : ℝ) : ℝ := ∑ x ∈ T ⌊s⌋₊, (√s - √x)

/-! ### Integrals of step functions -/

/-- Cutting a function off before `p`. -/
theorem integral_cut {f : ℝ → ℝ} {p s : ℝ} (hp : 0 ≤ p) (hs : p ≤ s)
    (hf : IntervalIntegrable f volume 0 s) :
    IntervalIntegrable (fun t => if p ≤ t then f t else 0) volume 0 s ∧
      ∫ t in 0..s, (if p ≤ t then f t else 0) = ∫ t in p..s, f t := by
  have h1 : IntervalIntegrable f volume p s :=
    hf.mono_set (by rw [Set.uIcc_of_le hs, Set.uIcc_of_le (hp.trans hs)]
                    exact Set.Icc_subset_Icc_left hp)
  have e1 : ∀ᵐ t ∂volume, t ∈ Set.uIoc 0 p → (0 : ℝ) = if p ≤ t then f t else 0 := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton p)] with t ht h
    rw [Set.uIoc_of_le hp] at h
    rw [ite_eq_right]
    exact not_le.mpr (lt_of_le_of_ne h.2 ht)
  have e2 : ∀ t ∈ Set.uIoc p s, f t = if p ≤ t then f t else 0 := fun t h => by
    rw [Set.uIoc_of_le hs] at h
    rw [ite_eq_left h.1.le]
  have i1 : IntervalIntegrable (fun t => if p ≤ t then f t else 0) volume 0 p :=
    (intervalIntegrable_const (c := (0 : ℝ))).congr_ae
      ((ae_restrict_iff' measurableSet_uIoc).mpr e1)
  have i2 : IntervalIntegrable (fun t => if p ≤ t then f t else 0) volume p s :=
    h1.congr e2
  refine ⟨i1.trans i2, ?_⟩
  rw [← integral_add_adjacent_intervals i1 i2, ← integral_congr_ae e1,
    ← integral_congr_ae (Filter.Eventually.of_forall e2)]
  simp

/-- The integral of the indicator of `[x, s - y]`. -/
theorem integral_window {x y s : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : 0 ≤ s) :
    IntervalIntegrable (fun t => if x ≤ t ∧ y ≤ s - t then (1 : ℝ) else 0) volume 0 s ∧
      ∫ t in 0..s, (if x ≤ t ∧ y ≤ s - t then (1 : ℝ) else 0) = max 0 (s - x - y) := by
  have hm : MeasurableSet {t : ℝ | x ≤ t ∧ y ≤ s - t} :=
    (measurableSet_le measurable_const measurable_id).inter
      (measurableSet_le measurable_const (measurable_const.sub measurable_id))
  have e : (fun t => if x ≤ t ∧ y ≤ s - t then (1 : ℝ) else 0) =
      (Set.Icc x (s - y)).indicator 1 := by
    ext t
    simp only [Set.indicator_apply, Set.mem_Icc, Pi.one_apply]
    congr 1
    exact propext ⟨fun h => ⟨h.1, by linarith [h.2]⟩, fun h => ⟨h.1, by linarith [h.2]⟩⟩
  rw [e]
  constructor
  · have h : IntervalIntegrable (1 : ℝ → ℝ) volume 0 s := intervalIntegrable_const (c := (1 : ℝ))
    exact ⟨h.1.indicator measurableSet_Icc, h.2.indicator measurableSet_Icc⟩
  · rw [integral_of_le hs, ← integral_Icc_eq_integral_Ioc, setIntegral_indicator measurableSet_Icc,
      Set.inter_eq_right.mpr (Set.Icc_subset_Icc hx (by linarith))]
    simp only [Pi.one_apply, MeasureTheory.integral_const, smul_eq_mul, mul_one,
      measureReal_restrict_apply_univ,
      Real.volume_real_Icc]
    rw [max_comm]; congr 1; ring

theorem integrable_sum {ι : Type*} {S : Finset ι} {f : ι → ℝ → ℝ} {s : ℝ}
    (h : ∀ i ∈ S, IntervalIntegrable (f i) volume 0 s) :
    IntervalIntegrable (fun t => ∑ i ∈ S, f i t) volume 0 s := by
  have := IntervalIntegrable.sum S h
  convert this using 1
  ext t; rw [Finset.sum_apply]

theorem A_eq_sum {s t : ℝ} (h : t ≤ s) :
    (A ⌊t⌋₊ : ℝ) = ∑ x ∈ T ⌊s⌋₊, if (x : ℝ) ≤ t then 1 else 0 := by
  rw [A, ← T_filter (Nat.floor_le_floor h), card_filter]
  push_cast
  refine sum_congr rfl fun x hx => ?_
  have := (T_bounds hx).1
  simp only [Nat.le_floor_iff' (show x ≠ 0 by omega)]

theorem A_mul_eq_sum {s t : ℝ} (h0 : 0 ≤ t) (h : t ≤ s) :
    (A ⌊t⌋₊ : ℝ) * A ⌊s - t⌋₊ = ∑ x ∈ T ⌊s⌋₊, ∑ y ∈ T ⌊s⌋₊,
      if (x : ℝ) ≤ t ∧ (y : ℝ) ≤ s - t then 1 else 0 := by
  rw [A_eq_sum h, A_eq_sum (show s - t ≤ s by linarith), sum_mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  split_ifs <;> simp_all

theorem O_eq_sum {s t : ℝ} (h0 : 0 ≤ t) (h : t ≤ s) :
    (O ⌊t⌋₊ : ℝ) = ∑ x ∈ T ⌊s⌋₊, ∑ y ∈ T ⌊s⌋₊,
      if ((x : ℝ) + y) ≤ t ∧ (0 : ℝ) ≤ s - t then 1 else 0 := by
  have e : O ⌊t⌋₊ = #{p ∈ T ⌊s⌋₊ ×ˢ T ⌊s⌋₊ | p.1 + p.2 ≤ ⌊t⌋₊} := by
    rw [O]
    congr 1
    ext ⟨x, y⟩
    simp only [mem_filter, mem_product, ← T_filter (Nat.floor_le_floor h)]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1.1, h2.1⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨⟨h1, by omega⟩, ⟨h2, by omega⟩⟩, h3⟩
  rw [e, card_filter, sum_product]
  push_cast
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  have h2 : 0 ≤ s - t := by linarith
  simp only [h2, and_true]
  congr 1
  rw [Nat.le_floor_iff h0]; push_cast; rfl

/-- Convolving the counting function with itself gives the integral of the ordered pair count. -/
theorem integral_A_mul {s : ℝ} (hs : 0 ≤ s) :
    IntervalIntegrable (fun t => (A ⌊t⌋₊ : ℝ) * A ⌊s - t⌋₊) volume 0 s ∧
    IntervalIntegrable (fun t => (O ⌊t⌋₊ : ℝ)) volume 0 s ∧
    ∫ t in 0..s, (A ⌊t⌋₊ : ℝ) * A ⌊s - t⌋₊ = ∫ t in 0..s, (O ⌊t⌋₊ : ℝ) := by
  have e1 : Set.EqOn (fun t => ∑ x ∈ T ⌊s⌋₊, ∑ y ∈ T ⌊s⌋₊,
      if (x : ℝ) ≤ t ∧ (y : ℝ) ≤ s - t then (1 : ℝ) else 0)
      (fun t => (A ⌊t⌋₊ : ℝ) * A ⌊s - t⌋₊) (Set.uIcc 0 s) := fun t ht => by
    rw [Set.uIcc_of_le hs] at ht; exact (A_mul_eq_sum ht.1 ht.2).symm
  have e2 : Set.EqOn (fun t => ∑ x ∈ T ⌊s⌋₊, ∑ y ∈ T ⌊s⌋₊,
      if ((x : ℝ) + y) ≤ t ∧ (0 : ℝ) ≤ s - t then (1 : ℝ) else 0)
      (fun t => (O ⌊t⌋₊ : ℝ)) (Set.uIcc 0 s) := fun t ht => by
    rw [Set.uIcc_of_le hs] at ht; exact (O_eq_sum ht.1 ht.2).symm
  have i1 := fun x y : ℕ => integral_window (Nat.cast_nonneg (α := ℝ) x) (Nat.cast_nonneg y) hs
  have i2 := fun x y : ℕ => integral_window (x := (x : ℝ) + y) (by positivity) le_rfl hs
  have j1 : ∀ x : ℕ, IntervalIntegrable (fun t => ∑ y ∈ T ⌊s⌋₊,
      if (x : ℝ) ≤ t ∧ (y : ℝ) ≤ s - t then (1 : ℝ) else 0) volume 0 s := fun x => by
    exact integrable_sum fun y _ => (i1 x y).1
  have j2 : ∀ x : ℕ, IntervalIntegrable (fun t => ∑ y ∈ T ⌊s⌋₊,
      if ((x : ℝ) + y) ≤ t ∧ (0 : ℝ) ≤ s - t then (1 : ℝ) else 0) volume 0 s := fun x => by
    exact integrable_sum fun y _ => (i2 x y).1
  refine ⟨?_, ?_, ?_⟩
  · refine IntervalIntegrable.congr (fun t ht => e1 (Set.uIoc_subset_uIcc ht)) ?_
    exact integrable_sum fun x _ => j1 x
  · refine IntervalIntegrable.congr (fun t ht => e2 (Set.uIoc_subset_uIcc ht)) ?_
    exact integrable_sum fun x _ => j2 x
  · rw [← integral_congr e1, ← integral_congr e2,
      integral_finsetSum fun x _ => j1 x, integral_finsetSum fun x _ => j2 x]
    refine sum_congr rfl fun x _ => ?_
    rw [integral_finsetSum fun y _ => (i1 x y).1, integral_finsetSum fun y _ => (i2 x y).1]
    refine sum_congr rfl fun y _ => ?_
    rw [(i1 x y).2, (i2 x y).2]
    congr 1; ring

theorem integrable_inv_sqrt (s : ℝ) :
    IntervalIntegrable (fun t : ℝ => t ^ (-(1 / 2) : ℝ)) volume 0 s :=
  intervalIntegrable_rpow' (by norm_num)

theorem integral_inv_sqrt {p s : ℝ} : ∫ t in p..s, t ^ (-(1 / 2) : ℝ) = 2 * (√s - √p) := by
  rw [integral_rpow (Or.inl (by norm_num)), show (-(1 / 2) + 1 : ℝ) = 1 / 2 by norm_num,
    ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  ring

/-- `2 J s = ∫ A(t) / √t` over `[0, s]`. -/
theorem integral_A_div {s : ℝ} (hs : 0 ≤ s) :
    IntervalIntegrable (fun t => (A ⌊t⌋₊ : ℝ) * t ^ (-(1 / 2) : ℝ)) volume 0 s ∧
      ∫ t in 0..s, (A ⌊t⌋₊ : ℝ) * t ^ (-(1 / 2) : ℝ) = 2 * J s := by
  have e : Set.EqOn (fun t => ∑ x ∈ T ⌊s⌋₊, if (x : ℝ) ≤ t then t ^ (-(1 / 2) : ℝ) else 0)
      (fun t => (A ⌊t⌋₊ : ℝ) * t ^ (-(1 / 2) : ℝ)) (Set.uIcc 0 s) := fun t ht => by
    rw [Set.uIcc_of_le hs] at ht
    simp only [A_eq_sum ht.2, sum_mul, ite_mul, one_mul, zero_mul]
  have i := fun x (hx : x ∈ T ⌊s⌋₊) => integral_cut (Nat.cast_nonneg (α := ℝ) x)
    ((Nat.le_floor_iff hs).mp (T_bounds hx).2) (integrable_inv_sqrt s)
  constructor
  · refine IntervalIntegrable.congr (fun t ht => e (Set.uIoc_subset_uIcc ht)) ?_
    exact integrable_sum fun x hx => (i x hx).1
  · rw [← integral_congr e, integral_finsetSum fun x hx => (i x hx).1, J, mul_sum]
    refine sum_congr rfl fun x hx => ?_
    rw [(i x hx).2, integral_inv_sqrt]

theorem integral_semicircle {s : ℝ} (hs : 0 < s) :
    ∫ t in 0..s, √(t * (s - t)) = Real.pi * s ^ 2 / 8 := by
  have h := integral_comp_mul_add (f := fun t => √(t * (s - t))) (a := -1) (b := 1)
    (show s / 2 ≠ 0 by positivity) (s / 2)
  rw [show s / 2 * -1 + s / 2 = 0 by ring, show s / 2 * 1 + s / 2 = s by ring] at h
  have e : ∀ x : ℝ, √((s / 2 * x + s / 2) * (s - (s / 2 * x + s / 2))) =
      s / 2 * √(1 - x ^ 2) := fun x => by
    rw [show (s / 2 * x + s / 2) * (s - (s / 2 * x + s / 2)) = (s / 2) ^ 2 * (1 - x ^ 2) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  simp only [e, intervalIntegral.integral_const_mul, integral_sqrt_one_sub_sq, smul_eq_mul] at h
  field_simp at h ⊢
  linarith

theorem integral_sqrt' {s : ℝ} (hs : 0 ≤ s) : ∫ t in 0..s, √t = 2 / 3 * (s * √s) := by
  simp only [Real.sqrt_eq_rpow]
  rw [integral_rpow (Or.inl (by norm_num))]
  rcases hs.eq_or_lt with rfl | hs
  · norm_num
  · rw [Real.zero_rpow (by norm_num), Real.rpow_add hs, Real.rpow_one]; ring

/-! ### The comparison -/

/-- The product bound on the square `[√2, β]²`, applied to `a / √t` and `b / √(s - t)`. -/
theorem mul_le_aux {a b p q P Q c β s : ℝ} (hP : 0 < P) (hQ : 0 < Q) (hp : p * P = 1)
    (hq : q * Q = 1) (hc : c ^ 2 = 2) (hc0 : 0 < c) (hβ : c ≤ β)
    (ha : a ≤ β * P) (hb : b ≤ β * Q) (ha' : c * P - 3 / 2 ≤ a) (hb' : c * Q - 3 / 2 ≤ b)
    (a0 : 0 ≤ a) (b0 : 0 ≤ b) (hs : P * Q ≤ s / 2) :
    a * b ≤ 2 * (P * Q) + (c + β) / 2 * (s / 2) *
      ((a * p - c + 3 / 2 * p) + (b * q - c + 3 / 2 * q)) := by
  have p0 : 0 < p := by
    by_contra h; nlinarith [mul_nonneg (neg_nonneg.mpr (not_lt.mp h)) hP.le]
  have q0 : 0 < q := by
    by_contra h; nlinarith [mul_nonneg (neg_nonneg.mpr (not_lt.mp h)) hQ.le]
  have ea : a = a * p * P := by linear_combination -a * hp
  have eb : b = b * q * Q := by linear_combination -b * hq
  set u := a * p
  set v := b * q
  have hu : u ≤ β := by
    have := mul_le_mul_of_nonneg_right ha p0.le
    calc u ≤ β * P * p := this
      _ = β := by linear_combination β * hp
  have hv : v ≤ β := by
    have := mul_le_mul_of_nonneg_right hb q0.le
    calc v ≤ β * Q * q := this
      _ = β := by linear_combination β * hq
  have hu' : 0 ≤ u - c + 3 / 2 * p := by
    have := mul_le_mul_of_nonneg_right ha' p0.le
    have e : (c * P - 3 / 2) * p = c - 3 / 2 * p := by linear_combination c * hp
    rw [e] at this; linarith
  have hv' : 0 ≤ v - c + 3 / 2 * q := by
    have := mul_le_mul_of_nonneg_right hb' q0.le
    have e : (c * Q - 3 / 2) * q = c - 3 / 2 * q := by linear_combination c * hq
    rw [e] at this; linarith
  have u0 : 0 ≤ u := by positivity
  have v0 : 0 ≤ v := by positivity
  set X := max u c - c
  set Y := max v c - c
  have X0 : 0 ≤ X := sub_nonneg.mpr (le_max_right _ _)
  have Y0 : 0 ≤ Y := sub_nonneg.mpr (le_max_right _ _)
  have X1 : X ≤ β - c := sub_le_sub_right (max_le hu hβ) _
  have Y1 : Y ≤ β - c := sub_le_sub_right (max_le hv hβ) _
  have X2 : X ≤ u - c + 3 / 2 * p := by
    have : max u c ≤ u + 3 / 2 * p := max_le (by linarith) (by linarith)
    linarith
  have Y2 : Y ≤ v - c + 3 / 2 * q := by
    have : max v c ≤ v + 3 / 2 * q := max_le (by linarith) (by linarith)
    linarith
  have huv : u * v ≤ (X + c) * (Y + c) :=
    mul_le_mul (by linarith [le_max_left u c]) (by linarith [le_max_left v c]) v0 (by linarith)
  have h1 : (X + c) * (Y + c) ≤ 2 + (c + β) / 2 * (X + Y) := by
    nlinarith [mul_nonneg X0 (sub_nonneg.mpr Y1), mul_nonneg Y0 (sub_nonneg.mpr X1)]
  have PQ : 0 < P * Q := mul_pos hP hQ
  have k0 : 0 ≤ (c + β) / 2 := by linarith
  calc a * b = u * v * (P * Q) := by rw [ea, eb]; ring
    _ ≤ (2 + (c + β) / 2 * (X + Y)) * (P * Q) :=
        mul_le_mul_of_nonneg_right (huv.trans h1) PQ.le
    _ = 2 * (P * Q) + (c + β) / 2 * (X + Y) * (P * Q) := by ring
    _ ≤ 2 * (P * Q) + (c + β) / 2 * (X + Y) * (s / 2) := by
        gcongr
    _ ≤ 2 * (P * Q) + (c + β) / 2 * ((u - c + 3 / 2 * p) + (v - c + 3 / 2 * q)) * (s / 2) := by
        have : 0 ≤ s / 2 := PQ.le.trans hs
        gcongr
    _ = _ := by ring

/-- The upper bound for the convolution. -/
theorem integral_A_mul_le {s β : ℝ} (hs : 0 < s) (hβ : √2 ≤ β)
    (hA : ∀ t : ℝ, 0 ≤ t → t ≤ s → (A ⌊t⌋₊ : ℝ) ≤ β * √t) :
    ∫ t in 0..s, (A ⌊t⌋₊ : ℝ) * A ⌊s - t⌋₊ ≤
      Real.pi * s ^ 2 / 4 + (√2 + β) * s * (J s - √2 / 2 * s + 3 / 2 * √s) := by
  let g : ℝ → ℝ := fun t =>
    (A ⌊t⌋₊ : ℝ) * t ^ (-(1 / 2) : ℝ) - √2 + 3 / 2 * t ^ (-(1 / 2) : ℝ)
  have i0 : IntervalIntegrable (fun t => (A ⌊t⌋₊ : ℝ) * t ^ (-(1 / 2) : ℝ) - √2) volume 0 s :=
    (integral_A_div hs.le).1.sub intervalIntegrable_const
  have i1 : IntervalIntegrable (fun t : ℝ => 3 / 2 * t ^ (-(1 / 2) : ℝ)) volume 0 s :=
    (integrable_inv_sqrt s).const_mul _
  have ig : IntervalIntegrable g volume 0 s := i0.add i1
  have eg : ∫ t in 0..s, g t = 2 * J s - √2 * s + 3 * √s := by
    simp only [g]
    rw [integral_add i0 i1, integral_sub (integral_A_div hs.le).1 intervalIntegrable_const,
      (integral_A_div hs.le).2, intervalIntegral.integral_const_mul, integral_inv_sqrt,
      intervalIntegral.integral_const]
    simp only [Real.sqrt_zero, smul_eq_mul]
    ring
  have ig' : IntervalIntegrable (fun t => g (s - t)) volume 0 s := by
    have := ig.comp_sub_left s
    rw [sub_zero, sub_self] at this
    exact this.symm
  have eg' : ∫ t in 0..s, g (s - t) = 2 * J s - √2 * s + 3 * √s := by
    rw [integral_comp_sub_left g s, sub_zero, sub_self, eg]
  have ic : IntervalIntegrable (fun t : ℝ => 2 * √(t * (s - t))) volume 0 s :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have ir : IntervalIntegrable (fun t => (√2 + β) / 2 * (s / 2) * (g t + g (s - t))) volume 0 s :=
    (ig.add ig').const_mul _
  have key : ∫ t in 0..s, (A ⌊t⌋₊ : ℝ) * A ⌊s - t⌋₊ ≤
      ∫ t in 0..s, (2 * √(t * (s - t)) + (√2 + β) / 2 * (s / 2) * (g t + g (s - t))) := by
    refine integral_mono_on_of_le_Ioo hs.le (integral_A_mul hs.le).1 (ic.add ir) fun t ht => ?_
    have t0 : 0 < t := ht.1
    have t1 : 0 < s - t := sub_pos.mpr ht.2
    have inv : ∀ x : ℝ, 0 < x → x ^ (-(1 / 2) : ℝ) * √x = 1 := fun x hx => by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx]; norm_num
    have lo : ∀ x : ℝ, √2 * √x - 3 / 2 ≤ A ⌊x⌋₊ := fun x => by
      have := sqrt_le_A x
      rwa [Real.sqrt_mul (by norm_num)] at this
    rw [Real.sqrt_mul t0.le]
    refine mul_le_aux (Real.sqrt_pos.mpr t0) (Real.sqrt_pos.mpr t1) (inv t t0) (inv _ t1)
      (Real.sq_sqrt (by norm_num)) (by positivity) hβ (hA t t0.le ht.2.le)
      (hA _ t1.le (by linarith)) (lo t) (lo _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) ?_
    nlinarith [sq_nonneg (√t - √(s - t)), Real.sq_sqrt t0.le, Real.sq_sqrt t1.le]
  refine key.trans (le_of_eq ?_)
  rw [integral_add ic ir, intervalIntegral.integral_const_mul, integral_semicircle hs,
    intervalIntegral.integral_const_mul, integral_add ig ig', eg, eg']
  ring

/-- The lower bound for the integral of the ordered pair count. -/
theorem le_integral_O {s : ℝ} (hs : 0 ≤ s) :
    s ^ 2 - 2 * s - 2 * (4 + √2) / 3 * (s * √s) ≤ ∫ t in 0..s, (O ⌊t⌋₊ : ℝ) := by
  have i1 : IntervalIntegrable (fun t : ℝ => 2 * t - 2) volume 0 s :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have i2 : IntervalIntegrable (fun t : ℝ => (4 + √2) * √t) volume 0 s :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have e : ∫ t in 0..s, (2 * t - 2 - (4 + √2) * √t) =
      s ^ 2 - 2 * s - 2 * (4 + √2) / 3 * (s * √s) := by
    rw [integral_sub i1 i2, integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      intervalIntegrable_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_id, integral_sqrt' hs,
      intervalIntegral.integral_const]
    simp only [smul_eq_mul]; ring
  rw [← e]
  refine integral_mono_on hs (i1.sub i2) (integral_A_mul hs).2.1 fun t ht => ?_
  have h1 := two_mul_R_eq ⌊t⌋₊
  have h2 := le_R ⌊t⌋₊
  have h3 : ((2 * ⌊t⌋₊ : ℕ) : ℝ) ≤ (O ⌊t⌋₊ + A (⌊t⌋₊ / 2) + 2 * A ⌊t⌋₊ : ℕ) := by
    exact_mod_cast (by omega)
  push_cast at h3
  have h4 := Nat.lt_floor_add_one t
  have h5 := A_le_two_sqrt ht.1
  have h6 := A_le_two_sqrt (show 0 ≤ t / 2 by linarith [ht.1])
  rw [Nat.floor_div_ofNat] at h6
  have h7 : 2 * √(t / 2) = √2 * √t := by
    rw [Real.sqrt_div ht.1]
    have : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)
    field_simp
    linear_combination -√t * this
  rw [h7] at h6
  linarith

/-- The weighted lower bound with a general constant `β`. -/
theorem J_lower {s β : ℝ} (hs : 0 < s) (hβ : √2 ≤ β)
    (hA : ∀ t : ℝ, 0 ≤ t → t ≤ s → (A ⌊t⌋₊ : ℝ) ≤ β * √t) :
    (1 - Real.pi / 4) * s ^ 2 - 2 * s - 2 * (4 + √2) / 3 * (s * √s) ≤
      (√2 + β) * s * (J s - √2 / 2 * s + 3 / 2 * √s) := by
  have h1 := integral_A_mul_le hs hβ hA
  have h2 := le_integral_O hs.le
  rw [← (integral_A_mul hs.le).2.2] at h2
  linarith

end Erdos954RosenSequence
