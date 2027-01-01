import Conjectures.PlanarShortWindows.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # The potential kernel: an integral formula

`a(x,y) = (2/π) ∫₀^π (1 - q(t)^|x| cos (y t)) / D(t) dt` with `q + 1/q + 2 cos t = 4`. This file
proves that its discrete Laplacian is the indicator of the origin, and that it is symmetric. -/

open MeasureTheory Set Filter
open scoped Topology Real

namespace PlanarShortWindows

/-- The Euclidean norm of a site. -/
noncomputable def nm (x : Site) : ℝ := √((x.1 : ℝ) ^ 2 + (x.2 : ℝ) ^ 2)

namespace Ker

noncomputable def D (t : ℝ) : ℝ := √((1 - Real.cos t) * (3 - Real.cos t))
noncomputable def q (t : ℝ) : ℝ := 2 - Real.cos t - D t

/-- The integrand. -/
noncomputable def f (n : ℕ) (y : ℤ) (t : ℝ) : ℝ := (1 - q t ^ n * Real.cos (y * t)) / D t

/-- The kernel given by the integral. -/
noncomputable def a (x : Site) : ℝ := 2 / π * ∫ t in (0 : ℝ)..π, f x.1.natAbs x.2 t

lemma D_sq (t : ℝ) : D t ^ 2 = (1 - Real.cos t) * (3 - Real.cos t) :=
  Real.sq_sqrt (mul_nonneg (by linarith [Real.cos_le_one t]) (by linarith [Real.cos_le_one t]))

lemma D_nonneg (t : ℝ) : 0 ≤ D t := Real.sqrt_nonneg _

lemma q_mul (t : ℝ) : q t * (4 - 2 * Real.cos t - q t) = 1 := by
  have := D_sq t; unfold q; nlinarith

lemma one_sub_cos_eq (t : ℝ) : 1 - Real.cos t = 2 * Real.sin (t / 2) ^ 2 := by
  have h := Real.cos_sq (t / 2); rw [show 2 * (t / 2) = t by ring] at h
  have := Real.sin_sq_add_cos_sq (t / 2); linarith

lemma one_sub_cos_ge {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ π) : 2 * (t / π) ^ 2 ≤ 1 - Real.cos t := by
  rw [one_sub_cos_eq]
  have h := Real.mul_le_sin (x := t / 2) (by linarith) (by linarith)
  have e : 2 / π * (t / 2) = t / π := by ring
  rw [e] at h
  have : 0 ≤ t / π := by positivity
  nlinarith

lemma D_ge {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ π) : 2 * t / π ≤ D t := by
  refine Real.le_sqrt_of_sq_le ?_
  have h := one_sub_cos_ge h0 h1
  have h2 := Real.cos_le_one t
  have e : (2 * t / π) ^ 2 = 2 * (2 * (t / π) ^ 2) := by ring
  rw [e]; nlinarith [sq_nonneg (t / π)]

lemma D_pos {t : ℝ} (h0 : 0 < t) (h1 : t ≤ π) : 0 < D t :=
  lt_of_lt_of_le (by positivity) (D_ge h0.le h1)

lemma one_sub_cos_le_D (t : ℝ) : 1 - Real.cos t ≤ D t := by
  refine Real.le_sqrt_of_sq_le ?_
  nlinarith [Real.cos_le_one t]

lemma q_le_one (t : ℝ) : q t ≤ 1 := by unfold q; linarith [one_sub_cos_le_D t]

lemma q_pos (t : ℝ) : 0 < q t := by
  have h := q_mul t
  have h2 : 0 < 4 - 2 * Real.cos t - q t := by
    unfold q; linarith [Real.cos_le_one t, D_nonneg t]
  by_contra h3
  nlinarith

lemma continuous_D : Continuous D := by unfold D; fun_prop
lemma continuous_q : Continuous q := by
  have := continuous_D
  unfold q; fun_prop

lemma one_sub_q_le (t : ℝ) : 1 - q t ≤ D t := by unfold q; linarith [Real.cos_le_one t]

lemma num_nonneg (n : ℕ) (y : ℤ) (t : ℝ) : 0 ≤ 1 - q t ^ n * Real.cos (y * t) := by
  have h1 := pow_le_one₀ (n := n) (q_pos t).le (q_le_one t)
  have h2 := pow_pos (q_pos t) n
  nlinarith [Real.cos_le_one (y * t)]

lemma num_le_two (n : ℕ) (y : ℤ) (t : ℝ) : 1 - q t ^ n * Real.cos (y * t) ≤ 2 := by
  have h1 := pow_le_one₀ (n := n) (q_pos t).le (q_le_one t)
  have h2 := pow_pos (q_pos t) n
  nlinarith [Real.neg_one_le_cos (y * t)]

lemma num_le (n : ℕ) (y : ℤ) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ π) :
    1 - q t ^ n * Real.cos (y * t) ≤ (n + 2 * |(y : ℝ)|) * D t := by
  have hb := one_add_mul_le_pow (a := q t - 1) (by linarith [q_pos t]) n
  rw [show 1 + (q t - 1) = q t by ring] at hb
  have h3 : 1 - q t ^ n ≤ n * D t := by
    have := mul_le_mul_of_nonneg_left (one_sub_q_le t) (Nat.cast_nonneg (α := ℝ) n)
    nlinarith
  have h4 : 1 - Real.cos (y * t) ≤ |(y : ℝ)| * t := by
    rw [one_sub_cos_eq]
    have a1 := Real.abs_sin_le_one (y * t / 2)
    have a2 : |Real.sin (y * t / 2)| ≤ |y * t / 2| := Real.abs_sin_le_abs
    rw [abs_div, abs_mul, abs_of_nonneg h0, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at a2
    rw [← sq_abs]; nlinarith [abs_nonneg (Real.sin (y * t / 2))]
  have h5 : t ≤ 2 * D t := by
    have := D_ge h0 h1
    have h6 : t / 2 ≤ 2 * t / π := by
      rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]; nlinarith [Real.pi_le_four]
    linarith
  have h6 : |(y : ℝ)| * t ≤ |(y : ℝ)| * (2 * D t) := mul_le_mul_of_nonneg_left h5 (abs_nonneg _)
  have h7 := pow_le_one₀ (n := n) (q_pos t).le (q_le_one t)
  nlinarith [pow_pos (q_pos t) n, Real.cos_le_one (y * t)]

lemma f_nonneg (n : ℕ) (y : ℤ) (t : ℝ) : 0 ≤ f n y t := div_nonneg (num_nonneg n y t) (D_nonneg t)

lemma measurable_f (n : ℕ) (y : ℤ) : Measurable (f n y) := by
  have h1 := continuous_D.measurable
  have h2 := continuous_q.measurable
  unfold f
  exact (measurable_const.sub ((h2.pow_const n).mul (by fun_prop))).div h1

lemma f_le (n : ℕ) (y : ℤ) {t : ℝ} (h0 : 0 < t) (h1 : t ≤ π) : f n y t ≤ n + 2 * |(y : ℝ)| := by
  rw [f, div_le_iff₀ (D_pos h0 h1)]; exact num_le n y h0.le h1

lemma intble_f (n : ℕ) (y : ℤ) : IntervalIntegrable (f n y) volume 0 π := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le]
  refine Measure.integrableOn_of_bounded (M := n + 2 * |(y : ℝ)|) (by simp)
    (measurable_f n y).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun t ht => ?_)
  rw [Real.norm_of_nonneg (f_nonneg _ _ _)]
  exact f_le n y ht.1 ht.2

lemma a_nonneg (x : Site) : 0 ≤ a x :=
  mul_nonneg (by positivity) (intervalIntegral.integral_nonneg Real.pi_pos.le fun t _ => f_nonneg _ _ t)

/-- A crude sublinear growth bound. -/
lemma a_le (x : Site) : a x ≤ 8 * √(|(x.1 : ℝ)| + 2 * |(x.2 : ℝ)|) := by
  set K := |(x.1 : ℝ)| + 2 * |(x.2 : ℝ)| with hK
  have hn : ((x.1.natAbs : ℕ) : ℝ) = |(x.1 : ℝ)| := by rw [Nat.cast_natAbs]; simp
  have hK0 : 0 ≤ K := by positivity
  have h : ∀ t ∈ Ioo (0 : ℝ) π, f x.1.natAbs x.2 t ≤ 2 * √K * t ^ (-(1 / 2) : ℝ) := by
    intro t ht
    have hD := D_pos ht.1 ht.2.le
    have h1 := num_le x.1.natAbs x.2 ht.1.le ht.2.le
    rw [hn, ← hK] at h1
    have h2 := num_le_two x.1.natAbs x.2 t
    have h3 := num_nonneg x.1.natAbs x.2 t
    have h5 : t ≤ 2 * D t := by
      have := D_ge ht.1.le ht.2.le
      have h6 : t / 2 ≤ 2 * t / π := by
        rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]; nlinarith [Real.pi_le_four, ht.1]
      linarith
    have e : t ^ (-(1 / 2) : ℝ) = 1 / √t := by
      rw [Real.rpow_neg ht.1.le, ← Real.sqrt_eq_rpow, one_div]
    rw [e, f, mul_one_div, div_le_div_iff₀ hD (Real.sqrt_pos.2 ht.1)]
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt ht.1.le, Real.sq_sqrt hK0]
    set u := 1 - q t ^ x.1.natAbs * Real.cos (x.2 * t)
    calc u ^ 2 * t ≤ (2 * (K * D t)) * (2 * D t) := by
          refine mul_le_mul ?_ h5 ht.1.le (by positivity)
          nlinarith
      _ = 2 ^ 2 * K * D t ^ 2 := by ring
  have hi : IntervalIntegrable (fun t : ℝ => 2 * √K * t ^ (-(1 / 2) : ℝ)) volume 0 π :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul _
  have h2 := intervalIntegral.integral_mono_on_of_le_Ioo Real.pi_pos.le (intble_f _ _) hi h
  rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num))] at h2
  rw [a]
  have e2 : (-(1 / 2) : ℝ) + 1 = 1 / 2 := by norm_num
  rw [e2, Real.zero_rpow (by norm_num), ← Real.sqrt_eq_rpow, sub_zero] at h2
  refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans ?_
  have h3 : 1 ≤ √π := Real.one_le_sqrt.2 (by linarith [Real.two_le_pi])
  have h4 := Real.sq_sqrt Real.pi_pos.le
  have e3 : 2 / π * (2 * √K * (√π / (1 / 2))) = 8 * √K * (√π / π) := by ring
  rw [e3]
  have h5 : √π / π ≤ 1 := by rw [div_le_one Real.pi_pos]; nlinarith
  nlinarith [Real.sqrt_nonneg K]

@[simp] lemma a_neg_fst (x y : ℤ) : a (-x, y) = a (x, y) := by simp [a]
@[simp] lemma a_neg_snd (x y : ℤ) : a (x, -y) = a (x, y) := by simp [a, f]

@[simp] lemma a_zero : a 0 = 0 := by simp [a, f]

/-- The sum of the integrand over the four neighbours. -/
lemma f_lap (x y : ℤ) (t : ℝ) (hD : D t ≠ 0) :
    f (x + 1).natAbs y t + f (x - 1).natAbs y t + f x.natAbs (y + 1) t + f x.natAbs (y - 1) t
      = 4 * f x.natAbs y t + if x = 0 then 2 * Real.cos (y * t) else 0 := by
  have hc : Real.cos ((y + 1 : ℤ) * t) + Real.cos ((y - 1 : ℤ) * t) =
      2 * Real.cos t * Real.cos (y * t) := by
    push_cast
    rw [add_mul, sub_mul, one_mul, Real.cos_add, Real.cos_sub]; ring
  have hq := q_mul t
  unfold f
  generalize Real.cos ((y + 1 : ℤ) * t) = A at hc ⊢
  generalize Real.cos ((y - 1 : ℤ) * t) = B at hc ⊢
  field_simp
  by_cases hx : x = 0
  · subst hx
    simp only [zero_add, zero_sub, Int.natAbs_neg, Int.natAbs_one, pow_one, Int.natAbs_zero,
      pow_zero, one_mul, ite_true]
    have : q t = 2 - Real.cos t - D t := rfl
    rw [this]; linear_combination (-1 : ℝ) * hc
  · rw [ite_eq_right hx]
    have h2 : q t ^ (x + 1).natAbs + q t ^ (x - 1).natAbs =
        (4 - 2 * Real.cos t) * q t ^ x.natAbs := by
      have key : ∀ m : ℕ, q t ^ (m + 2) + q t ^ m = (4 - 2 * Real.cos t) * q t ^ (m + 1) := by
        intro m; rw [pow_add, pow_add]; linear_combination (-(q t ^ m)) * hq
      rcases lt_or_gt_of_ne hx with h | h
      · obtain ⟨m, hm⟩ : ∃ m : ℕ, x = -(m + 1 : ℤ) := ⟨(-x - 1).toNat, by omega⟩
        rw [show (x + 1).natAbs = m by omega, show (x - 1).natAbs = m + 2 by omega,
          show x.natAbs = m + 1 by omega, add_comm]; exact key m
      · obtain ⟨m, hm⟩ : ∃ m : ℕ, x = (m + 1 : ℤ) := ⟨(x - 1).toNat, by omega⟩
        rw [show (x + 1).natAbs = m + 2 by omega, show (x - 1).natAbs = m by omega,
          show x.natAbs = m + 1 by omega]; exact key m
    linear_combination (-(q t ^ x.natAbs)) * hc - Real.cos (y * t) * h2

lemma integral_cos_int (y : ℤ) : ∫ t in (0 : ℝ)..π, Real.cos (y * t) = if y = 0 then π else 0 := by
  by_cases h : y = 0
  · simp [h]
  · have h' : (y : ℝ) ≠ 0 := by exact_mod_cast h
    rw [intervalIntegral.integral_comp_mul_left _ h', integral_cos]
    simp [h, Real.sin_int_mul_pi]

/-- The discrete Laplacian of the kernel. -/
lemma a_lap (x : Site) : avg (fun e => a (x + vec e)) = a x + if x = 0 then 1 else 0 := by
  obtain ⟨x, y⟩ := x
  have hi := intble_f
  have h : (∫ t in (0 : ℝ)..π, f (x + 1).natAbs y t) + (∫ t in (0 : ℝ)..π, f (x - 1).natAbs y t) +
      (∫ t in (0 : ℝ)..π, f x.natAbs (y + 1) t) + (∫ t in (0 : ℝ)..π, f x.natAbs (y - 1) t) =
      4 * (∫ t in (0 : ℝ)..π, f x.natAbs y t) + if x = 0 then 2 * (if y = 0 then π else 0) else 0 := by
    have e : (if x = 0 then 2 * (if y = 0 then π else 0) else 0 : ℝ) =
        ∫ t in (0 : ℝ)..π, if x = 0 then 2 * Real.cos (y * t) else 0 := by
      by_cases hx : x = 0
      · simp only [hx, ite_true]; rw [intervalIntegral.integral_const_mul, integral_cos_int]
      · simp [hx]
    have hi2 : IntervalIntegrable (fun t => if x = 0 then 2 * Real.cos (y * t) else 0) volume 0 π := by
      by_cases hx : x = 0
      · simp only [hx, ite_true]; exact Continuous.intervalIntegrable (by fun_prop) _ _
      · simp [hx]
    rw [e, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add (hi _ _) (hi _ _),
      ← intervalIntegral.integral_add ((hi _ _).add (hi _ _)) (hi _ _),
      ← intervalIntegral.integral_add (((hi _ _).add (hi _ _)).add (hi _ _)) (hi _ _),
      ← intervalIntegral.integral_add ((hi _ _).const_mul _) hi2]
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht => ?_)
    rw [uIoc_of_le Real.pi_pos.le] at ht
    exact f_lap x y t (D_pos ht.1 ht.2).ne'
  have hpi := Real.pi_pos.ne'
  have v1 : vec (0, true) = (1, 0) := rfl
  have v2 : vec (0, false) = (-1, 0) := rfl
  have v3 : vec (1, true) = (0, 1) := rfl
  have v4 : vec (1, false) = (0, -1) := rfl
  rw [avg_eq, v1, v2, v3, v4]
  simp only [a, Prod.mk_add_mk, add_zero, ← sub_eq_add_neg]
  have e0 : ((x, y) : Site) = 0 ↔ x = 0 ∧ y = 0 := Prod.mk_eq_zero
  rw [show ∀ A B C E : ℝ, (2 / π * A + 2 / π * B + 2 / π * C + 2 / π * E) / 4 =
    2 / π * (A + B + C + E) / 4 by intros; ring, h]
  by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> simp [hx, hy, e0] <;> first | ring1 | (field_simp; ring1)

/-- The maximum principle on `|y| ≤ x ≤ N` for a harmonic function. -/
lemma wedge {g : Site → ℝ} (hg : ∀ x : Site, x ≠ 0 → avg (fun e => g (x + vec e)) = g x) {N : ℤ}
    {δ : ℝ} (hδ : 0 ≤ δ) (h0 : ∀ x y : ℤ, |y| = x → g (x, y) = 0)
    (hN : ∀ y : ℤ, |y| ≤ N → g (N, y) ≤ δ * N) {x y : ℤ} (hy : |y| ≤ x) (hx : x ≤ N) :
    g (x, y) ≤ δ * x := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hN0 : 0 ≤ N := (abs_nonneg y).trans (hy.trans hx)
  set η := ε / ((N : ℝ) ^ 2 + 1) with hη
  have hη0 : 0 < η := by positivity
  let G : Site → ℝ := fun p => g p - δ * p.1 + η * (p.1 : ℝ) ^ 2
  let R : Finset Site := (Finset.Icc 0 N ×ˢ Finset.Icc (-N) N).filter fun p => |p.2| ≤ p.1
  have memR : ∀ p : Site, p ∈ R ↔ |p.2| ≤ p.1 ∧ p.1 ≤ N := by
    intro p
    simp only [R, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, abs_le]
    constructor
    · rintro ⟨⟨⟨_, h1⟩, _⟩, h2⟩; exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨⟨by omega, h2⟩, by omega, by omega⟩, h1⟩
  obtain ⟨p, hp, hmax⟩ := R.exists_max_image G ⟨(x, y), (memR _).2 ⟨hy, hx⟩⟩
  have hpR := (memR p).1 hp
  have hbd : ∀ k : ℤ, 0 ≤ k → k ≤ N → η * (k : ℝ) ^ 2 ≤ ε := by
    intro k h1 h2
    have h1' : (0 : ℝ) ≤ k := by exact_mod_cast h1
    have h2' : (k : ℝ) ≤ N := by exact_mod_cast h2
    have e : ε = η * ((N : ℝ) ^ 2 + 1) := by rw [hη]; field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left (by nlinarith) hη0.le
  have hp0 : 0 ≤ p.1 := (abs_nonneg _).trans hpR.1
  have hGp : G p ≤ ε := by
    by_cases h1 : |p.2| = p.1
    · have := h0 p.1 p.2 h1
      have h3 := hbd p.1 hp0 hpR.2
      have h4 : 0 ≤ δ * (p.1 : ℝ) := mul_nonneg hδ (by exact_mod_cast hp0)
      change g (p.1, p.2) - _ + _ ≤ _
      rw [this]; linarith
    by_cases h2 : p.1 = N
    · have := hN p.2 (h2 ▸ hpR.1)
      have h3 := hbd p.1 hp0 hpR.2
      change g (p.1, p.2) - _ + _ ≤ _
      rw [h2] at h3 ⊢; linarith
    exfalso
    have hlt : |p.2| < p.1 := lt_of_le_of_ne hpR.1 h1
    have hlt2 : p.1 < N := lt_of_le_of_ne hpR.2 h2
    have hpne : p ≠ 0 := by rintro rfl; simp at hlt
    have hl := hg p hpne
    have hav := avg_mono (g := fun e => G (p + vec e)) (h := fun _ => G p) fun e => by
      refine hmax _ ((memR _).2 ?_)
      rw [abs_lt] at hlt
      rw [abs_le]
      obtain ⟨i, b⟩ := e
      fin_cases i <;> cases b <;> simp [vec] <;> omega
    rw [avg_const] at hav
    rw [avg_eq] at hav hl
    simp only [G, vec, Prod.fst_add] at hav hl
    norm_num at hav hl
    nlinarith
  have := (hmax (x, y) ((memR _).2 ⟨hy, hx⟩)).trans hGp
  simp only [G] at this
  have : 0 ≤ η * (x : ℝ) ^ 2 := by positivity
  linarith

lemma a_swap_le {x y : ℤ} (hy : |y| ≤ x) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    σ * (a (x, y) - a (y, x)) ≤ 0 := by
  let g : Site → ℝ := fun p => σ * (a p - a (p.2, p.1))
  have hg : ∀ p : Site, p ≠ 0 → avg (fun e => g (p + vec e)) = g p := by
    intro p hp
    have h1 := a_lap p
    have h2 := a_lap (p.2, p.1)
    have hp' : ((p.2, p.1) : Site) ≠ 0 := by
      intro h; rw [Prod.mk_eq_zero] at h; exact hp (Prod.ext h.2 h.1)
    rw [ite_eq_right hp, avg_eq] at h1
    rw [ite_eq_right hp', avg_eq] at h2
    rw [avg_eq]
    simp only [g]
    simp only [vec] at h1 h2 ⊢
    norm_num at h1 h2 ⊢
    linear_combination σ * h1 - σ * h2
  have hlim : Tendsto (fun N : ℕ => (16 * √3 / √(N : ℝ)) * x) atTop (𝓝 (0 * x)) :=
    ((tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))).mul_const _
  rw [zero_mul] at hlim
  refine ge_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop (x.toNat + 1)] with N hN
  have hN1 : x ≤ N := by omega
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  refine wedge (g := g) hg (N := N) (by positivity) ?_ ?_ hy hN1
  · intro u v huv
    rcases abs_choice v with h | h <;> rw [h] at huv <;> subst huv <;> simp [g]
  · intro v hv
    have hv' : |(v : ℝ)| ≤ N := by exact_mod_cast hv
    have b : ∀ p : Site, |(p.1 : ℝ)| ≤ N → |(p.2 : ℝ)| ≤ N → a p ≤ 8 * √3 * √N := by
      intro p h1 h2
      refine (a_le p).trans ?_
      rw [mul_assoc, ← Real.sqrt_mul (by norm_num)]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (by norm_num)
    have b1 := b (N, v) (by simp) hv'
    have b2 := b (v, N) hv' (by simp)
    have n1 := a_nonneg ((N : ℤ), v)
    have n2 := a_nonneg (v, (N : ℤ))
    have e : 16 * √3 / √(N : ℝ) * ((N : ℤ) : ℝ) = 16 * √3 * √N := by
      have := Real.mul_self_sqrt hN0.le
      have h0 := (Real.sqrt_pos.2 hN0).ne'
      push_cast
      field_simp
      linear_combination -this
    rw [e]
    simp only [g]
    have n3 : 0 ≤ 8 * √3 * √(N : ℝ) := by positivity
    rcases hσ with rfl | rfl <;> linarith

lemma a_swap (x y : ℤ) : a (x, y) = a (y, x) := by
  have key : ∀ x y : ℤ, |y| ≤ x → a (x, y) = a (y, x) := by
    intro x y h
    have h1 := a_swap_le h 1 (Or.inl rfl)
    have h2 := a_swap_le h (-1) (Or.inr rfl)
    linarith
  rcases le_total |y| |x| with h | h
  · rcases abs_choice x with h1 | h1 <;> rw [h1] at h
    · exact key _ _ h
    · have := key _ _ h; simpa using this
  · rcases abs_choice y with h1 | h1 <;> rw [h1] at h
    · exact (key _ _ h).symm
    · have := key _ _ h; simpa using this.symm

end Ker
end PlanarShortWindows
