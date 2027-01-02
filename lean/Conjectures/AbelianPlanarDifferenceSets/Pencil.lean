import Conjectures.AbelianPlanarDifferenceSets.Cubic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Four lines through a point

Let `v n = g h P₀ P₁ P₂ P₃` with pairwise coprime factors and `v (m i) = g h P_i`, where each
`m i` has an orientation relative to `n`. The product of the four oriented factors divided by
`n - ω` is a unit times a cube, and its coefficient of `ω` is small when the `P_i` are large. This
contradicts the cubic computation.
-/

namespace AbelianPlanarDifferenceSets

open QuadraticAlgebra

namespace Eis

/-- Division with a remainder of smaller norm. -/
theorem exists_quotient (a : Eis) {b : Eis} (hb : 0 < nrm b) : ∃ q, nrm (a - q * b) < nrm b := by
  have round : ∀ x : ℤ, ∃ q, 2 * |x - q * nrm b| ≤ nrm b := by
    intro x
    refine ⟨(2 * x + nrm b) / (2 * nrm b), ?_⟩
    have h1 := Int.emod_add_mul_ediv (2 * x + nrm b) (2 * nrm b)
    have h2 := Int.emod_nonneg (2 * x + nrm b) (by linarith : 2 * nrm b ≠ 0)
    have h3 := Int.emod_lt_of_pos (2 * x + nrm b) (by linarith : 0 < 2 * nrm b)
    have h4 : |x - (2 * x + nrm b) / (2 * nrm b) * nrm b| * 2 =
        |2 * (x - (2 * x + nrm b) / (2 * nrm b) * nrm b)| := by
      rw [abs_mul]; norm_num; ring
    rw [mul_comm 2 |_|, h4, abs_le]
    constructor <;> nlinarith
  obtain ⟨p, hp⟩ := round (a * conj b).re
  obtain ⟨q, hq⟩ := round (a * conj b).im
  refine ⟨⟨p, q⟩, ?_⟩
  have h1 : (a - ⟨p, q⟩ * b) * conj b =
      ⟨(a * conj b).re - p * nrm b, (a * conj b).im - q * nrm b⟩ := by
    rw [sub_mul, mul_assoc, mul_conj]
    ext <;> simp
  have h2 := congrArg nrm h1
  rw [nrm_mul, nrm_conj] at h2
  set x := (a * conj b).re - p * nrm b
  set y := (a * conj b).im - q * nrm b
  have h3 : nrm ⟨x, y⟩ = x ^ 2 - x * y + y ^ 2 := rfl
  rw [h3] at h2
  have hx := sq_abs x
  have hy := sq_abs y
  have hxy : -(x * y) ≤ |x| * |y| := by rw [← abs_mul]; exact neg_le_abs _
  have h4 : 4 * (x ^ 2 - x * y + y ^ 2) ≤ 3 * nrm b ^ 2 := by
    have a1 : (2 * |x|) * (2 * |x|) ≤ nrm b * nrm b :=
      mul_le_mul hp hp (by positivity) hb.le
    have a2 : (2 * |y|) * (2 * |y|) ≤ nrm b * nrm b :=
      mul_le_mul hq hq (by positivity) hb.le
    have a3 : (2 * |x|) * (2 * |y|) ≤ nrm b * nrm b :=
      mul_le_mul hp hq (by positivity) hb.le
    nlinarith
  have h5 : 0 < nrm b ^ 2 := by positivity
  by_contra hcon
  have h6 : nrm b * nrm b ≤ nrm (a - ⟨p, q⟩ * b) * nrm b :=
    mul_le_mul_of_nonneg_right (not_lt.1 hcon) hb.le
  nlinarith

theorem eq_zero_of_nrm {z : Eis} (h : nrm z = 0) : z = 0 := by
  have h4 := four_nrm z
  rw [h] at h4
  have h1 : z.im = 0 := by nlinarith [sq_nonneg (2 * z.re - z.im), sq_nonneg z.im]
  have h2 : z.re = 0 := by rw [h1] at h4; nlinarith [sq_nonneg z.re]
  ext
  · simpa using h2
  · simpa using h1

/-- A greatest common divisor with a Bezout identity. -/
theorem exists_gcd (a b : Eis) : ∃ d x y : Eis, d ∣ a ∧ d ∣ b ∧ d = a * x + b * y := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, nrm b = N := ⟨_, (Int.toNat_of_nonneg (nrm_nonneg b)).symm⟩
  induction N using Nat.strong_induction_on generalizing a b with
  | _ N ih =>
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · have hb : b = 0 := eq_zero_of_nrm (by rw [hN, h0]; rfl)
      exact ⟨a, 1, 0, dvd_rfl, hb ▸ dvd_zero a, by ring⟩
    · obtain ⟨q, hq⟩ := exists_quotient a (b := b) (by rw [hN]; exact_mod_cast h0)
      obtain ⟨M, hM⟩ : ∃ M : ℕ, nrm (a - q * b) = M :=
        ⟨_, (Int.toNat_of_nonneg (nrm_nonneg _)).symm⟩
      rw [hM, hN] at hq
      obtain ⟨d, x, y, h1, h2, h3⟩ := ih M (by exact_mod_cast hq) b (a - q * b) hM
      refine ⟨d, y, x - q * y, ?_, h1, by rw [h3]; ring⟩
      have := dvd_add h2 (h1.mul_left q)
      rwa [sub_add_cancel] at this

theorem nrm_dvd {a b : Eis} (h : a ∣ b) : nrm a ∣ nrm b := by
  obtain ⟨c, rfl⟩ := h
  exact ⟨nrm c, nrm_mul a c⟩

theorem isCoprime_of_nrm {a b : Eis} (h : IsCoprime (nrm a) (nrm b)) : IsCoprime a b := by
  have h1 := h.map (Int.castRingHom Eis)
  have h2 : IsCoprime ((nrm a : ℤ) : Eis) ((nrm b : ℤ) : Eis) := h1
  rw [← mul_conj, ← mul_conj] at h2
  exact h2.of_mul_left_left.of_mul_right_left

/-- The common part of two divisors of `N`. -/
theorem common_part {N z₁ z₂ : Eis} {h p q r : ℤ} (d1 : z₁ ∣ N) (d2 : z₂ ∣ N)
    (n1 : nrm z₁ = h * p) (n2 : nrm z₂ = h * q) (hN : nrm N = h * (p * q * r)) (hh : 0 < h)
    (hp : p ≠ 0) (hq : q ≠ 0) (hpq : IsCoprime p q) (hr : IsCoprime h r) :
    ∃ w, w ∣ N ∧ nrm w = h := by
  obtain ⟨d, x, y, e1, e2, e3⟩ := exists_gcd z₁ z₂
  have hw1 := nrm_dvd e1
  have hw2 := nrm_dvd e2
  rw [n1] at hw1
  rw [n2] at hw2
  have hd : nrm d ∣ h := by
    obtain ⟨a, b, hab⟩ := hpq
    have h1 : h = a * (h * p) + b * (h * q) := by linear_combination (-h) * hab
    rw [h1]
    exact dvd_add (hw1.mul_left a) (hw2.mul_left b)
  refine ⟨d, e1.trans d1, ?_⟩
  apply Int.dvd_antisymm (nrm_nonneg d) hh.le hd
  have hz : z₁ * z₂ ∣ N * d := by
    rw [e3, mul_add]
    refine dvd_add ?_ ?_
    · obtain ⟨c, hc⟩ := d2
      exact ⟨c * x, by rw [hc]; ring⟩
    · obtain ⟨c, hc⟩ := d1
      exact ⟨c * y, by rw [hc]; ring⟩
  obtain ⟨c, hc⟩ := nrm_dvd hz
  rw [nrm_mul, nrm_mul, n1, n2, hN] at hc
  have h2 : r * nrm d = h * c := by
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hh.ne' hp) hq)
    linear_combination hc
  exact hr.dvd_of_dvd_mul_left ⟨c, h2⟩

/-- Removing the common part from the four divisors. -/
theorem four_product {N : Eis} {z : Fin 4 → Eis} {h : ℤ} {p : Fin 4 → ℤ} (hh : 0 < h)
    (hp : ∀ i, 0 < p i) (d : ∀ i, z i ∣ N) (nz : ∀ i, nrm (z i) = h * p i)
    (hN : nrm N = h * (p 0 * p 1 * p 2 * p 3)) (hc : ∀ i, IsCoprime h (p i))
    (hpp : ∀ i j, i ≠ j → IsCoprime (p i) (p j)) :
    ∃ u w, nrm u = 1 ∧ nrm w = h ∧ z 0 * z 1 * z 2 * z 3 = u * w ^ 3 * N := by
  obtain ⟨w, hwN, hw⟩ := common_part (d 0) (d 1) (nz 0) (nz 1) (r := p 2 * p 3)
    (by rw [hN]; ring) hh (hp 0).ne' (hp 1).ne' (hpp 0 1 (by decide)) ((hc 2).mul_right (hc 3))
  have hcop : ∀ i, ∃ c, nrm N = nrm (z i) * c ∧ IsCoprime h c := by
    intro i
    fin_cases i
    · exact ⟨p 1 * p 2 * p 3, by change _ = nrm (z 0) * _; rw [hN, nz]; ring,
        ((hc 1).mul_right (hc 2)).mul_right (hc 3)⟩
    · exact ⟨p 0 * p 2 * p 3, by change _ = nrm (z 1) * _; rw [hN, nz]; ring,
        ((hc 0).mul_right (hc 2)).mul_right (hc 3)⟩
    · exact ⟨p 0 * p 1 * p 3, by change _ = nrm (z 2) * _; rw [hN, nz]; ring,
        ((hc 0).mul_right (hc 1)).mul_right (hc 3)⟩
    · exact ⟨p 0 * p 1 * p 2, by change _ = nrm (z 3) * _; rw [hN, nz]; ring,
        ((hc 0).mul_right (hc 1)).mul_right (hc 2)⟩
  have hwz : ∀ i, w ∣ z i := by
    intro i
    obtain ⟨c, hc1, hc2⟩ := hcop i
    obtain ⟨y, hy⟩ := d i
    have h1 : nrm y = c := by
      apply mul_left_cancel₀ (a := nrm (z i)) (by rw [nz]; exact (mul_pos hh (hp i)).ne')
      rw [← hc1, hy, nrm_mul]
    have h2 : IsCoprime w y := isCoprime_of_nrm (by rw [hw, h1]; exact hc2)
    exact h2.dvd_of_dvd_mul_right (hy ▸ hwN)
  choose q hq using hwz
  obtain ⟨M, hM⟩ := hwN
  have hw0 : nrm w ≠ 0 := by rw [hw]; exact hh.ne'
  have nq : ∀ i, nrm (q i) = p i := by
    intro i
    apply mul_left_cancel₀ hh.ne'
    rw [← nz i, hq i, nrm_mul, hw]
  have dq : ∀ i, q i ∣ M := by
    intro i
    obtain ⟨y, hy⟩ := d i
    refine ⟨y, mul_cancel hw0 ?_⟩
    rw [← hM, hy, hq i, mul_assoc]
  have cq : ∀ i j, i ≠ j → IsCoprime (q i) (q j) := fun i j hij =>
    isCoprime_of_nrm (by rw [nq, nq]; exact hpp i j hij)
  have d01 := (cq 0 1 (by decide)).mul_dvd (dq 0) (dq 1)
  have d012 := ((cq 0 2 (by decide)).mul_left (cq 1 2 (by decide))).mul_dvd d01 (dq 2)
  have d0123 := (((cq 0 3 (by decide)).mul_left (cq 1 3 (by decide))).mul_left
    (cq 2 3 (by decide))).mul_dvd d012 (dq 3)
  obtain ⟨y, hy⟩ := d0123
  have hy1 : nrm y = 1 := by
    have h1 := congrArg nrm hM
    rw [hy] at h1
    simp only [nrm_mul, nq, hw, hN] at h1
    have h2 : h * (p 0 * p 1 * p 2 * p 3) ≠ 0 :=
      (mul_pos hh (mul_pos (mul_pos (mul_pos (hp 0) (hp 1)) (hp 2)) (hp 3))).ne'
    apply mul_left_cancel₀ h2
    linear_combination -h1
  refine ⟨conj y, w, by rw [nrm_conj, hy1], hw, ?_⟩
  have h3 := mul_conj y
  rw [hy1] at h3
  rw [hq 0, hq 1, hq 2, hq 3, hM, hy]
  calc _ = w ^ 4 * (q 0 * q 1 * q 2 * q 3) * 1 := by ring
    _ = w ^ 4 * (q 0 * q 1 * q 2 * q 3) * (y * conj y) := by rw [h3]; norm_num
    _ = _ := by ring

end Eis

open Eis

theorem rho_dvd_fac {m : ℕ} (hm : m % 3 = 1) (b : Bool) : rho ∣ fac m b := by
  obtain ⟨x, hx⟩ : ∃ x, m = 3 * x + 1 := ⟨m / 3, by omega⟩
  subst hx
  cases b
  · refine ⟨⟨2 * x + 1, x⟩, ?_⟩
    ext <;> simp [rho, fac] <;> ring
  · refine ⟨⟨2 * x + 1, x + 1⟩, ?_⟩
    ext <;> simp [rho, fac] <;> ring

/-- The four line factors give a unit times a cube. -/
theorem pencil_product {n g h : ℕ} {m P : Fin 4 → ℕ} (hg : g = 1 ∨ g = 3) (hh : 0 < h)
    (hP : ∀ i, 0 < P i) (hm : ∀ i, v (m i) = g * (h * P i))
    (hn : v n = g * (h * (P 0 * P 1 * P 2 * P 3))) (hc : ∀ i, h.Coprime (P i))
    (hpp : ∀ i j, i ≠ j → (P i).Coprime (P j)) {b : Fin 4 → Bool}
    (hd : ∀ i, fac (m i) (b i) ∣ fac n false) :
    ∃ u w, nrm u = 1 ∧ nrm w = h ∧ fac (m 0) (b 0) * fac (m 1) (b 1) * fac (m 2) (b 2) *
      fac (m 3) (b 3) = u * ((if g = 1 then 1 else rho ^ 3) * w ^ 3) * fac n false := by
  have cop : ∀ {x y : ℕ}, x.Coprime y → IsCoprime (x : ℤ) (y : ℤ) := fun h =>
    Nat.isCoprime_iff_coprime.2 h
  rcases hg with rfl | rfl
  · obtain ⟨u, w, h1, h2, h3⟩ := four_product (N := fac n false) (z := fun i => fac (m i) (b i))
      (h := h) (p := fun i => P i) (by exact_mod_cast hh) (fun i => by exact_mod_cast hP i) hd
      (fun i => by rw [nrm_fac, hm]; push_cast; ring) (by rw [nrm_fac, hn]; push_cast; ring)
      (fun i => cop (hc i)) (fun i j hij => cop (hpp i j hij))
    exact ⟨u, w, h1, h2, by rw [h3]; simp⟩
  · have hmod : ∀ {x y : ℕ}, v x = 3 * y → x % 3 = 1 := fun e =>
      three_dvd_v.1 (e ▸ Dvd.intro _ rfl)
    obtain ⟨N, hN⟩ := rho_dvd_fac (hmod hn) false
    choose z hz using fun i => rho_dvd_fac (hmod (hm i)) (b i)
    have hr0 : nrm rho ≠ 0 := by rw [nrm_rho]; norm_num
    obtain ⟨u, w, h1, h2, h3⟩ := four_product (N := N) (z := z)
      (h := h) (p := fun i => P i) (by exact_mod_cast hh) (fun i => by exact_mod_cast hP i)
      (fun i => by
        obtain ⟨y, hy⟩ := hd i
        refine ⟨y, mul_cancel hr0 ?_⟩
        rw [← hN, hy, hz i, mul_assoc])
      (fun i => by
        apply mul_left_cancel₀ hr0
        rw [← nrm_mul, ← hz i, nrm_fac, hm, nrm_rho]; push_cast; ring)
      (by
        apply mul_left_cancel₀ hr0
        rw [← nrm_mul, ← hN, nrm_fac, hn, nrm_rho]; push_cast; ring)
      (fun i => cop (hc i)) (fun i j hij => cop (hpp i j hij))
    refine ⟨u, w, h1, h2, ?_⟩
    rw [hz 0, hz 1, hz 2, hz 3, hN]
    calc _ = rho ^ 4 * (z 0 * z 1 * z 2 * z 3) := by ring
      _ = _ := by rw [h3]; norm_num; ring

/-- The absolute value of an Eisenstein integer. -/
noncomputable def av (z : Eis) : ℝ := Real.sqrt (nrm z)

theorem av_sq (z : Eis) : av z ^ 2 = nrm z := Real.sq_sqrt (by exact_mod_cast nrm_nonneg z)

theorem av_nonneg (z : Eis) : 0 ≤ av z := Real.sqrt_nonneg _

theorem av_mul (z w : Eis) : av (z * w) = av z * av w := by
  unfold av
  rw [nrm_mul]; push_cast
  exact Real.sqrt_mul (by exact_mod_cast nrm_nonneg z) _

/-- The sine inequality for the coefficient of `ω` of a product. -/
theorem im_mul_le (z w : Eis) :
    |((z * w).im : ℝ)| ≤ |(z.im : ℝ)| * av w + av z * |(w.im : ℝ)| := by
  have key : ∀ z : Eis, |(z.re : ℝ) - z.im / 2| ≤ av z := by
    intro z
    apply abs_le_of_sq_le_sq _ (av_nonneg z)
    rw [av_sq]
    unfold nrm; push_cast
    nlinarith [sq_nonneg (z.im : ℝ)]
  have e : ((z * w).im : ℝ) = z.im * (w.re - w.im / 2) + (z.re - z.im / 2) * w.im := by
    simp; ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (key w) (abs_nonneg _))
    (mul_le_mul_of_nonneg_right (key z) (abs_nonneg _))

/-- The coefficient bound for a pencil of four lines. -/
theorem pencil_bound {n g h B : ℕ} {m P : Fin 4 → ℕ} (hg : 0 < g) (hh : 0 < h) (hB : 0 < B)
    (hP : ∀ i, B ^ 2 ≤ P i) (hm : ∀ i, v (m i) = g * (h * P i))
    (hn : v n = g * (h * (P 0 * P 1 * P 2 * P 3))) {b : Fin 4 → Bool} {Q : Eis}
    (hQ : fac (m 0) (b 0) * fac (m 1) (b 1) * fac (m 2) (b 2) * fac (m 3) (b 3) =
      Q * fac n false) : |(Q.im : ℝ)| * B ^ 4 ≤ g * h * (4 * B ^ 3 + 1) := by
  set a := Real.sqrt (g * h) with ha
  set r := fun i => Real.sqrt (P i) with hr
  have hg0 : (0 : ℝ) < g := by exact_mod_cast hg
  have hh0 : (0 : ℝ) < h := by exact_mod_cast hh
  have hB0 : (0 : ℝ) < B := by exact_mod_cast hB
  have ha0 : 0 < a := Real.sqrt_pos.2 (by positivity)
  have ha2 : a ^ 2 = g * h := Real.sq_sqrt (by positivity)
  have hrB : ∀ i, (B : ℝ) ≤ r i := fun i => Real.le_sqrt_of_sq_le (by exact_mod_cast hP i)
  have hr0 : ∀ i, 0 < r i := fun i => hB0.trans_le (hrB i)
  have hav : ∀ i, av (fac (m i) (b i)) = a * r i := by
    intro i
    unfold av
    rw [nrm_fac, hm, ha, hr, ← Real.sqrt_mul (by positivity)]
    congr 1; push_cast; ring
  have havn : av (fac n false) = a * (r 0 * r 1 * r 2 * r 3) := by
    unfold av
    rw [nrm_fac, hn, ha, hr]
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity),
      ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    congr 1; push_cast; ring
  have him : ∀ i, |((fac (m i) (b i)).im : ℝ)| = 1 := by
    intro i
    cases b i <;> simp [fac]
  have h1 := im_mul_le (fac (m 0) (b 0)) (fac (m 1) (b 1))
  have h2 := im_mul_le (fac (m 0) (b 0) * fac (m 1) (b 1)) (fac (m 2) (b 2))
  have h3 := im_mul_le (fac (m 0) (b 0) * fac (m 1) (b 1) * fac (m 2) (b 2)) (fac (m 3) (b 3))
  have h4 := im_mul_le (fac (m 0) (b 0) * fac (m 1) (b 1) * fac (m 2) (b 2) * fac (m 3) (b 3))
    (conj (fac n false))
  have h5 : |((conj (fac n false)).im : ℝ)| = 1 := by simp [conj, fac]
  have h6 : av (conj (fac n false)) = av (fac n false) := by unfold av; rw [nrm_conj]
  rw [hQ, mul_assoc, mul_conj, nrm_fac, hn, ← hQ, h5, h6, havn] at h4
  simp only [av_mul, hav, him, one_mul, mul_one] at h1 h2 h3 h4
  have e : ((Q * (((g * (h * (P 0 * P 1 * P 2 * P 3)) : ℕ) : ℤ) : Eis)).im : ℝ) =
      Q.im * (a * (r 0 * r 1 * r 2 * r 3)) ^ 2 := by
    have e1 : ∀ i, r i ^ 2 = P i := fun i => Real.sq_sqrt (by positivity)
    have e2 : (Q * (((g * (h * (P 0 * P 1 * P 2 * P 3)) : ℕ) : ℤ) : Eis)).im =
        Q.im * ((g * (h * (P 0 * P 1 * P 2 * P 3)) : ℕ) : ℤ) := by simp
    rw [e2]
    push_cast
    rw [mul_pow, mul_pow, mul_pow, mul_pow, ha2, e1, e1, e1, e1]; ring
  rw [e, abs_mul, abs_of_nonneg (sq_nonneg (a * (r 0 * r 1 * r 2 * r 3)))] at h4
  set R := r 0 * r 1 * r 2 * r 3 with hR
  have hR0 : 0 < R := by
    rw [hR]; exact mul_pos (mul_pos (mul_pos (hr0 0) (hr0 1)) (hr0 2)) (hr0 3)
  -- divide by `a ^ 2 R`
  have h7 : |(Q.im : ℝ)| * R ≤ a ^ 2 * (r 1 * r 2 * r 3 + r 0 * r 2 * r 3 + r 0 * r 1 * r 3 +
      r 0 * r 1 * r 2 + 1) := by
    have hpos : 0 < a ^ 2 * R := by positivity
    apply le_of_mul_le_mul_right _ hpos
    have s1 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ a * r 2 by have := hr0 2; positivity)
    have s2 := mul_le_mul_of_nonneg_right (h2.trans (add_le_add_left s1 _))
      (show 0 ≤ a * r 3 by have := hr0 3; positivity)
    have s3 := mul_le_mul_of_nonneg_right (h3.trans (add_le_add_left s2 _))
      (show 0 ≤ a * R by positivity)
    have s4 := h4.trans (add_le_add_left s3 _)
    calc |(Q.im : ℝ)| * R * (a ^ 2 * R) = |(Q.im : ℝ)| * (a * R) ^ 2 := by ring
      _ ≤ _ := s4
      _ = _ := by rw [hR]; ring
  have key : ∀ x y z w : ℝ, 0 < x → 0 < y → 0 < z → (B : ℝ) ≤ w →
      (B : ℝ) * (x * y * z) ≤ x * y * z * w := by
    intro x y z w hx hy hz hw
    rw [mul_comm]; gcongr
  have t0 := key (r 1) (r 2) (r 3) (r 0) (hr0 1) (hr0 2) (hr0 3) (hrB 0)
  have t1 := key (r 0) (r 2) (r 3) (r 1) (hr0 0) (hr0 2) (hr0 3) (hrB 1)
  have t2 := key (r 0) (r 1) (r 3) (r 2) (hr0 0) (hr0 1) (hr0 3) (hrB 2)
  have t3 := key (r 0) (r 1) (r 2) (r 3) (hr0 0) (hr0 1) (hr0 2) (hrB 3)
  have t4 : (B : ℝ) ^ 4 ≤ R := by
    have a1 : (B : ℝ) * B ≤ r 0 * r 1 := mul_le_mul (hrB 0) (hrB 1) hB0.le (hr0 0).le
    have a2 : (B : ℝ) * B * B ≤ r 0 * r 1 * r 2 :=
      mul_le_mul a1 (hrB 2) hB0.le (mul_pos (hr0 0) (hr0 1)).le
    have a3 : (B : ℝ) * B * B * B ≤ r 0 * r 1 * r 2 * r 3 :=
      mul_le_mul a2 (hrB 3) hB0.le (mul_pos (mul_pos (hr0 0) (hr0 1)) (hr0 2)).le
    calc (B : ℝ) ^ 4 = B * B * B * B := by ring
      _ ≤ _ := a3
  have hsum : (r 1 * r 2 * r 3 + r 0 * r 2 * r 3 + r 0 * r 1 * r 3 + r 0 * r 1 * r 2 + 1) *
      (B : ℝ) ^ 4 ≤ (4 * B ^ 3 + 1) * R := by
    have s : (B : ℝ) * (r 1 * r 2 * r 3 + r 0 * r 2 * r 3 + r 0 * r 1 * r 3 + r 0 * r 1 * r 2) ≤
        4 * R := by rw [hR]; linarith
    have s' := mul_le_mul_of_nonneg_left s (show 0 ≤ (B : ℝ) ^ 3 by positivity)
    nlinarith
  apply le_of_mul_le_mul_right _ hR0
  calc |(Q.im : ℝ)| * B ^ 4 * R = |(Q.im : ℝ)| * R * B ^ 4 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h7 (by positivity)
    _ = a ^ 2 * ((r 1 * r 2 * r 3 + r 0 * r 2 * r 3 + r 0 * r 1 * r 3 + r 0 * r 1 * r 2 + 1) *
        (B : ℝ) ^ 4) := by ring
    _ ≤ a ^ 2 * ((4 * B ^ 3 + 1) * R) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by rw [ha2]; ring

/-- The arithmetic contradiction for a pencil of four lines. -/
theorem pencil_false {n g h μ : ℕ} {m P : Fin 4 → ℕ} (hg : g = Nat.gcd 3 (v n)) (hμ : 2 ≤ μ)
    (hhμ : v μ = g * h) (hP : ∀ i, h ^ 2 ≤ P i) (hm : ∀ i, v (m i) = g * (h * P i))
    (hn : v n = g * (h * (P 0 * P 1 * P 2 * P 3))) (hc : ∀ i, h.Coprime (P i))
    (hpp : ∀ i j, i ≠ j → (P i).Coprime (P j)) (ho : ∀ i, Orient n (m i))
    (h7 : g = 1 → μ = 2 → ∀ i, 31 ^ 2 ≤ P i) : False := by
  have hg' : g = 1 ∨ g = 3 := hg ▸ gcd_three n
  have hg0 : 0 < g := by rcases hg' with h | h <;> omega
  have hh : 0 < h := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, mul_zero] at hhμ; exact (v_pos μ).ne' hhμ
  have hodd : ¬ 2 ∣ h := fun h2 => v_odd μ (by rw [hhμ]; exact h2.mul_left g)
  have hh3 : ¬ 3 ∣ h := by
    intro h3
    rcases hg' with h1 | h1
    · have h4 : 3 ∣ v n := by rw [hn]; exact (h3.mul_right _).mul_left _
      rw [Nat.gcd_eq_left h4] at hg; omega
    · obtain ⟨x, hx⟩ := h3
      exact v_not_nine μ ⟨x, by rw [hhμ, h1, hx]; ring⟩
  have hh7 : 7 ≤ h := by
    have h1 := v_strictMono.monotone hμ
    have e : v 2 = 7 := rfl
    rcases hg' with h2 | h2
    · rw [hhμ, h2, e, one_mul] at h1; exact h1
    · have h3 : μ % 3 = 1 := three_dvd_v.1 (by rw [hhμ, h2]; exact Dvd.intro _ rfl)
      have h4 := v_strictMono.monotone (show 4 ≤ μ by omega)
      have e : v 4 = 21 := rfl
      rw [hhμ, h2, e] at h4; omega
  have hP0 : ∀ i, 0 < P i := fun i => lt_of_lt_of_le (by positivity) (hP i)
  choose b hb using fun i => exists_fac_dvd (ho i)
  obtain ⟨u, w, hu, hw, hprod⟩ := pencil_product hg' hh hP0 hm hn hc hpp hb
  have hbound := pencil_bound hg0 hh hh hP hm hn hprod
  set Q := u * ((if g = 1 then 1 else rho ^ 3) * w ^ 3) with hQ
  have hlt : |Q.im| < 5 * g := by
    have h1 : (|Q.im| : ℝ) < 5 * g := by
      have hg1 : (0 : ℝ) < g := by exact_mod_cast hg0
      have hhr : (0 : ℝ) < h := by exact_mod_cast hh
      have hh1 : (1 : ℝ) < h ^ 3 := one_lt_pow₀ (by exact_mod_cast (by omega : 1 < h)) (by norm_num)
      apply lt_of_mul_lt_mul_right _ (show 0 ≤ (h : ℝ) ^ 4 by positivity)
      refine hbound.trans_lt ?_
      calc (g : ℝ) * h * (4 * h ^ 3 + 1) < g * h * (4 * h ^ 3 + h ^ 3) := by gcongr
        _ = _ := by ring
    exact_mod_cast h1
  rcases hg' with h1 | h1
  · rw [ite_eq_left h1, one_mul] at hQ
    rw [h1, one_mul] at hhμ
    have h3' : ¬ 3 ∣ v μ := hhμ ▸ hh3
    obtain ⟨h2, h4⟩ := cubic_one hμ h3' hu (by rw [hw, hhμ]) (by rw [← hQ]; omega)
    have hbound' := pencil_bound (B := 31) hg0 hh (by norm_num) (h7 h1 h2) hm hn hprod
    rw [← hQ] at h4
    have h5 := Int.one_le_abs h4
    have h6 : (1 : ℝ) ≤ |(Q.im : ℝ)| := by exact_mod_cast h5
    have h8 : h = 7 := by rw [← hhμ, h2]; rfl
    rw [h1, h8] at hbound'
    norm_num at hbound'
    linarith
  · rw [ite_eq_right (by omega)] at hQ
    have h2 := cubic_three (h := h) (by exact_mod_cast hh7) (by exact_mod_cast hodd)
      (by exact_mod_cast hh3) hu hw
    rw [← hQ] at h2
    rw [h1] at hlt
    push_cast at hlt
    omega

end AbelianPlanarDifferenceSets
