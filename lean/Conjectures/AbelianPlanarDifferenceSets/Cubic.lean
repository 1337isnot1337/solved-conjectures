import Conjectures.AbelianPlanarDifferenceSets.Eisenstein
import Mathlib.NumberTheory.FLT.Three

/-!
# Small coefficients of a unit times a cube

The coefficient of `ω` in a unit times the cube of an Eisenstein integer of norm `h` is not small,
except for one value at `h = 7`. The exponent three case of Fermat's last theorem is used for
`4 h ^ 3 = 1 + 3 b ^ 2` and `4 h ^ 3 = b ^ 2 + 27`, and `v x = (v μ) ^ 3` is solved by enclosing a
square between consecutive squares.
-/

namespace AbelianPlanarDifferenceSets

open QuadraticAlgebra Eis

theorem no_cube_sum {a b c : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) : a ^ 3 + b ^ 3 ≠ c ^ 3 :=
  fermatLastTheoremFor_iff_int.1 fermatLastTheoremThree a b c ha hb hc

theorem cube_one {h b : ℤ} (hh : 1 < h) : 4 * h ^ 3 ≠ 1 + 3 * b ^ 2 := by
  intro e
  have h3 : 1 < h ^ 3 := one_lt_pow₀ hh (by norm_num)
  refine no_cube_sum (a := 1 + b) (b := 1 - b) (c := 2 * h) ?_ ?_ (by linarith)
    (by linear_combination -2 * e)
  · intro h0
    have : b = -1 := by linarith
    rw [this] at e; linarith
  · intro h0
    have : b = 1 := by linarith
    rw [this] at e; linarith

theorem cube_twentyseven {h b : ℤ} (hh : 1 < h) (h3 : ¬ 3 ∣ h) : 4 * h ^ 3 ≠ b ^ 2 + 27 := by
  intro e
  have key : b ^ 2 ≠ 81 := by
    intro h1
    have h2 : h ^ 3 = 3 ^ 3 := by linarith
    have h4 : h = 3 := by
      have h5 : (h - 3) * (h ^ 2 + 3 * h + 9) = 0 := by linear_combination h2
      rcases mul_eq_zero.1 h5 with h6 | h6
      · linarith
      · nlinarith
    exact h3 (h4 ▸ dvd_rfl)
  refine no_cube_sum (a := 9 + b) (b := 9 - b) (c := 6 * h) ?_ ?_ (by linarith)
    (by linear_combination -54 * e)
  · intro h0; apply key; rw [show b = -9 by linarith]; norm_num
  · intro h0; apply key; rw [show b = 9 by linarith]; norm_num

/-- The only solution of `4 (v μ) ^ 3 = b ^ 2 + 3` with `μ ≥ 2` has `μ = 2`. -/
theorem v_cube {μ : ℕ} (hμ : 2 ≤ μ) {b : ℤ} (e : 4 * ((v μ : ℕ) : ℤ) ^ 3 = b ^ 2 + 3) : μ = 2 := by
  by_contra hne
  have hμ3 : (3 : ℤ) ≤ μ := by exact_mod_cast (show 3 ≤ μ by omega)
  set x : ℤ := 2 * μ + 1 with hx
  have hx7 : 7 ≤ x := by linarith
  have h1 : 4 * ((v μ : ℕ) : ℤ) = x ^ 2 + 3 := by rw [hx]; unfold v; push_cast; ring
  have h2 : (8 * b) ^ 2 = (2 * x ^ 3 + 9 * x) ^ 2 + 27 * x ^ 2 - 84 := by
    have h3 : (4 * ((v μ : ℕ) : ℤ)) ^ 3 = (x ^ 2 + 3) ^ 3 := by rw [h1]
    linear_combination -64 * e + 4 * h3
  have hp : 0 < 2 * x ^ 3 + 9 * x := by positivity
  have h3 : 2 * x ^ 3 + 9 * x < |8 * b| :=
    lt_of_pow_lt_pow_left₀ 2 (abs_nonneg _) (by rw [sq_abs, h2]; nlinarith)
  have h4 : |8 * b| < 2 * x ^ 3 + 9 * x + 1 := by
    apply lt_of_pow_lt_pow_left₀ 2 (by linarith)
    rw [sq_abs, h2]
    have : 7 * x ^ 2 ≤ x ^ 3 := by
      calc 7 * x ^ 2 ≤ x * x ^ 2 := by gcongr
        _ = x ^ 3 := by ring
    nlinarith
  omega

theorem cube_coords (z : Eis) : z ^ 3 =
    ⟨z.re ^ 3 - 3 * z.re * z.im ^ 2 + z.im ^ 3, 3 * (z.re * z.im * (z.re - z.im))⟩ := by
  have h1 : z ^ 3 = z * z * z := by ring
  rw [h1]
  ext <;> simp <;> ring

/-- For odd norm the cube has odd constant coefficient and even coefficient of `ω`. -/
theorem cube_parity {z : Eis} (hz : ¬ 2 ∣ nrm z) : (z ^ 3).re % 2 = 1 ∧ (z ^ 3).im % 2 = 0 := by
  rw [cube_coords]
  have h1 : ¬ (z.re % 2 = 0 ∧ z.im % 2 = 0) := by
    rintro ⟨h1, h2⟩
    apply hz
    unfold nrm
    have a := Int.dvd_of_emod_eq_zero h1
    have b := Int.dvd_of_emod_eq_zero h2
    exact dvd_add (dvd_sub (dvd_pow a (by simp)) (a.mul_right _)) (dvd_pow b (by simp))
  obtain ⟨r, s⟩ := z
  simp only at h1 ⊢
  obtain ⟨x, hx⟩ : ∃ x, r = 2 * x ∨ r = 2 * x + 1 := ⟨r / 2, by omega⟩
  obtain ⟨y, hy⟩ : ∃ y, s = 2 * y ∨ s = 2 * y + 1 := ⟨s / 2, by omega⟩
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact absurd ⟨by omega, by omega⟩ h1
  · constructor
    · have e : (2 * x) ^ 3 - 3 * (2 * x) * (2 * y + 1) ^ 2 + (2 * y + 1) ^ 3 =
        2 * (4 * x ^ 3 - 3 * x * (2 * y + 1) ^ 2 + 4 * y ^ 3 + 6 * y ^ 2 + 3 * y) + 1 := by ring
      rw [e]; omega
    · have e : 3 * (2 * x * (2 * y + 1) * (2 * x - (2 * y + 1))) =
        2 * (3 * (x * (2 * y + 1) * (2 * x - (2 * y + 1)))) := by ring
      rw [e]; omega
  · constructor
    · have e : (2 * x + 1) ^ 3 - 3 * (2 * x + 1) * (2 * y) ^ 2 + (2 * y) ^ 3 =
        2 * (4 * x ^ 3 + 6 * x ^ 2 + 3 * x - 6 * (2 * x + 1) * y ^ 2 + 4 * y ^ 3) + 1 := by ring
      rw [e]; omega
    · have e : 3 * ((2 * x + 1) * (2 * y) * (2 * x + 1 - 2 * y)) =
        2 * (3 * ((2 * x + 1) * y * (2 * x + 1 - 2 * y))) := by ring
      rw [e]; omega
  · constructor
    · have e : (2 * x + 1) ^ 3 - 3 * (2 * x + 1) * (2 * y + 1) ^ 2 + (2 * y + 1) ^ 3 =
        2 * (4 * x ^ 3 + 6 * x ^ 2 + 3 * x - 3 * (2 * x + 1) * (2 * y ^ 2 + 2 * y) - 3 * x +
          4 * y ^ 3 + 6 * y ^ 2 + 3 * y - 1) + 1 := by ring
      rw [e]; omega
    · have e : 3 * ((2 * x + 1) * (2 * y + 1) * (2 * x + 1 - (2 * y + 1))) =
        2 * (3 * ((2 * x + 1) * (2 * y + 1) * (x - y))) := by ring
      rw [e]; omega

/-- A unit with even coefficient of `ω` is `1` or `-1`. -/
theorem unit_even {u : Eis} (hu : nrm u = 1) (h : u.im % 2 = 0) : u = 1 ∨ u = -1 := by
  rcases unit_cases hu with rfl | rfl | rfl | rfl | rfl | rfl
  · left; ext <;> simp
  · right; ext <;> simp
  all_goals simp at h

/-- No common factor three: a small coefficient forces norm seven. -/
theorem cubic_one {μ : ℕ} (hμ : 2 ≤ μ) (h3 : ¬ 3 ∣ v μ) {u z : Eis} (hu : nrm u = 1)
    (hz : nrm z = (v μ : ℕ)) (hk : |(u * z ^ 3).im| ≤ 4) : μ = 2 ∧ (u * z ^ 3).im ≠ 0 := by
  set k := (u * z ^ 3).im with hkdef
  have h3' : ¬ (3 : ℤ) ∣ (v μ : ℕ) := fun h => h3 (by exact_mod_cast h)
  have hh1 : (1 : ℤ) < (v μ : ℕ) := by
    exact_mod_cast (show 1 < v μ by unfold v; omega)
  have hnorm : nrm (u * z ^ 3) = ((v μ : ℕ) : ℤ) ^ 3 := by
    have : z ^ 3 = z * z * z := by ring
    rw [this, nrm_mul, nrm_mul, nrm_mul, hu, hz]; ring
  have h4 := four_nrm (u * z ^ 3)
  rw [hnorm, ← hkdef] at h4
  have hk0 : k ≠ 0 := by
    intro h0
    have h5 : (u * z ^ 3).re ^ 2 = ((v μ : ℕ) : ℤ) ^ 3 := by rw [h0] at h4; linarith
    have h6 : ((v μ : ℕ) : ℤ) ∣ (u * z ^ 3).re := by
      have h7 : ((v μ : ℕ) : ℤ) ^ 2 ∣ (u * z ^ 3).re ^ 2 := ⟨(v μ : ℕ), by rw [h5]; ring⟩
      exact (Int.pow_dvd_pow_iff (by norm_num)).1 h7
    obtain ⟨w, hw⟩ := h6
    rw [hw] at h5
    apply v_ne_sq (by omega : 1 ≤ μ) w
    apply mul_left_cancel₀ (pow_ne_zero 2 (by linarith : ((v μ : ℕ) : ℤ) ≠ 0))
    linear_combination h5
  refine ⟨?_, hk0⟩
  have hodd : ¬ 2 ∣ nrm z := by rw [hz]; exact fun h => v_odd μ (by exact_mod_cast h)
  obtain ⟨p1, p2⟩ := cube_parity hodd
  have hk4 := abs_le.1 hk
  have heven : k % 2 = 0 → 3 ∣ k := by
    intro he
    have h5 : k = u.re * (z ^ 3).im + u.im * (z ^ 3).re - u.im * (z ^ 3).im := by
      rw [hkdef]; simp; ring
    have h6 : u.im % 2 = 0 := by
      obtain ⟨a, ha⟩ : ∃ a, (z ^ 3).re = 2 * a + 1 := ⟨(z ^ 3).re / 2, by omega⟩
      obtain ⟨b, hb⟩ : ∃ b, (z ^ 3).im = 2 * b := ⟨(z ^ 3).im / 2, by omega⟩
      rw [ha, hb] at h5
      have h7 : k = 2 * (u.re * b + u.im * a - u.im * b) + u.im := by rw [h5]; ring
      omega
    have h7 : (3 : ℤ) ∣ (z ^ 3).im := by rw [cube_coords]; exact Dvd.intro _ rfl
    rcases unit_even hu h6 with rfl | rfl
    · rw [hkdef, one_mul]; exact h7
    · rw [hkdef, neg_one_mul, QuadraticAlgebra.im_neg]; exact (dvd_neg.2 h7)
  have hk3 : k ^ 2 ≠ 9 := by
    intro h9
    exact cube_twentyseven hh1 h3' (b := 2 * (u * z ^ 3).re - k) (by rw [h4, h9]; norm_num)
  have hk1 : k ^ 2 = 1 := by
    obtain ⟨a1, a2⟩ := hk4
    interval_cases k <;> first
      | (norm_num; done)
      | exact absurd rfl hk0
      | (have := heven rfl; omega)
      | (revert hk3; norm_num)
  exact v_cube hμ (b := 2 * (u * z ^ 3).re - k) (by rw [h4, hk1]; norm_num)

/-- The element `1 - ω` of norm three. -/
def rho : Eis := ⟨1, -1⟩

theorem nrm_rho : nrm rho = 3 := by simp [nrm, rho]

/-- A common factor three: the coefficient is not small. -/
theorem cubic_three {h : ℤ} (hh : 7 ≤ h) (h2 : ¬ 2 ∣ h) (h3 : ¬ 3 ∣ h) {u z : Eis}
    (hu : nrm u = 1) (hz : nrm z = h) : 15 ≤ |(u * (rho ^ 3 * z ^ 3)).im| := by
  by_contra hk
  push Not at hk
  have hrho : rho ^ 3 = ⟨-3, -6⟩ := by rw [cube_coords]; ext <;> simp [rho]
  set w := u * z ^ 3 with hw
  set t := 2 * w.re - w.im with ht
  have e1 : (u * (rho ^ 3 * z ^ 3)).im = -3 * t := by
    have : u * (rho ^ 3 * z ^ 3) = rho ^ 3 * w := by rw [hw]; ring
    rw [this, hrho, ht]; simp; ring
  have ht4 : |t| ≤ 4 := by
    rw [e1, abs_mul] at hk
    norm_num at hk
    omega
  have hnorm : nrm w = h ^ 3 := by
    have : z ^ 3 = z * z * z := by ring
    rw [hw, this, nrm_mul, nrm_mul, nrm_mul, hu, hz]; ring
  have h4 := four_nrm w
  rw [hnorm, ← ht] at h4
  have ht3 : ¬ 3 ∣ t := by
    rintro ⟨x, hx⟩
    apply h3
    have h5 : (3 : ℤ) ∣ h ^ 3 := by
      have h6 : (3 : ℤ) ∣ 4 * h ^ 3 := ⟨3 * x ^ 2 + w.im ^ 2, by rw [h4, hx]; ring⟩
      have h7 : IsCoprime (3 : ℤ) 4 := ⟨-1, 1, by norm_num⟩
      exact h7.dvd_of_dvd_mul_left h6
    exact Int.prime_three.dvd_of_dvd_pow h5
  have ht1 : t ^ 2 ≠ 1 := fun h5 => cube_one (h := h) (by linarith) (b := w.im) (by rw [h4, h5])
  have hodd : ¬ 2 ∣ nrm z := by rw [hz]; exact h2
  obtain ⟨p1, p2⟩ := cube_parity hodd
  have hkey : t % 2 = 0 → t = 2 * (z ^ 3).re - (z ^ 3).im ∨ t = -(2 * (z ^ 3).re - (z ^ 3).im) := by
    intro he
    have h6 : u.im % 2 = 0 := by
      have h5 : w.im = u.re * (z ^ 3).im + u.im * (z ^ 3).re - u.im * (z ^ 3).im := by
        rw [hw]; simp; ring
      obtain ⟨a, ha⟩ : ∃ a, (z ^ 3).re = 2 * a + 1 := ⟨(z ^ 3).re / 2, by omega⟩
      obtain ⟨b, hb⟩ : ∃ b, (z ^ 3).im = 2 * b := ⟨(z ^ 3).im / 2, by omega⟩
      rw [ha, hb] at h5
      have h7 : w.im = 2 * (u.re * b + u.im * a - u.im * b) + u.im := by rw [h5]; ring
      omega
    rcases unit_even hu h6 with rfl | rfl
    · left; rw [ht, hw, one_mul]
    · right; rw [ht, hw, neg_one_mul, QuadraticAlgebra.im_neg, QuadraticAlgebra.re_neg]; ring
  have hprod : 2 * (z ^ 3).re - (z ^ 3).im =
      (2 * z.re - z.im) * (z.re + z.im) * (z.re - 2 * z.im) := by rw [cube_coords]; ring
  have hsq : (2 * z.re - z.im) ^ 2 + (z.re + z.im) ^ 2 + (z.re - 2 * z.im) ^ 2 = 6 * h := by
    rw [← hz]; unfold nrm; ring
  have hsmall : t % 2 = 0 → False := by
    intro he
    have h5 : |(2 * z.re - z.im) * (z.re + z.im) * (z.re - 2 * z.im)| ≤ 4 ∧
        (2 * z.re - z.im) * (z.re + z.im) * (z.re - 2 * z.im) ≠ 0 := by
      rw [← hprod]
      have ht0 : t ≠ 0 := fun h => ht3 (h ▸ dvd_zero 3)
      rcases hkey he with h6 | h6
      · rw [← h6]; exact ⟨ht4, ht0⟩
      · rw [h6] at ht4 ht0
        rw [abs_neg] at ht4
        exact ⟨ht4, fun h => ht0 (by rw [h, neg_zero])⟩
    obtain ⟨h5, h6⟩ := h5
    have hA : 2 * z.re - z.im ≠ 0 := fun h => h6 (by rw [h]; ring)
    have hB : z.re + z.im ≠ 0 := fun h => h6 (by rw [h]; ring)
    have hC : z.re - 2 * z.im ≠ 0 := fun h => h6 (by rw [h]; ring)
    rw [abs_mul, abs_mul] at h5
    have a1 := Int.one_le_abs hA
    have a2 := Int.one_le_abs hB
    have a3 := Int.one_le_abs hC
    have a4 : 1 ≤ |2 * z.re - z.im| * |z.re + z.im| := one_le_mul_of_one_le_of_one_le a1 a2
    have b1 : |2 * z.re - z.im| ≤ 4 := by nlinarith
    have b2 : |z.re + z.im| ≤ 4 := by nlinarith
    have hC2 : z.re - 2 * z.im = (2 * z.re - z.im) - (z.re + z.im) := by ring
    rw [hC2] at h5 hsq
    obtain ⟨c1, c2⟩ := abs_le.1 b1
    obtain ⟨c3, c4⟩ := abs_le.1 b2
    generalize 2 * z.re - z.im = A at *
    generalize z.re + z.im = B at *
    interval_cases A <;> interval_cases B <;> norm_num at h5 <;> omega
  obtain ⟨a1, a2⟩ := abs_le.1 ht4
  interval_cases t <;> first
    | exact hsmall rfl
    | exact ht1 rfl
    | omega

end AbelianPlanarDifferenceSets
