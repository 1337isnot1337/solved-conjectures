import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# The one-variable kernel

The kernel of the written proof is an even power of `T_M(s) / (M s)`, where `T_M` is the Chebyshev
polynomial of odd degree `M = 2 m + 1`. Up to the sign `(-1) ^ m`, the quotient `T_M(s) / s` is a
polynomial in `s ^ 2`, and `cheb q b m` is its homogeneous version. It is defined in
every commutative ring, so that the same recursion gives real numbers and polynomials.
-/

namespace KrooRateSmoothBodies

/-- The homogeneous form of degree `m` in `q, b` with `sin φ * cheb (sin φ ^ 2) 1 m =
sin ((2 m + 1) φ)`. -/
def cheb {A : Type*} [CommRing A] (q b : A) : ℕ → A
  | 0 => 1
  | 1 => 3 * b - 4 * q
  | m + 2 => 2 * (b - 2 * q) * cheb q b (m + 1) - b ^ 2 * cheb q b m

lemma map_cheb {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (q b : A) (m : ℕ) :
    f (cheb q b m) = cheb (f q) (f b) m := by
  induction m using Nat.twoStepInduction with
  | zero => simp [cheb]
  | one => simp [cheb, map_ofNat f]
  | more m h1 h2 => simp [cheb, h1, h2, map_ofNat f]

lemma cheb_mul (c q b : ℝ) (m : ℕ) : cheb (c * q) (c * b) m = c ^ m * cheb q b m := by
  induction m using Nat.twoStepInduction with
  | zero => simp [cheb]
  | one => simp [cheb]; ring
  | more m h1 h2 => simp only [cheb, h1, h2]; ring

lemma continuous_cheb (m : ℕ) : Continuous fun p : ℝ × ℝ ↦ cheb p.1 p.2 m := by
  induction m using Nat.twoStepInduction with
  | zero => simpa [cheb] using continuous_const
  | one => simp only [cheb]; fun_prop
  | more m h1 h2 => simp only [cheb]; fun_prop

lemma sin_mul_cheb (φ : ℝ) (m : ℕ) :
    Real.sin φ * cheb (Real.sin φ ^ 2) 1 m = Real.sin ((2 * m + 1) * φ) := by
  induction m using Nat.twoStepInduction with
  | zero => simp [cheb]
  | one =>
    simp only [cheb]
    rw [show (2 * ((1 : ℕ) : ℝ) + 1) * φ = 3 * φ by norm_num, Real.sin_three_mul]; ring
  | more m h1 h2 =>
    have e : Real.sin ((2 * ((m + 2 : ℕ) : ℝ) + 1) * φ) + Real.sin ((2 * (m : ℝ) + 1) * φ) =
        2 * Real.sin ((2 * ((m + 1 : ℕ) : ℝ) + 1) * φ) * (1 - 2 * Real.sin φ ^ 2) := by
      have h3 : 1 - 2 * Real.sin φ ^ 2 = Real.cos (2 * φ) := by
        rw [Real.cos_two_mul, Real.cos_sq']; ring
      rw [h3, show (2 * ((m + 2 : ℕ) : ℝ) + 1) * φ = (2 * ((m + 1 : ℕ) : ℝ) + 1) * φ + 2 * φ by
        push_cast; ring, show (2 * (m : ℝ) + 1) * φ = (2 * ((m + 1 : ℕ) : ℝ) + 1) * φ - 2 * φ by
        push_cast; ring, Real.sin_add, Real.sin_sub]
      ring
    simp only [cheb]
    linear_combination 2 * (1 - 2 * Real.sin φ ^ 2) * h2 - h1 - e

lemma cheb_zero_one (m : ℕ) : cheb (0 : ℝ) 1 m = 2 * m + 1 := by
  induction m using Nat.twoStepInduction with
  | zero => simp [cheb]
  | one => simp [cheb]; norm_num
  | more m h1 h2 => simp only [cheb, h1, h2]; push_cast; ring

/-- The bound for the growth outside of the unit interval. -/
lemma abs_cheb_le {X : ℝ} (hX : 1 ≤ X) (m : ℕ) : |cheb X 1 m| ≤ (4 * X) ^ m := by
  induction m using Nat.twoStepInduction with
  | zero => simp [cheb]
  | one => simp only [cheb]; rw [abs_le]; constructor <;> linarith
  | more m h1 h2 =>
    simp only [cheb]
    have hp : 0 ≤ (4 * X) ^ m := by positivity
    have e : |2 * (1 - 2 * X) * cheb X 1 (m + 1)| ≤ (4 * X - 2) * (4 * X) ^ (m + 1) := by
      rw [abs_mul, show |2 * (1 - 2 * X)| = 4 * X - 2 by
        rw [abs_of_nonpos (by linarith)]; ring]
      exact mul_le_mul_of_nonneg_left h2 (by linarith)
    calc _ ≤ |2 * (1 - 2 * X) * cheb X 1 (m + 1)| + |1 ^ 2 * cheb X 1 m| := abs_sub _ _
      _ ≤ (4 * X - 2) * (4 * X) ^ (m + 1) + (4 * X) ^ m := by
        rw [one_pow, one_mul]; exact add_le_add e h1
      _ = (4 * X) ^ (m + 2) - (8 * X - 1) * (4 * X) ^ m := by ring
      _ ≤ _ := sub_le_self _ (mul_nonneg (by linarith) hp)

/-- The normalised kernel `D(s) = ± T_M(s) / (M s)` with `M = 2 m + 1`. -/
noncomputable def ker (m : ℕ) (s : ℝ) : ℝ := cheb (s ^ 2) 1 m / (2 * m + 1)

lemma continuous_ker (m : ℕ) : Continuous (ker m) := by
  unfold ker
  exact ((continuous_cheb m).comp
    (by fun_prop : Continuous fun s : ℝ ↦ (s ^ 2, (1 : ℝ)))).div_const _

lemma ker_zero (m : ℕ) : ker m 0 = 1 := by
  rw [ker, show (0 : ℝ) ^ 2 = 0 by norm_num, cheb_zero_one, div_self (by positivity)]

lemma sin_mul_ker (φ : ℝ) (m : ℕ) :
    (2 * m + 1) * (Real.sin φ * ker m (Real.sin φ)) = Real.sin ((2 * m + 1) * φ) := by
  rw [← sin_mul_cheb, ker]; field_simp

lemma mul_ker {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (m : ℕ) :
    (2 * m + 1) * (s * ker m s) = Real.sin ((2 * m + 1) * Real.arcsin s) := by
  have := sin_mul_ker (Real.arcsin s) m
  rwa [Real.sin_arcsin (by linarith) h1] at this

lemma abs_sin_nat_mul_le (φ : ℝ) (n : ℕ) : |Real.sin (n * φ)| ≤ n * |Real.sin φ| := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    rw [add_mul, one_mul, Real.sin_add]
    calc _ ≤ |Real.sin (n * φ) * Real.cos φ| + |Real.cos (n * φ) * Real.sin φ| := abs_add_le _ _
      _ ≤ |Real.sin (n * φ)| * 1 + 1 * |Real.sin φ| := by
        rw [abs_mul, abs_mul]
        gcongr
        · exact Real.abs_cos_le_one _
        · exact Real.abs_cos_le_one _
      _ ≤ _ := by linarith

/-- `M s |D(s)| ≤ 1` on `[0, 1]`. -/
lemma mul_abs_ker_le {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (m : ℕ) :
    (2 * m + 1) * s * |ker m s| ≤ 1 := by
  have h := Real.abs_sin_le_one ((2 * m + 1) * Real.arcsin s)
  rw [← mul_ker h0 h1, abs_mul, abs_mul, abs_of_nonneg h0,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * m + 1)] at h
  linarith

/-- `|D(s)| ≤ 1` on `[0, 1]`. -/
lemma abs_ker_le_one {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (m : ℕ) : |ker m s| ≤ 1 := by
  rcases h0.eq_or_lt with rfl | hs
  · simp [ker_zero]
  have h := abs_sin_nat_mul_le (Real.arcsin s) (2 * m + 1)
  push_cast at h
  rw [← mul_ker h0 h1, Real.sin_arcsin (by linarith) h1, abs_mul, abs_mul, abs_of_pos hs,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * m + 1)] at h
  have hM : (0 : ℝ) < 2 * m + 1 := by positivity
  have h2 := le_of_mul_le_mul_left h hM
  exact le_of_mul_le_mul_left (by linarith) hs

/-- `|a| ^ M |D(s)|` is small also for `s ≥ 1` if `2 s |a| ≤ 1`. -/
lemma pow_mul_ker_le {s a : ℝ} (h1 : 1 ≤ s) (ha : 0 ≤ a) (has : 2 * s * a ≤ 1) (m : ℕ) :
    (2 * m + 1) * s * (a ^ (2 * m + 1) * |ker m s|) ≤ 1 := by
  have hM : (0 : ℝ) < 2 * m + 1 := by positivity
  have h := abs_cheb_le (X := s ^ 2) (by nlinarith) m
  rw [ker, abs_div, abs_of_pos hM]
  calc _ = s * a ^ (2 * m + 1) * |cheb (s ^ 2) 1 m| := by field_simp
    _ ≤ s * a ^ (2 * m + 1) * (4 * s ^ 2) ^ m := by gcongr
    _ = (2 * s * a) ^ (2 * m) * (s * a) := by
      rw [show 4 * s ^ 2 = (2 * s) ^ 2 by ring, ← pow_mul]; ring
    _ ≤ 1 * 1 := by
      gcongr
      · exact pow_le_one₀ (by positivity) has
      · nlinarith [mul_nonneg (by linarith : 0 ≤ s) ha]
    _ = 1 := one_mul 1

/-- The arcsine is Lipschitz with constant `2` on `[0, 1/2]`. -/
lemma abs_arcsin_sub_le {s t : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1 / 2) (ht : 0 ≤ t) (ht' : t ≤ 1 / 2) :
    |Real.arcsin s - Real.arcsin t| ≤ 2 * |s - t| := by
  have key : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2), ‖1 / √(1 - x ^ 2)‖ ≤ 2 := by
    intro x hx
    have h : (1 / 2 : ℝ) ≤ √(1 - x ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith [hx.1, hx.2])
    rw [Real.norm_of_nonneg (by positivity), div_le_iff₀ (by linarith)]; linarith
  have := (convex_Icc (0 : ℝ) (1 / 2)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := Real.arcsin) (fun x hx ↦ (Real.hasDerivAt_arcsin (by linarith [hx.1])
      (by linarith [hx.2])).hasDerivWithinAt) key ⟨ht, ht'⟩ ⟨hs, hs'⟩
  simpa [Real.norm_eq_abs] using this

/-- The modulus of continuity of the kernel, used in place of a derivative bound. -/
lemma mul_abs_ker_sub_le {s t : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1 / 2) (ht : 0 ≤ t) (ht' : t ≤ 1 / 2)
    (m : ℕ) : s * |ker m s - ker m t| ≤ 3 * |s - t| := by
  have hM : (0 : ℝ) < 2 * m + 1 := by positivity
  have h1 : |s * ker m s - t * ker m t| ≤ 2 * |s - t| := by
    refine le_of_mul_le_mul_left ?_ hM
    rw [← abs_of_pos hM, ← abs_mul, mul_sub, mul_ker hs (by linarith), mul_ker ht (by linarith),
      abs_of_pos hM]
    have h2 := abs_arcsin_sub_le hs hs' ht ht'
    have h3 : |Real.sin ((2 * m + 1) * Real.arcsin s) - Real.sin ((2 * m + 1) * Real.arcsin t)| ≤
        |(2 * m + 1) * Real.arcsin s - (2 * m + 1) * Real.arcsin t| := by
      simpa [Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul
        ((2 * m + 1) * Real.arcsin s) ((2 * m + 1) * Real.arcsin t)
    rw [← mul_sub, abs_mul, abs_of_pos hM] at h3
    exact h3.trans (by gcongr)
  have h2 := abs_ker_le_one ht (by linarith) m
  rw [← abs_of_nonneg hs, ← abs_mul, abs_of_nonneg hs]
  calc _ = |(s * ker m s - t * ker m t) - (s - t) * ker m t| := by congr 1; ring
    _ ≤ |s * ker m s - t * ker m t| + |s - t| * |ker m t| := by
      rw [← abs_mul]; exact abs_sub _ _
    _ ≤ 2 * |s - t| + |s - t| * 1 := by gcongr
    _ = _ := by ring

/-- The kernel is at least `1/2` for `M s ≤ 1`. -/
lemma half_le_ker {s : ℝ} (h0 : 0 ≤ s) (m : ℕ) (hs : (2 * m + 1) * s ≤ 1) : 1 / 2 ≤ ker m s := by
  rcases h0.eq_or_lt with rfl | hpos
  · rw [ker_zero]; norm_num
  have hm : (0 : ℝ) ≤ m := by positivity
  have h1 : s ≤ 1 := by nlinarith
  have hπ := Real.pi_pos
  have hφ : 0 ≤ Real.arcsin s := Real.arcsin_nonneg.2 h0
  have hφ2 := Real.mul_le_sin hφ (Real.arcsin_le_pi_div_two s)
  have hφ3 := Real.sin_le hφ
  rw [Real.sin_arcsin (by linarith) h1] at hφ2 hφ3
  have hM : (0 : ℝ) < 2 * m + 1 := by positivity
  have h4 : (2 * m + 1) * Real.arcsin s ≤ Real.pi / 2 := by
    have : (2 * m + 1) * (2 / Real.pi * Real.arcsin s) ≤ 1 :=
      (mul_le_mul_of_nonneg_left hφ2 hM.le).trans hs
    rw [show (2 * m + 1) * (2 / Real.pi * Real.arcsin s) =
      ((2 * m + 1) * Real.arcsin s) / (Real.pi / 2) by field_simp,
      div_le_one (by positivity)] at this
    exact this
  have h5 := Real.mul_le_sin (by positivity) h4
  rw [← mul_ker h0 h1] at h5
  have h6 : 1 / 2 ≤ 2 / Real.pi := by
    rw [div_le_div_iff₀ (by norm_num) hπ]; linarith [Real.pi_le_four]
  have h7 : (2 * m + 1) * (s * (1 / 2)) ≤ (2 * m + 1) * (s * ker m s) := by
    refine le_trans ?_ h5
    calc _ ≤ (2 * m + 1) * (Real.arcsin s * (2 / Real.pi)) := by gcongr
      _ = _ := by ring
  exact le_of_mul_le_mul_left (le_of_mul_le_mul_left h7 hM) hpos

end KrooRateSmoothBodies
