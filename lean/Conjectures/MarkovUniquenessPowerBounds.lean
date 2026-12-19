import Mathlib.Tactic

/-!
# Power bounds for colliding Markoff maxima

Formalization of the partial theorem in `results/markov-uniqueness/power-bounds.md`.

Suppose `M` is the largest entry of two distinct sorted positive integer solutions
`(a, b, M)` and `(c, d, M)` of `x^2 + y^2 + z^2 = 3xyz`, and let `N` be the odd part of `M`.

1. `collision_factor_split`: `N = E F` with `E, F` coprime and `256 T^41 > (3M)^12`
   for `T = E` and `T = F`.
2. `collision_companion_bound`: for `D = 3M + 2` or `D = 3M - 2` and any power `p^e` of an
   odd prime dividing `D`, `M ≤ 10^12 (D / p^e)^11`.

The consequences `uniqueness_of_no_split`, `uniqueness_of_companion_test`,
`collision_factors_exceed` and `uniqueness_of_large_prime_power` give the sufficient tests
for uniqueness stated in the result.

The proof follows the written argument: Vieta descent and pairwise coprimality, the two norm
equations `U^2 + 3MUV + V^2 = M^4`, the allocation of odd prime blocks, the two successive
divisions (with the separate valuation argument at three when the first quotient vanishes),
and the companion estimate with its nearest-integer step. No external theorem is assumed.
-/

namespace MarkovUniquenessPowerBounds

/-- Coprimality from the absence of a common natural prime divisor. -/
lemma isCoprime_of_prime {x y : ℤ}
    (h : ∀ p : ℕ, p.Prime → (p:ℤ) ∣ x → (p:ℤ) ∣ y → False) : IsCoprime x y := by
  rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_eq_natAbs]
  apply Nat.coprime_of_dvd
  intro p hp h1 h2
  exact h p hp (Int.natCast_dvd.mpr h1) (Int.natCast_dvd.mpr h2)

lemma prime_dvd_of_dvd_sq {p : ℕ} (hp : p.Prime) {z : ℤ} (h : (p:ℤ) ∣ z ^ 2) :
    (p:ℤ) ∣ z :=
  (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow h

/-- One Vieta descent step for a sorted positive solution. -/
lemma descent {x y z : ℤ} (hx : 0 < x) (hxy : x ≤ y) (hyz : y ≤ z) (hy : 2 ≤ y)
    (h : x^2+y^2+z^2 = 3*x*y*z) : 0 < 3*x*y - z ∧ 3*x*y - z < y ∧ y < z := by
  have hz : 0 < z := by linarith
  have hprod : z * (3*x*y - z) = x^2 + y^2 := by linear_combination -h
  have h1 : 0 < 3*x*y - z := by
    by_contra hc
    have : z * (3*x*y - z) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hz.le (not_lt.mp hc)
    nlinarith
  have hneg : x^2 + 2*y^2 - 3*x*y^2 < 0 := by
    have h2 : x * x ≤ x * y := mul_le_mul_of_nonneg_left hxy hx.le
    have h3 : 0 < y * (x * (3*y - 1) - 2*y) := by
      apply mul_pos (by linarith)
      nlinarith
    nlinarith
  have hf : (y - z) * (y - (3*x*y - z)) < 0 := by
    have : (y - z) * (y - (3*x*y - z)) = x^2 + 2*y^2 - 3*x*y^2 := by
      linear_combination hprod
    rw [this]; exact hneg
  rcases mul_neg_iff.mp hf with ⟨h4, h5⟩ | ⟨h4, h5⟩
  · exact absurd h4 (by linarith)
  · exact ⟨h1, by linarith, by linarith⟩

lemma no_common_prime (p : ℕ) (hp : p.Prime) : ∀ n : ℕ, ∀ x y z : ℤ, 0 < x → x ≤ y →
    y ≤ z → x + y + z ≤ n → x^2+y^2+z^2 = 3*x*y*z → (p:ℤ) ∣ x → (p:ℤ) ∣ y →
    (p:ℤ) ∣ z → False := by
  intro n
  induction n with
  | zero => intro x y z hx hxy hyz hs; push_cast at hs; linarith
  | succ n ih =>
    intro x y z hx hxy hyz hs h px py pz
    by_cases hy : 2 ≤ y
    · obtain ⟨h1, h2, h3⟩ := descent hx hxy hyz hy h
      have pz' : (p:ℤ) ∣ 3*x*y - z := by
        exact Dvd.dvd.sub (Dvd.dvd.mul_left px _ |>.mul_right _) pz
      push_cast at hs
      rcases le_total x (3*x*y - z) with hle | hle
      · exact ih x (3*x*y-z) y hx hle h2.le (by linarith)
          (by linear_combination h) px pz' py
      · exact ih (3*x*y-z) x y h1 hle hxy (by linarith)
          (by linear_combination h) pz' px py
    · have hy1 : y = 1 := by omega
      subst hy1
      have := Int.le_of_dvd one_pos py
      have := hp.two_le
      omega

/-- Pairwise coprimality of a sorted positive Markoff triple. -/
lemma triple_coprime {x y z : ℤ} (hx : 0 < x) (hxy : x ≤ y) (hyz : y ≤ z)
    (h : x^2+y^2+z^2 = 3*x*y*z) :
    IsCoprime x y ∧ IsCoprime x z ∧ IsCoprime y z := by
  have key := fun p hp => no_common_prime p hp (x+y+z).toNat x y z hx hxy hyz
    (Int.self_le_toNat _) h
  refine ⟨?_, ?_, ?_⟩
  · refine isCoprime_of_prime fun p hp px py => key p hp px py ?_
    apply prime_dvd_of_dvd_sq hp
    have : z^2 = 3*x*y*z - x^2 - y^2 := by linear_combination h
    rw [this]
    exact ((px.mul_left _ |>.mul_right _ |>.mul_right _).sub
      (px.mul_left _ |> fun h => by simpa [sq] using h)).sub
      (py.mul_left _ |> fun h => by simpa [sq] using h)
  · refine isCoprime_of_prime fun p hp px pz => key p hp px ?_ pz
    apply prime_dvd_of_dvd_sq hp
    have : y^2 = 3*x*y*z - x^2 - z^2 := by linear_combination h
    rw [this]
    exact ((px.mul_left _ |>.mul_right _ |>.mul_right _).sub
      (px.mul_left _ |> fun h => by simpa [sq] using h)).sub
      (pz.mul_left _ |> fun h => by simpa [sq] using h)
  · refine isCoprime_of_prime fun p hp py pz => key p hp ?_ py pz
    apply prime_dvd_of_dvd_sq hp
    have : x^2 = 3*x*y*z - y^2 - z^2 := by linear_combination h
    rw [this]
    exact ((py.mul_left _ |>.mul_right _).sub
      (py.mul_left _ |> fun h => by simpa [sq] using h)).sub
      (pz.mul_left _ |> fun h => by simpa [sq] using h)

/-- Shape of a sorted positive Markoff triple. -/
lemma sorted_cases {x y z : ℤ} (hx : 0 < x) (hxy : x ≤ y) (hyz : y ≤ z)
    (h : x^2+y^2+z^2 = 3*x*y*z) :
    (x = 1 ∧ y = 1 ∧ (z = 1 ∨ z = 2)) ∨
      (2 ≤ y ∧ x < y ∧ y < z ∧ x*y ≤ z ∧ z ≤ 3*x*y) := by
  by_cases hy : 2 ≤ y
  · obtain ⟨h1, h2, h3⟩ := descent hx hxy hyz hy h
    right
    refine ⟨hy, ?_, h3, by nlinarith, by nlinarith⟩
    rcases lt_or_eq_of_le hxy with hlt | heq
    · exact hlt
    · exfalso
      have hc := (triple_coprime hx hxy hyz h).1
      rw [heq, isCoprime_self, Int.isUnit_iff] at hc
      rcases hc with hc | hc <;> omega
  · left
    have hy1 : y = 1 := by omega
    have hx1 : x = 1 := by omega
    subst hy1 hx1
    refine ⟨rfl, rfl, ?_⟩
    have : (z - 1) * (z - 2) = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h' | h'
    · left; linarith
    · right; linarith

/-! ## The two successive divisions -/

lemma division_ordered {x y T M : ℤ} (hx : 0 < x) (hxy : x ≤ y) (hT : 0 < T)
    (hcop : IsCoprime x y) (hTM : T ∣ M) (h3 : ¬ (3:ℤ) ∣ M)
    (h : x^2 + y^2 + 3*M*x*y = T^4) : T^7 ≤ 256 * (x*y)^12 := by
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  obtain ⟨K, hK⟩ := hTM
  obtain ⟨u, hu⟩ : ∃ u, x^2 + y^2 = T*u :=
    ⟨T^3 - 3*K*x*y, by rw [hK] at h; linear_combination h⟩
  have hu0 : 0 < u := by
    by_contra hc
    have : T * u ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hT.le (not_lt.mp hc)
    nlinarith
  have hcxu : IsCoprime x u := by
    have h1 : IsCoprime x (y^2 + x * x) := (hcop.pow_right (n := 2)).add_mul_left_right x
    have h2 : y^2 + x*x = T*u := by rw [← hu]; ring
    rw [h2] at h1
    exact h1.of_mul_right_right
  have hydiv : y ∣ x^2 * (u^4 - x^6) := by
    have h4 : (T*u)^4 = (x^2+y^2)^4 := by rw [hu]
    refine ⟨y*(4*x^6 + 6*x^4*y^2 + 4*x^2*y^4 + y^6) - (y + 3*M*x)*u^4, ?_⟩
    linear_combination u^4 * h + h4
  obtain ⟨v, hv⟩ : y ∣ u^4 - x^6 :=
    (hcop.symm.pow_right (n := 2)).dvd_of_dvd_mul_left hydiv
  have key : x^2 * (v^2 + x^10) = u * (T*v^2 - u^7 + 2*u^3*x^6) := by
    linear_combination v^2 * hu + (u^4 - x^6 + y*v) * hv
  have hudvd : u ∣ v^2 + x^10 :=
    (hcxu.symm.pow_right (n := 2)).dvd_of_dvd_mul_left (Dvd.intro _ key.symm)
  -- the bound y^2 ≤ 2 x^12 u^7
  have hx12 : 1 ≤ x^12 := one_le_pow₀ (by linarith)
  have hu7 : 1 ≤ u^7 := one_le_pow₀ (by linarith)
  have hyb : y^2 ≤ 2 * x^12 * u^7 := by
    rcases lt_trichotomy v 0 with hv0 | hv0 | hv0
    · have h1 : y ≤ x^6 := by
        have : y * v ≤ -y := by nlinarith
        have : 0 ≤ u^4 := by positivity
        nlinarith
      have h2 : y^2 ≤ x^12 := by
        have := pow_le_pow_left₀ hy.le h1 2
        calc y^2 ≤ (x^6)^2 := this
          _ = x^12 := by ring
      nlinarith
    · exfalso
      subst hv0
      have hux : u^4 = x^6 := by linarith
      have hx1 : x = 1 := by
        have hc : IsCoprime (x^6) (u^4) := hcxu.pow
        rw [hux, isCoprime_self, Int.isUnit_iff] at hc
        rcases hc with hc | hc
        · exact (pow_eq_one_iff_of_nonneg hx.le (by norm_num)).mp hc
        · have : 0 ≤ x^6 := by positivity
          linarith
      subst hx1
      have hu1 : u = 1 := by
        have : u^4 = 1 := by linarith
        exact (pow_eq_one_iff_of_nonneg hu0.le (by norm_num)).mp this
      subst hu1
      -- T = 1 + y^2
      have hT' : T = 1 + y^2 := by linarith
      have e1 : T * (3*K*y) = T * (T^3 - 1) := by rw [hK] at h; linear_combination h + hT'
      have e2 : 3*K*y = T^3 - 1 := mul_left_cancel₀ hT.ne' e1
      rw [hT'] at e2
      have e3 : y * (3*K) = y * (y*(3 + 3*y^2 + y^4)) := by linear_combination e2
      have e4 : 3*K = y*(3 + 3*y^2 + y^4) := mul_left_cancel₀ hy.ne' e3
      have h3y : (3:ℤ) ∣ y := by
        have : (3:ℤ) ∣ y^5 := by
          refine ⟨K - y - y^3, ?_⟩
          linear_combination -e4
        exact Int.prime_three.dvd_of_dvd_pow this
      obtain ⟨w, hw⟩ := h3y
      subst hw
      apply h3
      refine ⟨T * (w*(1 + 9*w^2 + 27*w^4)), ?_⟩
      rw [hK]
      have : K = 3 * (w*(1 + 9*w^2 + 27*w^4)) := by
        have : (3:ℤ) * K = 3 * (3 * (w*(1 + 9*w^2 + 27*w^4))) := by linear_combination e4
        exact mul_left_cancel₀ (by norm_num) this
      rw [this]; ring
    · have h1 : y * v ≤ u^4 := by
        have : 0 ≤ x^6 := by positivity
        linarith
      have h2 : u ≤ v^2 + x^10 := Int.le_of_dvd (by positivity) hudvd
      have hv1 : 1 ≤ v^2 := by nlinarith
      have h3' : (y*v)^2 ≤ (u^4)^2 := pow_le_pow_left₀ (by positivity) h1 2
      have h4 : u^8 ≤ u^7 * (v^2 + x^10) := by
        have := mul_le_mul_of_nonneg_left h2 (by positivity : (0:ℤ) ≤ u^7)
        calc u^8 = u^7 * u := by ring
          _ ≤ _ := this
      have hx10 : x^10 ≤ x^12 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have h5 : v^2 + x^10 ≤ v^2 * (2 * x^12) := by nlinarith
      have h6 : y^2 * v^2 ≤ (2 * x^12 * u^7) * v^2 := by
        have := mul_le_mul_of_nonneg_left h5 (by positivity : (0:ℤ) ≤ u^7)
        calc y^2 * v^2 = (y*v)^2 := by ring
          _ ≤ (u^4)^2 := h3'
          _ = u^8 := by ring
          _ ≤ u^7 * (v^2 + x^10) := h4
          _ ≤ u^7 * (v^2 * (2 * x^12)) := this
          _ = _ := by ring
      exact le_of_mul_le_mul_right h6 (by positivity)
  have hTu : T * u ≤ 2 * y^2 := by nlinarith
  have h7 : (T*u)^7 ≤ (2*y^2)^7 := pow_le_pow_left₀ (by positivity) hTu 7
  have h8 : (y^2)^6 * y^2 ≤ (y^2)^6 * (2 * x^12 * u^7) :=
    mul_le_mul_of_nonneg_left hyb (by positivity)
  have h9 : T^7 * u^7 ≤ (256 * (x*y)^12) * u^7 := by
    calc T^7 * u^7 = (T*u)^7 := by ring
      _ ≤ (2*y^2)^7 := h7
      _ = 128 * ((y^2)^6 * y^2) := by ring
      _ ≤ 128 * ((y^2)^6 * (2 * x^12 * u^7)) := by linarith
      _ = _ := by ring
  exact le_of_mul_le_mul_right h9 (by positivity)

/-- The first assertion for one norm equation: `256 T^41 > (3M)^12`. -/
lemma division_bound {x y T M : ℤ} (hx : 0 < x) (hy : 0 < y) (hT : 0 < T) (hM : 0 < M)
    (hcop : IsCoprime x y) (hTM : T ∣ M) (h3 : ¬ (3:ℤ) ∣ M)
    (h : x^2 + y^2 + 3*M*x*y = T^4) : (3*M)^12 < 256 * T^41 := by
  have h7 : T^7 ≤ 256 * (x*y)^12 := by
    rcases le_total x y with hxy | hxy
    · exact division_ordered hx hxy hT hcop hTM h3 h
    · have := division_ordered hy hxy hT hcop.symm hTM h3 (by linear_combination h)
      simpa [mul_comm] using this
  have hlt : 3*M*x*y < T^4 := by nlinarith
  have h12 : (3*M*x*y)^12 < (T^4)^12 :=
    pow_lt_pow_left₀ hlt (by positivity) (by norm_num)
  have : (3*M)^12 * T^7 < (256 * T^41) * T^7 := by
    calc (3*M)^12 * T^7 ≤ (3*M)^12 * (256 * (x*y)^12) :=
          mul_le_mul_of_nonneg_left h7 (by positivity)
      _ = 256 * (3*M*x*y)^12 := by ring
      _ < 256 * (T^4)^12 := by linarith
      _ = _ := by ring
  exact lt_of_mul_lt_mul_right this (by positivity)


/-! ## Collisions and the factor split -/

/-- A normalized collision: two Markoff triples `(a,b,M)`, `(c,d,M)` with
`a < c < d < b < M`. -/
structure Collision (a b c d M : ℤ) : Prop where
  ha : 0 < a
  hac : a < c
  hcd : c < d
  hdb : d < b
  hbM : b < M
  e1 : a^2 + b^2 + M^2 = 3*a*b*M
  e2 : c^2 + d^2 + M^2 = 3*c*d*M

lemma not_unit_of_dvd {p : ℕ} (hp : p.Prime) {x M : ℤ} (hx : IsCoprime x M)
    (h1 : (p:ℤ) ∣ x) (h2 : (p:ℤ) ∣ M) : False := by
  have := hx.isUnit_of_dvd' h1 h2
  rw [Int.isUnit_iff] at this
  have := hp.two_le
  omega

lemma zmod3_aux : ∀ x y : ZMod 3, x^2 + y^2 = 0 → x = 0 := by decide

namespace Collision

variable {a b c d M : ℤ} (hC : Collision a b c d M)
include hC

lemma hc : 0 < c := lt_trans hC.ha hC.hac
lemma hd : 0 < d := lt_trans hC.hc hC.hcd
lemma hb : 0 < b := lt_trans hC.hd hC.hdb
lemma hM : 0 < M := lt_trans hC.hb hC.hbM

lemma cop1 : IsCoprime a b ∧ IsCoprime a M ∧ IsCoprime b M :=
  triple_coprime hC.ha (by linarith [hC.hac, hC.hcd, hC.hdb]) hC.hbM.le hC.e1

lemma cop2 : IsCoprime c d ∧ IsCoprime c M ∧ IsCoprime d M :=
  triple_coprime hC.hc hC.hcd.le (by linarith [hC.hdb, hC.hbM]) hC.e2

lemma shape1 : 2 ≤ b ∧ a*b ≤ M ∧ M ≤ 3*a*b := by
  rcases sorted_cases hC.ha (by linarith [hC.hac, hC.hcd, hC.hdb]) hC.hbM.le hC.e1 with
    h | h
  · exfalso; have := hC.hac; have := hC.hcd; have := hC.hdb; omega
  · exact ⟨h.1, h.2.2.2.1, h.2.2.2.2⟩

lemma shape2 : c*d ≤ M ∧ M ≤ 3*c*d := by
  rcases sorted_cases hC.hc hC.hcd.le (by linarith [hC.hdb, hC.hbM]) hC.e2 with h | h
  · exfalso; have := hC.ha; have := hC.hac; have := hC.hcd; omega
  · exact ⟨h.2.2.2.1, h.2.2.2.2⟩

lemma hM3 : 3 ≤ M := by have := hC.shape1.1; have := hC.hbM; omega

lemma not3 : ¬ (3:ℤ) ∣ M := by
  intro h3
  have hsum : (3:ℤ) ∣ a^2 + b^2 := by
    obtain ⟨k, hk⟩ := h3
    exact ⟨k * (3*a*b - M), by linear_combination hC.e1 + (3*a*b - M) * hk⟩
  have hz : ((a^2 + b^2 : ℤ) : ZMod 3) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr hsum
  push_cast at hz
  have ha3 : ((a:ℤ) : ZMod 3) = 0 := zmod3_aux _ _ hz
  have hb3 : ((b:ℤ) : ZMod 3) = 0 := zmod3_aux _ _ (by rw [add_comm]; exact hz)
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at ha3 hb3
  have := hC.cop1.1.isUnit_of_dvd' (by exact_mod_cast ha3) (by exact_mod_cast hb3)
  rw [Int.isUnit_iff] at this; omega

lemma posA : 0 < b*d - a*c := by
  nlinarith [hC.ha, hC.hac, hC.hcd, hC.hdb, hC.hc, hC.hd]
lemma posB : 0 < b*c - a*d := by
  nlinarith [hC.ha, hC.hac, hC.hcd, hC.hdb, hC.hc, hC.hd]
lemma posA' : 0 < 3*M*a*c - b*c - a*d := by
  have h1 : b*c < M*c := mul_lt_mul_of_pos_right hC.hbM hC.hc
  have h2 : a*d < a*M := mul_lt_mul_of_pos_left (by linarith [hC.hdb, hC.hbM]) hC.ha
  have h3 : 0 < M*(a*c - a - c) + M*(2*a*c) := by
    have := hC.hM; have := hC.ha; have := hC.hc
    have : 0 ≤ a*c - a - c + 1 := by nlinarith
    nlinarith
  nlinarith
lemma posB' : 0 < 3*M*a*d - a*c - b*d := by
  have h1 : a*c < a*M := mul_lt_mul_of_pos_left (by linarith [hC.hcd, hC.hdb, hC.hbM]) hC.ha
  have h2 : b*d < M*d := mul_lt_mul_of_pos_right hC.hbM hC.hd
  have := hC.hM; have := hC.ha; have := hC.hd
  have : 0 ≤ a*d - a - d + 1 := by nlinarith
  nlinarith

lemma normA : (b*d - a*c)^2 + 3*M*(b*d - a*c)*(3*M*a*c - b*c - a*d)
    + (3*M*a*c - b*c - a*d)^2 = M^4 := by
  linear_combination (c^2 + d^2 - 3*M*c*d) * hC.e1 + (-M^2) * hC.e2

lemma normB : (b*c - a*d)^2 + 3*M*(b*c - a*d)*(3*M*a*d - a*c - b*d)
    + (3*M*a*d - a*c - b*d)^2 = M^4 := by
  linear_combination (c^2 + d^2 - 3*M*c*d) * hC.e1 + (-M^2) * hC.e2

lemma srin : (b*d - a*c) * (b*c - a*d) = M^2 * (a*b - c*d) := by
  linear_combination (c*d) * hC.e1 - (a*b) * hC.e2

/-- No odd prime dividing `M` divides both `A` and `B`. -/
lemma not_both {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hpM : (p:ℤ) ∣ M)
    (hA : (p:ℤ) ∣ b*d - a*c) (hB : (p:ℤ) ∣ b*c - a*d) : False := by
  have hpp := Nat.prime_iff_prime_int.mp hp
  have h1 : (p:ℤ) ∣ c * d * (b^2 - a^2) := by
    have : c * d * (b^2 - a^2) = b*d*(b*c - a*d) + a*d*(b*d - a*c) := by ring
    rw [this]; exact (hB.mul_left _).add (hA.mul_left _)
  rcases hpp.dvd_or_dvd h1 with h2 | h2
  · rcases hpp.dvd_or_dvd h2 with h3 | h3
    · exact not_unit_of_dvd hp hC.cop2.2.1 h3 hpM
    · exact not_unit_of_dvd hp hC.cop2.2.2 h3 hpM
  · have h4 : (p:ℤ) ∣ a^2 + b^2 := by
      obtain ⟨k, hk⟩ := hpM
      exact ⟨k * (3*a*b - M), by linear_combination hC.e1 + (3*a*b - M) * hk⟩
    have h5 : (p:ℤ) ∣ 2 * b^2 := by
      have : 2 * b^2 = (b^2 - a^2) + (a^2 + b^2) := by ring
      rw [this]; exact h2.add h4
    rcases hpp.dvd_or_dvd h5 with h6 | h6
    · have : (p:ℤ) ≤ 2 := Int.le_of_dvd (by norm_num) h6
      have := hp.two_le; omega
    · exact not_unit_of_dvd hp hC.cop1.2.2 (prime_dvd_of_dvd_sq hp h6) hpM

end Collision

/-- Removing an odd square factor from the second entry of a norm pair. -/
lemma odd_sq_dvd {g U V M : ℤ} (hg : IsCoprime g 2) (hU : g^2 ∣ U) (hM : g ∣ M)
    (h : U^2 + 3*M*U*V + V^2 = M^4) : g^2 ∣ V := by
  obtain ⟨U₁, rfl⟩ := hU
  obtain ⟨M₁, rfl⟩ := hM
  have h1 : (g^2)^2 ∣ (2*V + 3*g^3*M₁*U₁)^2 :=
    ⟨4*(M₁^4 - U₁^2) + 9*g^2*M₁^2*U₁^2, by linear_combination 4*h⟩
  have h2 : g^2 ∣ 2*V + 3*g^3*M₁*U₁ := (Int.pow_dvd_pow_iff two_ne_zero).mp h1
  have h3 : g^2 ∣ V * 2 := by
    have : g^2 ∣ 3*g^3*M₁*U₁ := ⟨3*g*M₁*U₁, by ring⟩
    have h4 := h2.sub this
    simpa [mul_comm] using h4
  exact (hg.pow_left).dvd_of_dvd_mul_right h3

lemma odd_isCoprime_two {n : ℕ} (hn : Odd n) : IsCoprime (n:ℤ) 2 := by
  obtain ⟨k, rfl⟩ := hn
  exact ⟨1, -(k:ℤ), by push_cast; ring⟩


lemma zmod8_odd_sq : ∀ t : ZMod 8, (2*t+1)^2 = 1 := by decide

lemma zmod8_key : ∀ x y n : ZMod 8, x^2 = 1 → y^2 = 1 → n^2 = 1 →
    x^2 + y^2 + (2*n)^2 = 3*x*y*(2*n) → 2*(x*y*n) = 2 := by decide

lemma zmod4_key : ∀ a b c d n : ZMod 4, a*b*n = 1 → c*d*n = 1 →
    b*d - a*c = 0 ∧ b*c - a*d = 0 ∧ 3*(2*n)*a*c - b*c - a*d = 0 ∧
      3*(2*n)*a*d - a*c - b*d = 0 := by decide

lemma odd_sq_zmod8 {x : ℤ} (hx : Odd x) : ((x:ℤ) : ZMod 8)^2 = 1 := by
  obtain ⟨k, rfl⟩ := hx
  push_cast
  exact zmod8_odd_sq _

lemma odd_of_coprime_even {x M : ℤ} (hx : IsCoprime x M) (hM : (2:ℤ) ∣ M) : Odd x := by
  rw [← Int.not_even_iff_odd, even_iff_two_dvd]
  intro h2
  exact not_unit_of_dvd Nat.prime_two hx (by exact_mod_cast h2) (by exact_mod_cast hM)

lemma triple_mod4 {x y M N : ℤ} (hx : Odd x) (hy : Odd y) (hN : Odd N) (hMN : M = 2*N)
    (h : x^2 + y^2 + M^2 = 3*x*y*M) : ((x:ℤ) : ZMod 4) * (y:ZMod 4) * (N:ZMod 4) = 1 := by
  have h8 : ((x:ℤ):ZMod 8)^2 + (y:ZMod 8)^2 + (2*(N:ZMod 8))^2 =
      3*(x:ZMod 8)*(y:ZMod 8)*(2*(N:ZMod 8)) := by
    have := congrArg (fun t : ℤ => (t : ZMod 8)) h
    simp only [hMN] at this
    push_cast at this
    exact this
  have h2 := zmod8_key _ _ _ (odd_sq_zmod8 hx) (odd_sq_zmod8 hy) (odd_sq_zmod8 hN) h8
  have hd : (8:ℤ) ∣ 2*(x*y*N) - 2 := by
    have : ((2*(x*y*N) - 2 : ℤ) : ZMod 8) = 0 := by push_cast; rw [h2]; ring
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mp this
  have hd4 : (4:ℤ) ∣ x*y*N - 1 := by
    obtain ⟨k, hk⟩ := hd
    exact ⟨k, by linarith⟩
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd (x*y*N - 1) 4).mpr (by exact_mod_cast hd4)
  push_cast at this
  linear_combination this

namespace Collision

variable {a b c d M : ℤ} (hC : Collision a b c d M)
include hC

/-- For even `M = 2N`, all four entries of the two norm pairs are divisible by `4`. -/
lemma even_div {N : ℤ} (hN : Odd N) (hMN : M = 2*N) :
    (4:ℤ) ∣ b*d - a*c ∧ (4:ℤ) ∣ 3*M*a*c - b*c - a*d ∧ (4:ℤ) ∣ b*c - a*d ∧
      (4:ℤ) ∣ 3*M*a*d - a*c - b*d := by
  have h2M : (2:ℤ) ∣ M := ⟨N, hMN⟩
  have oa := odd_of_coprime_even hC.cop1.2.1 h2M
  have ob := odd_of_coprime_even hC.cop1.2.2 h2M
  have oc := odd_of_coprime_even hC.cop2.2.1 h2M
  have od := odd_of_coprime_even hC.cop2.2.2 h2M
  have k1 := triple_mod4 oa ob hN hMN hC.e1
  have k2 := triple_mod4 oc od hN hMN hC.e2
  obtain ⟨r1, r2, r3, r4⟩ := zmod4_key _ _ _ _ _ k1 k2
  have cast4 : ∀ t : ℤ, ((t:ℤ) : ZMod 4) = 0 → (4:ℤ) ∣ t := fun t ht =>
    by exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd t 4).mp ht
  refine ⟨cast4 _ (by push_cast; exact r1), cast4 _ ?_, cast4 _ (by push_cast; exact r2),
    cast4 _ ?_⟩
  · rw [hMN]; push_cast; linear_combination r3
  · rw [hMN]; push_cast; linear_combination r4

end Collision

lemma pair_bound {M U V : ℤ} {E F : ℕ} (s : ℤ) (hs : s = 1 ∨ s = 2) (hFodd : Odd F)
    (hE0 : 0 < E) (hMg : M = s * F * E) (hM : 0 < M) (h3 : ¬ (3:ℤ) ∣ M)
    (hU : 0 < U) (hV : 0 < V) (hnorm : U^2 + 3*M*U*V + V^2 = M^4)
    (hsU : s^2 ∣ U) (hsV : s^2 ∣ V) (hFU : (F:ℤ)^2 ∣ U)
    (hgood : ∀ p : ℕ, p.Prime → (p:ℤ) ∣ U → (p:ℤ) ∣ E → False) :
    (3*M)^12 < 256 * (E:ℤ)^41 := by
  have hcopF2 : IsCoprime (F:ℤ) 2 := odd_isCoprime_two hFodd
  have hcop : IsCoprime (s^2) ((F:ℤ)^2) := by
    rcases hs with rfl | rfl
    · simp only [one_pow]; exact isCoprime_one_left
    · exact (hcopF2.symm.pow)
  have hFM : (F:ℤ) ∣ M := ⟨s * E, by rw [hMg]; ring⟩
  have hFV : (F:ℤ)^2 ∣ V := odd_sq_dvd hcopF2 hFU hFM hnorm
  have hgU : (s * F)^2 ∣ U := by rw [mul_pow]; exact hcop.mul_dvd hsU hFU
  have hgV : (s * F)^2 ∣ V := by rw [mul_pow]; exact hcop.mul_dvd hsV hFV
  have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have hF0 : (F:ℤ) ≠ 0 := by
    have : F ≠ 0 := by rintro rfl; simp at hFodd
    exact_mod_cast this
  have hg0 : s * (F:ℤ) ≠ 0 := mul_ne_zero hs0 hF0
  obtain ⟨x, hx⟩ := hgU
  obtain ⟨y, hy⟩ := hgV
  have heq : x^2 + y^2 + 3*M*x*y = (E:ℤ)^4 := by
    have : ((s*F)^2)^2 * (x^2 + y^2 + 3*M*x*y) = ((s*F)^2)^2 * (E:ℤ)^4 := by
      rw [hx, hy] at hnorm
      rw [hMg] at hnorm ⊢
      linear_combination hnorm
    exact mul_left_cancel₀ (pow_ne_zero _ (pow_ne_zero _ hg0)) this
  have hg2 : 0 < (s*F)^2 := by positivity
  have hx0 : 0 < x := by
    by_contra hc
    have : (s*F)^2 * x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hg2.le (not_lt.mp hc)
    linarith
  have hy0 : 0 < y := by
    by_contra hc
    have : (s*F)^2 * y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hg2.le (not_lt.mp hc)
    linarith
  have hcxy : IsCoprime x y := by
    refine isCoprime_of_prime fun p hp px py => ?_
    have hpE4 : (p:ℤ) ∣ (E:ℤ)^4 := by
      rw [← heq]
      exact ((dvd_pow px two_ne_zero).add (dvd_pow py two_ne_zero)).add
        ((px.mul_left _).mul_right _)
    have hpE : (p:ℤ) ∣ E := (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow hpE4
    exact hgood p hp (by rw [hx]; exact px.mul_left _) hpE
  have hEM : (E:ℤ) ∣ M := ⟨s * F, by rw [hMg]; ring⟩
  exact division_bound hx0 hy0 (by exact_mod_cast hE0) hM hcxy hEM h3 heq

namespace Collision

variable {a b c d M : ℤ} (hC : Collision a b c d M)
include hC

lemma part1_core (s : ℤ) (N : ℕ) (hs : s = 1 ∨ s = 2) (hN : Odd N) (hMN : M = s * N)
    (hs4 : s^2 ∣ b*d - a*c ∧ s^2 ∣ 3*M*a*c - b*c - a*d ∧ s^2 ∣ b*c - a*d ∧
      s^2 ∣ 3*M*a*d - a*c - b*d) :
    ∃ E F : ℕ, Nat.Coprime E F ∧ E * F = N ∧ (3*M)^12 < 256 * (E:ℤ)^41 ∧
      (3*M)^12 < 256 * (F:ℤ)^41 := by
  set A := b*d - a*c with hAdef
  set B := b*c - a*d with hBdef
  set E : ℕ := Int.gcd (N:ℤ) B with hEdef
  set F : ℕ := Int.gcd (N:ℤ) A with hFdef
  have hEN : E ∣ N := by
    have := Int.gcd_dvd_left (N:ℤ) B
    exact_mod_cast this
  have hFN : F ∣ N := by
    have := Int.gcd_dvd_left (N:ℤ) A
    exact_mod_cast this
  have hEB : (E:ℤ) ∣ B := Int.gcd_dvd_right _ _
  have hFA : (F:ℤ) ∣ A := Int.gcd_dvd_right _ _
  have hNM : (N:ℤ) ∣ M := ⟨s, by rw [hMN]; ring⟩
  have hbad : ∀ p : ℕ, p.Prime → (p:ℤ) ∣ N → (p:ℤ) ∣ A → (p:ℤ) ∣ B → False := by
    intro p hp hpN hpA hpB
    have hp2 : p ≠ 2 := by
      rintro rfl
      have : 2 ∣ N := by exact_mod_cast hpN
      exact (Nat.not_even_iff_odd.mpr hN) (even_iff_two_dvd.mpr this)
    exact hC.not_both hp hp2 (hpN.trans hNM) hpA hpB
  have hcopEF : Nat.Coprime E F := by
    apply Nat.coprime_of_dvd
    intro p hp hpE hpF
    exact hbad p hp (by exact_mod_cast hpE.trans hEN)
      ((Int.natCast_dvd_natCast.mpr hpF).trans hFA) ((Int.natCast_dvd_natCast.mpr hpE).trans hEB)
  have hN2 : (N:ℤ)^2 ∣ A * B := by
    refine ⟨s^2 * (a*b - c*d), ?_⟩
    rw [hAdef, hBdef, hC.srin, hMN]; ring
  have hEF : E * F = N := by
    apply Nat.dvd_antisymm (Nat.Coprime.mul_dvd_of_dvd_of_dvd hcopEF hEN hFN)
    have h1 : N ∣ A.natAbs * B.natAbs := by
      rw [← Int.natAbs_mul]
      exact Int.natCast_dvd.mp ((dvd_pow_self (N:ℤ) two_ne_zero).trans hN2)
    have h2 := Nat.dvd_gcd_mul_gcd_iff_dvd_mul.mpr h1
    have hE' : E = Nat.gcd N B.natAbs := by rw [hEdef, Int.gcd_eq_natAbs]; simp
    have hF' : F = Nat.gcd N A.natAbs := by rw [hFdef, Int.gcd_eq_natAbs]; simp
    rw [hE', hF', mul_comm]
    exact h2
  have hcopFB : IsCoprime ((F:ℤ)^2) B := by
    refine IsCoprime.pow_left (isCoprime_of_prime fun p hp hpF hpB => ?_)
    exact hbad p hp (hpF.trans (by exact_mod_cast hFN)) (hpF.trans hFA) hpB
  have hcopEA : IsCoprime ((E:ℤ)^2) A := by
    refine IsCoprime.pow_left (isCoprime_of_prime fun p hp hpE hpA => ?_)
    exact hbad p hp (hpE.trans (by exact_mod_cast hEN)) hpA (hpE.trans hEB)
  have hF2A : (F:ℤ)^2 ∣ A := by
    have : (F:ℤ)^2 ∣ A * B :=
      (pow_dvd_pow_of_dvd (by exact_mod_cast hFN) 2).trans hN2
    exact hcopFB.dvd_of_dvd_mul_right this
  have hE2B : (E:ℤ)^2 ∣ B := by
    have : (E:ℤ)^2 ∣ A * B :=
      (pow_dvd_pow_of_dvd (by exact_mod_cast hEN) 2).trans hN2
    exact hcopEA.dvd_of_dvd_mul_left this
  have hN0 : 0 < N := hN.pos
  have hE0 : 0 < E := Nat.pos_of_ne_zero (by rintro h; rw [h] at hEF; omega)
  have hF0 : 0 < F := Nat.pos_of_ne_zero (by rintro h; rw [h] at hEF; omega)
  have hEodd : Odd E := Odd.of_dvd_nat hN hEN
  have hFodd : Odd F := Odd.of_dvd_nat hN hFN
  have hMsEF : M = s * F * E := by
    rw [hMN, ← hEF]; push_cast; ring
  refine ⟨E, F, hcopEF, hEF, ?_, ?_⟩
  · exact pair_bound s hs hFodd hE0 hMsEF hC.hM hC.not3 hC.posA hC.posA' hC.normA
      hs4.1 hs4.2.1 hF2A (fun p hp hpA hpE =>
        hbad p hp (hpE.trans (by exact_mod_cast hEN)) hpA (hpE.trans hEB))
  · exact pair_bound s hs hEodd hF0 (by rw [hMsEF]; ring) hC.hM hC.not3 hC.posB hC.posB'
      hC.normB hs4.2.2.1 hs4.2.2.2 hE2B (fun p hp hpB hpF =>
        hbad p hp (hpF.trans (by exact_mod_cast hFN)) (hpF.trans hFA) hpB)

end Collision


/-! ## The companion estimate -/

lemma abs_sign_mul {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) (x : ℤ) : |σ * x| = |x| := by
  rcases hσ with rfl | rfl <;> simp

lemma sign_sq {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) : σ^2 = 1 := by
  rcases hσ with rfl | rfl <;> norm_num

/-- The integer `t = q^2 f_a(3k/q)` never vanishes: `9a^2-4` is not a square. -/
lemma t_ne_zero {a k q : ℤ} (ha : 0 < a) (hq : 0 < q) : 9*k^2 - 9*a*k*q + q^2 ≠ 0 := by
  intro h
  have h1 : (18*k - 9*a*q)^2 = (3*q)^2 * (9*a^2 - 4) := by linear_combination 36*h
  have h2 : (3*q)^2 ∣ (18*k - 9*a*q)^2 := ⟨_, h1⟩
  obtain ⟨l, hl⟩ := (Int.pow_dvd_pow_iff two_ne_zero).mp h2
  have h3 : (3*q)^2 * l^2 = (3*q)^2 * (9*a^2 - 4) := by rw [← h1, hl]; ring
  have h4 : l^2 = 9*a^2 - 4 := mul_left_cancel₀ (by positivity) h3
  have h5 := sq_abs l
  have h6 := abs_nonneg l
  rcases le_or_gt |l| (3*a - 1) with h7 | h7
  · have : |l|^2 ≤ (3*a-1)^2 := pow_le_pow_left₀ h6 h7 2
    nlinarith
  · have : 3*a ≤ |l| := by omega
    have : (3*a)^2 ≤ |l|^2 := pow_le_pow_left₀ (by linarith) this 2
    nlinarith

lemma lem_SW {a b c d M σ τ : ℤ} (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1)
    (ha : 0 < a) (hac : a < c) (hcd : c < d) (hdb : d < b)
    (hab : a*b ≤ M) (hcdM : c*d ≤ M) : a * ((b + σ*a) + τ*(d + σ*c)) ≤ 4*M := by
  have hc : 0 < c := by linarith
  have h1 : a * a ≤ a * b := mul_le_mul_of_nonneg_left (by linarith) ha.le
  have h2 : a * (c + d) ≤ c * (c + d) := mul_le_mul_of_nonneg_right hac.le (by linarith)
  have h3 : c * c ≤ c * d := mul_le_mul_of_nonneg_left hcd.le hc.le
  have h4 : a * d ≤ c * d := mul_le_mul_of_nonneg_right hac.le (by linarith)
  have h5 : 0 ≤ a * c := by positivity
  have h6 : a * c ≤ a * d := mul_le_mul_of_nonneg_left hcd.le ha.le
  have h7 : 0 ≤ a * a := by positivity
  rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl <;> nlinarith

lemma lem_G {a b c d M τ : ℤ} (hτ : τ = 1 ∨ τ = -1) (ha : 0 < a) (hac : a < c)
    (hd : 0 < d) (hdb : d < b) (hbM : b < M) (hM : 0 < M) :
    |3*M*(a + τ*c) - 2*(b + τ*d)| ≤ 10*M*c := by
  rw [abs_le]
  have h1 : M*a ≤ M*c := mul_le_mul_of_nonneg_left hac.le hM.le
  have h2 : M ≤ M*c := le_mul_of_one_le_right hM.le (by linarith)
  have h3 : 0 < M*a := by positivity
  rcases hτ with rfl | rfl <;> constructor <;> nlinarith

lemma lem_Y {a b k q M : ℤ} (ha : 0 < a) (hq : 0 < q) (hk : 0 < k) (hk2 : k ≤ 2*q)
    (hb : 0 < b) (hbM : b < M) : |3*k*M + q*b - 3*a*q*M| ≤ 10*a*q*M := by
  have hM : 0 < M := by linarith
  rw [abs_le]
  have h1 : k * M ≤ 2*q*M := mul_le_mul_of_nonneg_right hk2 hM.le
  have h2 : q * b ≤ q * M := mul_le_mul_of_nonneg_left hbM.le hq.le
  have h3 : q * M ≤ a * (q * M) := le_mul_of_one_le_left (by positivity) (by linarith)
  have h4 : 0 ≤ k*M := by positivity
  have h5 : 0 ≤ q*b := by positivity
  have h6 : 0 ≤ a * (q * M) := by positivity
  constructor <;> nlinarith

lemma lem_n {a c k q τ : ℤ} (hτ : τ = 1 ∨ τ = -1) (ha : 0 < a) (hac : a < c)
    (hq : 0 < q) (hk : 0 < k) (hk2 : k ≤ 2*q) :
    (2*k - q*(a + τ*c))^2 ≤ 36 * q^2 * c^2 := by
  have hc : 0 < c := by linarith
  have h1 : |2*k - q*(a + τ*c)| ≤ 6*q*c := by
    rw [abs_le]
    have h2 : q * a ≤ q * c := mul_le_mul_of_nonneg_left hac.le hq.le
    have h3 : q ≤ q * c := le_mul_of_one_le_right hq.le (by linarith)
    have h4 : 0 ≤ q * a := by positivity
    have h5 : 0 ≤ q * c := by positivity
    rcases hτ with rfl | rfl <;> constructor <;> nlinarith
  have := pow_le_pow_left₀ (abs_nonneg _) h1 2
  rw [sq_abs] at this
  calc (2*k - q*(a + τ*c))^2 ≤ (6*q*c)^2 := this
    _ = 36 * q^2 * c^2 := by ring

lemma lem_L {a c k q τ : ℤ} (hτ : τ = 1 ∨ τ = -1) (ha : 0 < a) (hac : a < c)
    (hq : 0 < q) (hk : 0 < k) (hk2 : k ≤ 2*q) :
    |3*c*q^2 - τ*(6*k*q - 3*a*q^2)| ≤ 18 * q^2 * c := by
  have hc : 0 < c := by linarith
  have h1 : |τ*(6*k*q - 3*a*q^2)| ≤ 12*q^2 + 3*c*q^2 := by
    rw [abs_sign_mul hτ]
    have h2 : k*q ≤ 2*q*q := mul_le_mul_of_nonneg_right hk2 hq.le
    have h3 : a*q^2 ≤ c*q^2 := mul_le_mul_of_nonneg_right hac.le (by positivity)
    have h4 : 0 ≤ k*q := by positivity
    have h5 : 0 ≤ a*q^2 := by positivity
    rw [abs_le]; constructor <;> nlinarith
  have h6 : q^2 ≤ c * q^2 := le_mul_of_one_le_left (by positivity) (by linarith)
  calc |3*c*q^2 - τ*(6*k*q - 3*a*q^2)| ≤ |3*c*q^2| + |τ*(6*k*q - 3*a*q^2)| := abs_sub _ _
    _ ≤ 3*c*q^2 + (12*q^2 + 3*c*q^2) := by
      rw [abs_of_nonneg (by positivity : (0:ℤ) ≤ 3*c*q^2)]; linarith
    _ ≤ 18 * q^2 * c := by linarith

namespace Collision

variable {a b c d M : ℤ} (hC : Collision a b c d M)
include hC

/-- First stage: `a k ≤ 2q` and the approximation `|3kM - qb - τqd| ≤ 5qc`. -/
lemma stage1 {σ τ P q k : ℤ} (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1)
    (hq : 0 < q) (hD : 3*M + 2*σ = q*P)
    (hkP : k*P = (b + σ*a) + τ*(d + σ*c)) :
    a * k ≤ 2 * q ∧ |3*k*M - q*b - τ*q*d| ≤ 5*q*c := by
  have ha := hC.ha; have hac := hC.hac; have hcd := hC.hcd; have hdb := hC.hdb
  have hbM := hC.hbM; have hc := hC.hc; have hd := hC.hd
  have hM := hC.hM; have hM3 := hC.hM3
  obtain ⟨_, hab, _⟩ := hC.shape1
  obtain ⟨hcdM, _⟩ := hC.shape2
  obtain ⟨D, hDdef⟩ : ∃ D : ℤ, D = 3*M + 2*σ := ⟨_, rfl⟩
  have hD2 : 2*M ≤ D := by rcases hσ with rfl | rfl <;> linarith
  have hDpos : 0 < D := by linarith
  have hkD : k * D = q * ((b + σ*a) + τ*(d + σ*c)) := by
    rw [hDdef, hD, ← hkP]; ring
  have hSW := lem_SW hσ hτ ha hac hcd hdb hab hcdM
  have hak : a * k ≤ 2 * q := by
    have h1 : a * k * D ≤ 4 * q * M := by
      calc a * k * D = q * (a * ((b + σ*a) + τ*(d + σ*c))) := by rw [mul_assoc, hkD]; ring
        _ ≤ q * (4 * M) := mul_le_mul_of_nonneg_left hSW hq.le
        _ = 4 * q * M := by ring
    have h3 : (4*q) * M ≤ (2*q) * D := by
      have := mul_le_mul_of_nonneg_left hD2 (by positivity : (0:ℤ) ≤ 2*q); linarith
    exact le_of_mul_le_mul_right (by linarith) hDpos
  refine ⟨hak, ?_⟩
  have hZid : D * (3*k*M - q*b - τ*q*d) = σ * (q * (3*M*(a + τ*c) - 2*(b + τ*d))) := by
    rw [hDdef]
    have := hkD; rw [hDdef] at this
    linear_combination 3*M*this
  have hGb := lem_G hτ ha hac hd hdb hbM hM
  have e1 : |D * (3*k*M - q*b - τ*q*d)| = D * |3*k*M - q*b - τ*q*d| := by
    rw [abs_mul, abs_of_pos hDpos]
  have h1 : D * |3*k*M - q*b - τ*q*d| = q * |3*M*(a + τ*c) - 2*(b + τ*d)| := by
    rw [← e1, hZid, abs_sign_mul hσ, abs_mul, abs_of_pos hq]
  have h2 : (2*M) * |3*k*M - q*b - τ*q*d| ≤ (2*M) * (5*q*c) := by
    calc (2*M) * |3*k*M - q*b - τ*q*d| ≤ D * |3*k*M - q*b - τ*q*d| :=
          mul_le_mul_of_nonneg_right hD2 (abs_nonneg _)
      _ = q * |3*M*(a + τ*c) - 2*(b + τ*d)| := h1
      _ ≤ q * (10*M*c) := mul_le_mul_of_nonneg_left hGb hq.le
      _ = (2*M) * (5*q*c) := by ring
  exact le_of_mul_le_mul_left h2 (by linarith)

/-- Second stage: the bound `c |t| ≤ 61 a q^2` for `t = q^2 f_a(3k/q)`. -/
lemma stage2 {τ q k : ℤ} (hτ : τ = 1 ∨ τ = -1) (hq : 0 < q) (hk : 0 < k)
    (hk2 : k ≤ 2*q) (hZb : |3*k*M - q*b - τ*q*d| ≤ 5*q*c) :
    c * |9*k^2 - 9*a*k*q + q^2| ≤ 61 * a * q^2 := by
  have ha := hC.ha; have hac := hC.hac; have hcd := hC.hcd; have hdb := hC.hdb
  have hbM := hC.hbM; have hc := hC.hc; have hd := hC.hd; have hb := hC.hb
  have hM := hC.hM
  obtain ⟨hcdM, _⟩ := hC.shape2
  obtain ⟨X, hX⟩ : ∃ X : ℤ, X = 3*k*M - q*b := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℤ, Y = 3*k*M + q*b - 3*a*q*M := ⟨_, rfl⟩
  obtain ⟨t, htdef⟩ : ∃ t : ℤ, t = 9*k^2 - 9*a*k*q + q^2 := ⟨_, rfl⟩
  rw [← htdef]
  have hXb : c * |X| ≤ 6*q*M := by
    have h1 : |X| ≤ 5*q*c + q*d := by
      have : X = (3*k*M - q*b - τ*q*d) + τ*(q*d) := by rw [hX]; ring
      rw [this]
      calc |(3*k*M - q*b - τ*q*d) + τ*(q*d)| ≤ |3*k*M - q*b - τ*q*d| + |τ*(q*d)| :=
            abs_add_le _ _
        _ = |3*k*M - q*b - τ*q*d| + q*d := by rw [abs_sign_mul hτ, abs_of_pos (show (0:ℤ) < q*d by positivity)]
        _ ≤ 5*q*c + q*d := by linarith
    have h2 : c * |X| ≤ c * (5*q*c + q*d) := mul_le_mul_of_nonneg_left h1 hc.le
    have h3 : q * (c*c) ≤ q * M := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left hcd.le hc.le).trans hcdM) hq.le
    have h4 : q * (c*d) ≤ q * M := mul_le_mul_of_nonneg_left hcdM hq.le
    linarith [show c * (5*q*c + q*d) = 5*(q*(c*c)) + q*(c*d) by ring]
  have hYb : |Y| ≤ 10*a*q*M := by rw [hY]; exact lem_Y ha hq hk hk2 hb hbM
  have ht : t * M^2 = X * Y - q^2 * a^2 := by
    rw [htdef, hX, hY]; linear_combination q^2 * hC.e1
  have h1 : c * |t| * M^2 ≤ (61 * a * q^2) * M^2 := by
    have e : c * |t| * M^2 = c * |X * Y - q^2 * a^2| := by
      rw [← ht, abs_mul, abs_of_nonneg (by positivity : (0:ℤ) ≤ M^2)]; ring
    rw [e]
    have h2 : |X * Y - q^2 * a^2| ≤ |X| * |Y| + q^2 * a^2 := by
      calc |X * Y - q^2 * a^2| ≤ |X * Y| + |q^2 * a^2| := abs_sub _ _
        _ = |X| * |Y| + q^2 * a^2 := by
          rw [abs_mul, abs_of_nonneg (by positivity : (0:ℤ) ≤ q^2 * a^2)]
    have h3 : c * |X| * |Y| ≤ (6*q*M) * (10*a*q*M) :=
      mul_le_mul hXb hYb (abs_nonneg _) (by positivity)
    have h4 : c * a ≤ M * M := mul_le_mul (by linarith) (by linarith) ha.le hM.le
    have h5 : c * (q^2 * a^2) ≤ a * q^2 * M^2 := by
      have := mul_le_mul_of_nonneg_left h4 (by positivity : (0:ℤ) ≤ a * q^2)
      linarith [show c * (q^2 * a^2) = a * q^2 * (c * a) by ring,
        show a * q^2 * M^2 = a * q^2 * (M * M) by ring]
    calc c * |X * Y - q^2 * a^2| ≤ c * (|X| * |Y| + q^2 * a^2) :=
          mul_le_mul_of_nonneg_left h2 hc.le
      _ = c * |X| * |Y| + c * (q^2 * a^2) := by ring
      _ ≤ (6*q*M) * (10*a*q*M) + a * q^2 * M^2 := add_le_add h3 h5
      _ = (61 * a * q^2) * M^2 := by ring
  exact le_of_mul_le_mul_right h1 (by positivity)

/-- Third stage: the congruence gives `2M ≤ 153 q^3 c^4`. -/
lemma stage3 {σ τ P q k : ℤ} (hτ : τ = 1 ∨ τ = -1) (hσ : σ = 1 ∨ σ = -1)
    (hq : 0 < q) (hk : 0 < k) (hk2 : k ≤ 2*q) (hD : 3*M + 2*σ = q*P)
    (hPdiv : P ∣ 9*q^2*(a^2-c^2)^2 + 4*(2*k - q*(a + τ*c))^2) :
    2*M ≤ 153 * q^3 * c^4 := by
  have ha := hC.ha; have hac := hC.hac; have hM3 := hC.hM3
  have hc : 0 < c := hC.hc
  have hnb := lem_n hτ ha hac hq hk hk2
  have hlt : a^2 < c^2 := pow_lt_pow_left₀ hac ha.le two_ne_zero
  have hac2 : (a^2 - c^2)^2 ≤ c^4 := by
    have h1 : (c^2 - a^2)^2 ≤ (c^2)^2 :=
      pow_le_pow_left₀ (by linarith) (by linarith [sq_nonneg a]) 2
    calc (a^2 - c^2)^2 = (c^2 - a^2)^2 := by ring
      _ ≤ (c^2)^2 := h1
      _ = c^4 := by ring
  have hPpos : 0 < 9*q^2*(a^2-c^2)^2 + 4*(2*k - q*(a + τ*c))^2 := by
    have h0 : a^2 - c^2 ≠ 0 := by linarith
    have h1 : 0 < (a^2-c^2)^2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 h0))
    have h2 : 0 < 9*q^2*(a^2-c^2)^2 := by positivity
    have h3 : 0 ≤ 4*(2*k - q*(a + τ*c))^2 := by positivity
    linarith
  have hPle := Int.le_of_dvd hPpos hPdiv
  have hc1 : c^2 ≤ c^4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h1 : 9*q^2*(a^2-c^2)^2 ≤ 9*q^2*c^4 :=
    mul_le_mul_of_nonneg_left hac2 (by positivity)
  have h2 : q^2*c^2 ≤ q^2*c^4 := mul_le_mul_of_nonneg_left hc1 (by positivity)
  have hP153 : P ≤ 153 * q^2 * c^4 := by
    linarith [show 36 * q^2 * c^2 = 36 * (q^2*c^2) by ring,
      show 153 * q^2 * c^4 = 9*q^2*c^4 + 144 * (q^2*c^4) by ring]
  have h3 := mul_le_mul_of_nonneg_left hP153 hq.le
  have hD2 : 2*M ≤ 3*M + 2*σ := by rcases hσ with rfl | rfl <;> linarith
  linarith [show q * (153 * q^2 * c^4) = 153 * q^3 * c^4 by ring]

/-- Fourth stage: for `c > 256 q^2` the nearest-integer argument gives
`M ≤ 1116 a c^3`. -/
lemma stage4 {τ q k : ℤ} (hτ : τ = 1 ∨ τ = -1) (hq : 0 < q) (hk : 0 < k)
    (hk2 : k ≤ 2*q) (ha2 : a ≤ 2*q) (hZb : |3*k*M - q*b - τ*q*d| ≤ 5*q*c)
    (htb : c * |9*k^2 - 9*a*k*q + q^2| ≤ 61 * a * q^2) (hcs : 256 * q^2 < c) :
    M ≤ 1116 * a * c^3 := by
  have ha := hC.ha; have hac := hC.hac; have hcd := hC.hcd; have hdb := hC.hdb
  have hbM := hC.hbM; have hc := hC.hc; have hd := hC.hd; have hb := hC.hb
  have hM := hC.hM
  obtain ⟨hcdM, hcd3⟩ := hC.shape2
  have hτ2 := sign_sq hτ
  obtain ⟨t, htdef⟩ : ∃ t : ℤ, t = 9*k^2 - 9*a*k*q + q^2 := ⟨_, rfl⟩
  rw [← htdef] at htb
  obtain ⟨Z, hZ⟩ : ∃ Z : ℤ, Z = 3*k*M - q*b - τ*q*d := ⟨_, rfl⟩
  rw [← hZ] at hZb
  obtain ⟨Y, hY⟩ : ∃ Y : ℤ, Y = 3*k*M + q*b - 3*a*q*M := ⟨_, rfl⟩
  have hYb : |Y| ≤ 10*a*q*M := by rw [hY]; exact lem_Y ha hq hk hk2 hb hbM
  have ht2 : 2*|t| < q^2 := by
    have h1 : 256 * q^2 * |t| ≤ c * |t| := mul_le_mul_of_nonneg_right hcs.le (abs_nonneg _)
    have h2 : a * q^2 ≤ (2*q) * q^2 := mul_le_mul_of_nonneg_right ha2 (by positivity)
    have h4 : q^2 * (256 * |t|) ≤ q^2 * (122 * q) := by
      linarith [show q^2 * (256*|t|) = 256*q^2*|t| by ring,
        show q^2*(122*q) = 61*((2*q)*q^2) by ring, show 61*a*q^2 = 61*(a*q^2) by ring]
    have h5 : 256 * |t| ≤ 122 * q := le_of_mul_le_mul_left h4 (by positivity)
    have h6 : q ≤ q^2 := by nlinarith only [hq]
    linarith
  obtain ⟨L, hLdef⟩ : ∃ L : ℤ, L = 3*c*q^2 - τ*(6*k*q - 3*a*q^2) := ⟨_, rfl⟩
  obtain ⟨J, hJdef⟩ : ∃ J : ℤ, J = 3*c*t - τ*(6*k*q - 3*a*q^2) := ⟨_, rfl⟩
  obtain ⟨R, hRdef⟩ : ∃ R : ℤ, R = M*(t - q^2) + L*d := ⟨_, rfl⟩
  have hR1 : M * R = Z * (Y - τ*q*d) + q^2*(c^2 - a^2) := by
    rw [hRdef, hLdef, htdef, hZ, hY]
    linear_combination (-q^2) * hC.e2 + q^2 * hC.e1 + (-q^2*d^2) * hτ2
  have hR2 : (3*c*M - d) * R = M^2 * J - (t - q^2)*d*M + L*c^2 := by
    rw [hRdef, hJdef, hLdef]
    linear_combination (-(3*c*q^2 - τ*(6*k*q - 3*a*q^2))) * hC.e2
  have hLb : |L| ≤ 18 * q^2 * c := by rw [hLdef]; exact lem_L hτ ha hac hq hk hk2
  have hqM : q*M ≤ a*q*M := by
    have := mul_le_mul_of_nonneg_right (show (1:ℤ) ≤ a by linarith)
      (by positivity : (0:ℤ) ≤ q*M)
    linarith
  have hYd : |Y - τ*q*d| ≤ 11*a*q*M := by
    have hqd : q*d ≤ q*M := mul_le_mul_of_nonneg_left (by linarith) hq.le
    calc |Y - τ*q*d| ≤ |Y| + |τ*(q*d)| := by rw [mul_assoc]; exact abs_sub _ _
      _ = |Y| + q*d := by rw [abs_sign_mul hτ, abs_of_pos (show (0:ℤ) < q*d by positivity)]
      _ ≤ 11*a*q*M := by linarith
  have hcM : c ≤ M := by linarith
  have hRb : |R| ≤ 56 * a * q^2 * c := by
    have h1 : M * |R| ≤ M * (56 * a * q^2 * c) := by
      have e : M * |R| = |Z * (Y - τ*q*d) + q^2*(c^2 - a^2)| := by
        rw [← hR1, abs_mul, abs_of_pos hM]
      rw [e]
      have h2 : |c^2 - a^2| ≤ c^2 := by
        have : a^2 < c^2 := pow_lt_pow_left₀ hac ha.le two_ne_zero
        rw [abs_le]; constructor <;> linarith [sq_nonneg a]
      have h3 : |Z| * |Y - τ*q*d| ≤ (5*q*c) * (11*a*q*M) :=
        mul_le_mul hZb hYd (abs_nonneg _) (by positivity)
      have h4 : q^2 * c^2 ≤ a * q^2 * c * M := by
        have h5 : c * c ≤ c * M := mul_le_mul_of_nonneg_left hcM hc.le
        have h6 : c * M ≤ a * (c * M) := le_mul_of_one_le_left (by positivity) (by linarith)
        have := mul_le_mul_of_nonneg_left (h5.trans h6) (by positivity : (0:ℤ) ≤ q^2)
        linarith [show q^2 * c^2 = q^2 * (c*c) by ring,
          show a * q^2 * c * M = q^2 * (a * (c * M)) by ring]
      calc |Z * (Y - τ*q*d) + q^2*(c^2 - a^2)| ≤ |Z * (Y - τ*q*d)| + |q^2*(c^2 - a^2)| :=
            abs_add_le _ _
        _ = |Z| * |Y - τ*q*d| + q^2 * |c^2 - a^2| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0:ℤ) ≤ q^2)]
        _ ≤ (5*q*c) * (11*a*q*M) + q^2 * c^2 := by
            have := mul_le_mul_of_nonneg_left h2 (by positivity : (0:ℤ) ≤ q^2)
            linarith
        _ ≤ M * (56 * a * q^2 * c) := by
            linarith [show (5*q*c) * (11*a*q*M) = 55 * (a * q^2 * c * M) by ring,
              show M * (56 * a * q^2 * c) = 56 * (a * q^2 * c * M) by ring]
    exact le_of_mul_le_mul_left h1 hM
  obtain ⟨w, hwdef⟩ : ∃ w : ℤ, w = t - q^2 := ⟨_, rfl⟩
  obtain ⟨G2, hG2def⟩ : ∃ G2 : ℤ, G2 = M * J - w * d := ⟨_, rfl⟩
  have hG2id : M * G2 = (3*c*M - d) * R - L * c^2 := by
    rw [hG2def, hR2, hwdef]; ring
  have hG2b : |G2| ≤ 186 * a * q^2 * c^2 := by
    have h1 : M * |G2| ≤ M * (186 * a * q^2 * c^2) := by
      have e : M * |G2| = |(3*c*M - d) * R - L * c^2| := by
        rw [← hG2id, abs_mul, abs_of_pos hM]
      rw [e]
      have hcM' : M ≤ c * M := le_mul_of_one_le_left hM.le (by linarith)
      have hpos : 0 < 3*c*M - d := by linarith
      have h2 : |3*c*M - d| * |R| ≤ (3*c*M) * (56 * a * q^2 * c) := by
        rw [abs_of_pos hpos]
        exact mul_le_mul (by linarith) hRb (abs_nonneg _) (by positivity)
      have h3 : |L| * c^2 ≤ (18 * q^2 * c) * c^2 :=
        mul_le_mul_of_nonneg_right hLb (by positivity)
      have h4 : c^3 ≤ a * c^2 * M := by
        have h5 : c^2 * c ≤ c^2 * M := mul_le_mul_of_nonneg_left hcM (by positivity)
        have h6 : c^2 * M ≤ a * (c^2 * M) := le_mul_of_one_le_left (by positivity) (by linarith)
        linarith [show c^3 = c^2 * c by ring, show a * c^2 * M = a * (c^2 * M) by ring]
      have h7 := mul_le_mul_of_nonneg_left h4 (by positivity : (0:ℤ) ≤ 18 * q^2)
      calc |(3*c*M - d) * R - L * c^2| ≤ |(3*c*M - d) * R| + |L * c^2| := abs_sub _ _
        _ = |3*c*M - d| * |R| + |L| * c^2 := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0:ℤ) ≤ c^2)]
        _ ≤ (3*c*M) * (56 * a * q^2 * c) + (18 * q^2 * c) * c^2 := add_le_add h2 h3
        _ ≤ M * (186 * a * q^2 * c^2) := by
            linarith [show (3*c*M) * (56 * a * q^2 * c) = 168 * (a * q^2 * c^2 * M) by ring,
              show (18 * q^2 * c) * c^2 = 18 * q^2 * c^3 by ring,
              show 18 * q^2 * (a * c^2 * M) = 18 * (a * q^2 * c^2 * M) by ring,
              show M * (186 * a * q^2 * c^2) = 186 * (a * q^2 * c^2 * M) by ring]
    exact le_of_mul_le_mul_left h1 hM
  have hw1 : q^2 < 2*|w| := by
    have := abs_sub_abs_le_abs_sub (q^2) t
    rw [abs_of_nonneg (by positivity : (0:ℤ) ≤ q^2), abs_sub_comm, ← hwdef] at this
    linarith
  have hw2 : 2*|w| < 3*q^2 := by
    have := abs_sub t (q^2)
    rw [abs_of_nonneg (by positivity : (0:ℤ) ≤ q^2), ← hwdef] at this
    linarith
  have hlow : q^2 * M ≤ 6*c*|G2| := by
    by_cases hJ : J = 0
    · have e : |G2| = |w| * d := by
        rw [hG2def, hJ, mul_zero, zero_sub, abs_neg, abs_mul, abs_of_pos hd]
      rw [e]
      have h1 : 2*|w| * M ≤ 2*|w| * (3*c*d) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h2 : q^2 * M ≤ 2*|w| * M := mul_le_mul_of_nonneg_right hw1.le hM.le
      linarith [show 6*c*(|w| * d) = 2*|w| * (3*c*d) by ring]
    · have hJ1 : 1 ≤ |J| := Int.one_le_abs hJ
      have h1 : M - |w| * d ≤ |G2| := by
        have := abs_sub_abs_le_abs_sub (M * J) (w * d)
        rw [abs_mul, abs_mul, abs_of_pos hM, abs_of_pos hd, ← hG2def] at this
        have : M * 1 ≤ M * |J| := mul_le_mul_of_nonneg_left hJ1 hM.le
        linarith
      have h2 : 2*|w| * (c*d) ≤ (3*q^2) * M :=
        mul_le_mul hw2.le hcdM (by positivity) (by positivity)
      have h3 : 10 * q^2 * M ≤ 6 * c * M := by
        have : 10*q^2 ≤ 6*c := by linarith [sq_nonneg q]
        exact mul_le_mul_of_nonneg_right this hM.le
      have h4 : 6*c*(M - |w| * d) ≤ 6*c*|G2| := mul_le_mul_of_nonneg_left h1 (by positivity)
      linarith [show 6*c*(M - |w| * d) = 6 * c * M - 3 * (2*|w| * (c*d)) by ring,
        show 3 * ((3*q^2) * M) = 9 * q^2 * M by ring]
  have h1 : q^2 * M ≤ q^2 * (1116 * a * c^3) := by
    have := mul_le_mul_of_nonneg_left hG2b (by positivity : (0:ℤ) ≤ 6*c)
    linarith [show 6*c*(186 * a * q^2 * c^2) = q^2 * (1116 * a * c^3) by ring]
  exact le_of_mul_le_mul_left h1 (by positivity)

/-- The companion estimate for fixed signs `σ, τ` and an odd prime power `P` with
`D = 3M+2σ = qP` and `S + τW = kP`. -/
lemma companion_core {σ τ P q k : ℤ} (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1)
    (hq : 0 < q) (hk : 0 < k) (hD : 3*M + 2*σ = q*P)
    (hkP : k*P = (b + σ*a) + τ*(d + σ*c))
    (hPdiv : P ∣ 9*q^2*(a^2-c^2)^2 + 4*(2*k - q*(a + τ*c))^2) :
    M ≤ 10^12 * q^11 := by
  have ha := hC.ha; have hac := hC.hac; have hc := hC.hc
  obtain ⟨hak, hZb⟩ := hC.stage1 hσ hτ hq hD hkP
  have hk2 : k ≤ 2*q := by nlinarith only [hak, ha, hk]
  have ha2 : a ≤ 2*q := by nlinarith only [hak, ha, hk]
  have htb := hC.stage2 hτ hq hk hk2 hZb
  have ht1 : 1 ≤ |9*k^2 - 9*a*k*q + q^2| := Int.one_le_abs (t_ne_zero ha hq)
  have hc122 : c ≤ 122 * q^3 := by
    have h1 : c * 1 ≤ c * |9*k^2 - 9*a*k*q + q^2| := mul_le_mul_of_nonneg_left ht1 hc.le
    have h2 : a * q^2 ≤ (2*q) * q^2 := mul_le_mul_of_nonneg_right ha2 (by positivity)
    linarith [show (2*q) * q^2 = 2 * q^3 by ring]
  have hMb := hC.stage3 hτ hσ hq hk hk2 hD hPdiv
  by_cases hcs : c ≤ 256 * q^2
  · have h1 : c^4 ≤ (256*q^2)^4 := pow_le_pow_left₀ hc.le hcs 4
    have h2 : 2*M ≤ 153 * 256^4 * q^11 := by
      calc 2*M ≤ 153 * q^3 * c^4 := hMb
        _ ≤ 153 * q^3 * (256*q^2)^4 := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 153 * 256^4 * q^11 := by ring
    have : (0:ℤ) ≤ q^11 := by positivity
    linarith
  · push Not at hcs
    have hfin := hC.stage4 hτ hq hk hk2 ha2 hZb htb hcs
    have h1 : c^3 ≤ (122*q^3)^3 := pow_le_pow_left₀ hc.le hc122 3
    have h2 : a * c^3 ≤ (2*q) * (122*q^3)^3 := mul_le_mul ha2 h1 (by positivity) (by positivity)
    have h3 : q^10 ≤ q^11 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h4 : M ≤ 1116 * 2 * 122^3 * q^10 := by
      calc M ≤ 1116 * a * c^3 := hfin
        _ = 1116 * (a * c^3) := by ring
        _ ≤ 1116 * ((2*q) * (122*q^3)^3) := by linarith
        _ = 1116 * 2 * 122^3 * q^10 := by ring
    have : (0:ℤ) ≤ q^10 := by positivity
    linarith

end Collision


namespace Collision

variable {a b c d M : ℤ} (hC : Collision a b c d M)
include hC

lemma S_gt_W {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) : d + σ*c < b + σ*a ∧ 0 < d + σ*c := by
  have ha := hC.ha; have hac := hC.hac; have hcd := hC.hcd; have hdb := hC.hdb
  have hbM := hC.hbM; have hc := hC.hc
  rcases hσ with rfl | rfl
  · refine ⟨?_, by linarith⟩
    have hid : (b - d) * (3*M*c - b - d) = (c - a) * (3*M*b - c - a) := by
      linear_combination hC.e2 - hC.e1
    have h1 : 0 < 3*M*c - b - d := by nlinarith
    have h2 : 3*M*c - b - d < 3*M*b - c - a := by nlinarith
    have h3 : (c - a) * (3*M*c - b - d) < (c - a) * (3*M*b - c - a) :=
      mul_lt_mul_of_pos_left h2 (by linarith)
    have h4 : (c - a) * (3*M*c - b - d) < (b - d) * (3*M*c - b - d) := by linarith
    have h5 : c - a < b - d := lt_of_mul_lt_mul_right h4 h1.le
    linarith
  · constructor <;> linarith

/-- The second assertion of the theorem, for a normalized collision, in integer form. -/
lemma companion {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {e : ℕ}
    {q : ℤ} (hq : 0 < q) (hD : 3*M + 2*σ = q * (p:ℤ)^e) : M ≤ 10^12 * q^11 := by
  have hσ2 := sign_sq hσ
  obtain ⟨P, hPdef⟩ : ∃ P : ℤ, P = (p:ℤ)^e := ⟨_, rfl⟩
  rw [← hPdef] at hD
  have hp0 : (0:ℤ) < p := by exact_mod_cast hp.pos
  have hP : 0 < P := by rw [hPdef]; positivity
  have hpp := Nat.prime_iff_prime_int.mp hp
  obtain ⟨S, hSdef⟩ : ∃ S : ℤ, S = b + σ*a := ⟨_, rfl⟩
  obtain ⟨W, hWdef⟩ : ∃ W : ℤ, W = d + σ*c := ⟨_, rfl⟩
  obtain ⟨hWS, hW0⟩ := hC.S_gt_W hσ
  rw [← hSdef, ← hWdef] at hWS
  rw [← hWdef] at hW0
  obtain ⟨D, hDdef⟩ : ∃ D : ℤ, D = 3*M + 2*σ := ⟨_, rfl⟩
  rw [← hDdef] at hD
  have compS : S^2 + M^2 = D*(a*S - σ*a^2) := by
    rw [hSdef, hDdef]; linear_combination hC.e1 + a^2 * hσ2
  have compW : W^2 + M^2 = D*(c*W - σ*c^2) := by
    rw [hWdef, hDdef]; linear_combination hC.e2 + c^2 * hσ2
  have hPD : P ∣ D := ⟨q, by rw [hD]; ring⟩
  -- choose τ with P ∣ S + τ W
  obtain ⟨τ, hτ, hPτ⟩ : ∃ τ : ℤ, (τ = 1 ∨ τ = -1) ∧ P ∣ S + τ*W := by
    rcases Nat.eq_zero_or_pos e with he | he
    · refine ⟨1, Or.inl rfl, ?_⟩
      rw [hPdef, he, pow_zero]; exact one_dvd _
    have hpP : (p:ℤ) ∣ P := by
      rw [hPdef]; exact dvd_pow_self _ (by omega)
    have hpD : (p:ℤ) ∣ D := hpP.trans hPD
    have hprod : P ∣ (S - W) * (S + W) := by
      have : (S - W) * (S + W) = D * ((a*S - σ*a^2) - (c*W - σ*c^2)) := by
        linear_combination compS - compW
      rw [this]; exact hPD.mul_right _
    have hnotboth : ¬ ((p:ℤ) ∣ S - W ∧ (p:ℤ) ∣ S + W) := by
      rintro ⟨h1, h2⟩
      have h3 : (p:ℤ) ∣ 2 * S := by
        have : 2 * S = (S - W) + (S + W) := by ring
        rw [this]; exact h1.add h2
      have hp2' : ¬ (p:ℤ) ∣ 2 := by
        intro h
        have : (p:ℤ) ≤ 2 := Int.le_of_dvd (by norm_num) h
        have := hp.two_le; omega
      have hS : (p:ℤ) ∣ S := (hpp.dvd_or_dvd h3).resolve_left hp2'
      have hM2 : (p:ℤ) ∣ M^2 := by
        have : M^2 = D*(a*S - σ*a^2) - S^2 := by linear_combination compS
        rw [this]
        exact (hpD.mul_right _).sub (dvd_pow hS two_ne_zero)
      have hM : (p:ℤ) ∣ M := prime_dvd_of_dvd_sq hp hM2
      apply hp2'
      have : (2:ℤ) = σ * (D - 3*M) := by rw [hDdef]; linear_combination -2 * hσ2
      rw [this]
      exact (hpD.sub (hM.mul_left 3)).mul_left σ
    by_cases h1 : (p:ℤ) ∣ S - W
    · refine ⟨-1, Or.inr rfl, ?_⟩
      have h2 : ¬ (p:ℤ) ∣ S + W := fun h2 => hnotboth ⟨h1, h2⟩
      have hcop : IsCoprime P (S + W) := by
        rw [hPdef]
        exact ((Irreducible.coprime_iff_not_dvd hpp.irreducible).mpr h2).pow_left
      have := hcop.dvd_of_dvd_mul_right hprod
      simpa [sub_eq_add_neg] using this
    · refine ⟨1, Or.inl rfl, ?_⟩
      have hcop : IsCoprime P (S - W) := by
        rw [hPdef]
        exact ((Irreducible.coprime_iff_not_dvd hpp.irreducible).mpr h1).pow_left
      have := hcop.dvd_of_dvd_mul_left hprod
      simpa using this
  have hτ2 := sign_sq hτ
  obtain ⟨k, hk⟩ := hPτ
  have hSτW : 0 < S + τ*W := by rcases hτ with rfl | rfl <;> linarith
  have hk0 : 0 < k := by
    by_contra hc
    have : P * k ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hP.le (not_lt.mp hc)
    linarith
  have hkP : k * P = S + τ*W := by rw [hk]; ring
  -- the divisibility P ∣ 9 q^2 (a^2-c^2)^2 + 4 n^2
  obtain ⟨n, hndef⟩ : ∃ n : ℤ, n = 2*k - q*(a + τ*c) := ⟨_, rfl⟩
  have hnS : n*S = k*P*(k - τ*c*q) - σ*q*(a^2 - c^2) := by
    have h1 : P*(n*S) = (2*(S+τ*W) - D*(a+τ*c))*S := by
      rw [hndef, hD]; linear_combination (2*S) * hkP
    have h2 : P*(k*P*(k - τ*c*q) - σ*q*(a^2 - c^2)) =
        (S+τ*W)^2 - τ*c*D*(S+τ*W) - σ*D*(a^2-c^2) := by
      rw [hD]; linear_combination (k*P + (S + τ*W) - τ*c*q*P) * hkP
    have h3 : (2*(S+τ*W) - D*(a+τ*c))*S = (S+τ*W)^2 - τ*c*D*(S+τ*W) - σ*D*(a^2-c^2) := by
      linear_combination compS - compW + (c*D*W - W^2) * hτ2
    exact mul_left_cancel₀ hP.ne' (by rw [h1, h2, h3])
  have hE0 : P ∣ n*S + σ*q*(a^2 - c^2) := ⟨k*(k - τ*c*q), by rw [hnS]; ring⟩
  have h9 : P ∣ 9*S^2 + 4 := by
    have : 9*S^2 + 4 = D*(9*(a*S - σ*a^2) - (3*M - 2*σ)) := by
      linear_combination 9*compS + (3*M - 2*σ)*hDdef - 4*hσ2
    rw [this]; exact hPD.mul_right _
  have hPdiv : P ∣ 9*q^2*(a^2-c^2)^2 + 4*(2*k - q*(a + τ*c))^2 := by
    rw [← hndef]
    have : 9*q^2*(a^2-c^2)^2 + 4*n^2 = 9*(n*S + σ*q*(a^2 - c^2))^2
        - 18*(n*S + σ*q*(a^2 - c^2))*(n*S) + n^2*(9*S^2 + 4) := by
      linear_combination (-9*q^2*(a^2-c^2)^2) * hσ2
    rw [this]
    exact ((dvd_pow hE0 two_ne_zero).mul_left 9 |>.sub
      ((hE0.mul_left 18).mul_right _)).add (h9.mul_left _)
  rw [hSdef, hWdef] at hkP
  rw [hDdef] at hD
  exact hC.companion_core hσ hτ hq hk0 hD hkP hPdiv

lemma not4 : ¬ (4:ℤ) ∣ M := by
  intro h4
  have h2M : (2:ℤ) ∣ M := (show (2:ℤ) ∣ 4 by norm_num).trans h4
  obtain ⟨k1, hk1⟩ := odd_of_coprime_even hC.cop1.2.1 h2M
  obtain ⟨k2, hk2⟩ := odd_of_coprime_even hC.cop1.2.2 h2M
  obtain ⟨m, hm⟩ := h4
  have hsum : (4:ℤ) ∣ a^2 + b^2 :=
    ⟨m * (3*a*b - M), by linear_combination hC.e1 + (3*a*b - M) * hm⟩
  have h2 : (2:ℤ) = (a^2 + b^2) - 4*(k1^2 + k1 + k2^2 + k2) := by rw [hk1, hk2]; ring
  have : (4:ℤ) ∣ 2 := by rw [h2]; exact hsum.sub (dvd_mul_right _ _)
  norm_num at this

end Collision


/-! ## The statement for natural-number Markoff triples -/

/-- `(x, y, z)` is a sorted positive integer solution of the Markoff equation
`x^2 + y^2 + z^2 = 3xyz`, with largest entry `z`. -/
def IsSortedMarkoff (x y z : ℕ) : Prop :=
  0 < x ∧ x ≤ y ∧ y ≤ z ∧ x^2 + y^2 + z^2 = 3*x*y*z

/-- The odd part of a positive integer. -/
def oddPart (M : ℕ) : ℕ := M / 2 ^ M.factorization 2

lemma order_of_lt {a b c d M : ℤ} (ha : 0 < a) (hac : a < c) (hcd : c < d) (hbM : b < M)
    (hdM : d < M) (e1 : a^2 + b^2 + M^2 = 3*a*b*M)
    (e2 : c^2 + d^2 + M^2 = 3*c*d*M) : d < b := by
  by_contra hdb
  push Not at hdb
  have hid : (c - a) * (3*M*d - c - a) + (d - b) * (3*M*a - d - b) = 0 := by
    linear_combination e1 - e2
  have hc : 0 < c := by linarith
  have hd : 0 < d := by linarith
  have h1 : 0 < (c - a) * (3*M*d - c - a) := by
    apply mul_pos (by linarith)
    have : M ≤ M*d := le_mul_of_one_le_right (by linarith) (by linarith)
    linarith
  have h2 : 0 ≤ (d - b) * (3*M*a - d - b) := by
    apply mul_nonneg (by linarith)
    have : M ≤ M*a := le_mul_of_one_le_right (by linarith) (by linarith)
    linarith
  linarith

lemma normalize {a b c d M : ℕ} (h1 : IsSortedMarkoff a b M) (h2 : IsSortedMarkoff c d M)
    (hne : (a, b) ≠ (c, d)) :
    Collision (a:ℤ) b c d M ∨ Collision (c:ℤ) d a b M := by
  obtain ⟨ha, hab, hbM, e1⟩ := h1
  obtain ⟨hc, hcd, hdM, e2⟩ := h2
  have e1' : (a:ℤ)^2 + (b:ℤ)^2 + (M:ℤ)^2 = 3*a*b*M := by exact_mod_cast e1
  have e2' : (c:ℤ)^2 + (d:ℤ)^2 + (M:ℤ)^2 = 3*c*d*M := by exact_mod_cast e2
  have hne' : ¬ ((a:ℤ) = c ∧ (b:ℤ) = d) := by
    rintro ⟨h1, h2⟩
    apply hne
    rw [Nat.cast_inj.mp h1, Nat.cast_inj.mp h2]
  have ha' : (0:ℤ) < a := by exact_mod_cast ha
  have hc' : (0:ℤ) < c := by exact_mod_cast hc
  have hab' : (a:ℤ) ≤ b := by exact_mod_cast hab
  have hcd' : (c:ℤ) ≤ d := by exact_mod_cast hcd
  have hbM' : (b:ℤ) ≤ M := by exact_mod_cast hbM
  have hdM' : (d:ℤ) ≤ M := by exact_mod_cast hdM
  rcases sorted_cases ha' hab' hbM' e1' with ⟨ha1, hb1, hM12⟩ | ⟨hb2, hab2, hbM2, -, -⟩ <;>
    rcases sorted_cases hc' hcd' hdM' e2' with ⟨hc1, hd1, hM12'⟩ | ⟨hd2, hcd2, hdM2, -, -⟩
  · exact absurd ⟨ha1.trans hc1.symm, hb1.trans hd1.symm⟩ hne'
  · exfalso; rcases hM12 with h | h <;> omega
  · exfalso; rcases hM12' with h | h <;> omega
  · rcases lt_trichotomy (a:ℤ) c with hlt | heq | hgt
    · left
      exact ⟨ha', hlt, hcd2, order_of_lt ha' hlt hcd2 hbM2 hdM2 e1' e2', hbM2, e1', e2'⟩
    · exfalso
      rw [← heq] at e2'
      have h0 : ((b:ℤ) - d) * (b + d - 3*a*M) = 0 := by linear_combination e1' - e2'
      have h3 : (b:ℤ) + d - 3*a*M < 0 := by
        have : (M:ℤ) ≤ a*M := le_mul_of_one_le_left (by linarith) (by linarith)
        linarith
      rcases mul_eq_zero.mp h0 with h | h
      · exact hne' ⟨heq, by linarith⟩
      · linarith
    · right
      exact ⟨hc', hgt, hab2, order_of_lt hc' hgt hab2 hdM2 hbM2 e2' e1', hdM2, e2', e1'⟩

lemma odd_part_cases (M : ℕ) (hM : 0 < M) (h4 : ¬ 4 ∣ M) :
    (Odd M ∧ oddPart M = M) ∨ ∃ N₀, Odd N₀ ∧ M = 2 * N₀ ∧ oddPart M = N₀ := by
  rcases Nat.even_or_odd M with he | ho
  · right
    obtain ⟨N₀, hN₀⟩ := he
    have hN : ¬ 2 ∣ N₀ := by
      rintro ⟨m, rfl⟩; exact h4 ⟨m, by omega⟩
    have hN0 : N₀ ≠ 0 := by omega
    have hM2 : M = 2 * N₀ := by omega
    refine ⟨N₀, Nat.odd_iff.mpr (by omega), hM2, ?_⟩
    have hf : M.factorization 2 = 1 := by
      rw [hM2, Nat.factorization_mul two_ne_zero hN0, Finsupp.add_apply,
        Nat.prime_two.factorization_self, Nat.factorization_eq_zero_of_not_dvd hN]
    unfold oddPart
    rw [hf, hM2]; simp
  · left
    refine ⟨ho, ?_⟩
    have hf : M.factorization 2 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (by
        rintro ⟨m, rfl⟩; exact (Nat.not_even_iff_odd.mpr ho) (even_two_mul m))
    unfold oddPart
    rw [hf]; simp

lemma part1_of_collision {a b c d : ℤ} {M : ℕ} (hC : Collision a b c d M) :
    ∃ E F : ℕ, Nat.Coprime E F ∧ E * F = oddPart M ∧
      (3*M)^12 < 256 * E^41 ∧ (3*M)^12 < 256 * F^41 := by
  have h4 : ¬ 4 ∣ M := fun h => hC.not4 (by exact_mod_cast h)
  have hM0 : 0 < M := by exact_mod_cast hC.hM
  rcases odd_part_cases M hM0 h4 with ⟨ho, hN⟩ | ⟨N₀, ho, hM2, hN⟩
  · obtain ⟨E, F, hcop, hEF, hE, hF⟩ := hC.part1_core 1 M (Or.inl rfl) ho (by ring)
      ⟨by simp, by simp, by simp, by simp⟩
    exact ⟨E, F, hcop, hEF.trans hN.symm, by exact_mod_cast hE, by exact_mod_cast hF⟩
  · have hM2' : (M:ℤ) = 2 * (N₀:ℤ) := by exact_mod_cast hM2
    have hoz : Odd (N₀:ℤ) := by exact_mod_cast ho.natCast
    obtain ⟨d1, d2, d3, d4⟩ := hC.even_div hoz hM2'
    have h22 : (2:ℤ)^2 = 4 := by norm_num
    obtain ⟨E, F, hcop, hEF, hE, hF⟩ := hC.part1_core 2 N₀ (Or.inr rfl) ho hM2'
      ⟨h22 ▸ d1, h22 ▸ d2, h22 ▸ d3, h22 ▸ d4⟩
    exact ⟨E, F, hcop, hEF.trans hN.symm, by exact_mod_cast hE, by exact_mod_cast hF⟩

lemma part2_of_collision {a b c d : ℤ} {M : ℕ} (hC : Collision a b c d M) {D p e : ℕ}
    (hD : D = 3*M + 2 ∨ D = 3*M - 2) (hp : p.Prime) (hp2 : p ≠ 2) (hdvd : p^e ∣ D) :
    M ≤ 10^12 * (D / p^e)^11 := by
  have hM3 : (3:ℤ) ≤ M := hC.hM3
  have hM3' : 3 ≤ M := by exact_mod_cast hM3
  have hDpos : 0 < D := by omega
  have hqD : D / p^e * p^e = D := Nat.div_mul_cancel hdvd
  have hq : 0 < D / p^e := by
    rcases Nat.eq_zero_or_pos (D / p^e) with h | h
    · rw [h, zero_mul] at hqD; omega
    · exact h
  have hqz : ((D / p^e : ℕ) : ℤ) * (p:ℤ)^e = (D:ℤ) := by exact_mod_cast hqD
  have key : (M:ℤ) ≤ 10^12 * ((D / p^e : ℕ) : ℤ)^11 := by
    rcases hD with hD | hD
    · have hDz : (D:ℤ) = 3*(M:ℤ) + 2*1 := by rw [hD]; push_cast; ring
      exact hC.companion (Or.inl rfl) hp hp2 (by exact_mod_cast hq) (by rw [← hDz, hqz])
    · have hDz : (D:ℤ) = 3*(M:ℤ) + 2*(-1) := by omega
      exact hC.companion (Or.inr rfl) hp hp2 (by exact_mod_cast hq) (by rw [← hDz, hqz])
  exact_mod_cast key

/-- **Main partial theorem, part (1).** If `M` is the largest entry of two distinct sorted
positive Markoff triples, then the odd part `N` of `M` splits as `N = E F` with coprime `E, F`
and `256 T^41 > (3M)^12` for both `T = E` and `T = F`. -/
theorem collision_factor_split {a b c d M : ℕ} (h1 : IsSortedMarkoff a b M)
    (h2 : IsSortedMarkoff c d M) (hne : (a, b) ≠ (c, d)) :
    ∃ E F : ℕ, Nat.Coprime E F ∧ E * F = M / 2 ^ M.factorization 2 ∧
      (3*M)^12 < 256 * E^41 ∧ (3*M)^12 < 256 * F^41 := by
  rcases normalize h1 h2 hne with hC | hC
  · exact part1_of_collision hC
  · exact part1_of_collision hC

/-- **Main partial theorem, part (2).** If `M` is the largest entry of two distinct sorted
positive Markoff triples, `D = 3M + 2` or `D = 3M - 2`, and `P = p^e` is a power of an odd
prime dividing `D`, then `M ≤ 10^12 (D/P)^11`. -/
theorem collision_companion_bound {a b c d M : ℕ} (h1 : IsSortedMarkoff a b M)
    (h2 : IsSortedMarkoff c d M) (hne : (a, b) ≠ (c, d)) {D p e : ℕ}
    (hD : D = 3*M + 2 ∨ D = 3*M - 2) (hp : p.Prime) (hp2 : p ≠ 2) (hdvd : p^e ∣ D) :
    M ≤ 10^12 * (D / p^e)^11 := by
  rcases normalize h1 h2 hne with hC | hC
  · exact part2_of_collision hC hD hp hp2 hdvd
  · exact part2_of_collision hC hD hp hp2 hdvd

/-- Both assertions of the partial theorem together. -/
theorem markoff_collision_power_bounds {a b c d M : ℕ} (h1 : IsSortedMarkoff a b M)
    (h2 : IsSortedMarkoff c d M) (hne : (a, b) ≠ (c, d)) :
    (∃ E F : ℕ, Nat.Coprime E F ∧ E * F = M / 2 ^ M.factorization 2 ∧
      (3*M)^12 < 256 * E^41 ∧ (3*M)^12 < 256 * F^41) ∧
    (∀ D p e : ℕ, (D = 3*M + 2 ∨ D = 3*M - 2) → p.Prime → p ≠ 2 → p^e ∣ D →
      M ≤ 10^12 * (D / p^e)^11) :=
  ⟨collision_factor_split h1 h2 hne,
    fun _ _ _ hD hp hp2 hdvd => collision_companion_bound h1 h2 hne hD hp hp2 hdvd⟩

/-! ## Consequences: three sufficient tests for uniqueness -/

/-- In particular both factors exceed `M^(12/41)`: `T^41 > M^12` for `T = E, F`. -/
theorem collision_factors_exceed {a b c d M : ℕ} (h1 : IsSortedMarkoff a b M)
    (h2 : IsSortedMarkoff c d M) (hne : (a, b) ≠ (c, d)) :
    ∃ E F : ℕ, Nat.Coprime E F ∧ E * F = M / 2 ^ M.factorization 2 ∧
      M^12 < E^41 ∧ M^12 < F^41 := by
  obtain ⟨E, F, hcop, hEF, hE, hF⟩ := collision_factor_split h1 h2 hne
  refine ⟨E, F, hcop, hEF, ?_, ?_⟩
  · have : (3*M)^12 = 531441 * M^12 := by ring
    omega
  · have : (3*M)^12 = 531441 * M^12 := by ring
    omega

/-- **Test 1.** If the odd part of `M` has no coprime split `N = E F` with
`256 E^41 > (3M)^12` and `256 F^41 > (3M)^12`, then `M` determines its sorted triple. -/
theorem uniqueness_of_no_split {a b c d M : ℕ} (h1 : IsSortedMarkoff a b M)
    (h2 : IsSortedMarkoff c d M)
    (hsplit : ¬ ∃ E F : ℕ, Nat.Coprime E F ∧ E * F = M / 2 ^ M.factorization 2 ∧
      (3*M)^12 < 256 * E^41 ∧ (3*M)^12 < 256 * F^41) : (a, b) = (c, d) := by
  by_contra hne
  exact hsplit (collision_factor_split h1 h2 hne)

/-- **Tests 2 and 3.** If an odd prime power `P = p^e` dividing `D = 3M - 2` or `D = 3M + 2`
satisfies `10^12 (D/P)^11 < M`, then `M` determines its sorted triple. -/
theorem uniqueness_of_companion_test {a b c d M : ℕ} (h1 : IsSortedMarkoff a b M)
    (h2 : IsSortedMarkoff c d M) {D p e : ℕ} (hD : D = 3*M - 2 ∨ D = 3*M + 2)
    (hp : p.Prime) (hp2 : p ≠ 2) (hdvd : p^e ∣ D) (htest : 10^12 * (D / p^e)^11 < M) :
    (a, b) = (c, d) := by
  by_contra hne
  have := collision_companion_bound h1 h2 hne hD.symm hp hp2 hdvd
  omega

/-- **Prime-power criterion.** If a prime power `p^j` divides the odd part `N` of `M` and
`(N / p^j)^41 ≤ M^12` (that is, `p^j ≥ N / M^(12/41)`), then `M` determines its sorted
triple: the whole block `p^j` lies in one factor and the other factor would be too small. -/
theorem uniqueness_of_large_prime_power {a b c d M : ℕ} (h1 : IsSortedMarkoff a b M)
    (h2 : IsSortedMarkoff c d M) {p j : ℕ} (hp : p.Prime)
    (hdvd : p^j ∣ M / 2 ^ M.factorization 2)
    (hsmall : (M / 2 ^ M.factorization 2 / p^j)^41 ≤ M^12) : (a, b) = (c, d) := by
  by_contra hne
  obtain ⟨E, F, hcop, hEF, hE, hF⟩ := collision_factors_exceed h1 h2 hne
  set N := M / 2 ^ M.factorization 2 with hNdef
  have hN0 : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · rw [h] at hEF
      rcases Nat.mul_eq_zero.mp hEF with h' | h'
      · rw [h'] at hE; simp at hE
      · rw [h'] at hF; simp at hF
    · exact h
  have hblock : p^j ∣ E ∨ p^j ∣ F := by
    rcases Nat.eq_zero_or_pos j with hj | hj
    · left; rw [hj, pow_zero]; exact one_dvd _
    · rw [← Nat.Coprime.isPrimePow_dvd_mul hcop (hp.isPrimePow.pow hj.ne'), hEF]
      exact hdvd
  have hpj : 0 < p^j := pow_pos hp.pos j
  rcases hblock with ⟨E', hE'⟩ | ⟨F', hF'⟩
  · have hq : N / p^j = E' * F := by
      rw [← hEF, hE', mul_assoc, Nat.mul_div_cancel_left _ hpj]
    have hFle : F ≤ N / p^j := by
      rw [hq]
      have : 0 < E' := by
        rcases Nat.eq_zero_or_pos E' with h | h
        · rw [h, mul_zero] at hE'; rw [hE'] at hE; simp at hE
        · exact h
      exact Nat.le_mul_of_pos_left F this
    have := Nat.pow_le_pow_left hFle 41
    omega
  · have hq : N / p^j = E * F' := by
      rw [← hEF, hF', mul_left_comm, Nat.mul_div_cancel_left _ hpj]
    have hEle : E ≤ N / p^j := by
      rw [hq]
      have : 0 < F' := by
        rcases Nat.eq_zero_or_pos F' with h | h
        · rw [h, mul_zero] at hF'; rw [hF'] at hF; simp at hF
        · exact h
      exact Nat.le_mul_of_pos_right E this
    have := Nat.pow_le_pow_left hEle 41
    omega

end MarkovUniquenessPowerBounds

#print axioms MarkovUniquenessPowerBounds.markoff_collision_power_bounds
#print axioms MarkovUniquenessPowerBounds.uniqueness_of_no_split
#print axioms MarkovUniquenessPowerBounds.uniqueness_of_companion_test
#print axioms MarkovUniquenessPowerBounds.uniqueness_of_large_prime_power
#print axioms MarkovUniquenessPowerBounds.collision_factors_exceed
