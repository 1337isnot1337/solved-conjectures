import Conjectures.AbelianPlanarDifferenceSets.Three
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.FinCases

/-!
# Eisenstein integers and the orientation of the axes

Coordinates `r + s ω` with `ω ^ 2 + ω + 1 = 0`. The planar orders on the axes give divisors of
`n - ω`. When all three axes are cyclic at three the orientations are determined, and the orders
satisfy `a b = c (a + b + 1) + 1 - g`.
-/

namespace AbelianPlanarDifferenceSets

open QuadraticAlgebra

/-- `v t` is not a square for `t ≥ 1`. -/
theorem v_ne_sq {t : ℕ} (ht : 1 ≤ t) (x : ℤ) : x ^ 2 ≠ (v t : ℕ) := by
  intro h
  have h1 : x ^ 2 = (t : ℤ) ^ 2 + t + 1 := by rw [h]; unfold v; push_cast; ring
  have h2 : (1 : ℤ) ≤ t := by exact_mod_cast ht
  have h3 : (t : ℤ) < |x| := lt_of_pow_lt_pow_left₀ 2 (abs_nonneg _) (by rw [sq_abs]; linarith)
  have h4 : |x| < (t : ℤ) + 1 := lt_of_pow_lt_pow_left₀ 2 (by linarith) (by rw [sq_abs]; nlinarith)
  omega

/-- The Eisenstein integers `r + s ω`, with `ω ^ 2 = -1 - ω`. -/
abbrev Eis := QuadraticAlgebra ℤ (-1) (-1)

namespace Eis

/-- Complex conjugation. -/
def conj (z : Eis) : Eis := ⟨z.re - z.im, -z.im⟩

/-- The norm `r ^ 2 - r s + s ^ 2`. -/
def nrm (z : Eis) : ℤ := z.re ^ 2 - z.re * z.im + z.im ^ 2

theorem mul_conj (z : Eis) : z * conj z = ((nrm z : ℤ) : Eis) := by
  ext
  · rw [QuadraticAlgebra.re_intCast]; simp [conj, nrm]; ring
  · rw [QuadraticAlgebra.im_intCast]; simp [conj]; ring

theorem nrm_mul (z w : Eis) : nrm (z * w) = nrm z * nrm w := by
  simp [nrm]; ring

theorem nrm_intCast (k : ℤ) : nrm (k : Eis) = k ^ 2 := by simp [nrm]

theorem nrm_conj (z : Eis) : nrm (conj z) = nrm z := by simp [nrm, conj]; ring

theorem conj_mul (z w : Eis) : conj (z * w) = conj z * conj w := by
  ext <;> simp [conj] <;> ring

theorem conj_intCast (k : ℤ) : conj (k : Eis) = k := by ext <;> simp [conj]

theorem nrm_nonneg (z : Eis) : 0 ≤ nrm z := by
  unfold nrm; nlinarith [sq_nonneg (2 * z.re - z.im), sq_nonneg z.im]

theorem four_nrm (z : Eis) : 4 * nrm z = (2 * z.re - z.im) ^ 2 + 3 * z.im ^ 2 := by
  unfold nrm; ring

/-- Cancellation of a nonzero integer. -/
theorem intCast_cancel {k : ℤ} (hk : k ≠ 0) {z w : Eis} (h : (k : Eis) * z = k * w) : z = w := by
  have h1 := congrArg QuadraticAlgebra.re h
  have h2 := congrArg QuadraticAlgebra.im h
  simp at h1 h2
  ext
  · tauto
  · tauto

theorem mul_cancel {y z w : Eis} (hy : nrm y ≠ 0) (h : y * z = y * w) : z = w := by
  apply intCast_cancel hy
  rw [← mul_conj, mul_comm y, mul_assoc, mul_assoc, h]

/-- The elements of norm one. -/
theorem unit_cases {u : Eis} (h : nrm u = 1) :
    u = ⟨1, 0⟩ ∨ u = ⟨-1, 0⟩ ∨ u = ⟨0, 1⟩ ∨ u = ⟨0, -1⟩ ∨ u = ⟨1, 1⟩ ∨ u = ⟨-1, -1⟩ := by
  obtain ⟨r, s⟩ := u
  have h4 := four_nrm ⟨r, s⟩
  rw [h] at h4
  simp only at h4
  have hs : -1 ≤ s ∧ s ≤ 1 := by constructor <;> nlinarith [sq_nonneg (2 * r - s)]
  have hr : -1 ≤ r ∧ r ≤ 1 := by constructor <;> nlinarith [sq_nonneg (2 * r - s), sq_nonneg s]
  obtain ⟨hs1, hs2⟩ := hs
  obtain ⟨hr1, hr2⟩ := hr
  simp only [QuadraticAlgebra.ext_iff]
  interval_cases r <;> interval_cases s <;> simp_all

/-- The factor `m - ω` or `m - conj ω`. -/
def fac (m : ℕ) : Bool → Eis
  | false => ⟨m, -1⟩
  | true => ⟨m + 1, 1⟩

theorem nrm_fac (m : ℕ) (b : Bool) : nrm (fac m b) = (v m : ℕ) := by
  cases b <;> simp [nrm, fac, v]; ring

theorem conj_fac (m : ℕ) (b : Bool) : conj (fac m b) = fac m (!b) := by
  cases b <;> ext <;> simp [conj, fac]

theorem exists_fac_dvd {n m : ℕ} (h : Orient n m) : ∃ b, fac m b ∣ fac n false := by
  rcases h with ⟨k, hk⟩ | ⟨k, hk⟩
  · refine ⟨false, 1 + k * conj (fac m false), ?_⟩
    have h1 : fac m false * (1 + k * conj (fac m false)) =
        fac m false + k * (fac m false * conj (fac m false)) := by ring
    rw [h1, mul_conj, nrm_fac]
    ext
    · simp [fac]; linarith
    · simp [fac]
  · refine ⟨true, k * conj (fac m true) - 1, ?_⟩
    have h1 : fac m true * (k * conj (fac m true) - 1) =
        k * (fac m true * conj (fac m true)) - fac m true := by ring
    rw [h1, mul_conj, nrm_fac]
    ext
    · simp [fac]; linarith
    · simp [fac]

/-- Two divisors of `N` with norms `b h₁`, `b h₂` for coprime `h₁, h₂`: their product divides
`b N`. -/
theorem two_factor {z₁ z₂ N : Eis} {b h₁ h₂ : ℤ} (hb : b ≠ 0) (h1 : z₁ ∣ N) (h2 : z₂ ∣ N)
    (n1 : nrm z₁ = b * h₁) (n2 : nrm z₂ = b * h₂) (hc : IsCoprime h₁ h₂) :
    ∃ z : Eis, z₁ * z₂ * z = b * N ∧ h₁ * h₂ * nrm z = nrm N := by
  obtain ⟨x, hx⟩ := h1
  obtain ⟨y, hy⟩ := h2
  obtain ⟨α, β, hαβ⟩ := hc
  have hz : z₁ * z₂ * (α * conj z₁ * y + β * conj z₂ * x) = b * N := by
    have e : z₁ * z₂ * (α * conj z₁ * y + β * conj z₂ * x) =
        α * (z₁ * conj z₁) * (z₂ * y) + β * (z₂ * conj z₂) * (z₁ * x) := by ring
    rw [e, mul_conj, mul_conj, ← hx, ← hy, n1, n2]
    have h3 : (b : Eis) * ((α * h₁ + β * h₂ : ℤ) : Eis) = b := by rw [hαβ]; simp
    calc _ = (b : Eis) * ((α * h₁ + β * h₂ : ℤ) : Eis) * N := by push_cast; ring
      _ = _ := by rw [h3]
  refine ⟨_, hz, ?_⟩
  have h4 := congrArg nrm hz
  rw [nrm_mul, nrm_mul, nrm_mul, n1, n2, nrm_intCast] at h4
  have h5 : b ^ 2 ≠ 0 := pow_ne_zero _ hb
  apply mul_left_cancel₀ h5
  rw [← h4]; ring

theorem three_dvd_fac_mul {a b : ℕ} (ha : a % 3 = 1) (hb : b % 3 = 1) (i j : Bool) :
    ((3 : ℤ) : Eis) ∣ fac a i * fac b j := by
  obtain ⟨x, hx⟩ : ∃ x, a = 3 * x + 1 := ⟨a / 3, by omega⟩
  obtain ⟨y, hy⟩ : ∃ y, b = 3 * y + 1 := ⟨b / 3, by omega⟩
  subst hx hy
  cases i <;> cases j
  · exact ⟨⟨3 * x * y + x + y, -(x + y + 1)⟩, by ext <;> simp [fac] <;> ring⟩
  · exact ⟨⟨(3 * x + 1) * y + 2 * x + 1, x - y⟩, by ext <;> simp [fac] <;> ring⟩
  · exact ⟨⟨(3 * y + 1) * x + 2 * y + 1, y - x⟩, by ext <;> simp [fac] <;> ring⟩
  · exact ⟨⟨3 * x * y + 2 * x + 2 * y + 1, x + y + 1⟩, by ext <;> simp [fac] <;> ring⟩

/-- Divisibility of a product by a divisor of the norm of one of its factors. -/
theorem dvd_of_fac {z N W : Eis} (h : z ∣ N) : ((nrm z : ℤ) : Eis) ∣ z * W * conj N := by
  obtain ⟨x, hx⟩ := h
  refine ⟨W * conj x, ?_⟩
  rw [hx, conj_mul, ← mul_conj]; ring

/-- The product of the three oriented factors is a unit times `g (n - ω)`. -/
theorem three_factor {n g a b c f₀ f₁ f₂ : ℕ} {i j k : Bool} (hg : g = 1 ∨ g = 3)
    (ha : v a = g * f₀) (hb : v b = g * f₁) (hc : v c = g * f₂) (hn : v n = g * (f₀ * f₁ * f₂))
    (h01 : f₀.Coprime f₁) (h02 : f₀.Coprime f₂) (h12 : f₁.Coprime f₂)
    (da : fac a i ∣ fac n false) (db : fac b j ∣ fac n false) (dc : fac c k ∣ fac n false) :
    ∃ u : Eis, nrm u = 1 ∧ fac a i * fac b j * fac c k = (g : ℤ) * u * fac n false := by
  have hg0 : g ≠ 0 := by rcases hg with h | h <;> omega
  have cast : ∀ {x y : ℕ}, x.Coprime y → IsCoprime ((x : ℤ) : Eis) ((y : ℤ) : Eis) := fun h =>
    (Nat.isCoprime_iff_coprime.2 h).map (Int.castRingHom Eis)
  set W := fac a i * fac b j * fac c k * conj (fac n false) with hW
  have d0 : ((f₀ : ℤ) : Eis) ∣ W := by
    have h1 := dvd_of_fac (W := fac b j * fac c k) da
    rw [nrm_fac, ha] at h1
    refine (Dvd.intro_left ((g : ℤ) : Eis) (by push_cast; ring)).trans (h1.trans ?_)
    rw [hW]; exact Dvd.intro 1 (by ring)
  have d1 : ((f₁ : ℤ) : Eis) ∣ W := by
    have h1 := dvd_of_fac (W := fac a i * fac c k) db
    rw [nrm_fac, hb] at h1
    refine (Dvd.intro_left ((g : ℤ) : Eis) (by push_cast; ring)).trans (h1.trans ?_)
    rw [hW]; exact Dvd.intro 1 (by ring)
  have d2 : ((f₂ : ℤ) : Eis) ∣ W := by
    have h1 := dvd_of_fac (W := fac a i * fac b j) dc
    rw [nrm_fac, hc] at h1
    refine (Dvd.intro_left ((g : ℤ) : Eis) (by push_cast; ring)).trans (h1.trans ?_)
    rw [hW]; exact Dvd.intro 1 (by ring)
  have d012 : (((f₀ * f₁ * f₂ : ℕ) : ℤ) : Eis) ∣ W := by
    have h1 := (cast h01).mul_dvd d0 d1
    have h2 : IsCoprime (((f₀ : ℤ) : Eis) * ((f₁ : ℤ) : Eis)) ((f₂ : ℤ) : Eis) :=
      (cast h02).mul_left (cast h12)
    have h3 := h2.mul_dvd h1 d2
    push_cast at h3 ⊢
    exact h3
  have dall : (((g * v n : ℕ) : ℤ) : Eis) ∣ W := by
    rcases hg with rfl | rfl
    · rw [hn]; simpa using d012
    · have h3 : ∀ {x f : ℕ}, v x = 3 * f → x % 3 = 1 ∧ Nat.Coprime 3 f := by
        intro x f hx
        refine ⟨three_dvd_v.1 (hx ▸ Dvd.intro _ rfl), ?_⟩
        rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
        rintro ⟨y, rfl⟩
        exact v_not_nine x ⟨y, by rw [hx]; ring⟩
      have d9 : ((9 : ℤ) : Eis) ∣ W := by
        have e1 := three_dvd_fac_mul (h3 ha).1 (h3 hb).1 i j
        have e2 := three_dvd_fac_mul (h3 hc).1 (h3 hn).1 k true
        rw [hW, conj_fac, mul_assoc]
        have := mul_dvd_mul e1 e2
        refine dvd_trans (Dvd.intro 1 ?_) this
        ext <;> simp
      have hc9 : Nat.Coprime 9 (f₀ * f₁ * f₂) := by
        have := (((h3 ha).2.mul_right (h3 hb).2).mul_right (h3 hc).2).pow_left 2
        exact this
      have h4 := (cast hc9).mul_dvd (by exact_mod_cast d9) d012
      rw [hn]
      refine dvd_trans (Dvd.intro 1 ?_) h4
      push_cast; ring
  obtain ⟨u, hu⟩ := dall
  have hvn : ((v n : ℕ) : ℤ) ≠ 0 := by exact_mod_cast (v_pos n).ne'
  have hP : fac a i * fac b j * fac c k = (g : ℤ) * u * fac n false := by
    apply mul_cancel (y := conj (fac n false)) (by rw [nrm_conj, nrm_fac]; exact hvn)
    have h1 := mul_conj (fac n false)
    rw [nrm_fac] at h1
    calc _ = W := by rw [hW]; ring
      _ = (g : ℤ) * u * ((v n : ℕ) : ℤ) := by rw [hu]; push_cast; ring
      _ = _ := by rw [← h1]; ring
  refine ⟨u, ?_, hP⟩
  have h5 := congrArg nrm hP
  simp only [nrm_mul, nrm_fac, nrm_intCast] at h5
  rw [ha, hb, hc] at h5
  have h6 : (g : ℤ) ^ 2 * (v n : ℕ) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by exact_mod_cast hg0)) hvn
  apply mul_left_cancel₀ h6
  calc _ = (g : ℤ) ^ 2 * nrm u * (v n : ℕ) := by ring
    _ = _ := by rw [← h5, hn]; push_cast; ring

end Eis

open Eis

section Signs
variable {n g a b c : ℕ}

theorem distinct_bounds (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : (a : ℤ) + b + c + 15 ≤ a * b * c := by
  have key : ∀ x y z : ℕ, 2 ≤ x → x < y → y < z → (x : ℤ) + y + z + 15 ≤ x * y * z := by
    intro x y z hx hxy hyz
    obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hx
    obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_lt hxy
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_lt hyz
    push_cast
    have : (0 : ℤ) ≤ p := by positivity
    have : (0 : ℤ) ≤ q := by positivity
    have : (0 : ℤ) ≤ r := by positivity
    ring_nf
    nlinarith [mul_nonneg ‹(0 : ℤ) ≤ p› ‹(0 : ℤ) ≤ q›, mul_nonneg ‹(0 : ℤ) ≤ p› ‹(0 : ℤ) ≤ r›,
      mul_nonneg ‹(0 : ℤ) ≤ q› ‹(0 : ℤ) ≤ r›, mul_nonneg (mul_nonneg ‹(0 : ℤ) ≤ p›
      ‹(0 : ℤ) ≤ q›) ‹(0 : ℤ) ≤ r›, mul_nonneg ‹(0 : ℤ) ≤ p› (sq_nonneg (p : ℤ)),
      mul_nonneg ‹(0 : ℤ) ≤ q› (sq_nonneg (p : ℤ)), mul_nonneg ‹(0 : ℤ) ≤ r› (sq_nonneg (p : ℤ)),
      mul_nonneg ‹(0 : ℤ) ≤ p› (sq_nonneg (q : ℤ)), sq_nonneg (p : ℤ), sq_nonneg (q : ℤ)]
  rcases lt_or_gt_of_ne hab with h1 | h1 <;> rcases lt_or_gt_of_ne hac with h2 | h2 <;>
    rcases lt_or_gt_of_ne hbc with h3 | h3
  · have := key a b c ha h1 h3; linarith
  · have := key a c b ha h2 h3; linarith
  · omega
  · have := key c a b hc h2 h1; linarith
  · have := key b a c hb h1 h2; linarith
  · omega
  · have := key b c a hb h3 h2; linarith
  · have := key c b a hc h3 h1; linarith

/-- All three factors cannot have the same orientation. -/
theorem same_sign_false (hg : g ≤ 3) (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) (s : Bool) {u : Eis} (hu : nrm u = 1)
    (h : fac a false * fac b false * fac c false = (g : ℤ) * u * fac n s) : False := by
  have hd := distinct_bounds ha hb hc hab hac hbc
  have h1 := congrArg QuadraticAlgebra.re h
  have h2 := congrArg QuadraticAlgebra.im h
  have ha' : (2 : ℤ) ≤ a := by exact_mod_cast ha
  have hb' : (2 : ℤ) ≤ b := by exact_mod_cast hb
  have hc' : (2 : ℤ) ≤ c := by exact_mod_cast hc
  have hg' : (g : ℤ) ≤ 3 := by exact_mod_cast hg
  have hg0 : (0 : ℤ) ≤ g := by positivity
  have hn0 : (0 : ℤ) ≤ n := by positivity
  have hgn := mul_nonneg hg0 hn0
  have hab' : (4 : ℤ) ≤ a * b := by nlinarith
  have hac' : (4 : ℤ) ≤ a * c := by nlinarith
  have hbc' : (4 : ℤ) ≤ b * c := by nlinarith
  rcases unit_cases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> cases s <;>
    simp [fac] at h1 h2 <;> nlinarith

/-- The mixed orientation fixes the unit and gives the two orientation formulas. -/
theorem mixed_sign (hg : g = 1 ∨ g = 3) (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c)
    (hmod : (g = 1 ∧ a % 3 ≠ 1 ∧ b % 3 = a % 3 ∧ c % 3 = a % 3) ∨
      (g = 3 ∧ a % 3 = 1 ∧ b % 3 = 1 ∧ c % 3 = 1)) (s : Bool) {u : Eis} (hu : nrm u = 1)
    (h : fac a false * fac b false * fac c true = (g : ℤ) * u * fac n s) :
    s = false ∧ (a : ℤ) * b = c * (a + b + 1) + 1 - g ∧
      (g : ℤ) * n = (v c : ℕ) * (a + b + 1) - g * (c + 1) := by
  have hd := distinct_bounds ha hb hc hab hac hbc
  have h1 := congrArg QuadraticAlgebra.re h
  have h2 := congrArg QuadraticAlgebra.im h
  have ha' : (2 : ℤ) ≤ a := by exact_mod_cast ha
  have hb' : (2 : ℤ) ≤ b := by exact_mod_cast hb
  have hc' : (2 : ℤ) ≤ c := by exact_mod_cast hc
  have hg' : (g : ℤ) ≤ 3 := by rcases hg with rfl | rfl <;> norm_num
  have hg0 : (0 : ℤ) ≤ g := by positivity
  have hn0 : (0 : ℤ) ≤ n := by positivity
  have hgn := mul_nonneg hg0 hn0
  have hab' : (4 : ℤ) ≤ a * b := by nlinarith
  have hac' : (4 : ℤ) ≤ a * c := by nlinarith
  have hbc' : (4 : ℤ) ≤ b * c := by nlinarith
  -- the coefficient of `ω` is not `+ g`
  have hQ : ¬ (a : ℤ) * b - 1 - (a + b + 1) * c = g := by
    intro hQ
    rcases hmod with ⟨rfl, h3, h4, h5⟩ | ⟨rfl, h3, h4, h5⟩
    · obtain ⟨x, hx⟩ : ∃ x r : ℕ, a = 3 * x + r ∧ (r = 0 ∨ r = 2) :=
        ⟨a / 3, a % 3, by omega, by omega⟩
      obtain ⟨r, hx, hr⟩ := hx
      obtain ⟨y, hy⟩ : ∃ y : ℕ, b = 3 * y + r := ⟨b / 3, by omega⟩
      obtain ⟨z, hz⟩ : ∃ z : ℕ, c = 3 * z + r := ⟨c / 3, by omega⟩
      subst hx hy hz
      push_cast at hQ
      rcases hr with rfl | rfl
      · push_cast at hQ
        have : (3 : ℤ) * (3 * x * y - (3 * x + 3 * y + 1) * z) = 2 := by linear_combination hQ
        omega
      · push_cast at hQ
        have : (3 : ℤ) * (3 * x * y + 2 * x + 2 * y + 1 - (3 * x + 3 * y + 5) * z -
            2 * x - 2 * y - 3)
            = 2 := by linear_combination hQ
        omega
    · obtain ⟨x, hx⟩ : ∃ x : ℕ, a = 3 * x + 1 := ⟨a / 3, by omega⟩
      obtain ⟨y, hy⟩ : ∃ y : ℕ, b = 3 * y + 1 := ⟨b / 3, by omega⟩
      obtain ⟨z, hz⟩ : ∃ z : ℕ, c = 3 * z + 1 := ⟨c / 3, by omega⟩
      subst hx hy hz
      push_cast at hQ
      have : (9 : ℤ) * (x * y - (x + y + 1) * z) = 6 := by linear_combination hQ
      omega
  have hv : ((v c : ℕ) : ℤ) = c ^ 2 + c + 1 := by unfold v; push_cast; ring
  rw [hv]
  rcases unit_cases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> cases s <;>
    simp [fac] at h1 h2
  case inl.false => exact ⟨rfl, by linarith, by nlinarith⟩
  all_goals exfalso
  case inl.true => exact hQ (by linarith)
  all_goals nlinarith

end Signs

end AbelianPlanarDifferenceSets
