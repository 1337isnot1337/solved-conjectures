import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

/-!
# Simultaneous projections in a plane over a large prime field (planes.md)

The first part of planes.md states: for a fixed finite set of labels and an accuracy `ρ > 0`
there are directions `d_i` in the plane over `𝔽_P`, for all large primes `P`, such that for each
label `i` and arbitrary targets on the real two-dimensional torus, one for each partner `j ≠ i`,
a single point `v` has coordinates in every basis `(d_i, d_j)` within `ρ` of the target for `j`.
A coordinate `c ∈ 𝔽_P` is read as the real number `c.val / P` modulo one.

The written proof uses generic directions, the Schwartz–Zippel bound and the density of
trigonometric polynomials. Here the directions are explicit integer vectors
`d_j = (p_j, p_j x_j)` with `x_j = G ^ 3 ^ j` and `p_j = G ^ (j 3^(n+1))`, independent of `P`.
For `v = (0, Λ_i y)` the coordinates of `v` in the basis `(d_i, d_j)` are `A_{ij} y` and
`B_{ij} y` with integers `A_{ij}, B_{ij}`. After a fixed unimodular change of the coordinates
with `j < i` (consecutive differences), the coefficients have pairwise distinct orders of
magnitude in powers of `G`. A nested-interval argument (`lacunary_near`) then finds a real `x`
with every `A x`, `B x` close to its target modulo one, and `y = ⌊x P⌋` works for large `P`.

Main result: `simultaneous_projection`.
-/

open Finset

namespace CillerueloQuasiSidon

/-- `t` lies within `ρ` of an integer. -/
def Near (t ρ : ℝ) : Prop := ∃ m : ℤ, |t - m| ≤ ρ

lemma Near.mono {t ρ σ : ℝ} (h : Near t ρ) (hσ : ρ ≤ σ) : Near t σ :=
  let ⟨m, hm⟩ := h; ⟨m, hm.trans hσ⟩

lemma Near.add {s t ρ σ : ℝ} (hs : Near s ρ) (ht : Near t σ) : Near (s + t) (ρ + σ) := by
  obtain ⟨m, hm⟩ := hs
  obtain ⟨k, hk⟩ := ht
  refine ⟨m + k, ?_⟩
  calc |s + t - ((m + k : ℤ) : ℝ)| = |(s - m) + (t - k)| := by push_cast; ring_nf
    _ ≤ |s - m| + |t - k| := abs_add_le _ _
    _ ≤ ρ + σ := add_le_add hm hk

lemma Near.add_int {t ρ : ℝ} (h : Near t ρ) (z : ℤ) : Near (t + z) ρ := by
  obtain ⟨m, hm⟩ := h
  exact ⟨m + z, by push_cast; convert hm using 2; ring⟩

lemma Near.neg {t ρ : ℝ} (h : Near t ρ) : Near (-t) ρ := by
  obtain ⟨m, hm⟩ := h
  exact ⟨-m, by push_cast; rw [show -t - -(m : ℝ) = -(t - m) by ring, abs_neg]; exact hm⟩

lemma Near.of_close {s t ρ σ : ℝ} (h : Near s ρ) (hst : |t - s| ≤ σ) : Near t (ρ + σ) := by
  obtain ⟨m, hm⟩ := h
  refine ⟨m, ?_⟩
  calc |t - m| = |(s - m) + (t - s)| := by ring_nf
    _ ≤ |s - m| + |t - s| := abs_add_le _ _
    _ ≤ ρ + σ := add_le_add hm hst

lemma near_sum {ι : Type*} [DecidableEq ι] (S : Finset ι) (f : ι → ℝ) (ρ : ℝ)
    (h : ∀ k ∈ S, Near (f k) ρ) : Near (∑ k ∈ S, f k) (S.card * ρ) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have := (h a (mem_insert_self _ _)).add (ih fun k hk => h k (mem_insert_of_mem hk))
    exact this.mono (by push_cast; linarith)

/-! ## One coordinate and the nested intervals -/

/-- In an interval of length `ℓ ≥ 2 / |u|` there is a subinterval of length `2ρ/|u|` on which
`u x - θ` is within `ρ` of an integer. -/
lemma near_step (u θ a ℓ ρ : ℝ) (hu : u ≠ 0) (hρ1 : ρ ≤ 1 / 2) (hℓ : 2 ≤ ℓ * |u|) :
    ∃ b, a ≤ b ∧ b + 2 * ρ / |u| ≤ a + ℓ ∧
      ∀ x, b ≤ x → x ≤ b + 2 * ρ / |u| → Near (u * x - θ) ρ := by
  have key : ∀ u θ : ℝ, 0 < u → 2 ≤ ℓ * u → ∃ b, a ≤ b ∧ b + 2 * ρ / u ≤ a + ℓ ∧
      ∀ x, b ≤ x → x ≤ b + 2 * ρ / u → Near (u * x - θ) ρ := by
    intro u θ hu hℓ
    set m : ℤ := ⌈u * a - θ + ρ⌉ with hm
    have h1 := Int.le_ceil (u * a - θ + ρ)
    have h2 := Int.ceil_lt_add_one (u * a - θ + ρ)
    rw [← hm] at h1 h2
    refine ⟨(m + θ - ρ) / u, ?_, ?_, ?_⟩
    · rw [le_div_iff₀ hu]; linarith
    · rw [← add_div, div_le_iff₀ hu]; nlinarith
    · intro x hx1 hx2
      refine ⟨m, ?_⟩
      rw [div_le_iff₀ hu] at hx1
      rw [← add_div, le_div_iff₀ hu] at hx2
      rw [abs_le]; constructor <;> nlinarith
  rcases lt_or_gt_of_ne hu with hneg | hpos
  · obtain ⟨b, h1, h2, h3⟩ := key (-u) (-θ) (by linarith) (by rwa [abs_of_neg hneg] at hℓ)
    refine ⟨b, h1, by rwa [abs_of_neg hneg], fun x hx1 hx2 => ?_⟩
    rw [abs_of_neg hneg] at hx2
    have := (h3 x hx1 hx2).neg
    convert this using 1; ring
  · rw [abs_of_pos hpos] at hℓ ⊢
    exact key u θ hpos hℓ

/-- **Lacunary coefficients.** If the nonzero coefficients `u k`, `k ∈ S`, have pairwise
ratios at most `ρ ≤ 1/2` (in one direction or the other), then for any targets `θ k` every
interval of length `ℓ ≥ 2 / |u k|` contains a real `x` with all `u k * x - θ k` within `ρ` of
integers. -/
theorem lacunary_near {ι : Type*} [DecidableEq ι] (u θ : ι → ℝ) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hρ1 : ρ ≤ 1 / 2) (S : Finset ι) (hu : ∀ k ∈ S, u k ≠ 0)
    (hlac : ∀ k ∈ S, ∀ l ∈ S, k ≠ l → |u k| ≤ ρ * |u l| ∨ |u l| ≤ ρ * |u k|)
    (a ℓ : ℝ) (hℓ0 : 0 ≤ ℓ) (hℓ : ∀ k ∈ S, 2 ≤ ℓ * |u k|) :
    ∃ x, a ≤ x ∧ x ≤ a + ℓ ∧ ∀ k ∈ S, Near (u k * x - θ k) ρ := by
  induction S using Finset.strongInduction generalizing a ℓ with
  | H S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hne
    · exact ⟨a, le_rfl, by linarith, by simp⟩
    obtain ⟨k0, hk0, hmin⟩ := S.exists_min_image (fun k => |u k|) hne
    have hu0 : 0 < |u k0| := abs_pos.2 (hu k0 hk0)
    obtain ⟨b, hab, hbl, hnear⟩ := near_step (u k0) (θ k0) a ℓ ρ (hu k0 hk0) hρ1 (hℓ k0 hk0)
    obtain ⟨x, hx1, hx2, hx⟩ := ih (S.erase k0) (Finset.erase_ssubset hk0)
      (fun k hk => hu k (mem_of_mem_erase hk))
      (fun k hk l hl hkl => hlac k (mem_of_mem_erase hk) l (mem_of_mem_erase hl) hkl)
      b (2 * ρ / |u k0|) (by positivity) (fun k hk => by
        have hk' := mem_erase.1 hk
        have h1 := hmin k hk'.2
        have hk0' : 0 < |u k| := abs_pos.2 (hu k hk'.2)
        rcases hlac k0 hk0 k hk'.2 (Ne.symm hk'.1) with h | h
        · rw [div_mul_eq_mul_div, le_div_iff₀ hu0]; linarith
        · exfalso; nlinarith)
    refine ⟨x, by linarith, by linarith, fun k hk => ?_⟩
    by_cases hkk : k = k0
    · subst hkk; exact hnear x hx1 hx2
    · exact hx k (mem_erase.2 ⟨hkk, hk⟩)

/-! ## The explicit directions -/

section Directions

variable (n G : ℕ)

/-- `x_j = G ^ 3 ^ j`, the slope of the direction `d_j`. -/
def xs (j : ℕ) : ℤ := (G : ℤ) ^ 3 ^ j

/-- `p_j = G ^ (j 3^(n+1))`, the multiplier of the direction `d_j`. -/
def ps (j : ℕ) : ℤ := (G : ℤ) ^ (j * 3 ^ (n + 1))

/-- The direction `d_j = (p_j, p_j x_j)`. -/
def dirs (j : ℕ) : ℤ × ℤ := (ps n G j, ps n G j * xs G j)

/-- The determinant of `(d_i, d_j)`. -/
def dl (i j : ℕ) : ℤ := ps n G i * ps n G j * (xs G j - xs G i)

/-- The product of the determinants `dl i k` over `k < n`, `k ≠ i, j`. -/
def prodRest (i j : ℕ) : ℤ := ∏ k ∈ ((range n).erase i).erase j, dl n G i k

/-- `Λ_i`, the product of the determinants `dl i k` over `k < n`, `k ≠ i`. -/
def lam (i : ℕ) : ℤ := ∏ k ∈ (range n).erase i, dl n G i k

/-- The first coordinate of `(0, Λ_i)` in the basis `(d_i, d_j)`. -/
def acoef (i j : ℕ) : ℤ := -(ps n G j) * prodRest n G i j

/-- The second coordinate of `(0, Λ_i)` in the basis `(d_i, d_j)`. -/
def bcoef (i j : ℕ) : ℤ := ps n G i * prodRest n G i j

lemma lam_eq {i j : ℕ} (hj : j < n) (hij : j ≠ i) :
    lam n G i = dl n G i j * prodRest n G i j := by
  unfold lam prodRest
  rw [Finset.mul_prod_erase _ _ (mem_erase.2 ⟨hij, mem_range.2 hj⟩)]

lemma coef_decomp {i j : ℕ} (hj : j < n) (hij : j ≠ i) :
    acoef n G i j * (dirs n G i).1 + bcoef n G i j * (dirs n G j).1 = 0 ∧
    acoef n G i j * (dirs n G i).2 + bcoef n G i j * (dirs n G j).2 = lam n G i := by
  rw [lam_eq n G hj hij]
  simp only [acoef, bcoef, dirs, dl]
  constructor <;> ring

variable {G}

lemma xs_real (j : ℕ) : ((xs G j : ℤ) : ℝ) = (G : ℝ) ^ 3 ^ j := by simp [xs]

lemma ps_real (j : ℕ) : ((ps n G j : ℤ) : ℝ) = (G : ℝ) ^ (j * 3 ^ (n + 1)) := by simp [ps]

lemma two_xs_le (hG : 2 ≤ G) {j k : ℕ} (hjk : j < k) :
    2 * (G : ℝ) ^ 3 ^ j ≤ (G : ℝ) ^ 3 ^ k := by
  have hG' : (2 : ℝ) ≤ G := by exact_mod_cast hG
  have h3 : 3 ^ j < 3 ^ k := Nat.pow_lt_pow_right (by norm_num) hjk
  have e : (G : ℝ) ^ 3 ^ k = (G : ℝ) ^ 3 ^ j * (G : ℝ) ^ (3 ^ k - 3 ^ j) := by
    rw [← pow_add]; congr 1; omega
  have h1 : (G : ℝ) ^ 1 ≤ (G : ℝ) ^ (3 ^ k - 3 ^ j) :=
    pow_le_pow_right₀ (by linarith) (by omega)
  rw [e]
  have : (0 : ℝ) < (G : ℝ) ^ 3 ^ j := by positivity
  nlinarith

lemma xs_strictMono (hG : 2 ≤ G) {j k : ℕ} (hjk : j < k) :
    (G : ℝ) ^ 3 ^ j < (G : ℝ) ^ 3 ^ k := by
  have := two_xs_le hG hjk
  have : (0 : ℝ) < (G : ℝ) ^ 3 ^ j := by have : (0 : ℝ) < G := by exact_mod_cast (by omega : 0 < G)
                                         positivity
  linarith

lemma dl_ne_zero (hG : 2 ≤ G) {i j : ℕ} (hij : j ≠ i) : dl n G i j ≠ 0 := by
  have hG0 : (G : ℤ) ≠ 0 := by exact_mod_cast (by omega : G ≠ 0)
  have hx : xs G j - xs G i ≠ 0 := by
    intro h
    have h' : ((xs G j : ℤ) : ℝ) = ((xs G i : ℤ) : ℝ) := by exact_mod_cast (by linarith : xs G j = xs G i)
    rw [xs_real, xs_real] at h'
    rcases lt_or_gt_of_ne hij with hl | hl
    · linarith [xs_strictMono hG hl]
    · linarith [xs_strictMono hG hl]
  unfold dl ps
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hG0) (pow_ne_zero _ hG0)) hx

/-- The real coefficient of the first coordinate of `(0, 1)` in the basis `(d_i, d_j)`. -/
noncomputable def alpha (n G i j : ℕ) : ℝ :=
  -1 / ((G : ℝ) ^ (i * 3 ^ (n + 1)) * ((G : ℝ) ^ 3 ^ j - (G : ℝ) ^ 3 ^ i))

/-- The real coefficient of the second coordinate of `(0, 1)` in the basis `(d_i, d_j)`. -/
noncomputable def beta (n G i j : ℕ) : ℝ :=
  1 / ((G : ℝ) ^ (j * 3 ^ (n + 1)) * ((G : ℝ) ^ 3 ^ j - (G : ℝ) ^ 3 ^ i))

lemma G_pos (hG : 2 ≤ G) : (0 : ℝ) < G := by exact_mod_cast (by omega : 0 < G)

lemma sub_ne (hG : 2 ≤ G) {i j : ℕ} (hij : j ≠ i) :
    (G : ℝ) ^ 3 ^ j - (G : ℝ) ^ 3 ^ i ≠ 0 := by
  rcases lt_or_gt_of_ne hij with hl | hl
  · linarith [xs_strictMono hG hl]
  · linarith [xs_strictMono hG hl]

lemma acoef_real (hG : 2 ≤ G) {i j : ℕ} (hj : j < n) (hij : j ≠ i) :
    ((acoef n G i j : ℤ) : ℝ) = lam n G i * alpha n G i j := by
  rw [lam_eq n G hj hij]
  have h0 := G_pos hG
  have hs := sub_ne hG hij
  simp only [acoef, dl, alpha, Int.cast_mul, Int.cast_neg, Int.cast_sub, ps_real, xs_real]
  field_simp

lemma bcoef_real (hG : 2 ≤ G) {i j : ℕ} (hj : j < n) (hij : j ≠ i) :
    ((bcoef n G i j : ℤ) : ℝ) = lam n G i * beta n G i j := by
  rw [lam_eq n G hj hij]
  have h0 := G_pos hG
  have hs := sub_ne hG hij
  simp only [bcoef, dl, beta, Int.cast_mul, Int.cast_sub, ps_real, xs_real]
  field_simp

/-- The transformed coefficients for the label `i`: for `j < i` the first coordinates are
replaced by consecutive differences. -/
noncomputable def ucoef (n G i : ℕ) : ℕ × Bool → ℝ
  | (j, false) => if i < j then alpha n G i j
      else alpha n G i j - (if j + 1 < i then alpha n G i (j + 1) else 0)
  | (j, true) => beta n G i j

/-- The order of magnitude of `ucoef n G i k`, as a power of `G⁻¹`. -/
def expo (n i : ℕ) : ℕ × Bool → ℕ
  | (j, false) => if i < j then i * 3 ^ (n + 1) + 3 ^ j
      else if j + 1 < i then i * 3 ^ (n + 1) + (2 * 3 ^ i - 3 ^ (j + 1))
      else i * 3 ^ (n + 1) + 3 ^ i
  | (j, true) => j * 3 ^ (n + 1) + 3 ^ max i j

lemma ratio_bounds {X Y : ℝ} (hY : 0 < Y) (h2 : 2 * Y ≤ X) :
    1 ≤ X / (X - Y) ∧ X / (X - Y) ≤ 2 := by
  have hXY : 0 < X - Y := by linarith
  rw [le_div_iff₀ hXY, div_le_iff₀ hXY]; constructor <;> linarith

lemma ratio_bounds' {X Y : ℝ} (hY : 0 < Y) (h2 : 2 * Y ≤ X) :
    1 / 2 ≤ (X - Y) / X ∧ (X - Y) / X ≤ 1 := by
  have hX : 0 < X := by linarith
  rw [le_div_iff₀ hX, div_le_iff₀ hX]; constructor <;> linarith

lemma ucoef_bounds (hG : 2 ≤ G) {i j : ℕ} (hij : j ≠ i) (b : Bool) :
    1 / 2 ≤ |ucoef n G i (j, b)| * (G : ℝ) ^ expo n i (j, b) ∧
      |ucoef n G i (j, b)| * (G : ℝ) ^ expo n i (j, b) ≤ 4 := by
  have h0 := G_pos hG
  set T := 3 ^ (n + 1)
  have hX : ∀ k, (0 : ℝ) < (G : ℝ) ^ 3 ^ k := fun k => by positivity
  have hP : ∀ k, (0 : ℝ) < (G : ℝ) ^ (k * T) := fun k => by positivity
  -- the basic shape `|±1/(P (X - Y))| * (P X) = X / (X - Y)`
  have shape : ∀ (P X Y : ℝ) (s : ℝ), 0 < P → 0 < Y → 2 * Y ≤ X → (s = 1 ∨ s = -1) →
      |s / (P * (X - Y))| * (P * X) = X / (X - Y) := by
    intro P X Y s hP hY h2 hs
    have hXY : 0 < X - Y := by linarith
    have : |s| = 1 := by rcases hs with rfl | rfl <;> simp
    rw [abs_div, this, abs_of_pos (by positivity)]
    field_simp
  cases b with
  | true =>
    simp only [ucoef, expo, beta]
    rcases lt_or_gt_of_ne hij with hl | hl
    · -- j < i
      rw [max_eq_left hl.le, pow_add (G : ℝ)]
      have e : (1 : ℝ) / ((G : ℝ) ^ (j * T) * ((G : ℝ) ^ 3 ^ j - (G : ℝ) ^ 3 ^ i)) =
          (-1) / ((G : ℝ) ^ (j * T) * ((G : ℝ) ^ 3 ^ i - (G : ℝ) ^ 3 ^ j)) := by
        rw [show (G : ℝ) ^ 3 ^ j - (G : ℝ) ^ 3 ^ i = -((G : ℝ) ^ 3 ^ i - (G : ℝ) ^ 3 ^ j) by ring,
          mul_neg, div_neg, neg_div]
      rw [e, shape _ _ _ _ (hP j) (hX j) (two_xs_le hG hl) (Or.inr rfl)]
      obtain ⟨u1, u2⟩ := ratio_bounds (hX j) (two_xs_le hG hl); exact ⟨by linarith, by linarith⟩
    · rw [max_eq_right hl.le, pow_add (G : ℝ),
        shape _ _ _ _ (hP j) (hX i) (two_xs_le hG hl) (Or.inl rfl)]
      obtain ⟨u1, u2⟩ := ratio_bounds (hX i) (two_xs_le hG hl); exact ⟨by linarith, by linarith⟩
  | false =>
    simp only [ucoef, expo, alpha]
    by_cases hl : i < j
    · simp only [hl, ↓reduceIte]
      rw [pow_add (G : ℝ), shape _ _ _ _ (hP i) (hX i) (two_xs_le hG hl) (Or.inr rfl)]
      obtain ⟨u1, u2⟩ := ratio_bounds (hX i) (two_xs_le hG hl); exact ⟨by linarith, by linarith⟩
    · have hji : j < i := lt_of_le_of_ne (not_lt.1 hl) hij
      simp only [hl, ↓reduceIte]
      by_cases h1 : j + 1 < i
      · simp only [h1, ↓reduceIte]
        have hj1 : j < j + 1 := Nat.lt_succ_self j
        set Xi := (G : ℝ) ^ 3 ^ i
        set Xj := (G : ℝ) ^ 3 ^ j
        set Xk := (G : ℝ) ^ 3 ^ (j + 1)
        set P := (G : ℝ) ^ (i * T)
        have a1 := two_xs_le hG hji
        have a2 := two_xs_le hG h1
        have a3 := two_xs_le hG hj1
        have hXi := hX i; have hXj := hX j; have hXk := hX (j + 1); have hPi := hP i
        have hD1 : 0 < Xi - Xj := by linarith
        have hD2 : 0 < Xi - Xk := by linarith
        have hval : -1 / (P * (Xj - Xi)) - -1 / (P * (Xk - Xi)) =
            -((Xk - Xj) / (P * (Xi - Xj) * (Xi - Xk))) := by
          have n1 : Xj - Xi ≠ 0 := (by linarith : Xj - Xi < 0).ne
          have n2 : Xk - Xi ≠ 0 := (by linarith : Xk - Xi < 0).ne
          have n3 : P ≠ 0 := hPi.ne'
          rw [div_sub_div _ _ (mul_ne_zero n3 n1) (mul_ne_zero n3 n2), neg_div', div_eq_div_iff
            (mul_ne_zero (mul_ne_zero n3 n1) (mul_ne_zero n3 n2))
            (mul_ne_zero (mul_ne_zero n3 hD1.ne') hD2.ne')]
          ring
        have hpow : (G : ℝ) ^ (2 * 3 ^ i - 3 ^ (j + 1)) * Xk = Xi ^ 2 := by
          have h3 : 3 ^ (j + 1) ≤ 3 ^ i := Nat.pow_le_pow_right (by norm_num) h1.le
          rw [← pow_add, ← pow_mul, show 2 * 3 ^ i - 3 ^ (j + 1) + 3 ^ (j + 1) = 3 ^ i * 2 by
            omega]
        rw [hval, abs_neg, abs_of_pos (div_pos (by linarith) (by positivity)), pow_add (G : ℝ)]
        have e : (Xk - Xj) / (P * (Xi - Xj) * (Xi - Xk)) *
            (P * (G : ℝ) ^ (2 * 3 ^ i - 3 ^ (j + 1))) =
            ((Xk - Xj) / Xk) * (Xi / (Xi - Xj)) * (Xi / (Xi - Xk)) := by
          have hg : (G : ℝ) ^ (2 * 3 ^ i - 3 ^ (j + 1)) = Xi ^ 2 / Xk := by
            rw [← hpow, mul_div_assoc, div_self hXk.ne', mul_one]
          have nk : Xk ≠ 0 := hXk.ne'
          have nP : P ≠ 0 := hPi.ne'
          rw [hg]; field_simp
        rw [e]
        obtain ⟨b1, b2⟩ := ratio_bounds' hXj a3
        obtain ⟨c1, c2⟩ := ratio_bounds hXj a1
        obtain ⟨d1, d2⟩ := ratio_bounds hXk a2
        have p1 : 0 ≤ (Xk - Xj) / Xk := by linarith
        constructor
        · have : 1 / 2 * 1 * 1 ≤ ((Xk - Xj) / Xk) * (Xi / (Xi - Xj)) * (Xi / (Xi - Xk)) := by
            apply mul_le_mul (mul_le_mul b1 c1 (by norm_num) p1) d1 (by norm_num) (by positivity)
          linarith
        · have : ((Xk - Xj) / Xk) * (Xi / (Xi - Xj)) * (Xi / (Xi - Xk)) ≤ 1 * 2 * 2 := by
            apply mul_le_mul (mul_le_mul b2 c2 (by positivity) (by norm_num)) d2 (by positivity)
              (by norm_num)
          linarith
      · simp only [h1, ↓reduceIte, sub_zero]
        have hji' : j + 1 = i := by omega
        have e : (-1 : ℝ) / ((G : ℝ) ^ (i * T) * ((G : ℝ) ^ 3 ^ j - (G : ℝ) ^ 3 ^ i)) =
            1 / ((G : ℝ) ^ (i * T) * ((G : ℝ) ^ 3 ^ i - (G : ℝ) ^ 3 ^ j)) := by
          rw [show (G : ℝ) ^ 3 ^ j - (G : ℝ) ^ 3 ^ i = -((G : ℝ) ^ 3 ^ i - (G : ℝ) ^ 3 ^ j) by ring,
            mul_neg, div_neg, neg_div, neg_neg]
        rw [e, pow_add (G : ℝ), shape _ _ _ _ (hP i) (hX j) (two_xs_le hG hji) (Or.inl rfl)]
        obtain ⟨u1, u2⟩ := ratio_bounds (hX j) (two_xs_le hG hji); exact ⟨by linarith, by linarith⟩

lemma split_eq {q q' V V' T : ℕ} (hV : V < T) (hV' : V' < T) (h : q * T + V = q' * T + V') :
    q = q' ∧ V = V' := by
  have hq : q = q' := by
    rcases lt_trichotomy q q' with h1 | h1 | h1
    · have : (q + 1) * T ≤ q' * T := Nat.mul_le_mul_right _ h1
      nlinarith
    · exact h1
    · have : (q' + 1) * T ≤ q * T := Nat.mul_le_mul_right _ h1
      nlinarith
  subst hq; exact ⟨rfl, by omega⟩

/-- The index set of the coordinates for the label `i`. -/
def coordSet (n i : ℕ) : Finset (ℕ × Bool) := ((range n).erase i) ×ˢ (univ : Finset Bool)

lemma mem_coordSet {n i j : ℕ} {b : Bool} : (j, b) ∈ coordSet n i ↔ j < n ∧ j ≠ i := by
  simp [coordSet, and_comm]

lemma expo_injOn {n i : ℕ} (hi : i < n) {k l : ℕ × Bool} (hk : k ∈ coordSet n i)
    (hl : l ∈ coordSet n i) (h : expo n i k = expo n i l) : k = l := by
  obtain ⟨j, b⟩ := k
  obtain ⟨j', b'⟩ := l
  rw [mem_coordSet] at hk hl
  have hT : ∀ m, m < n → 3 ^ m < 3 ^ (n + 1) := fun m hm =>
    Nat.pow_lt_pow_right (by norm_num) (by omega)
  have h3i : 3 ^ (i + 1) = 3 * 3 ^ i := by ring
  have h2i : 2 * 3 ^ i < 3 ^ (n + 1) := by
    have : 3 ^ (i + 1) ≤ 3 ^ n := Nat.pow_le_pow_right (by norm_num) hi
    have : 3 ^ (n + 1) = 3 * 3 ^ n := by ring
    have : 0 < 3 ^ i := by positivity
    omega
  have hmax : 3 ^ max i j < 3 ^ (n + 1) := hT _ (max_lt hi hk.1)
  have hmax' : 3 ^ max i j' < 3 ^ (n + 1) := hT _ (max_lt hi hl.1)
  -- the value of the false coordinates below `3^(n+1)`
  have hVf : ∀ m, m < n → m ≠ i →
      (if i < m then 3 ^ m else if m + 1 < i then 2 * 3 ^ i - 3 ^ (m + 1) else 3 ^ i) <
        3 ^ (n + 1) := by
    intro m hm hmi
    split_ifs
    · exact hT m hm
    · exact lt_of_le_of_lt (Nat.sub_le _ _) h2i
    · exact hT i hi
  have hexf : ∀ m, expo n i (m, false) = i * 3 ^ (n + 1) +
      (if i < m then 3 ^ m else if m + 1 < i then 2 * 3 ^ i - 3 ^ (m + 1) else 3 ^ i) := by
    intro m; simp only [expo]; split_ifs <;> rfl
  have hext : ∀ m, expo n i (m, true) = m * 3 ^ (n + 1) + 3 ^ max i m := fun m => rfl
  cases b <;> cases b'
  · rw [hexf, hexf] at h
    obtain ⟨-, hV⟩ := split_eq (hVf j hk.1 hk.2) (hVf j' hl.1 hl.2) h
    have inj : ∀ {a b : ℕ}, 3 ^ a = 3 ^ b → a = b := fun h =>
      Nat.pow_right_injective (le_refl 2 |>.trans (by norm_num)) h
    congr 1
    by_cases a1 : i < j <;> by_cases a2 : i < j' <;> simp only [a1, a2, ↓reduceIte] at hV
    · exact inj hV
    · have : 3 ^ (i + 1) ≤ 3 ^ j := Nat.pow_le_pow_right (by norm_num) a1
      split_ifs at hV with a3
      · have h5 : 3 ^ j ≤ 2 * 3 ^ i := by rw [hV]; exact Nat.sub_le _ _
        have h6 := le_trans this h5
        rw [h3i] at h6
        have : 0 < 3 ^ i := by positivity
        omega
      · exact absurd (inj hV) (by omega)
    · have : 3 ^ (i + 1) ≤ 3 ^ j' := Nat.pow_le_pow_right (by norm_num) a2
      split_ifs at hV with a3
      · have h5 : 3 ^ j' ≤ 2 * 3 ^ i := by rw [← hV]; exact Nat.sub_le _ _
        have h6 := le_trans this h5
        rw [h3i] at h6
        have : 0 < 3 ^ i := by positivity
        omega
      · exact absurd (inj hV.symm) (by omega)
    · split_ifs at hV with a3 a4 a4
      · have b1 : 3 ^ (j + 1) ≤ 3 ^ i := Nat.pow_le_pow_right (by norm_num) a3.le
        have b2 : 3 ^ (j' + 1) ≤ 3 ^ i := Nat.pow_le_pow_right (by norm_num) a4.le
        have : 3 ^ (j + 1) = 3 ^ (j' + 1) := by
          generalize 3 ^ (j + 1) = t at *; generalize 3 ^ (j' + 1) = t' at *; omega
        have := inj this; omega
      · have b1 : 3 ^ (j + 1) < 3 ^ i := Nat.pow_lt_pow_right (by norm_num) a3
        generalize 3 ^ (j + 1) = t at *; omega
      · have b2 : 3 ^ (j' + 1) < 3 ^ i := Nat.pow_lt_pow_right (by norm_num) a4
        generalize 3 ^ (j' + 1) = t at *; omega
      · omega
  · rw [hexf, hext] at h
    have := (split_eq (hVf j hk.1 hk.2) hmax' h).1
    exact absurd this.symm hl.2
  · rw [hext, hexf] at h
    have := (split_eq hmax (hVf j' hl.1 hl.2) h).1
    exact absurd this hk.2
  · rw [hext, hext] at h
    rw [(split_eq hmax hmax' h).1]

/-- Distinct orders of magnitude give the lacunary condition of `lacunary_near`. -/
lemma lac_of_bounds {ι : Type*} (S : Finset ι) (u : ι → ℝ) (e : ι → ℕ) (g ρ : ℝ) (hg : 1 ≤ g)
    (hρg : 8 ≤ ρ * g) (hb : ∀ k ∈ S, 1 / 2 ≤ |u k| * g ^ e k ∧ |u k| * g ^ e k ≤ 4)
    (hinj : ∀ k ∈ S, ∀ l ∈ S, e k = e l → k = l) :
    ∀ k ∈ S, ∀ l ∈ S, k ≠ l → |u k| ≤ ρ * |u l| ∨ |u l| ≤ ρ * |u k| := by
  have one : ∀ k ∈ S, ∀ l ∈ S, e k < e l → |u l| ≤ ρ * |u k| := by
    intro k hk l hl hlt
    obtain ⟨hk1, -⟩ := hb k hk
    obtain ⟨-, hl2⟩ := hb l hl
    have hA : 0 < g ^ e k := by positivity
    have hB : g * g ^ e k ≤ g ^ e l := by
      rw [← pow_succ']; exact pow_le_pow_right₀ hg hlt
    have h1 : |u l| * (g * g ^ e k) ≤ 4 :=
      le_trans (mul_le_mul_of_nonneg_left hB (abs_nonneg _)) hl2
    have h2 : |u l| * g ≤ 8 * |u k| := by
      have : |u l| * g * g ^ e k ≤ 8 * |u k| * g ^ e k := by nlinarith
      exact le_of_mul_le_mul_right this hA
    have hg0 : 0 < g := by linarith
    have : |u l| * 8 ≤ |u l| * (ρ * g) := mul_le_mul_of_nonneg_left hρg (abs_nonneg _)
    nlinarith [abs_nonneg (u l), abs_nonneg (u k)]
  intro k hk l hl hkl
  rcases lt_trichotomy (e k) (e l) with h | h | h
  · exact Or.inr (one k hk l hl h)
  · exact absurd (hinj k hk l hl h) hkl
  · exact Or.inl (one l hl k hk h)

/-- Telescoping for the consecutive differences. -/
lemma telescope (f : ℕ → ℝ) {j i : ℕ} (h : j < i) :
    ∑ l ∈ Ico j i, (f l - if l + 1 < i then f (l + 1) else 0) = f j := by
  obtain ⟨d, rfl⟩ : ∃ d, i = j + d + 1 := ⟨i - j - 1, by omega⟩
  induction d generalizing j with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega), show j + (d + 1) + 1 = j + 1 + d + 1 by ring,
      ih (j := j + 1) (by omega)]
    split_ifs with hc
    · ring
    · omega

end Directions

/-! ## Reading coordinates in `𝔽_P` and the main statement -/

lemma intCast_ne_zero_of_natAbs_lt {P : ℕ} {z : ℤ} (hz : z ≠ 0) (h : z.natAbs < P) :
    (z : ZMod P) ≠ 0 := by
  intro h0
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
  have := Nat.le_of_dvd (Int.natAbs_pos.2 hz) (Int.natCast_dvd.1 h0)
  omega

/-- Replacing `x` by `⌊x P⌋ / P` and reducing modulo `P`. -/
lemma discretize {P : ℕ} [NeZero P] (hP : (0 : ℝ) < P) (z : ℤ) (θ x ρ₁ σ : ℝ)
    (hz : (z.natAbs : ℝ) ≤ ρ₁ * P) (h : Near (z * x - θ) σ) :
    Near ((((z * ⌊x * P⌋ : ℤ) : ZMod P).val : ℝ) / P - θ) (σ + ρ₁) := by
  set y := ⌊x * P⌋
  have hval : ((((z * y : ℤ) : ZMod P).val : ℤ) : ℝ) = (z * y : ℤ) - P * ((z * y) / (P : ℤ) : ℤ) := by
    rw [ZMod.val_intCast, Int.emod_def]; push_cast; ring
  have hval' : ((((z * y : ℤ) : ZMod P).val : ℝ)) / P =
      (z : ℝ) * y / P + ((-((z * y) / (P : ℤ)) : ℤ) : ℝ) := by
    have : ((((z * y : ℤ) : ZMod P).val : ℝ)) = ((((z * y : ℤ) : ZMod P).val : ℤ) : ℝ) := by
      norm_cast
    rw [this, hval]; push_cast; field_simp; ring
  rw [hval', show (z : ℝ) * y / P + ((-((z * y) / (P : ℤ)) : ℤ) : ℝ) - θ =
    ((z : ℝ) * y / P - θ) + ((-((z * y) / (P : ℤ)) : ℤ) : ℝ) by ring]
  apply Near.add_int
  apply h.of_close
  have hy1 : (y : ℝ) ≤ x * P := Int.floor_le _
  have hy2 : x * P < y + 1 := Int.lt_floor_add_one _
  have hd : |(y : ℝ) / P - x| ≤ 1 / P := by
    have e : (y : ℝ) / P - x = (y - x * P) / P := by field_simp
    rw [e, abs_div, abs_of_pos hP]
    apply div_le_div_of_nonneg_right _ hP.le
    rw [abs_le]; constructor <;> linarith
  have hzabs : |(z : ℝ)| = (z.natAbs : ℝ) := by simp [Nat.cast_natAbs, Int.cast_abs]
  have e2 : (z : ℝ) * y / P - θ - (z * x - θ) = z * ((y : ℝ) / P - x) := by ring
  rw [e2, abs_mul, hzabs]
  calc (z.natAbs : ℝ) * |(y : ℝ) / P - x| ≤ (z.natAbs : ℝ) * (1 / P) :=
        mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg _)
    _ ≤ ρ₁ := by rw [mul_one_div, div_le_iff₀ hP]; exact hz

/-- **Simultaneous projections** (planes.md). For every number `n` of labels and accuracy
`ρ > 0` there are integer directions `d j` (independent of the prime) and a bound `P₀` such that
for every prime `P ≥ P₀`:
* any two of the directions `d i, d j` with `i ≠ j < n` are linearly independent over `𝔽_P`;
* for every label `i < n` and every choice of targets `θ j` on the real two-dimensional torus,
  there is one point `v ∈ 𝔽_P²` whose coordinates `(α, β)` in every basis `(d i, d j)`, `j < n`,
  `j ≠ i`, satisfy: `α.val / P` and `β.val / P` are within `ρ` of `(θ j).1` and `(θ j).2`
  modulo one. -/
theorem simultaneous_projection (n : ℕ) (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ d : ℕ → ℤ × ℤ, ∃ P₀ : ℕ, ∀ P : ℕ, P.Prime → P₀ ≤ P →
      (∀ i < n, ∀ j < n, i ≠ j →
        (((d i).1 * (d j).2 - (d i).2 * (d j).1 : ℤ) : ZMod P) ≠ 0) ∧
      ∀ i < n, ∀ θ : ℕ → ℝ × ℝ, ∃ v : ZMod P × ZMod P, ∀ j < n, j ≠ i → ∀ α β : ZMod P,
        v = (α * (d i).1 + β * (d j).1, α * (d i).2 + β * (d j).2) →
        Near ((α.val : ℝ) / P - (θ j).1) ρ ∧ Near ((β.val : ℝ) / P - (θ j).2) ρ := by
  set ρ₁ : ℝ := min (1 / 2) (ρ / (n + 1)) with hρ₁
  have hρ₁0 : 0 < ρ₁ := lt_min (by norm_num) (by positivity)
  have hρ₁h : ρ₁ ≤ 1 / 2 := min_le_left _ _
  have hρ₁n : ((n : ℝ) + 1) * ρ₁ ≤ ρ := by
    have := min_le_right (1 / 2 : ℝ) (ρ / (n + 1))
    rw [← hρ₁, le_div_iff₀ (by positivity)] at this; linarith
  set G : ℕ := ⌈8 / ρ₁⌉₊ + 2 with hGdef
  have hG : 2 ≤ G := by omega
  have hρG : 8 ≤ ρ₁ * G := by
    have h1 : 8 / ρ₁ ≤ ⌈8 / ρ₁⌉₊ := Nat.le_ceil _
    have : (8 / ρ₁) ≤ (G : ℝ) := by rw [hGdef]; push_cast; linarith
    rw [div_le_iff₀ hρ₁0] at this; linarith
  set M : ℕ := ∑ i ∈ range n, ∑ j ∈ range n,
    ((acoef n G i j).natAbs + (bcoef n G i j).natAbs + (dl n G i j).natAbs) with hM
  refine ⟨dirs n G, ⌈(M : ℝ) / ρ₁⌉₊ + M + 1, fun P hP hP0 => ?_⟩
  have := Fact.mk hP
  have hPpos : (0 : ℝ) < P := by exact_mod_cast hP.pos
  have hMle : ∀ i < n, ∀ j < n, (acoef n G i j).natAbs + (bcoef n G i j).natAbs +
      (dl n G i j).natAbs ≤ M := by
    intro i hi j hj
    rw [hM]
    calc _ ≤ ∑ j ∈ range n, ((acoef n G i j).natAbs + (bcoef n G i j).natAbs +
          (dl n G i j).natAbs) :=
          Finset.single_le_sum (f := fun j => (acoef n G i j).natAbs + (bcoef n G i j).natAbs +
            (dl n G i j).natAbs) (fun _ _ => Nat.zero_le _) (mem_range.2 hj)
      _ ≤ _ := Finset.single_le_sum (f := fun i => ∑ j ∈ range n, ((acoef n G i j).natAbs +
            (bcoef n G i j).natAbs + (dl n G i j).natAbs)) (fun _ _ => Nat.zero_le _)
            (mem_range.2 hi)
  have hPM : (M : ℝ) ≤ ρ₁ * P := by
    have h1 : (⌈(M : ℝ) / ρ₁⌉₊ : ℝ) ≤ P := by exact_mod_cast (by omega : ⌈(M : ℝ) / ρ₁⌉₊ ≤ P)
    have := (Nat.le_ceil ((M : ℝ) / ρ₁)).trans h1
    rw [div_le_iff₀ hρ₁0] at this; linarith
  have hdet : ∀ i < n, ∀ j < n, i ≠ j → ((dl n G i j : ℤ) : ZMod P) ≠ 0 := by
    intro i hi j hj hij
    apply intCast_ne_zero_of_natAbs_lt (dl_ne_zero n hG (Ne.symm hij))
    have := hMle i hi j hj; omega
  refine ⟨fun i hi j hj hij => ?_, fun i hi θ => ?_⟩
  · have e : (dirs n G i).1 * (dirs n G j).2 - (dirs n G i).2 * (dirs n G j).1 = dl n G i j := by
      simp only [dirs, dl]; ring
    rw [e]; exact hdet i hi j hj hij
  -- the lacunary system for the label `i`
  set S := coordSet n i with hS
  set c : ℕ × Bool → ℝ := fun k => (lam n G i : ℝ) * ucoef n G i k with hc
  set θ' : ℕ × Bool → ℝ := fun k => match k with
    | (j, false) => if i < j then (θ j).1 else (θ j).1 - (if j + 1 < i then (θ (j + 1)).1 else 0)
    | (j, true) => (θ j).2 with hθ'
  have hlam : (lam n G i : ℝ) ≠ 0 := by
    have : lam n G i ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun k hk => dl_ne_zero n hG (mem_erase.1 hk).1
    exact_mod_cast this
  have hbnd : ∀ k ∈ S, 1 / 2 ≤ |ucoef n G i k| * (G : ℝ) ^ expo n i k ∧
      |ucoef n G i k| * (G : ℝ) ^ expo n i k ≤ 4 := by
    rintro ⟨j, b⟩ hk; exact ucoef_bounds n hG (mem_coordSet.1 hk).2 b
  have hc0 : ∀ k ∈ S, c k ≠ 0 := by
    intro k hk
    have := (hbnd k hk).1
    refine mul_ne_zero hlam fun h0 => ?_
    rw [h0, abs_zero, zero_mul] at this; norm_num at this
  have hlac : ∀ k ∈ S, ∀ l ∈ S, k ≠ l → |c k| ≤ ρ₁ * |c l| ∨ |c l| ≤ ρ₁ * |c k| := by
    intro k hk l hl hkl
    have := lac_of_bounds S (ucoef n G i) (expo n i) G ρ₁
      (by exact_mod_cast (by omega : 1 ≤ G)) hρG hbnd
      (fun k hk l hl h => expo_injOn hi hk hl h) k hk l hl hkl
    simp only [hc, abs_mul]
    have hl0 := abs_nonneg (lam n G i : ℝ)
    rcases this with h | h
    · left; nlinarith
    · right; nlinarith
  set ℓ : ℝ := ∑ k ∈ S, 2 / |c k|
  obtain ⟨x, -, -, hx⟩ := lacunary_near c θ' ρ₁ hρ₁0.le hρ₁h S hc0 hlac 0 ℓ
    (Finset.sum_nonneg fun k hk => by positivity) (fun k hk => by
      have h1 : 2 / |c k| ≤ ℓ :=
        Finset.single_le_sum (f := fun k => 2 / |c k|) (fun k _ => by positivity) hk
      have h2 : 0 < |c k| := abs_pos.2 (hc0 k hk)
      rw [div_le_iff₀ h2] at h1; linarith)
  refine ⟨(0, ((lam n G i * ⌊x * P⌋ : ℤ) : ZMod P)), fun j hj hji α β hv => ?_⟩
  have hjS : ∀ b, (j, b) ∈ S := fun b => mem_coordSet.2 ⟨hj, hji⟩
  obtain ⟨e1, e2⟩ := coef_decomp n G hj hji
  set y := ⌊x * P⌋
  -- the coordinates of `v`
  have hαβ : α = ((acoef n G i j * y : ℤ) : ZMod P) ∧ β = ((bcoef n G i j * y : ℤ) : ZMod P) := by
    simp only [dirs] at hv e1 e2
    obtain ⟨hv1, hv2⟩ := Prod.mk.inj hv
    have E1 : ((acoef n G i j : ℤ) : ZMod P) * (ps n G i : ZMod P) +
        (bcoef n G i j : ZMod P) * (ps n G j : ZMod P) = 0 := by exact_mod_cast congrArg (Int.cast (R := ZMod P)) e1
    have E2 : ((acoef n G i j : ℤ) : ZMod P) * ((ps n G i : ZMod P) * (xs G i : ZMod P)) +
        (bcoef n G i j : ZMod P) * ((ps n G j : ZMod P) * (xs G j : ZMod P)) =
        (lam n G i : ZMod P) := by exact_mod_cast congrArg (Int.cast (R := ZMod P)) e2
    push_cast at hv1 hv2
    have hd := hdet i hi j hj (Ne.symm hji)
    have D : ((dl n G i j : ℤ) : ZMod P) =
        (ps n G i : ZMod P) * (ps n G j : ZMod P) * ((xs G j : ZMod P) - (xs G i : ZMod P)) := by
      simp only [dl]; push_cast; ring
    rw [D] at hd
    constructor
    · have h1 : (α - (acoef n G i j : ZMod P) * (y : ZMod P)) *
          ((ps n G i : ZMod P) * (ps n G j : ZMod P) * ((xs G j : ZMod P) - (xs G i : ZMod P))) = 0 := by
        linear_combination (-((ps n G j : ZMod P) * (xs G j : ZMod P))) * hv1 +
          (ps n G j : ZMod P) * hv2 - (y : ZMod P) * (ps n G j : ZMod P) * (xs G j : ZMod P) * E1 +
          (y : ZMod P) * (ps n G j : ZMod P) * E2
      push_cast
      exact sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_right hd)
    · have h1 : (β - (bcoef n G i j : ZMod P) * (y : ZMod P)) *
          ((ps n G i : ZMod P) * (ps n G j : ZMod P) * ((xs G j : ZMod P) - (xs G i : ZMod P))) = 0 := by
        linear_combination (-(ps n G i : ZMod P)) * hv2 - (y : ZMod P) * (ps n G i : ZMod P) * E2 +
          (ps n G i : ZMod P) * (xs G i : ZMod P) * hv1 +
          (y : ZMod P) * (ps n G i : ZMod P) * (xs G i : ZMod P) * E1
      push_cast
      exact sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_right hd)
  obtain ⟨rfl, rfl⟩ := hαβ
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hAb : ((acoef n G i j).natAbs : ℝ) ≤ ρ₁ * P := by
    have := hMle i hi j hj
    have : ((acoef n G i j).natAbs : ℝ) ≤ M := by exact_mod_cast (by omega)
    linarith
  have hBb : ((bcoef n G i j).natAbs : ℝ) ≤ ρ₁ * P := by
    have := hMle i hi j hj
    have : ((bcoef n G i j).natAbs : ℝ) ≤ M := by exact_mod_cast (by omega)
    linarith
  constructor
  · -- the first coordinate
    have hA : Near ((acoef n G i j : ℝ) * x - (θ j).1) (n * ρ₁) := by
      rw [acoef_real n hG hj hji]
      by_cases hij : i < j
      · have := hx (j, false) (hjS false)
        simp only [hc, hθ', ucoef, hij, ↓reduceIte] at this
        exact this.mono (by nlinarith)
      · have hji' : j < i := lt_of_le_of_ne (not_lt.1 hij) hji
        have hsum : (lam n G i : ℝ) * alpha n G i j * x - (θ j).1 =
            ∑ l ∈ Ico j i, (c (l, false) * x - θ' (l, false)) := by
          rw [Finset.sum_congr rfl (fun l hl => show c (l, false) * x - θ' (l, false) =
              (lam n G i : ℝ) * x * (alpha n G i l - if l + 1 < i then alpha n G i (l + 1) else 0) -
              ((θ l).1 - if l + 1 < i then (θ (l + 1)).1 else 0) by
            have hl' : ¬ i < l := by have := (mem_Ico.1 hl).2; omega
            simp only [hc, hθ', ucoef, hl', ↓reduceIte]; ring)]
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, telescope _ hji',
            telescope (fun l => (θ l).1) hji']
          ring
        rw [hsum]
        have := near_sum (Ico j i) (fun l => c (l, false) * x - θ' (l, false)) ρ₁
          (fun l hl => hx (l, false) (mem_coordSet.2 ⟨by have := (mem_Ico.1 hl).2; omega,
            by have := (mem_Ico.1 hl).2; omega⟩))
        refine this.mono ?_
        rw [Nat.card_Ico]
        have : ((i - j : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega)
        nlinarith
    exact (discretize hPpos _ _ x ρ₁ _ hAb hA).mono (by nlinarith)
  · -- the second coordinate
    have hB : Near ((bcoef n G i j : ℝ) * x - (θ j).2) ρ₁ := by
      rw [bcoef_real n hG hj hji]
      have := hx (j, true) (hjS true)
      simpa only [hc, hθ', ucoef] using this
    exact (discretize hPpos _ _ x ρ₁ _ hBb hB).mono (by nlinarith)

end CillerueloQuasiSidon
