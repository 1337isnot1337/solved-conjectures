import Conjectures.WeetmanLocalFinite.Curvature
import Conjectures.WeetmanLocalFinite.CurvatureNumeric

/-!
# Two ranges of parameters with `m ≥ 2`

The curvature bounds are positive, so that the graph is finite, in two ranges:

* `LocalSRG.finite_of_l_small`: `m ≥ 2` and `l ≤ m` or `l² ≤ k`;
* `LocalSRG.finite_of_eigenvalues`: the nonprincipal eigenvalues `p` and `-q` of the links satisfy
  `q > 2` and `q² ≤ m (q - 2)`.

The first uses `LocalSRG.curv_ge` with `σ = 1 / (m + 1)`, the second `LocalSRG.curv_ge_interlace`.
These ranges do not cover all parameters with `m ≥ 2`.
-/

open Finset

noncomputable section

namespace WeetmanLocalFinite

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [G.LocallyFinite] {v k l m : ℕ}

/-- For `u` of sum zero on the link, `⟨u, A u⟩² ≤ |u|² ((k - m) |u|² + (l - m) ⟨u, A u⟩)`. -/
theorem LocalSRG.form_sq_le (h : LocalSRG G v k l m) (x : V) (u : V → ℝ)
    (hsum : ∑ y ∈ G.neighborFinset x, u y = 0) :
    linkForm G (G.neighborFinset x) u ^ 2 ≤ (∑ y ∈ G.neighborFinset x, u y ^ 2) *
      ((k - m) * ∑ y ∈ G.neighborFinset x, u y ^ 2
        + (l - m) * linkForm G (G.neighborFinset x) u) := by
  have h1 := h.sum_sq x u
  rw [hsum] at h1
  have h2 := sum_mul_sq_le_sq_mul_sq (G.neighborFinset x) u
    fun y => ∑ j ∈ G.neighborFinset x ∩ G.neighborFinset y, u j
  rw [h1] at h2
  simp only [mul_sum] at h2
  simpa [linkForm, mul_sum] using h2

/-- A lower bound for `tripleForm`, from the square of `s w z - (u w + u z) / 2`, where `s w z` is
the sum of `u` over the common neighbours of `w` and `z` in the link. -/
theorem LocalSRG.tripleForm_ge (h : LocalSRG G v k l m) (x : V) (u : V → ℝ) :
    2 * l * linkForm G (G.neighborFinset x) u - 1 / 2 * (k * ∑ y ∈ G.neighborFinset x, u y ^ 2
      + linkForm G (G.neighborFinset x) u) ≤ tripleForm G (G.neighborFinset x) u := by
  set X := G.neighborFinset x with hX
  have hadj : ∀ y ∈ X, G.Adj x y := fun y hy => by simpa [hX] using hy
  let s : V → V → ℝ := fun w z => ∑ j ∈ X ∩ G.neighborFinset w ∩ G.neighborFinset z, u j
  have hs : ∀ w z, s w z = s z w := fun w z => by simp only [s]; rw [inter_right_comm]
  have e1 : ∑ w ∈ X, ∑ z ∈ X ∩ G.neighborFinset w, u w * s w z = l * linkForm G X u := by
    rw [linkForm, mul_sum]
    refine sum_congr rfl fun w hw => ?_
    simp only [s, mul_sum]
    have : ∑ z ∈ X ∩ G.neighborFinset w, ∑ j ∈ X ∩ G.neighborFinset w ∩ G.neighborFinset z,
        u w * u j = ∑ j ∈ X ∩ G.neighborFinset w,
          ∑ _z ∈ X ∩ G.neighborFinset w ∩ G.neighborFinset j, u w * u j :=
      sum_comm' fun a b => by
        simp only [mem_inter, SimpleGraph.mem_neighborFinset, G.adj_comm a b]; tauto
    rw [this]
    refine sum_congr rfl fun j hj => ?_
    have hj' := mem_inter.1 hj
    rw [sum_const, nsmul_eq_mul, h.tri x w j (hadj w hw) (hadj j hj'.1) (by simpa using hj'.2)]
  have e2 : ∑ w ∈ X, ∑ z ∈ X ∩ G.neighborFinset w, u z * s w z = l * linkForm G X u := by
    rw [sum_inter_swap X fun w z => u z * s w z, ← e1]
    exact sum_congr rfl fun w _ => sum_congr rfl fun z _ => by rw [hs]
  have e3 : ∑ w ∈ X, ∑ _z ∈ X ∩ G.neighborFinset w, u w ^ 2 = k * ∑ y ∈ X, u y ^ 2 := by
    rw [mul_sum]
    refine sum_congr rfl fun y hy => ?_
    rw [sum_const, nsmul_eq_mul, h.edge x y (hadj y hy)]
  have e4 : ∑ w ∈ X, ∑ z ∈ X ∩ G.neighborFinset w, u z ^ 2 = k * ∑ y ∈ X, u y ^ 2 := by
    rw [sum_inter_swap X fun _ z => u z ^ 2, e3]
  have e5 : ∑ w ∈ X, ∑ z ∈ X ∩ G.neighborFinset w, (s w z - (u w + u z) / 2) ^ 2
      = tripleForm G X u - ∑ w ∈ X, ∑ z ∈ X ∩ G.neighborFinset w, u w * s w z
        - ∑ w ∈ X, ∑ z ∈ X ∩ G.neighborFinset w, u z * s w z
        + 1 / 4 * ∑ w ∈ X, ∑ _z ∈ X ∩ G.neighborFinset w, u w ^ 2
        + 1 / 4 * ∑ w ∈ X, ∑ z ∈ X ∩ G.neighborFinset w, u z ^ 2 + 1 / 2 * linkForm G X u := by
    simp only [tripleForm, linkForm, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun w _ => sum_congr rfl fun z _ => by simp only [s]; ring
  have e6 : 0 ≤ ∑ w ∈ X, ∑ z ∈ X ∩ G.neighborFinset w, (s w z - (u w + u z) / 2) ^ 2 :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  rw [e5, e1, e2, e3, e4] at e6
  linarith

/-- Splitting off the mean on the link. -/
theorem LocalSRG.exists_mean (h : LocalSRG G v k l m) (hv : 0 < v) (f : V → ℝ) (x : V) :
    ∃ (μ : ℝ) (u : V → ℝ), (∀ y, f y - f x = u y + μ) ∧
      ∑ y ∈ G.neighborFinset x, u y = 0 := by
  have hv' : (v : ℝ) ≠ 0 := by exact_mod_cast hv.ne'
  refine ⟨(∑ y ∈ G.neighborFinset x, (f y - f x)) / v,
    fun y => f y - f x - (∑ y ∈ G.neighborFinset x, (f y - f x)) / v, fun y => by ring, ?_⟩
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, h.deg]
  field_simp; ring

/-- It suffices to bound the curvature form in terms of the square sum and the mean. -/
theorem LocalSRG.finite_of_bound (h : LocalSRG G v k l m) (hv : 0 < v) (hc : G.Connected)
    {κ : ℝ} (hκ : 0 < κ)
    (hb : ∀ (f : V → ℝ) (x : V) (μ : ℝ) (u : V → ℝ), (∀ y, f y - f x = u y + μ) →
      ∑ y ∈ G.neighborFinset x, u y = 0 →
      κ * (∑ y ∈ G.neighborFinset x, u y ^ 2 + v * μ ^ 2) ≤ curv G f x) : Finite V := by
  refine finite_of_curv h.deg hc hκ fun f x => ?_
  obtain ⟨μ, u, hu, hsum⟩ := h.exists_mean hv f x
  refine le_trans (le_of_eq ?_) (hb f x μ u hu hsum)
  rw [← h.sum_sq_add x u μ hsum]
  exact congrArg _ (sum_congr rfl fun y _ => by rw [hu])

/-- The range `m ≥ 2` with `l ≤ m` or `l² ≤ k`. -/
theorem LocalSRG.finite_of_l_small (h : LocalSRG G v k l m) (hv : 0 < v) (hk : 0 < k)
    (hpar : (m : ℝ) * (v - 1 - k) = k * (k - 1 - l)) (hc : G.Connected) (hm : 2 ≤ m)
    (hl : l ≤ m ∨ l ^ 2 ≤ k) : Finite V := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
  have hD : (0 : ℝ) < m * (m + 1) ^ 2 := by positivity
  have hD1 : (1 : ℝ) ≤ m * (m + 1) ^ 2 := by nlinarith [sq_nonneg (m : ℝ)]
  -- the polynomial inequality for every Rayleigh quotient
  have hpoly : ∀ θ : ℝ, θ ^ 2 ≤ (l - m) * θ + (k - m) →
      1 + 4 * m * θ * curvW m k l ≤ curvK m k l := by
    intro θ hθ
    by_cases hlm : l ≤ m
    · have hlm' : (l : ℝ) ≤ m := by exact_mod_cast hlm
      rcases le_total 0 θ with h0 | h0
      · refine curv_poly_small hm' (by linarith) hl0 hlm' h0 ?_
        nlinarith [mul_nonneg (sub_nonneg.2 hlm') h0]
      · have e1 := curv_poly_small hm' (by linarith : (0 : ℝ) ≤ k) hl0 hlm' le_rfl (by simp)
        have e2 : 0 ≤ curvW m k l := by
          rw [curvW]; nlinarith [sq_nonneg ((l : ℝ) - 5 / 2)]
        have e3 : 0 ≤ 4 * (m : ℝ) * (-θ) * curvW m k l :=
          mul_nonneg (mul_nonneg (by positivity) (by linarith)) e2
        linarith
    · refine curv_poly_large hm' (by exact_mod_cast (not_le.1 hlm)) ?_ hθ
      exact_mod_cast hl.resolve_left hlm
  refine h.finite_of_bound hv hc (κ := 1 / (m * (m + 1) ^ 2)) (by positivity)
    fun f x μ u hu hsum => ?_
  have h1 := h.curv_ge f x μ u hu hsum (1 / (m + 1))
  have h2 := h.form_sq_le x u hsum
  have h3 := h.tripleForm_ge x u
  simp only at h1
  set N := ∑ y ∈ G.neighborFinset x, u y ^ 2
  set a := linkForm G (G.neighborFinset x) u
  set T := tripleForm G (G.neighborFinset x) u
  have hN : 0 ≤ N := sum_nonneg fun _ _ => sq_nonneg _
  have h4 : N ≤ N * curvK m k l - 4 * m * a * curvW m k l := by
    rcases hN.eq_or_lt with h0 | h0
    · rw [← h0, zero_mul] at h2
      have : a = 0 := by nlinarith [sq_nonneg a]
      rw [← h0, this]; simp
    · have e1 := hpoly (a / N) (by
        rw [div_pow, div_le_iff₀ (by positivity)]
        refine h2.trans (le_of_eq ?_)
        field_simp; ring)
      have e2 := mul_le_mul_of_nonneg_left e1 hN
      have e3 : N * (1 + 4 * m * (a / N) * curvW m k l) = N + 4 * m * a * curvW m k l := by
        field_simp
      linarith
  refine le_trans ?_ h1
  have h5 : (m * (m + 1) ^ 2 : ℝ) * ((4 + k) * v * μ ^ 2 + (2 + 3 * k - 2 * (v - 1 - k)) * N - 4 * a
        + 8 * (1 / (m + 1)) * (m * (v - 1 - k) * N - (k - 1 - l) * a)
        - 4 * (1 / (m + 1)) ^ 2 * (m ^ 2 * (v - 1 - k) * N - 2 * m * (k - 1 - l) * a
          + k * (k - m) * N + (l - m) * l * a
          + (m - 1) * ((k - m) * N + (l - m) * a) - T))
      = m * (m + 1) ^ 2 * ((4 + k) * v * μ ^ 2)
        + (N * curvK m k l - 4 * m * a * curvW m k l)
        + 4 * m * (T - (2 * l * a - 1 / 2 * (k * N + a))) := by
    have : (m : ℝ) + 1 ≠ 0 := by positivity
    simp only [curvK, curvW]
    field_simp
    linear_combination 2 * (2 * m ^ 2 + 4 * m - 2) * N * hpar
  have h6 : 0 ≤ 4 * (m : ℝ) * (T - (2 * l * a - 1 / 2 * (k * N + a))) :=
    mul_nonneg (by positivity) (sub_nonneg.2 h3)
  have h7 : (v : ℝ) * μ ^ 2 ≤ m * (m + 1) ^ 2 * ((4 + k) * v * μ ^ 2) := by
    have e1 : 0 ≤ (v : ℝ) * μ ^ 2 := by positivity
    nlinarith [mul_nonneg e1 (sub_nonneg.2 hD1),
      mul_nonneg (mul_nonneg hD.le e1) (by linarith : (0 : ℝ) ≤ 3 + k)]
  rw [one_div, inv_mul_le_iff₀ hD, h5]
  linarith

/-- `|A u + c u|² ≥ 0` for `u` of sum zero on the link. -/
theorem LocalSRG.shift_nonneg (h : LocalSRG G v k l m) (x : V) (u : V → ℝ)
    (hsum : ∑ y ∈ G.neighborFinset x, u y = 0) (c : ℝ) :
    0 ≤ (k - m) * ∑ y ∈ G.neighborFinset x, u y ^ 2
      + (l - m) * linkForm G (G.neighborFinset x) u
      + 2 * c * linkForm G (G.neighborFinset x) u + c ^ 2 * ∑ y ∈ G.neighborFinset x, u y ^ 2 := by
  set X := G.neighborFinset x
  have e4 := h.sum_sq x u
  rw [hsum] at e4
  have e5 : ∑ y ∈ X, (∑ j ∈ X ∩ G.neighborFinset y, u j + c * u y) ^ 2
      = ∑ y ∈ X, (∑ j ∈ X ∩ G.neighborFinset y, u j) ^ 2 + 2 * c * linkForm G X u
        + c ^ 2 * ∑ y ∈ X, u y ^ 2 := by
    simp only [linkForm, ← mul_sum]
    rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun y _ => by ring
  have e6 : 0 ≤ ∑ y ∈ X, (∑ j ∈ X ∩ G.neighborFinset y, u j + c * u y) ^ 2 :=
    sum_nonneg fun _ _ => sq_nonneg _
  rw [e5, e4] at e6
  linarith

/-- The least eigenvalue of a link bounds the adjacency form of every set of link vertices. -/
theorem LocalSRG.linkForm_ge (h : LocalSRG G v k l m) (hv : 0 < v) {p q : ℝ} (hp : 0 ≤ p)
    (hq : 0 < q) (hpq : p * q = k - m) (hsub : p - q = l - m) (x : V) (P : Finset V)
    (hP : P ⊆ G.neighborFinset x) (g : V → ℝ) : -(q * ∑ y ∈ P, g y ^ 2) ≤ linkForm G P g := by
  set w : V → ℝ := fun j => if j ∈ P then g j else 0 with hw
  set X := G.neighborFinset x with hX
  have hv' : (v : ℝ) ≠ 0 := by exact_mod_cast hv.ne'
  set μ := (∑ y ∈ X, w y) / v with hμ
  set u : V → ℝ := fun y => w y - μ with hu
  have hsum : ∑ y ∈ X, u y = 0 := by
    simp only [hu]
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, h.deg, hμ]; field_simp; ring
  have e0 : (fun y => u y + μ) = w := by funext y; simp [hu]
  have e1 := h.linkForm_add x u μ hsum
  rw [e0, linkForm_extend hP] at e1
  have e2 := h.sum_sq_add x u μ hsum
  have e3 : ∑ y ∈ X, (u y + μ) ^ 2 = ∑ y ∈ P, g y ^ 2 := by
    rw [sum_congr rfl fun y _ => by rw [congrFun e0 y], ← sum_subset hP fun j _ hj => by
      simp [hw, hj]]
    exact sum_congr rfl fun j hj => by simp [hw, hj]
  rw [e3] at e2
  have e6 := h.shift_nonneg x u hsum q
  rw [← hpq, ← hsub] at e6
  have e7 : 0 ≤ (p + q) * (linkForm G X u + q * ∑ y ∈ X, u y ^ 2) := by linarith
  have e8 := nonneg_of_mul_nonneg_right e7 (by linarith)
  have e9 : 0 ≤ (v : ℝ) * k * μ ^ 2 := by positivity
  have e10 : 0 ≤ q * (v * μ ^ 2) := by positivity
  rw [e1, e2]
  linarith

/-- The range `q > 2`, `q² ≤ m (q - 2)`, where `p` and `-q` are the roots of
`t² = (l - m) t + (k - m)`. -/
theorem LocalSRG.finite_of_eigenvalues (h : LocalSRG G v k l m) (hv : 0 < v)
    (hpar : (m : ℝ) * (v - 1 - k) = k * (k - 1 - l)) (hc : G.Connected) {p q : ℝ} (hp : 0 ≤ p)
    (hq : 2 < q) (hpq : p * q = k - m) (hsub : p - q = l - m) (hqm : q ^ 2 ≤ m * (q - 2)) :
    Finite V := by
  have hmq : q + 2 ≤ m := by
    have : 0 ≤ (q - 2) * (m - (q + 2)) := by nlinarith
    linarith [nonneg_of_mul_nonneg_right this (by linarith)]
  have hk : (k : ℝ) = m + p * q := by linarith
  have hτ : (k : ℝ) - 1 - l = (p + 1) * (q - 1) := by linarith [hpq, hsub]
  have hb : 0 ≤ (v : ℝ) - 1 - k := by
    have : 0 ≤ (m : ℝ) * (v - 1 - k) := by
      rw [hpar, hτ]; exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by linarith) (by linarith))
    exact nonneg_of_mul_nonneg_right this (by linarith)
  refine h.finite_of_bound hv hc (κ := 2) two_pos fun f x μ u hu hsum => ?_
  have h1 := h.curv_ge_interlace (by linarith) (fun x P hP g =>
    h.linkForm_ge hv hp (by linarith) hpq hsub x P hP g) f x μ u hu hsum
  have h2 := h.shift_nonneg x u hsum (-p)
  rw [← hpq, ← hsub] at h2
  simp only at h1
  set N := ∑ y ∈ G.neighborFinset x, u y ^ 2
  set a := linkForm G (G.neighborFinset x) u
  set b : ℝ := v - 1 - k
  set τ : ℝ := k - 1 - l
  have hN : 0 ≤ N := sum_nonneg fun _ _ => sq_nonneg _
  have h3 : 0 ≤ p * N - a :=
    nonneg_of_mul_nonneg_right (by linarith : 0 ≤ (p + q) * (p * N - a)) (by linarith)
  have hm0 : (0 : ℝ) < m := by linarith
  have hmq0 : (0 : ℝ) < m + q := by linarith
  have hτ0 : 0 ≤ τ := by rw [hτ]; exact mul_nonneg (by linarith) (by linarith)
  -- the coefficient of `N` at `a = p N`
  have h4 : 0 ≤ (m + q) * (3 * k - 4 * p) + 2 * b * (m - q) - 4 * τ * p := by
    have e1 : m * ((m + q) * (3 * k - 4 * p) + 2 * b * (m - q) - 4 * τ * p)
        = m * (m + q) * (3 * m + p * (3 * q - 4))
          + 2 * τ * (m * (m - q) + p * (m * (q - 2) - q ^ 2)) := by
      linear_combination 2 * (m - q) * hpar + (3 * m * (m + q) + 2 * τ * (m - q)) * hk
    have e2 : 0 ≤ p * (3 * q - 4) := mul_nonneg hp (by linarith)
    have e3 : 0 ≤ p * (m * (q - 2) - q ^ 2) := mul_nonneg hp (by linarith)
    have e4 : 0 ≤ (m : ℝ) * (m - q) := mul_nonneg hm0.le (by linarith)
    have e5 : 0 ≤ m * (m + q) * (3 * m + p * (3 * q - 4))
          + 2 * τ * (m * (m - q) + p * (m * (q - 2) - q ^ 2)) :=
      add_nonneg (mul_nonneg (by positivity) (by linarith))
        (mul_nonneg (by linarith) (by linarith))
    rw [← e1] at e5
    exact nonneg_of_mul_nonneg_right e5 hm0
  have h5 := mul_nonneg hN h4
  have h6 : 0 ≤ (m + q + τ) * (p * N - a) := mul_nonneg (by linarith) h3
  have h7 : 0 ≤ (v : ℝ) * μ ^ 2 := by positivity
  have h8 : 0 ≤ (k : ℝ) * (v * μ ^ 2) := by positivity
  refine le_trans ?_ h1
  have h9 : 4 * ((q * (b * N) + τ * a) / (m + q)) ≤ (3 * k + 2 * b) * N - 4 * a := by
    rw [← mul_div_assoc, div_le_iff₀ hmq0]
    linarith
  linarith

end WeetmanLocalFinite
