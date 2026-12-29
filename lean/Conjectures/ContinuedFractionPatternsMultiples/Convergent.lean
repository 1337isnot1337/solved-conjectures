import Conjectures.ContinuedFractionPatternsMultiples.Pairs
import Conjectures.ContinuedFractionPatternsMultiples.CFTail

/-!
# A convergent before a large partial quotient

The first step of Section 5 of the proof. If the partial quotient of index `i` of an irrational
`β` exceeds `j`, the preceding convergent `p / q` satisfies `q |p - β q| < 1 / j`. With `t` the
negative logarithm of `|p - β q|` and a suitable integral basis `L` of determinant one with first
column `± (p, q)`, the matrix `a t U(-β) L` has the form `(1, x; y, 1 + x y)` with `0 ≤ x < 1` and
`|y| < 1 / j`, and `e^t` grows with `i`.
-/

namespace ContinuedFractionPatternsMultiples

open Set Filter Topology Matrix
open QueffelecContinuedFractionNormal

theorem mul_U_00 (g : RM) (c : ℝ) : (g * U c) 0 0 = g 0 0 := by
  simp [U, Matrix.mul_apply, Fin.sum_univ_two]

theorem mul_U_10 (g : RM) (c : ℝ) : (g * U c) 1 0 = g 1 0 := by
  simp [U, Matrix.mul_apply, Fin.sum_univ_two]

theorem mul_U_01 (g : RM) (c : ℝ) : (g * U c) 0 1 = g 0 0 * c + g 0 1 := by
  simp [U, Matrix.mul_apply, Fin.sum_univ_two]

theorem fract_mem_Irr {β : ℝ} (hβ : Irrational β) : Int.fract β ∈ Irr := by
  have hirr : Irrational (Int.fract β) := by
    rw [Int.fract]; exact hβ.sub_intCast _
  refine ⟨?_, Int.fract_lt_one β, hirr⟩
  exact lt_of_le_of_ne (Int.fract_nonneg β) fun h => hirr ⟨0, by simp [h]⟩

/-- **A primitive vector as first column.** For a primitive integral vector `(p, q)` with
`p - β q ≠ 0`, at time `t = -log |p - β q|` an integral basis of determinant one with first column
`± (p, q)`, reduced along it, gives a matrix (3) of the form `(1, x; y, 1 + x y)` with
`0 ≤ x < 1` and `|y| = |q| |p - β q|`. -/
theorem exists_unit_basis {β : ℝ} {p q : ℤ} (hcop : IsCoprime p q)
    (he0 : (p : ℝ) - β * q ≠ 0) :
    ∃ L ∈ Γ, L.det = 1 ∧
      (a (-Real.log |(p : ℝ) - β * q|) * U (-β) * toR L) 0 0 = 1 ∧
      0 ≤ (a (-Real.log |(p : ℝ) - β * q|) * U (-β) * toR L) 0 1 ∧
      (a (-Real.log |(p : ℝ) - β * q|) * U (-β) * toR L) 0 1 < 1 ∧
      |(a (-Real.log |(p : ℝ) - β * q|) * U (-β) * toR L) 1 0| =
        |(q : ℝ)| * |(p : ℝ) - β * q| := by
  obtain ⟨u, v, huv⟩ := hcop
  set e : ℝ := p - β * q
  set ε : ℤ := if 0 < e then 1 else -1
  have hεe : (ε : ℝ) * e = |e| := by
    by_cases h : 0 < e
    · simp [ε, h, abs_of_pos h]
    · have h' : e < 0 := lt_of_le_of_ne (not_lt.1 h) he0
      simp [ε, h, abs_of_neg h']
  have hεε : ε * ε = 1 := by by_cases h : 0 < e <;> simp [ε, h]
  set L₁ : ZM := !![ε * p, -(ε * v); ε * q, ε * u]
  have hL₁ : L₁.det = 1 := by
    simp only [L₁, det_fin_two_of]
    have : ε * p * (ε * u) - -(ε * v) * (ε * q) = (ε * ε) * (u * p + v * q) := by ring
    rw [this, hεε, huv, one_mul]
  -- the time
  set t := -Real.log |e|
  have hepos : 0 < |e| := abs_pos.2 he0
  have het : Real.exp t = |e|⁻¹ := by rw [Real.exp_neg, Real.exp_log hepos]
  have hent : Real.exp (-t) = |e| := by rw [neg_neg, Real.exp_log hepos]
  set X := (a t * U (-β) * toR L₁) 0 1
  set L : ZM := L₁ * UZ (-⌊X⌋)
  have hLdet : L.det = 1 := by
    rw [Matrix.det_mul, hL₁, one_mul]; simp [UZ, det_fin_two_of]
  have hg : a t * U (-β) * toR L = (a t * U (-β) * toR L₁) * U (-⌊X⌋) := by
    rw [toR_mul, toR_UZ]; push_cast; simp only [Matrix.mul_assoc]
  obtain ⟨g00, g10⟩ := real_entries t β L₁ 0
  have g00' : (a t * U (-β) * toR L₁) 0 0 = 1 := by
    rw [g00]
    simp only [L₁, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.empty_val',
      Matrix.cons_val_fin_one, Matrix.cons_val_one, Int.cast_mul]
    rw [het, show (ε : ℝ) * p - β * (ε * q) = ε * e by simp only [e]; ring, hεe,
      inv_mul_cancel₀ hepos.ne']
  refine ⟨L, Or.inl hLdet, hLdet, ?_, ?_, ?_, ?_⟩
  · rw [hg, mul_U_00, g00']
  · rw [hg, mul_U_01, g00']
    linarith [Int.fract_nonneg X, show X - ⌊X⌋ = Int.fract X from rfl]
  · rw [hg, mul_U_01, g00']
    linarith [Int.fract_lt_one X, show X - ⌊X⌋ = Int.fract X from rfl]
  · rw [hg, mul_U_10, g10, hent]
    simp only [L₁, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.empty_val',
      Matrix.cons_val_fin_one, Matrix.cons_val_one, Int.cast_mul]
    have hε1 : |(ε : ℝ)| = 1 := by by_cases h : 0 < e <;> simp [ε, h]
    rw [abs_mul, abs_abs, abs_mul, hε1, one_mul, mul_comm]

/-- **A convergent before a large partial quotient**, as a matrix (3). -/
theorem exists_basis {β : ℝ} (hβ : Irrational β) {j i : ℕ} (hj : 0 < j)
    (hi : j < partialQuotient β i) :
    ∃ L ∈ Γ, L.det = 1 ∧ ∃ t : ℝ, (2 : ℝ) ^ (i / 2) ≤ Real.exp t ∧
      (a t * U (-β) * toR L) 0 0 = 1 ∧ 0 ≤ (a t * U (-β) * toR L) 0 1 ∧
      (a t * U (-β) * toR L) 0 1 < 1 ∧ |(a t * U (-β) * toR L) 1 0| < 1 / j := by
  set x := Int.fract β
  have hx := fract_mem_Irr hβ
  set W := pre x i
  set τ := gauss^[i] x
  have hτ : τ ∈ Irr := irr_iterate hx i
  have hW : Pos W := pos_pre hx i
  have hxW : ev W τ = x := ev_pre hx i
  have hlen : W.length = i := length_pre x i
  -- the small complete quotient
  have hτj : τ < 1 / j := by
    have h1 : partialQuotient β i = ⌊τ⁻¹⌋₊ := rfl
    rw [h1] at hi
    have h2 : ((j + 1 : ℕ) : ℝ) ≤ τ⁻¹ :=
      (Nat.cast_le.2 hi).trans (Nat.floor_le (inv_nonneg.2 hτ.1.le))
    have hj' : (0 : ℝ) < j := by exact_mod_cast hj
    rw [lt_div_iff₀ hj']
    have := mul_le_mul_of_nonneg_left h2 hτ.1.le
    rw [mul_inv_cancel₀ hτ.1.ne'] at this
    push_cast at this
    nlinarith [hτ.1]
  -- continuants
  set D := (den W : ℝ)
  set D' := (den' W : ℝ)
  set Nn := (num W : ℝ)
  set Nn' := (num' W : ℝ)
  have hD : 0 < D := show (0 : ℝ) < (den W : ℝ) by exact_mod_cast den_pos hW
  have hD' : 0 ≤ D' := by positivity
  have hden : 0 < D + D' * τ := by nlinarith [hτ.1]
  have hev : x = (Nn + Nn' * τ) / (D + D' * τ) := by rw [← hxW]; exact ev_eq hW hτ.1.le
  have hdetW := det_eq W
  set σ : ℤ := (-1) ^ W.length
  have hσ : σ * σ = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have hdetR : D * Nn' - D' * Nn = σ := by
    simp only [D, D', Nn, Nn', σ]; exact_mod_cast hdetW
  set f := ⌊β⌋
  have hβf : β = f + x := (Int.floor_add_fract β).symm
  -- the integral basis
  set p : ℤ := (num W : ℤ) + f * (den W : ℤ)
  set q : ℤ := (den W : ℤ)
  set p' : ℤ := (num' W : ℤ) + f * (den' W : ℤ)
  set q' : ℤ := (den' W : ℤ)
  set e : ℝ := p - β * q
  have he : e = -(σ * τ) / (D + D' * τ) := by
    have h1 : e = Nn - D * x := by simp only [e, p, q, Nn, D]; push_cast; rw [hβf]; ring
    have hx' : x * (D + D' * τ) = Nn + Nn' * τ := by rw [hev]; exact div_mul_cancel₀ _ hden.ne'
    rw [h1, eq_div_iff hden.ne']
    linear_combination (-τ) * hdetR - D * hx'
  have he0 : e ≠ 0 := by
    rw [he]
    refine div_ne_zero ?_ hden.ne'
    have : (σ : ℝ) ≠ 0 := by
      intro h; have := congrArg (fun r : ℤ => (r : ℝ)) hσ; simp [h] at this
    exact neg_ne_zero.2 (mul_ne_zero this hτ.1.ne')
  have habs : |e| = τ / (D + D' * τ) := by
    rw [he, abs_div, abs_neg, abs_mul, abs_of_pos hden, abs_of_pos hτ.1]
    have : |(σ : ℝ)| = 1 := by
      have h := congrArg (fun r : ℤ => (r : ℝ)) hσ
      simp only [Int.cast_mul, Int.cast_one] at h
      have := abs_mul_abs_self (σ : ℝ)
      rw [h] at this
      nlinarith [abs_nonneg (σ : ℝ)]
    rw [this, one_mul]
  set δ₀ : ℤ := p * q' - p' * q
  have hδ₀ : δ₀ = -σ := by
    simp only [δ₀, p, q, p', q', σ]
    linear_combination -hdetW
  have hδδ : δ₀ * δ₀ = 1 := by rw [hδ₀, neg_mul_neg, hσ]
  have hcop : IsCoprime p q := ⟨δ₀ * q', -(δ₀ * p'), by linear_combination hδδ⟩
  obtain ⟨L, hL, hLdet, h00, h01, h01', h10⟩ := exists_unit_basis (β := β) hcop he0
  have hepos : 0 < |e| := abs_pos.2 he0
  refine ⟨L, hL, hLdet, -Real.log |e|, ?_, h00, h01, h01', ?_⟩
  · rw [Real.exp_neg, Real.exp_log hepos]
    have h1 : (2 : ℝ) ^ (i / 2) ≤ D := by
      have := two_pow_le_den hW
      rw [hlen] at this
      show (2 : ℝ) ^ (i / 2) ≤ (den W : ℝ)
      exact_mod_cast this
    have h2 : |e| ≤ τ / D := by
      rw [habs]
      exact div_le_div_of_nonneg_left hτ.1.le hD (by nlinarith [hτ.1])
    have h3 : τ / D ≤ 1 / D := div_le_div_of_nonneg_right hτ.2.1.le hD.le
    have h4 : |e| ≤ 1 / D := h2.trans h3
    have h5 : D ≤ |e|⁻¹ := by
      rw [le_inv_comm₀ hD hepos]; simpa using h4
    linarith
  · rw [h10]
    have hq : |(q : ℝ)| = D := by simp only [q, D]; rw [Int.cast_natCast, abs_of_pos hD]
    rw [hq, show (p : ℝ) - β * q = e from rfl, habs]
    calc D * (τ / (D + D' * τ)) ≤ τ := by
          rw [mul_div_assoc', div_le_iff₀ hden]; nlinarith [hτ.1, mul_nonneg hD' hτ.1.le]
      _ < 1 / j := hτj

end ContinuedFractionPatternsMultiples
