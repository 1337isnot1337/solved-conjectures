import Conjectures.ContinuedFractionPatternsMultiples.RigidRows
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Rat.Cast.Order

/-!
# Rigidity at a horizontal vector

The lemma of Section 4 of the proof. For a pair `(U x, C)` of the limiting set, `x` is an integer
`-b`, and for every prime the matrix `C p U(b)` has exactly one nonzero entry in each row and
column, which is a unit.
-/

namespace ContinuedFractionPatternsMultiples

open Set Filter Topology Matrix

variable {Q : ℕ → Set Pair}

/-- The norm of the factor of `n` assigned to row `i`. -/
theorem norm_rowFac_eq (ch : ℕ → Fin 2) {n : ℕ} (hn : n ≠ 0) (i : Fin 2) (p : Nat.Primes) :
    ‖((rowFac ch n i : ℕ) : ℚ_[p])‖ = if ch p = i then ‖(n : ℚ_[p])‖ else 1 := by
  rw [norm_rowFac, norm_natCast_eq' p hn, rowExp]
  split_ifs <;> simp

/-- One step of the last part of Section 4: the rows on the axes allow the real parameter to be
multiplied by `m / n`. -/
theorem axis_step (hQ : Ops Q) {y : ℝ} {C : PM} (hz : (U y, C) ∈ Zset Q) {ch : ℕ → Fin 2}
    (hax : Axis C ch) {A B n m : ℕ} (hA : 0 < A) (hB : 0 < B) (hn : 0 < n) (hm : 0 < m)
    (h : A * B = n * m)
    (hnorm : ∀ (p : Nat.Primes) (k : Fin 2), ‖((![B, A] k : ℕ) : ℚ_[p])‖ =
      if k = ch p then ‖(n : ℚ_[p])‖ else ‖(m : ℚ_[p])‖) :
    ∃ C' : PM, (U (y * m / n), C') ∈ Zset Q ∧ Axis C' ch := by
  set R : ZM := !![(n : ℤ), 0; 0, (m : ℤ)]
  have hdet : R.det = A * B ∨ R.det = -(A * B) := Or.inl (by
    simp [R, det_fin_two_of]; exact_mod_cast h.symm)
  have hn0 : ∀ p : Nat.Primes, ‖(n : ℚ_[p])‖ ≠ 0 := fun p => by
    rw [norm_ne_zero_iff]; exact_mod_cast hn.ne'
  have hm0 : ∀ p : Nat.Primes, ‖(m : ℚ_[p])‖ ≠ 0 := fun p => by
    rw [norm_ne_zero_iff]; exact_mod_cast hm.ne'
  have hc : Cond C A B R := by
    intro p k l
    rw [mul_diag_apply, hnorm, norm_mul]
    obtain ⟨h1, h2⟩ := hax p k
    by_cases hk : k = ch p
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hk)]
      obtain ⟨u0, u1⟩ := h1 hk
      fin_cases l
      · simp [u0]
      · simp [u1]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hk)]
      obtain ⟨u0, u1⟩ := h2 hk
      fin_cases l
      · simp [u0]
      · simp [u1]
  have hz' := Zset_op hQ hz hA hB hdet hc (Real.log B - Real.log n)
  simp only [op] at hz'
  rw [opR_diag_U hA hB hn hm h] at hz'
  refine ⟨_, hz', fun p k => ?_⟩
  have e : ∀ l, opP A B R C p k l =
      ((![B, A] k : ℕ) : ℚ_[p])⁻¹ * (C p k l * ((![n, m] l : ℕ) : ℚ_[p])) := fun l => by
    rw [opP_apply, mul_diag_apply]
  obtain ⟨h1, h2⟩ := hax p k
  have hk0 : ((![B, A] k : ℕ) : ℚ_[p]) ≠ 0 := by exact_mod_cast dv_ne_zero hA hB k
  refine ⟨fun hk => ?_, fun hk => ?_⟩
  · obtain ⟨u0, u1⟩ := h1 hk
    refine ⟨?_, by rw [e, u1, zero_mul, mul_zero]⟩
    rw [e, norm_mul, norm_inv, hnorm, ite_eq_left_of_eq_true _ _ (eq_true hk), norm_mul, u0, one_mul]
    simp only [Matrix.cons_val_zero]
    exact inv_mul_cancel₀ (hn0 p)
  · obtain ⟨u0, u1⟩ := h2 hk
    refine ⟨by rw [e, u0, zero_mul, mul_zero], ?_⟩
    rw [e, norm_mul, norm_inv, hnorm, ite_eq_right_of_eq_false _ _ (eq_false hk), norm_mul, u1, one_mul]
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact inv_mul_cancel₀ (hm0 p)

/-- Division of the real parameter by `n`. -/
theorem axis_div (hQ : Ops Q) {y : ℝ} {C : PM} (hz : (U y, C) ∈ Zset Q) {ch : ℕ → Fin 2}
    (hax : Axis C ch) {n : ℕ} (hn : 0 < n) :
    ∃ C' : PM, (U (y / n), C') ∈ Zset Q ∧ Axis C' ch := by
  have h := axis_step hQ hz hax (rowFac_pos ch n 1) (rowFac_pos ch n 0) hn one_pos
    (by rw [mul_one]; exact rowFac_mul ch hn.ne') (fun p k => by
      have e : (![rowFac ch n 0, rowFac ch n 1] k : ℕ) = rowFac ch n k := dv_rowFac ch n k
      rw [e, norm_rowFac_eq ch hn.ne']
      generalize ch p = c
      fin_cases k <;> fin_cases c <;> simp)
  simpa using h

/-- Multiplication of the real parameter by `m`. -/
theorem axis_mul (hQ : Ops Q) {y : ℝ} {C : PM} (hz : (U y, C) ∈ Zset Q) {ch : ℕ → Fin 2}
    (hax : Axis C ch) {m : ℕ} (hm : 0 < m) :
    ∃ C' : PM, (U (y * m), C') ∈ Zset Q ∧ Axis C' ch := by
  have h := axis_step hQ hz hax (rowFac_pos ch m 0) (rowFac_pos ch m 1) one_pos hm
    (by rw [one_mul, mul_comm]; exact rowFac_mul ch hm.ne') (fun p k => by
      have e : (![rowFac ch m 1, rowFac ch m 0] k : ℕ) = rowFac ch m (if k = 0 then 1 else 0) := by
        fin_cases k <;> rfl
      rw [e, norm_rowFac_eq ch hm.ne']
      generalize ch p = c
      fin_cases k <;> fin_cases c <;> simp)
  simpa using h

/-- All positive rational multiples of the real parameter occur. -/
theorem axis_rat (hQ : Ops Q) {y : ℝ} {C : PM} (hz : (U y, C) ∈ Zset Q) {ch : ℕ → Fin 2}
    (hax : Axis C ch) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    ∃ C' : PM, (U (y * m / n), C') ∈ Zset Q := by
  obtain ⟨C1, h1, a1⟩ := axis_mul hQ hz hax hm
  obtain ⟨C2, h2, -⟩ := axis_div hQ h1 a1 hn
  exact ⟨C2, h2⟩

/-- A real number whose positive rational multiples all avoid an open interval modulo one is
zero. -/
theorem eq_zero_of_avoid {y c d : ℝ} (hcd : c < d)
    (h : ∀ m n : ℕ, 0 < m → 0 < n → ∀ k : ℤ, y * m / n + k ∉ Ioo c d) : y = 0 := by
  by_contra hy
  set t := (c + d) / 2
  set ε := (d - c) / 2
  have hε : 0 < ε := by simp only [ε]; linarith
  obtain ⟨K, hK⟩ : ∃ K : ℤ, 0 < (t + K) / y := by
    rcases lt_or_gt_of_ne hy with hy | hy
    · refine ⟨⌊-t⌋ - 1, div_pos_of_neg_of_neg ?_ hy⟩
      have := Int.floor_le (-t)
      push_cast; linarith
    · refine ⟨⌈-t⌉ + 1, div_pos ?_ hy⟩
      have := Int.le_ceil (-t)
      push_cast; linarith
  set r := (t + K) / y
  have hya : 0 < |y| := abs_pos.2 hy
  set δ := ε / |y|
  have hδ : 0 < δ := div_pos hε hya
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show max (r - δ) 0 < r + δ from
    max_lt (by linarith) (by linarith))
  have hq0 : (0 : ℝ) < q := lt_of_le_of_lt (le_max_right _ _) hq1
  have hqr : |(q : ℝ) - r| < δ := abs_sub_lt_iff.2
    ⟨by linarith, by linarith [le_max_left (r - δ) 0]⟩
  have hnum : 0 < q.num := Rat.num_pos.2 (by exact_mod_cast hq0)
  have hm : 0 < q.num.toNat := by omega
  have hcast : ((q.num.toNat : ℕ) : ℝ) = (q.num : ℝ) := by
    have := Int.toNat_of_nonneg hnum.le
    exact_mod_cast this
  have hyq : y * (q.num.toNat : ℕ) / (q.den : ℕ) = y * q := by
    rw [hcast, Rat.cast_def, mul_div_assoc]
  have hclose : |y * q - (t + K)| < ε := by
    have e : y * q - (t + K) = y * ((q : ℝ) - r) := by
      simp only [r]; field_simp
    rw [e, abs_mul]
    calc |y| * |(q : ℝ) - r| < |y| * δ := mul_lt_mul_of_pos_left hqr hya
      _ = ε := by simp only [δ]; field_simp
  refine h _ _ hm q.den_pos (-K) ?_
  rw [hyq]
  obtain ⟨l1, l2⟩ := abs_sub_lt_iff.1 hclose
  constructor <;> push_cast <;> simp only [t, ε] at l1 l2 <;> linarith

/-- **The lemma of Section 4.** For a pair `(U x, C)` of the limiting set there is an integer
`b` with `x + b = 0` such that for every prime the rows of `C p U(b)` lie on the coordinate axes
with unit entries (row `defaultCh C p` on the first axis). -/
theorem rigid (hQ : Ops Q) (hav : Avoid Q) {x : ℝ} {C : PM} (hz : (U x, C) ∈ Zset Q) :
    ∃ b : ℤ, x + b = 0 ∧ Axis (fun p => C p * toP (UZ b) p) (defaultCh C) := by
  obtain ⟨c, d, hcd, havoid⟩ := Zset_avoidU hav
  obtain ⟨b, hb⟩ := exists_axis hQ hav hz
  refine ⟨b, ?_, hb⟩
  have hz' := Zset_mulUZ hQ hz b
  rw [U_add] at hz'
  refine eq_zero_of_avoid hcd fun m n hm hn k => ?_
  obtain ⟨C', hC'⟩ := axis_rat hQ hz' hb hm hn
  exact havoid _ _ hC' k

end ContinuedFractionPatternsMultiples
