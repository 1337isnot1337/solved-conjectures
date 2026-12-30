import Conjectures.ContinuedFractionPatternsMultiples.RigidCore

/-!
# Rigidity at a horizontal vector: the rows lie on the axes

The middle part of Section 4. For a pair `(U x, C)` of the limiting set, at no prime do both
rows of `C p` have a unit first entry; the other row has first entry zero; and after right
multiplication by an integral unipotent `U b` the rows lie on the two coordinate axes.
-/

namespace ContinuedFractionPatternsMultiples

open Set Filter Topology Matrix

variable {Q : ℕ → Set Pair}

/-- The entries of the residue part of (6). -/
theorem opP_apply (A B : ℕ) (R : ZM) (C : PM) (p : Nat.Primes) (i j : Fin 2) :
    opP A B R C p i j = ((![B, A] i : ℕ) : ℚ_[p])⁻¹ * (C p * toP R p) i j := by
  rw [opP, Matrix.mul_assoc]
  fin_cases i <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Right multiplication by an integral diagonal matrix. -/
theorem mul_diag_apply {p : Nat.Primes} (M : QM p) (n m : ℕ) (i j : Fin 2) :
    (M * toP !![(n : ℤ), 0; 0, (m : ℤ)] p) i j = M i j * ((![n, m] j : ℕ) : ℚ_[p]) := by
  fin_cases j <;> simp [toP, Matrix.mul_apply, Fin.sum_univ_two]

/-- The real part of (6) for an integral diagonal basis change and a unipotent matrix. -/
theorem opR_diag_U {A B n m : ℕ} (hA : 0 < A) (hB : 0 < B) (hn : 0 < n) (hm : 0 < m)
    (h : A * B = n * m) (y : ℝ) :
    opR A B (Real.log B - Real.log n) !![(n : ℤ), 0; 0, (m : ℤ)] (U y) = U (y * m / n) := by
  have hA' : (A : ℝ) ≠ 0 := by positivity
  have hB' : (B : ℝ) ≠ 0 := by positivity
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have h' : (A : ℝ) * B = n * m := by exact_mod_cast h
  have e1 : Real.exp (Real.log B - Real.log n) = B / n := by
    rw [Real.exp_sub, Real.exp_log (by positivity), Real.exp_log (by positivity)]
  have e2 : Real.exp (-(Real.log B - Real.log n)) = n / B := by
    rw [Real.exp_neg, e1, inv_div]
  simp only [opR, e1, e2]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [U, toR, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp
  linear_combination -h'

/-- Right multiplication by an integral unipotent matrix keeps the limiting set. -/
theorem Zset_mulUZ (hQ : Ops Q) {g : RM} {C : PM} (hz : (g, C) ∈ Zset Q) (b : ℤ) :
    (g * U b, fun p => C p * toP (UZ b) p) ∈ Zset Q := by
  have hint : Integral C := Zset_integral hQ hz
  have hc : Cond C 1 1 (UZ b) := fun p i j => by
    have : ((![1, 1] i : ℕ) : ℚ_[p]) = 1 := by fin_cases i <;> simp
    rw [this, norm_one]; exact norm_mul_toP_le (hint p).1 _ i j
  have h := Zset_op hQ hz one_pos one_pos (Or.inl (by simp [UZ, det_fin_two_of])) hc 0
  have e : op 1 1 0 (UZ b) (g, C) = (g * U b, fun p => C p * toP (UZ b) p) := by
    simp only [op, opR, toR_UZ, Prod.mk.injEq]
    constructor
    · simp [← Matrix.one_fin_two]
    · funext p
      simp only [opP, Nat.cast_one, inv_one, ← Matrix.one_fin_two, Matrix.one_mul]
  rwa [e] at h

/-- A residue matrix in `GL₂(ℤ_p)` has a row whose first entry is a unit. -/
theorem exists_unit_row {C : PM} (hint : Integral C) (p : Nat.Primes) :
    ‖C p 0 0‖ = 1 ∨ ‖C p 1 0‖ = 1 := by
  by_contra h
  push Not at h
  have h0 : ‖C p 0 0‖ < 1 := lt_of_le_of_ne ((hint p).1 0 0) h.1
  have h1 : ‖C p 1 0‖ < 1 := lt_of_le_of_ne ((hint p).1 1 0) h.2
  have hd := (hint p).2
  rw [Matrix.det_fin_two] at hd
  have a1 : ‖C p 0 0 * C p 1 1‖ < 1 := by
    rw [norm_mul]
    calc ‖C p 0 0‖ * ‖C p 1 1‖ ≤ ‖C p 0 0‖ * 1 :=
          mul_le_mul_of_nonneg_left ((hint p).1 1 1) (norm_nonneg _)
      _ < 1 := by linarith
  have a2 : ‖C p 0 1 * C p 1 0‖ < 1 := by
    rw [norm_mul]
    calc ‖C p 0 1‖ * ‖C p 1 0‖ ≤ 1 * ‖C p 1 0‖ :=
          mul_le_mul_of_nonneg_right ((hint p).1 0 1) (norm_nonneg _)
      _ < 1 := by linarith
  have := norm_sub_le_of_le a1.le a2.le
  have h3 : ‖C p 0 0 * C p 1 1 - C p 0 1 * C p 1 0‖ ≤ max ‖C p 0 0 * C p 1 1‖ ‖C p 0 1 * C p 1 0‖ := by
    rw [sub_eq_add_neg]
    exact (Padic.nonarchimedean _ _).trans (by rw [norm_neg])
  have : max ‖C p 0 0 * C p 1 1‖ ‖C p 0 1 * C p 1 0‖ < 1 := max_lt a1 a2
  linarith

/-- The default choice of rows: the first row when its first entry is a unit. -/
noncomputable def defaultCh (C : PM) : ℕ → Fin 2 := fun n =>
  if h : n.Prime then (if ‖C ⟨n, h⟩ 0 0‖ = 1 then 0 else 1) else 0

theorem defaultCh_apply (C : PM) (p : Nat.Primes) :
    defaultCh C p = if ‖C p 0 0‖ = 1 then 0 else 1 := by
  simp only [defaultCh, p.2, ↓reduceDIte]
  rfl

theorem defaultCh_spec {C : PM} (hint : Integral C) (p : Nat.Primes) :
    ‖C p (defaultCh C p) 0‖ = 1 := by
  rw [defaultCh_apply]
  split_ifs with h
  · exact h
  · exact (exists_unit_row hint p).resolve_left h

theorem exists_prime_ne (p : Nat.Primes) : ∃ q : Nat.Primes, q ≠ p := by
  obtain ⟨q, hq, hqp⟩ := Nat.exists_infinite_primes ((p : ℕ) + 1)
  exact ⟨⟨q, hqp⟩, fun h => by rw [← h] at hq; simp at hq⟩

theorem intCast_inj_of_mul {p : Nat.Primes} {b b' : ℤ} {w : ℚ_[p]} (hw : w ≠ 0)
    (h : -(b : ℚ_[p]) * w = -(b' : ℚ_[p]) * w) : b = b' := by
  have := mul_right_cancel₀ hw h
  exact_mod_cast neg_inj.1 this

/-- **No two unit rows.** For a pair `(U x, C)` of the limiting set, at no prime do both rows of
`C p` have a unit first entry. -/
theorem not_both_units (hQ : Ops Q) (hav : Avoid Q) {x : ℝ} {C : PM} (hz : (U x, C) ∈ Zset Q)
    (p : Nat.Primes) : ¬ (‖C p 0 0‖ = 1 ∧ ‖C p 1 0‖ = 1) := by
  classical
  rintro ⟨h0, h1⟩
  obtain ⟨c, d, hcd, havoid⟩ := Zset_avoidU hav
  have hint : Integral C := Zset_integral hQ hz
  set ch0 := Function.update (defaultCh C) (p : ℕ) 0
  set ch1 := Function.update (defaultCh C) (p : ℕ) 1
  have hch : ∀ (i : Fin 2), ‖C p i 0‖ = 1 → ∀ q : Nat.Primes,
      ‖C q (Function.update (defaultCh C) (p : ℕ) i q) 0‖ = 1 := by
    intro i hi q
    by_cases hq : (q : ℕ) = p
    · have : q = p := Subtype.ext hq
      subst this; simpa using hi
    · rw [Function.update_of_ne hq]; exact defaultCh_spec hint q
  obtain ⟨b0, hb0⟩ := chosen_rows hQ hcd havoid hz ch0 (hch 0 h0)
  obtain ⟨b1, hb1⟩ := chosen_rows hQ hcd havoid hz ch1 (hch 1 h1)
  obtain ⟨q, hq⟩ := exists_prime_ne p
  have hqp : (q : ℕ) ≠ p := fun h => hq (Subtype.ext h)
  have e0 := hb0 q
  have e1 := hb1 q
  simp only [ch0, ch1, Function.update_of_ne hqp] at e0 e1
  have hw : C q (defaultCh C q) 0 ≠ 0 := by
    intro h; have := defaultCh_spec hint q; rw [h, norm_zero] at this; exact zero_ne_one this
  have hbb : b0 = b1 := intCast_inj_of_mul hw (e0.symm.trans e1)
  subst hbb
  have f0 := hb0 p
  have f1 := hb1 p
  simp only [ch0, ch1, Function.update_self] at f0 f1
  have hd := (hint p).2
  rw [Matrix.det_fin_two, f0, f1] at hd
  have : C p 0 0 * (-(b0 : ℚ_[p]) * C p 1 0) - -(b0 : ℚ_[p]) * C p 0 0 * C p 1 0 = 0 := by ring
  rw [this, norm_zero] at hd
  exact zero_ne_one hd

/-- The `p`-adic norm of a power of `p`. -/
theorem norm_prime_pow (p : Nat.Primes) (h : ℕ) :
    ‖(((p : ℕ) ^ h : ℕ) : ℚ_[p])‖ = (p : ℝ) ^ (-(h : ℤ)) := by
  rw [Nat.cast_pow, Padic.norm_p_pow]

theorem not_dvd_prime_pow {p q : Nat.Primes} (hq : q ≠ p) (h : ℕ) : ¬ (q : ℕ) ∣ (p : ℕ) ^ h := by
  intro hd
  exact hq (Subtype.ext ((Nat.prime_dvd_prime_iff_eq q.2 p.2).1 (q.2.dvd_of_dvd_pow hd)))

/-- The magnification used for the unchosen row: if `[B, A] j = p ^ h` and `[B, A] i = 1`,
the first entry of row `j` is divided by `p ^ h`. -/
theorem other_row_core (hQ : Ops Q) (hav : Avoid Q) {x : ℝ} {C : PM} (hz : (U x, C) ∈ Zset Q)
    (p : Nat.Primes) (h : ℕ) {A B : ℕ} (hAB : A * B = (p : ℕ) ^ h) (i j : Fin 2) (hij : i ≠ j)
    (hj : (![B, A] j : ℕ) = (p : ℕ) ^ h) (hi : (![B, A] i : ℕ) = 1)
    (hci : ‖C p i 0‖ = 1) (hcj : ‖C p j 0‖ = (p : ℝ) ^ (-(h : ℤ))) : False := by
  have hint : Integral C := Zset_integral hQ hz
  have hP : 0 < (p : ℕ) ^ h := pow_pos p.2.pos h
  have hA : 0 < A := Nat.pos_of_mul_pos_right (hAB ▸ hP)
  have hB : 0 < B := Nat.pos_of_mul_pos_left (hAB ▸ hP)
  set R : ZM := !![((1 : ℕ) : ℤ), 0; 0, (((p : ℕ) ^ h : ℕ) : ℤ)]
  have hdet : R.det = A * B ∨ R.det = -(A * B) := Or.inl (by
    simp [R, det_fin_two_of]; exact_mod_cast hAB.symm)
  have hall : ∀ k : Fin 2, k = i ∨ k = j := by
    intro k; fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all
  have hc : Cond C A B R := by
    intro q k l
    by_cases hq : q = p
    · subst hq
      rw [mul_diag_apply]
      rcases hall k with rfl | rfl
      · rw [hi, Nat.cast_one, norm_one]
        exact norm_mul_le_of_le ((hint q).1 _ _) 1 (by
          fin_cases l <;> exact norm_natCast_le_one _ _)
      · rw [hj, norm_mul]
        fin_cases l
        · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Nat.cast_one, norm_one,
            mul_one]
          rw [hcj, norm_prime_pow]
        · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
          exact mul_le_of_le_one_left (norm_nonneg _) ((hint q).1 _ _)
    · rw [norm_dv_eq_one (by rw [hAB]; exact not_dvd_prime_pow hq h)]
      exact norm_mul_toP_le (hint q).1 R k l
  have hz' := Zset_op hQ hz hA hB hdet hc (Real.log B - Real.log ((1 : ℕ) : ℝ))
  have hreal := opR_diag_U hA hB one_pos hP (by rw [hAB, one_mul]) x
  simp only [op] at hz'
  rw [hreal] at hz'
  have key : ∀ k : Fin 2, ‖opP A B R C p k 0‖ = 1 := by
    intro k
    rw [opP_apply, mul_diag_apply]
    simp only [Fin.isValue, Matrix.cons_val_zero, Nat.cast_one, mul_one]
    rcases hall k with rfl | rfl
    · rw [hi, Nat.cast_one, inv_one, one_mul, hci]
    · rw [hj, norm_mul, norm_inv, hcj, norm_prime_pow]
      have : (0 : ℝ) < (p : ℝ) ^ (-(h : ℤ)) := zpow_pos (by exact_mod_cast p.2.pos) _
      field_simp
  exact not_both_units hQ hav hz' p ⟨key 0, key 1⟩

/-- **The unchosen row.** In a pair `(U x, C)` of the limiting set, if row `i` of `C p` has a unit
first entry then the other row has first entry zero. -/
theorem other_row_zero (hQ : Ops Q) (hav : Avoid Q) {x : ℝ} {C : PM} (hz : (U x, C) ∈ Zset Q)
    (p : Nat.Primes) (i j : Fin 2) (hij : i ≠ j) (hci : ‖C p i 0‖ = 1) : C p j 0 = 0 := by
  have hint : Integral C := Zset_integral hQ hz
  by_contra hc
  have hlt : ‖C p j 0‖ < 1 := by
    refine lt_of_le_of_ne ((hint p).1 _ _) fun h1 => not_both_units hQ hav hz p ?_
    fin_cases i <;> fin_cases j <;> simp_all
  have hv := Padic.norm_eq_zpow_neg_valuation hc
  have hpos : 0 < (C p j 0).valuation := by
    by_contra hle
    push Not at hle
    have : (1 : ℝ) ≤ (p : ℝ) ^ (-(C p j 0).valuation) :=
      one_le_zpow₀ (by exact_mod_cast p.2.one_lt.le) (by omega)
    rw [← hv] at this; linarith
  set h := (C p j 0).valuation.toNat
  have hh : ‖C p j 0‖ = (p : ℝ) ^ (-(h : ℤ)) := by
    rw [hv, Int.toNat_of_nonneg hpos.le]
  fin_cases i <;> fin_cases j
  · exact hij rfl
  · exact other_row_core hQ hav hz p h (A := (p : ℕ) ^ h) (B := 1) (by ring) 0 1 (by decide)
      rfl rfl hci hh
  · exact other_row_core hQ hav hz p h (A := 1) (B := (p : ℕ) ^ h) (by ring) 1 0 (by decide)
      rfl rfl hci hh
  · exact hij rfl

/-- Rows on the coordinate axes: row `ch p` of `C p` is a unit times `(1, 0)` and the other row
a unit times `(0, 1)`. -/
def Axis (C : PM) (ch : ℕ → Fin 2) : Prop :=
  ∀ (p : Nat.Primes) (i : Fin 2), (i = ch p → ‖C p i 0‖ = 1 ∧ C p i 1 = 0) ∧
    (i ≠ ch p → C p i 0 = 0 ∧ ‖C p i 1‖ = 1)

/-- After right multiplication by an integral unipotent, the rows lie on the axes. -/
theorem exists_axis (hQ : Ops Q) (hav : Avoid Q) {x : ℝ} {C : PM} (hz : (U x, C) ∈ Zset Q) :
    ∃ b : ℤ, Axis (fun p => C p * toP (UZ b) p) (defaultCh C) := by
  obtain ⟨c, d, hcd, havoid⟩ := Zset_avoidU hav
  have hint : Integral C := Zset_integral hQ hz
  obtain ⟨b, hb⟩ := chosen_rows hQ hcd havoid hz (defaultCh C) (defaultCh_spec hint)
  refine ⟨b, fun p i => ⟨fun hi => ?_, fun hi => ?_⟩⟩
  · subst hi
    simp only [toP, UZ, Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
      Matrix.cons_val_fin_one, Int.cast_one, Int.cast_zero, mul_one, mul_zero, add_zero,
      Fin.isValue]
    refine ⟨defaultCh_spec hint p, ?_⟩
    rw [hb p]; ring
  · have h0 := other_row_zero hQ hav hz p (defaultCh C p) i (Ne.symm hi) (defaultCh_spec hint p)
    simp only [toP, UZ, Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
      Matrix.cons_val_fin_one, Int.cast_one, Int.cast_zero, mul_one, mul_zero, add_zero,
      Fin.isValue, h0, zero_mul, zero_add]
    refine ⟨trivial, ?_⟩
    have hd := (hint p).2
    rw [Matrix.det_fin_two] at hd
    have hw := defaultCh_spec hint p
    have hrow := hb p
    have hi' : ∀ k : Fin 2, k ≠ i → k = defaultCh C p := by
      intro k hk; fin_cases i <;> fin_cases k <;> simp_all <;> omega
    have hcases : (defaultCh C p = 0 ∧ i = 1) ∨ (defaultCh C p = 1 ∧ i = 0) := by
      revert hi; generalize defaultCh C p = e; intro hi
      fin_cases e <;> fin_cases i <;> simp_all
    rcases hcases with ⟨he, rfl⟩ | ⟨he, rfl⟩
    · rw [he] at hw hrow
      rw [hrow, h0] at hd
      have : ‖C p 0 0 * C p 1 1 - -(b : ℚ_[p]) * C p 0 0 * 0‖ = ‖C p 1 1‖ := by
        rw [mul_zero, sub_zero, norm_mul, hw, one_mul]
      rwa [this] at hd
    · rw [he] at hw hrow
      rw [hrow, h0] at hd
      have : ‖0 * (-(b : ℚ_[p]) * C p 1 0) - C p 0 1 * C p 1 0‖ = ‖C p 0 1‖ := by
        rw [zero_mul, zero_sub, norm_neg, norm_mul, hw, mul_one]
      rwa [this] at hd

end ContinuedFractionPatternsMultiples
