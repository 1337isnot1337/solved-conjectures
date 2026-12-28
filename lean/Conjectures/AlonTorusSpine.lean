import Conjectures.AlonTorusSpine.Lower
import Conjectures.AlonTorusSpine.Upper
import Conjectures.AlonTorusSpine.Slice

/-!
# Alon's question on eliminating cycles in the torus

`T(m, d)` is the graph on `(ℤ/m)^d` in which two vertices are adjacent when they differ by `±1` in
exactly one coordinate. A cycle is nontrivial if its lift to `ℤ^d` is not closed, a vertex spine is
a set of vertices that meets every nontrivial cycle, and `S₁(m, d) = spineNumber m d` is the least
size of a vertex spine.

* `theorem_one` (in `AlonTorusSpine.Lower`): the lower bound of Theorem 1 for all `m ≥ 3`, `d ≥ 1`.
* `theorem_one_large_side`: the bound `(1/5) log(2d+1) m^(d-1)` for `m ≥ (10d+2) log(2d+1)`.
* `corollary_two_lower`: `S₁(m, d) ≥ c' log(min(m, d)) m^(d-1)`, with `c' = 1/200`.
* `spineNumber_upper` (in `AlonTorusSpine.Upper`): Alon's upper bound, proved here with the constant
  `24` for every side `m ≥ 3`.
* `corollary_two_order`: for each `ε > 0` the order of `S₁(m, d)` is `(log d) m^(d-1)` in the range
  `m ≥ d^ε`.
* `alon_question`: no absolute constant `C` satisfies `S₁(2n, d) ≤ C (2n)^(d-1)` for all `n` and
  `d`. The side in Alon's paper is `2n`.
-/

namespace AlonTorusSpine

/-- The bound `S₁(m, d) ≥ m^(d-1)`, one vertex for each line in one direction. -/
theorem pow_le_spineNumber {m d : ℕ} (hm : 3 ≤ m) (hd : 1 ≤ d) :
    m ^ (d - 1) ≤ spineNumber m d := by
  have : NeZero m := ⟨by omega⟩
  have h1 : (0 : ℝ) < spineNumber m 1 := by
    refine lt_of_lt_of_le ?_ (theorem_one hm le_rfl)
    refine mul_pos (div_pos (Real.log_pos (by norm_num)) (denominator_pos m 1)) ?_
    have : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    positivity
  have h2 : 1 ≤ spineNumber m 1 := by exact_mod_cast h1
  exact (Nat.le_mul_of_pos_right _ h2).trans (pow_mul_spineNumber_le hd)

/-- **Corollary 2, lower bound**, with the explicit constant `1/200`. -/
theorem corollary_two_lower {m d : ℕ} (hm : 3 ≤ m) (hd : 2 ≤ d) :
    1 / 200 * Real.log (min m d : ℕ) * (m : ℝ) ^ (d - 1) ≤ spineNumber m d := by
  have : NeZero m := ⟨by omega⟩
  have hmR : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hsq : 0 ≤ Real.sqrt m := Real.sqrt_nonneg _
  have hsq2 : Real.sqrt m * Real.sqrt m = m := Real.mul_self_sqrt (by linarith)
  have hsq1 : 1 ≤ Real.sqrt m := by nlinarith
  set e := min d ⌈Real.sqrt m⌉₊ with he
  have hceil1 : 1 ≤ ⌈Real.sqrt m⌉₊ := Nat.one_le_ceil_iff.2 (by linarith)
  have he1 : 1 ≤ e := le_min (by omega) hceil1
  have hed : e ≤ d := min_le_left _ _
  have he1R : (1 : ℝ) ≤ e := by exact_mod_cast he1
  have heub : (e : ℝ) ≤ 2 * Real.sqrt m := by
    have h1 : (e : ℝ) ≤ ⌈Real.sqrt m⌉₊ := by exact_mod_cast min_le_right _ _
    have h2 := Nat.ceil_lt_add_one hsq
    linarith
  have hpos : (0 : ℝ) < m := by linarith
  set L := Real.log (2 * (e : ℝ) + 1) with hL
  have hL0 : 0 ≤ L := Real.log_nonneg (by linarith)
  have hL1 : L ≤ 2 * e := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 * e + 1 by linarith)
    linarith
  -- the denominator in Theorem 1 is bounded
  have hden : 4 + (10 * (e : ℝ) + 2) * (L / m) ≤ 100 := by
    have h1 : (10 * (e : ℝ) + 2) * L ≤ 96 * m := by
      have h2 : (e : ℝ) * e ≤ 4 * m := by nlinarith
      calc (10 * (e : ℝ) + 2) * L ≤ (12 * e) * (2 * e) := by
            apply mul_le_mul _ hL1 hL0 (by positivity)
            linarith
        _ ≤ _ := by nlinarith
    rw [← mul_div_assoc]
    have := (div_le_iff₀ hpos).2 h1
    linarith
  have hlog : Real.log (min m d : ℕ) ≤ 2 * L := by
    have hmin : (0 : ℝ) < (min m d : ℕ) := by
      exact_mod_cast (by omega : 0 < min m d)
    rcases le_total d ⌈Real.sqrt m⌉₊ with h | h
    · have h1 : e = d := min_eq_left h
      have h2 : Real.log (min m d : ℕ) ≤ L := by
        refine Real.log_le_log hmin ?_
        have h3 : ((min m d : ℕ) : ℝ) ≤ e := by rw [h1]; exact_mod_cast min_le_right _ _
        linarith
      linarith
    · have h1 : e = ⌈Real.sqrt m⌉₊ := min_eq_right h
      have h2 : Real.sqrt m ≤ e := by rw [h1]; exact Nat.le_ceil _
      have h3 : Real.log (min m d : ℕ) ≤ Real.log m :=
        Real.log_le_log hmin (by exact_mod_cast min_le_left _ _)
      have h4 : Real.log (Real.sqrt m) ≤ L := Real.log_le_log (by linarith) (by linarith)
      rw [Real.log_sqrt hpos.le] at h4
      linarith
  have h1 := theorem_one hm he1
  have h2 : ((m ^ (d - e) * spineNumber m e : ℕ) : ℝ) ≤ spineNumber m d := by
    exact_mod_cast pow_mul_spineNumber_le hed
  push_cast at h2
  refine le_trans ?_ h2
  have h3 : L / 100 ≤ L / (4 + (10 * e + 2) * (L / m)) :=
    div_le_div_of_nonneg_left hL0 (denominator_pos m e) hden
  have hpow : (m : ℝ) ^ (d - 1) = (m : ℝ) ^ (d - e) * (m : ℝ) ^ (e - 1) := by
    rw [← pow_add]; congr 1; omega
  calc 1 / 200 * Real.log (min m d : ℕ) * (m : ℝ) ^ (d - 1)
      ≤ L / 100 * (m : ℝ) ^ (d - 1) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        linarith
    _ = (m : ℝ) ^ (d - e) * (L / 100 * (m : ℝ) ^ (e - 1)) := by rw [hpow]; ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (le_trans ?_ h1) (by positivity)
        exact mul_le_mul_of_nonneg_right h3 (by positivity)

/-- **Corollary 2, exact order.** For every `ε > 0` there are positive constants `c` and `C` such
that `c (log d) m^(d-1) ≤ S₁(m, d) ≤ C (log d) m^(d-1)` for all `m ≥ 3` and `d ≥ 2` with
`m ≥ d^ε`. -/
theorem corollary_two_order (ε : ℝ) (hε : 0 < ε) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ m d : ℕ, 3 ≤ m → 2 ≤ d → (d : ℝ) ^ ε ≤ m →
      c * Real.log d * (m : ℝ) ^ (d - 1) ≤ spineNumber m d ∧
      (spineNumber m d : ℝ) ≤ C * Real.log d * (m : ℝ) ^ (d - 1) := by
  refine ⟨1 / 200 * min ε 1, 24, by positivity, by norm_num, fun m d hm hd hmd =>
    ⟨le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) (corollary_two_lower hm hd),
      spineNumber_upper hm hd⟩⟩
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  have hlog : 0 < Real.log d := Real.log_pos hd1
  have h1 : min ε 1 * Real.log d ≤ Real.log (min m d : ℕ) := by
    rcases le_total m d with h | h
    · rw [min_eq_left h]
      have h2 := Real.log_le_log (by positivity) hmd
      rw [Real.log_rpow (by linarith)] at h2
      exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hlog.le).trans h2
    · rw [min_eq_right h]
      have := mul_le_mul_of_nonneg_right (min_le_right ε 1) hlog.le
      linarith
  linarith

/-- For every constant `C` there is a dimension `d ≥ 2` in which `S₁(m, d) > C m^(d-1)` for all
large sides `m`. -/
theorem exceeds_every_constant (C : ℝ) :
    ∃ d : ℕ, 2 ≤ d ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀, C * (m : ℝ) ^ (d - 1) < spineNumber m d := by
  obtain ⟨d, hd⟩ := exists_nat_gt (max 2 (Real.exp (5 * C)))
  have hd2 : (2 : ℝ) < d := (le_max_left _ _).trans_lt hd
  have hde : Real.exp (5 * C) < d := (le_max_right _ _).trans_lt hd
  obtain ⟨m₀, hm₀⟩ := exists_nat_ge ((10 * d + 2) * Real.log (2 * d + 1))
  refine ⟨d, by exact_mod_cast hd2.le, max 3 m₀, fun m hm => ?_⟩
  have hm3 : 3 ≤ m := (le_max_left _ _).trans hm
  have hm1 : (m₀ : ℝ) ≤ m := by exact_mod_cast (le_max_right _ _).trans hm
  refine lt_of_lt_of_le ?_ (theorem_one_large_side hm3
    (by exact_mod_cast (by linarith : (1 : ℝ) ≤ d)) (hm₀.trans hm1))
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  refine mul_lt_mul_of_pos_right ?_ (by positivity)
  have h1 : 5 * C < Real.log (2 * d + 1) :=
    (Real.lt_log_iff_exp_lt (by linarith)).2 (by linarith)
  linarith

/-- **The answer to Alon's question is no**: no absolute constant `C` satisfies
`S₁(2n, d) ≤ C (2n)^(d-1)` for all `n ≥ 3` and `d ≥ 2`. His torus `G(n, d)` has side `2n`. -/
theorem alon_question :
    ¬ ∃ C : ℝ, ∀ n d : ℕ, 3 ≤ n → 2 ≤ d →
      (spineNumber (2 * n) d : ℝ) ≤ C * ((2 * n : ℕ) : ℝ) ^ (d - 1) := by
  rintro ⟨C, hC⟩
  obtain ⟨d, hd, m₀, h⟩ := exceeds_every_constant C
  exact absurd (hC (m₀ + 3) d (by omega) hd) (not_le.2 (h _ (by omega)))

/-- The trivial bound `S₁(m, d) ≤ m^d`: delete every vertex. -/
theorem spineNumber_le_pow {m d : ℕ} (hm : 1 ≤ m) : spineNumber m d ≤ m ^ d := by
  have : NeZero m := ⟨by omega⟩
  simpa [ZMod.card] using spineNumber_le (isSpine_univ m d)

/-- For `d ≥ 1` a side `m ≥ 3` has a nontrivial cycle: the empty set is not a spine. -/
theorem exists_nontrivial_cycle {m d : ℕ} (hm : 3 ≤ m) (hd : 1 ≤ d) :
    ∃ (a : Fin d → ZMod m) (c : (torus m d).Walk a a), c.IsCycle ∧ IsNontrivial c := by
  by_contra h
  push Not at h
  have h1 : IsSpine m d ∅ := fun a c hc hn => absurd hn (h a c hc)
  have h2 := (pow_le_spineNumber hm hd).trans (spineNumber_le h1)
  have h3 : 0 < m ^ (d - 1) := Nat.pow_pos (by omega)
  simp only [Finset.card_empty] at h2
  omega

end AlonTorusSpine
