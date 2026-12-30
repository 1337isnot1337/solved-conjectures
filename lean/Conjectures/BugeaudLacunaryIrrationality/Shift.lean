import Conjectures.BugeaudLacunaryIrrationality.Formula

/-!
# Adding a rational number preserves the irrationality exponent

Used in `EXAMPLES.md`, Section 4, and `RECURRENCE.md`, Section 1, where a finite change of
the series adds a rational. For irrational `x` and rational `r`,
`μ(x + r) = μ(x)` (`irrationalityExponent_add_rat`).
-/

namespace BugeaudLacunaryIrrationality

open Filter Finset

/-- In a `GoodApprox` set with `t > 0`, only finitely many denominators lie below `N`. -/
theorem goodApprox_exists_large {x t : ℝ} (ht : 0 < t) (hg : GoodApprox x t) (N : ℕ) :
    ∃ p : ℤ × ℕ, (0 < p.2 ∧ Nat.Coprime p.1.natAbs p.2 ∧
      |x - (p.1 : ℝ) / p.2| < (p.2 : ℝ) ^ (-t)) ∧ N ≤ p.2 := by
  by_contra hcon
  push Not at hcon
  set B : ℤ := ⌈(N : ℝ) * (|x| + 1)⌉
  apply hg
  refine Set.Finite.subset ((Finset.Icc (-B) B ×ˢ Finset.range N).finite_toSet) ?_
  rintro ⟨p, q⟩ hpq
  have hqN := hcon (p, q) hpq
  obtain ⟨hq, -, hlt⟩ := hpq
  simp only at hq hqN hlt
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hle1 : (q : ℝ) ^ (-t) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hq1 (by linarith)
  have hqpos : (0 : ℝ) < q := by linarith
  have hp : |(p : ℝ)| ≤ N * (|x| + 1) := by
    have h1 : |x - p / q| < 1 := hlt.trans_le hle1
    have h2 : |(p : ℝ) / q| < |x| + 1 := by
      have := abs_sub_abs_le_abs_sub ((p : ℝ) / q) x
      rw [abs_sub_comm] at this; linarith
    rw [abs_div, abs_of_pos hqpos, div_lt_iff₀ hqpos] at h2
    have hqN' : (q : ℝ) ≤ N := by exact_mod_cast hqN.le
    nlinarith [abs_nonneg x]
  simp only [Finset.coe_product, Finset.coe_Icc, Finset.coe_range, Set.mem_prod, Set.mem_Icc,
    Set.mem_Iio]
  refine ⟨?_, hqN⟩
  have hB : (N : ℝ) * (|x| + 1) ≤ B := Int.le_ceil _
  have h3 : |p| ≤ B := by
    have : ((|p| : ℤ) : ℝ) ≤ B := by rw [Int.cast_abs]; linarith
    exact_mod_cast this
  exact abs_le.1 h3

/-- Shifting by a rational: `GoodApprox x t → GoodApprox (x + r) t'` for `0 < t' < t`. -/
theorem goodApprox_add_rat {x : ℝ} (hx : Irrational x) (r : ℚ) {t t' : ℝ} (ht' : 0 < t')
    (htt : t' < t) (hg : GoodApprox x t) : GoodApprox (x + r) t' := by
  have ht : 0 < t := ht'.trans htt
  set b : ℕ := r.den
  have hb : (1 : ℝ) ≤ b := by exact_mod_cast r.den_pos
  obtain ⟨Q0, hQ0⟩ := exists_nat_gt ((b : ℝ) ^ (t' / (t - t')))
  refine infinite_of_arbitrarily_close (hx.add_ratCast r) _ (fun ε hε => ?_)
  -- denominators beyond `Q1` give error below `ε`
  obtain ⟨Q1, hQ1⟩ := exists_nat_gt (ε ^ (-(1 / t)))
  obtain ⟨⟨p, q⟩, ⟨hq, -, hlt⟩, hN⟩ := goodApprox_exists_large ht hg (max (max Q0 Q1) 1)
  simp only at hq hlt hN
  have hqQ0 : (Q0 : ℝ) ≤ q := by exact_mod_cast (le_max_left _ _).trans ((le_max_left _ _).trans hN)
  have hqQ1 : (Q1 : ℝ) ≤ q := by exact_mod_cast (le_max_right _ _).trans ((le_max_left _ _).trans hN)
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  have hbq : 0 < q * b := Nat.mul_pos hq r.den_pos
  obtain ⟨p'', q'', hq'', hq''le, hcop, heq⟩ := exists_reduced (p * b + r.num * q) hbq
  refine ⟨(p'', q''), ⟨hq'', hcop, ?_⟩, hq'', ?_⟩
  all_goals simp only
  all_goals rw [heq]
  all_goals have hfrac : ((p * b + r.num * q : ℤ) : ℝ) / ((q * b : ℕ) : ℝ) = p / q + r := by
              rw [Rat.cast_def]; push_cast; field_simp; simp only [b]; ring
  all_goals rw [hfrac, show x + r - (p / q + r) = x - p / q by ring]
  · -- `q ^ (-t) ≤ (q b) ^ (-t') ≤ q'' ^ (-t')`
    refine lt_of_lt_of_le hlt ?_
    have h1 : (q : ℝ) ^ (-t) ≤ ((q * b : ℕ) : ℝ) ^ (-t') := by
      push_cast
      rw [Real.mul_rpow hqpos.le (by linarith)]
      have hbt : (b : ℝ) ^ t' ≤ (q : ℝ) ^ (t - t') := by
        have : (b : ℝ) ^ t' = ((b : ℝ) ^ (t' / (t - t'))) ^ (t - t') := by
          rw [← Real.rpow_mul (by linarith)]; congr 1; field_simp
        rw [this]
        exact Real.rpow_le_rpow (by positivity) (hQ0.le.trans hqQ0) (by linarith)
      have e1 : (q : ℝ) ^ (-t) = (q : ℝ) ^ (-t') * ((q : ℝ) ^ (t - t'))⁻¹ := by
        rw [← Real.rpow_neg hqpos.le, ← Real.rpow_add hqpos]; congr 1; ring
      rw [e1, Real.rpow_neg (by linarith : (0 : ℝ) ≤ b)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact inv_anti₀ (by positivity) hbt
    refine h1.trans (Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hq'') ?_ (by linarith))
    exact_mod_cast hq''le
  · refine lt_of_lt_of_le hlt ?_
    -- `q ^ (-t) ≤ Q1 ^ (-t) ≤ ε`
    have hQ1pos : (0 : ℝ) < Q1 := lt_of_le_of_lt (by positivity) hQ1
    calc (q : ℝ) ^ (-t) ≤ (Q1 : ℝ) ^ (-t) :=
          Real.rpow_le_rpow_of_nonpos hQ1pos hqQ1 (by linarith)
      _ ≤ (ε ^ (-(1 / t))) ^ (-t) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hQ1.le (by linarith)
      _ = ε := by
          rw [← Real.rpow_mul hε.le]; field_simp; simp

theorem irrationalityExponent_le_add_rat {x : ℝ} (hx : Irrational x) (r : ℚ) :
    irrationalityExponent x ≤ irrationalityExponent (x + r) := by
  refine iSup₂_le fun t hg => ?_
  by_cases ht : t ≤ 2
  · have h2 := two_le_irrationalityExponent (hx.add_ratCast r)
    refine le_trans ?_ h2
    have : (t : EReal) ≤ ((2 : ℝ) : EReal) := EReal.coe_le_coe_iff.2 ht
    exact this.trans (le_of_eq rfl)
  · push Not at ht
    refine le_irrationalityExponent_of_forall fun t' ht' => ?_
    exact goodApprox_anti (le_max_left t' 1)
      (goodApprox_add_rat hx r (lt_of_lt_of_le one_pos (le_max_right t' 1))
        (max_lt ht' (by linarith)) hg)

/-- Adding a rational does not change the irrationality exponent of an irrational number. -/
theorem irrationalityExponent_add_rat {x : ℝ} (hx : Irrational x) (r : ℚ) :
    irrationalityExponent (x + r) = irrationalityExponent x := by
  refine le_antisymm ?_ (irrationalityExponent_le_add_rat hx r)
  have := irrationalityExponent_le_add_rat (hx.add_ratCast r) (-r)
  simpa using this

end BugeaudLacunaryIrrationality
