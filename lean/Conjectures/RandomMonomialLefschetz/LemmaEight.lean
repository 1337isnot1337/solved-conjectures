import Conjectures.RandomMonomialLefschetz.Loss
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-!
# The expected Hilbert function

Lemma 8 of the written proof: the bound for the expected number of monomials outside the ideal.
-/

namespace RandomMonomialLefschetz

open Finset

/-- The probability that a monomial of degree at most `D` lies outside the ideal: none of its
non-constant divisors is chosen. -/
theorem prob_notMem_up_le {n : ℕ} {p : ℝ} (hp : 0 ≤ p) (hp2 : p ≤ 1 / 2) {D : ℕ} {u : Fin n →₀ ℕ}
    (hu : u.degree ≤ D) :
    Pr (low n D) p (fun B => u ∉ up (B : Set (Fin n →₀ ℕ))) ≤
      2 * Real.exp (-(p * ∏ i, ((u i : ℝ) + 1))) := by
  let Q : Finset (Fin n →₀ ℕ) := box fun i => range (u i + 1)
  have h0 : (0 : Fin n →₀ ℕ) ∈ Q := mem_box.mpr fun i => by simp
  have hcard : (#(Q.erase 0) : ℝ) = ∏ i, ((u i : ℝ) + 1) - 1 := by
    have h1 := card_erase_add_one h0
    have h2 : #Q = ∏ i, (u i + 1) := by simp only [Q]; rw [card_box]; simp
    rw [h2] at h1
    have h3 : ((#(Q.erase 0) + 1 : ℕ) : ℝ) = ((∏ i, (u i + 1) : ℕ) : ℝ) := by rw [h1]
    push_cast at h3
    linarith
  have hsub : Q.erase 0 ⊆ low n D := fun g hg => by
    obtain ⟨hg0, hg⟩ := mem_erase.mp hg
    refine mem_low.mpr ⟨hg0, (Finsupp.degree_mono fun i => ?_).trans hu⟩
    exact Nat.lt_succ_iff.mp (mem_range.mp (mem_box.mp hg i))
  have h1 : Pr (low n D) p (fun B => u ∉ up (B : Set (Fin n →₀ ℕ))) ≤
      Pr (low n D) p (fun B => ∀ x ∈ Q.erase 0, x ∉ B) := by
    refine Pr_mono hp (by linarith) fun B _ h x hx hxB => h ⟨x, hxB, fun i => ?_⟩
    exact Nat.lt_succ_iff.mp (mem_range.mp (mem_box.mp (mem_of_mem_erase hx) i))
  refine h1.trans ((Pr_avoid_le_exp (by linarith) hsub (t := p * ∏ i, ((u i : ℝ) + 1) - p)
    (by rw [hcard]; linarith)).trans ?_)
  have h2 : Real.exp p ≤ 2 := by
    have h3 := one_sub_ge_exp (p := 1 / 2) (by norm_num) le_rfl
    norm_num at h3
    have h4 : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
    have h5 : Real.exp p * Real.exp p ≤ 4 := by
      rw [← Real.exp_add]
      exact (Real.exp_le_exp.mpr (by linarith)).trans h4
    nlinarith [Real.exp_pos p]
  calc Real.exp (-(p * ∏ i, ((u i : ℝ) + 1) - p))
      = Real.exp p * Real.exp (-(p * ∏ i, ((u i : ℝ) + 1))) := by rw [← Real.exp_add]; ring_nf
    _ ≤ _ := by gcongr

theorem cnt_eq_sum {n : ℕ} (B : Set (Fin n →₀ ℕ)) (d : ℕ) [DecidablePred fun u => u ∉ up B] :
    (cnt B d : ℝ) = ∑ u ∈ mons n d, if u ∉ up B then (1 : ℝ) else 0 := by
  rw [sum_boole, cnt]
  congr 1
  rw [← Set.ncard_coe_finset]
  congr 1
  ext u
  simp [mem_mons, and_comm]

theorem Ex_cnt {n : ℕ} (D : ℕ) (p : ℝ) (d : ℕ) :
    Ex (low n D) p (fun B => cnt (B : Set (Fin n →₀ ℕ)) d) =
      ∑ u ∈ mons n d, Pr (low n D) p (fun B => u ∉ up (B : Set (Fin n →₀ ℕ))) := by
  classical
  simp only [cnt_eq_sum]
  rw [Ex_sum]
  refine sum_congr rfl fun u _ => Ex_congr fun B _ => ?_
  by_cases h : u ∈ up (B : Set (Fin n →₀ ℕ)) <;> simp [h]

theorem sum_exp_le {a : ℝ} (ha : 0 < a) (X : ℕ) :
    ∑ y ∈ Icc 1 X, Real.exp (-(a * y)) ≤ min (X : ℝ) (1 / a) := by
  refine le_min ?_ ?_
  · calc ∑ y ∈ Icc 1 X, Real.exp (-(a * y)) ≤ ∑ _y ∈ Icc 1 X, (1 : ℝ) := sum_le_sum fun y _ => by
          rw [Real.exp_le_one_iff]; have : 0 ≤ a * y := by positivity
          linarith
      _ = X := by simp
  · have h : ∀ X : ℕ, ∑ y ∈ Icc 1 X, Real.exp (-(a * y)) + Real.exp (-(a * X)) / a ≤ 1 / a := by
      intro X
      induction X with
      | zero => simp
      | succ X ih =>
        rw [sum_Icc_succ_top (by omega)]
        have h1 : Real.exp (-(a * X)) = Real.exp (-(a * (X + 1 : ℕ))) * Real.exp a := by
          rw [← Real.exp_add]; push_cast; ring_nf
        have h2 := Real.add_one_le_exp a
        have h3 : Real.exp (-(a * (X + 1 : ℕ))) + Real.exp (-(a * (X + 1 : ℕ))) / a ≤
            Real.exp (-(a * X)) / a := by
          rw [h1, le_div_iff₀ ha, add_mul, div_mul_cancel₀ _ ha.ne']
          nlinarith [Real.exp_pos (-(a * (X + 1 : ℕ)))]
        linarith
    have := h X
    have : 0 ≤ Real.exp (-(a * X)) / a := by positivity
    linarith [h X]

/-- The sum over the second exponent. -/
theorem sum_min_le {θ : ℝ} (hθ : 0 < θ) {X : ℕ} (hX : 0 < X) (hθX : θ * X ≤ 1) :
    ∑ x ∈ Icc 1 X, min (X : ℝ) (1 / (θ * x)) ≤ 1 / θ * (2 + max 0 (Real.log (θ * X ^ 2))) := by
  have hX0 : (0 : ℝ) < X := by exact_mod_cast hX
  set m := ⌊1 / (θ * X)⌋₊ with hm
  have hm1 : (m : ℝ) * X ≤ 1 / θ := by
    have h1 : (m : ℝ) ≤ 1 / (θ * X) := Nat.floor_le (by positivity)
    calc (m : ℝ) * X ≤ 1 / (θ * X) * X := by gcongr
      _ = 1 / θ := by field_simp
  have hm2 : 1 / (θ * X) ≤ m + 1 := (Nat.lt_floor_add_one _).le
  have hm3 : 1 ≤ m := Nat.le_floor (by
    rw [Nat.cast_one, le_div_iff₀ (by positivity)]; linarith)
  rcases le_total X m with hXm | hmX
  · calc ∑ x ∈ Icc 1 X, min (X : ℝ) (1 / (θ * x)) ≤ ∑ _x ∈ Icc 1 X, (X : ℝ) :=
          sum_le_sum fun x _ => min_le_left _ _
      _ = X * X := by simp
      _ ≤ m * X := by gcongr
      _ ≤ 1 / θ := hm1
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (by linarith [le_max_left 0 (Real.log (θ * X ^ 2))])
  · have hsplit : ∑ x ∈ Icc 1 X, min (X : ℝ) (1 / (θ * x)) =
        ∑ x ∈ Icc 1 m, min (X : ℝ) (1 / (θ * x)) + ∑ x ∈ Icc (m + 1) X, min (X : ℝ) (1 / (θ * x)) := by
      rw [← sum_union (disjoint_left.mpr fun x h1 h2 => by
        have := (mem_Icc.mp h1).2; have := (mem_Icc.mp h2).1; omega)]
      congr 1
      ext x; simp only [mem_union, mem_Icc]; omega
    have h1 : ∑ x ∈ Icc 1 m, min (X : ℝ) (1 / (θ * x)) ≤ 1 / θ := by
      calc _ ≤ ∑ _x ∈ Icc 1 m, (X : ℝ) := sum_le_sum fun x _ => min_le_left _ _
        _ = m * X := by simp
        _ ≤ _ := hm1
    have hH : ∀ k : ℕ, ((harmonic k : ℚ) : ℝ) = ∑ x ∈ Icc 1 k, 1 / (x : ℝ) := fun k => by
      rw [harmonic_eq_sum_Icc]; push_cast; simp
    have h2 : ∑ x ∈ Icc (m + 1) X, 1 / (x : ℝ) ≤ 1 + Real.log (θ * X ^ 2) := by
      have h3 : ∑ x ∈ Icc (m + 1) X, 1 / (x : ℝ) = (harmonic X : ℝ) - harmonic m := by
        rw [hH, hH, eq_sub_iff_add_eq', ← sum_union (disjoint_left.mpr fun x h1 h2 => by
          have := (mem_Icc.mp h1).2; have := (mem_Icc.mp h2).1; omega)]
        congr 1
        ext x; simp only [mem_union, mem_Icc]; omega
      have h4 := harmonic_le_one_add_log X
      have h5 := log_add_one_le_harmonic m
      have h6 : Real.log (θ * X ^ 2) = Real.log X - Real.log (1 / (θ * X)) := by
        rw [← Real.log_div (by positivity) (by positivity)]
        congr 1; field_simp
      have h7 : Real.log (1 / (θ * X)) ≤ Real.log (m + 1) := Real.log_le_log (by positivity) hm2
      push_cast at h5
      rw [h3, h6]
      linarith
    have h3 : ∑ x ∈ Icc (m + 1) X, min (X : ℝ) (1 / (θ * x)) ≤
        1 / θ * (1 + Real.log (θ * X ^ 2)) := by
      calc _ ≤ ∑ x ∈ Icc (m + 1) X, 1 / θ * (1 / (x : ℝ)) := sum_le_sum fun x _ =>
            (min_le_right _ _).trans (le_of_eq (by rw [one_div_mul_one_div]))
        _ ≤ _ := by rw [← mul_sum]; gcongr
    rw [hsplit]
    calc _ ≤ 1 / θ + 1 / θ * (1 + Real.log (θ * X ^ 2)) := add_le_add h1 h3
      _ = 1 / θ * (2 + Real.log (θ * X ^ 2)) := by ring
      _ ≤ _ := by gcongr; exact le_max_right _ _

/-- The sum over all monomials of degree `d` in three variables. -/
theorem sum_mons_le {p : ℝ} (hp : 0 < p) (d : ℕ) :
    ∑ u ∈ mons 3 d, Real.exp (-(p * ∏ i, ((u i : ℝ) + 1))) ≤
      3 * ∑ x ∈ Icc 1 (d + 1), ∑ y ∈ Icc 1 (d + 1), Real.exp (-(p * d / 3 * x * y)) := by
  have h1 : ∀ i : Fin 3, ∀ s ⊆ (mons 3 d).filter fun u => d ≤ 3 * u i,
      ∑ u ∈ s, Real.exp (-(p * ∏ i, ((u i : ℝ) + 1))) ≤
        ∑ x ∈ Icc 1 (d + 1), ∑ y ∈ Icc 1 (d + 1), Real.exp (-(p * d / 3 * x * y)) := by
    intro i s hs
    obtain ⟨j, hij⟩ : ∃ j, i ≠ j := by clear hs; revert i; decide
    obtain ⟨l, hil, hjl⟩ := exists_third hij
    have hdeg := degree_eq_three hij hil hjl
    have hall : ∀ a : Fin 3, a = i ∨ a = j ∨ a = l := by
      clear hs hdeg; revert i j l; decide
    have hprod : ∀ f : Fin 3 → ℝ, ∏ a, f a = f i * f j * f l :=
      prod_three hij hil hjl
    rw [← sum_product']
    refine (sum_le_sum fun u hu => ?_).trans
      ((sum_image (f := fun q : ℕ × ℕ => Real.exp (-(p * d / 3 * q.1 * q.2)))
        (g := fun u : Fin 3 →₀ ℕ => (u j + 1, u l + 1)) fun u hu v hv huv => ?_).symm.le.trans
        (sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => (Real.exp_pos _).le))
    · have h2 : (d : ℝ) ≤ 3 * u i := by exact_mod_cast (mem_filter.mp (hs hu)).2
      rw [hprod, Real.exp_le_exp, neg_le_neg_iff]
      push_cast
      calc p * d / 3 * (u j + 1) * (u l + 1) ≤ p * (3 * (u i + 1)) / 3 * (u j + 1) * (u l + 1) := by
            gcongr; linarith
        _ = _ := by ring
    · obtain ⟨h2, h3⟩ := Prod.mk.inj huv
      have h4 := mem_mons.mp (mem_filter.mp (hs hu)).1
      have h5 := mem_mons.mp (mem_filter.mp (hs hv)).1
      rw [hdeg] at h4 h5
      ext a
      rcases hall a with rfl | rfl | rfl <;> omega
    · intro q hq
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hq
      have h4 := mem_mons.mp (mem_filter.mp (hs hu)).1
      rw [hdeg] at h4
      simp only [mem_product, mem_Icc]
      omega
  set R := ∑ x ∈ Icc 1 (d + 1), ∑ y ∈ Icc 1 (d + 1), Real.exp (-(p * d / 3 * x * y))
  calc _ ≤ ∑ i : Fin 3, ∑ u ∈ (mons 3 d).filter (fun u => d ≤ 3 * u i),
          Real.exp (-(p * ∏ i, ((u i : ℝ) + 1))) := by
        rw [Finset.sum_comm' (t' := mons 3 d) (s' := fun u => univ.filter fun i => d ≤ 3 * u i)
          (fun i u => by simp [and_comm])]
        refine sum_le_sum fun u hu => ?_
        rw [sum_const, nsmul_eq_mul]
        refine le_mul_of_one_le_left (Real.exp_pos _).le ?_
        have : (univ.filter fun i => d ≤ 3 * u i).Nonempty := by
          refine ⟨lead u, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
          have h4 := mem_mons.mp hu
          rw [degree_three] at h4
          have := le_lead u 0
          have := le_lead u 1
          have := le_lead u 2
          omega
        exact_mod_cast this.card_pos
    _ ≤ ∑ _i : Fin 3, R := sum_le_sum fun i _ => h1 i _ subset_rfl
    _ = 3 * R := by simp

/-- Lemma 8 in terms of `p` only. -/
theorem Ex_cnt_le {p : ℝ} (hp : 0 < p) (hp2 : p ≤ 1 / 2) {d D : ℕ} (hd : 0 < d) (hdD : d ≤ D)
    (hpd : p * d ^ 2 ≤ 1) (hpd3 : 1 ≤ p * d ^ 3) :
    Ex (low 3 D) p (fun B => cnt (B : Set (Fin 3 →₀ ℕ)) d) ≤
      18 / (p * d) * (3 + Real.log (p * d ^ 3)) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  set θ := p * d / 3 with hθ
  have hθ0 : 0 < θ := by positivity
  rw [Ex_cnt]
  calc ∑ u ∈ mons 3 d, Pr (low 3 D) p (fun B => u ∉ up (B : Set (Fin 3 →₀ ℕ)))
      ≤ ∑ u ∈ mons 3 d, 2 * Real.exp (-(p * ∏ i, ((u i : ℝ) + 1))) := sum_le_sum fun u hu =>
        prob_notMem_up_le hp.le hp2 ((mem_mons.mp hu).trans_le hdD)
    _ ≤ 2 * (3 * ∑ x ∈ Icc 1 (d + 1), ∑ y ∈ Icc 1 (d + 1), Real.exp (-(θ * x * y))) := by
        rw [← mul_sum]; gcongr; exact sum_mons_le hp d
    _ ≤ 2 * (3 * ∑ x ∈ Icc 1 (d + 1), min ((d + 1 : ℕ) : ℝ) (1 / (θ * x))) := by
        gcongr with x hx
        have hx0 : (0 : ℝ) < x := by exact_mod_cast (mem_Icc.mp hx).1
        exact sum_exp_le (by positivity) (d + 1)
    _ ≤ 2 * (3 * (1 / θ * (2 + max 0 (Real.log (θ * ((d + 1 : ℕ) : ℝ) ^ 2))))) := by
        gcongr
        refine sum_min_le hθ0 (by omega) ?_
        rw [hθ]; push_cast
        nlinarith
    _ ≤ 2 * (3 * (1 / θ * (2 + (1 + Real.log (p * d ^ 3))))) := by
        have h0 := Real.log_nonneg hpd3
        gcongr
        refine max_le (by linarith) ?_
        have h1 : θ * ((d + 1 : ℕ) : ℝ) ^ 2 ≤ Real.exp 1 * (p * d ^ 3) := by
          have h2 := Real.add_one_le_exp 1
          push_cast
          calc θ * ((d : ℝ) + 1) ^ 2 ≤ θ * (2 * d) ^ 2 := by gcongr; linarith
            _ = 4 / 3 * (p * d ^ 3) := by rw [hθ]; ring
            _ ≤ _ := by gcongr; linarith
        calc _ ≤ Real.log (Real.exp 1 * (p * d ^ 3)) := Real.log_le_log (by positivity) h1
          _ = _ := by rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp]
    _ = _ := by rw [hθ]; field_simp; ring

open MeasureTheory ProbabilityTheory in
/-- The integral over the Bernoulli measure on a finite set as a finite sum. -/
theorem integral_setBernoulli {α : Type*} [DecidableEq α] [Countable α] (U : Finset α)
    (p : unitInterval) (f : Set α → ℝ) :
    ∫ B, f B ∂(setBernoulli (U : Set α) p) = Ex U p fun B => f B := by
  classical
  have hw : ∀ B ∈ U.powerset, 0 ≤ (p : ℝ) ^ #B * (1 - (p : ℝ)) ^ (#U - #B) := fun B _ =>
    mul_nonneg (pow_nonneg p.2.1 _) (pow_nonneg (sub_nonneg.mpr p.2.2) _)
  have h : setBernoulli (U : Set α) p = ∑ B ∈ U.powerset,
      ENNReal.ofReal ((p : ℝ) ^ #B * (1 - (p : ℝ)) ^ (#U - #B)) • Measure.dirac (B : Set α) := by
    ext S hS
    rw [← ENNReal.ofReal_toReal (measure_ne_top (setBernoulli (U : Set α) p) S),
      ← measureReal_def, setBernoulli_real_eq, Pr, Ex, Measure.finsetSum_apply,
      ENNReal.ofReal_sum_of_nonneg fun B hB => mul_nonneg (hw B hB) (by positivity)]
    refine sum_congr rfl fun B hB => ?_
    rw [Measure.smul_apply, Measure.dirac_apply' _ hS, ENNReal.ofReal_mul (hw B hB), smul_eq_mul]
    by_cases hBS : (B : Set α) ∈ S <;> simp [hBS]
  rw [h, integral_finsetSum_measure fun B _ =>
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top, Ex]
  refine sum_congr rfl fun B hB => ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hw B hB), smul_eq_mul]

open ProbabilityTheory in
/-- **Lemma 8.** Let `0 < p ≤ 1/2`, `L = p^(-1/3)`, `L ≤ d ≤ p^(-1/2)` and `d < D`. Then the expected
value of the Hilbert function in degree `d` is at most `54 L^2 (L/d) (1 + log (d/L))`. -/
theorem lemma_8 (K : Type*) [Field K] {p : unitInterval} (hp : 0 < (p : ℝ))
    (hp2 : (p : ℝ) ≤ 1 / 2) {d D : ℕ} (hL : (p : ℝ) ^ (-(1 / 3) : ℝ) ≤ d)
    (hR : (d : ℝ) ≤ (p : ℝ) ^ (-(1 / 2) : ℝ)) (hdD : d < D) :
    ∫ B, (hilb (monIdeal K B) d : ℝ) ∂(setBernoulli (lowMonomials 3 D) p) ≤
      54 * ((p : ℝ) ^ (-(1 / 3) : ℝ)) ^ 2 * ((p : ℝ) ^ (-(1 / 3) : ℝ) / d) *
        (1 + Real.log (d / (p : ℝ) ^ (-(1 / 3) : ℝ))) := by
  set L := (p : ℝ) ^ (-(1 / 3) : ℝ) with hLdef
  have hL0 : 0 < L := Real.rpow_pos_of_pos hp _
  have hd0 : (0 : ℝ) < d := hL0.trans_le hL
  have hL3 : (p : ℝ) * L ^ 3 = 1 := by
    rw [hLdef, ← Real.rpow_natCast, ← Real.rpow_mul hp.le]
    norm_num
    rw [Real.rpow_neg_one, mul_inv_cancel₀ hp.ne']
  have hR2 : (p : ℝ) * d ^ 2 ≤ 1 := by
    have h1 : (d : ℝ) ^ 2 ≤ ((p : ℝ) ^ (-(1 / 2) : ℝ)) ^ 2 := by gcongr
    have h2 : (p : ℝ) * ((p : ℝ) ^ (-(1 / 2) : ℝ)) ^ 2 = 1 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hp.le]
      norm_num
      rw [Real.rpow_neg_one, mul_inv_cancel₀ hp.ne']
    calc (p : ℝ) * d ^ 2 ≤ p * ((p : ℝ) ^ (-(1 / 2) : ℝ)) ^ 2 := by gcongr
      _ = 1 := h2
  have h3 : (p : ℝ) * d ^ 3 = (d / L) ^ 3 := by
    rw [div_pow, eq_div_iff (by positivity)]
    calc (p : ℝ) * d ^ 3 * L ^ 3 = (p * L ^ 3) * d ^ 3 := by ring
      _ = _ := by rw [hL3, one_mul]
  have h4 : 1 ≤ (d : ℝ) / L := (one_le_div hL0).mpr hL
  rw [← Set.Finite.coe_toFinset (finite_lowMonomials 3 D), integral_setBernoulli]
  simp only [hilb_monIdeal]
  refine (Ex_cnt_le hp hp2 (by exact_mod_cast hd0) hdD.le hR2 ?_).trans (le_of_eq ?_)
  · rw [h3]; exact one_le_pow₀ h4
  · have h5 : 1 / (p : ℝ) = L ^ 3 := by rw [div_eq_iff hp.ne', mul_comm, hL3]
    rw [h3, Real.log_pow, ← div_div, show 18 / (p : ℝ) = 18 * L ^ 3 by rw [← h5]; ring]
    push_cast; ring

end RandomMonomialLefschetz
