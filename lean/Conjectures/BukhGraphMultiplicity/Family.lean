import Conjectures.BukhGraphMultiplicity.Cosine
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.ComputeDegree

/-!
# Numbers `2 cos (2π / Q)` without interlacing polynomials
-/

namespace BukhGraphMultiplicity

open Finset Polynomial

/-- An interlacing polynomial gives integral weights. -/
theorem Conj.exists_weights {μ : ℝ} {e : ℕ} {r : Fin (e + 1) → ℝ} (h : Conj μ e r) {g : ℤ[X]}
    (hg : g ∈ Interlacers μ) : (Weights r).Nonempty := by
  obtain ⟨hgm, hgd, hroot⟩ := hg
  have hgd' : g.natDegree = e := by have := h.deg_eq; omega
  have hx : ∀ l : Fin e, ∃ x, r l.castSucc < x ∧ x < r l.succ ∧ aeval x g = 0 := fun l => by
    refine hroot _ _ (h.mono (Fin.castSucc_lt_succ)) ((h.iff _).2 ⟨_, rfl⟩)
      ((h.iff _).2 ⟨_, rfl⟩) fun c hc1 hc2 hc => ?_
    obtain ⟨j, rfl⟩ := (h.iff c).1 hc
    have h1 := h.mono.lt_iff_lt.1 hc1
    have h2 := h.mono.lt_iff_lt.1 hc2
    rw [Fin.lt_def] at h1 h2
    simp at h1 h2
    omega
  choose x hx1 hx2 hx0 using hx
  have hxm : StrictMono x := fun a b hab => by
    refine (hx2 a).trans_le (le_trans (h.mono.monotone ?_) (hx1 b).le)
    rw [Fin.le_def]; rw [Fin.lt_def] at hab; simpa using hab
  have hprod : g.map (Int.castRingHom ℝ) = ∏ l, (X - C (x l)) := by
    refine eq_of_monic_of_dvd_of_natDegree_le (monic_prod_of_monic _ _ fun j _ => monic_X_sub_C _)
      (hgm.map _) (Finset.prod_dvd_of_coprime
        (fun i _ j _ hij => pairwise_coprime_X_sub_C hxm.injective hij) fun j _ => ?_) ?_
    · rw [dvd_iff_isRoot, IsRoot, eval_map, ← algebraMap_int_eq, ← aeval_def]
      exact hx0 j
    · rw [natDegree_prod_of_monic _ _ fun j _ => monic_X_sub_C _, hgm.natDegree_map, hgd']
      simp
  have hev : ∀ y : ℝ, aeval y g = ∏ l, (y - x l) := fun y => by
    rw [aeval_def, algebraMap_int_eq, ← eval_map, hprod, eval_prod]; simp
  have hden : ∀ j, ∏ i ∈ univ.erase j, (r j - r i) = ∏ l, (r j - r (j.succAbove l)) := fun j => by
    have : univ.erase j = univ.map (Fin.succAboveEmb j) := by
      ext i
      simp only [mem_erase, mem_univ, and_true, mem_map, true_and, Fin.coe_succAboveEmb]
      exact Fin.exists_succAbove_eq_iff.symm
    rw [this, Finset.prod_map]; rfl
  have hpos : ∀ j, 0 < aeval (r j) g / ∏ i ∈ univ.erase j, (r j - r i) := fun j => by
    rw [hev, hden, ← Finset.prod_div_distrib]
    refine Finset.prod_pos fun l _ => ?_
    rcases lt_or_ge l.castSucc j with hl | hl
    · rw [Fin.succAbove_of_castSucc_lt _ _ hl]
      refine div_pos (sub_pos.2 ((hx2 l).trans_le (h.mono.monotone ?_))) (sub_pos.2 (h.mono hl))
      rw [Fin.lt_def] at hl; rw [Fin.le_def]; simpa using hl
    · rw [Fin.succAbove_of_le_castSucc _ _ hl]
      refine div_pos_of_neg_of_neg (sub_neg.2 ((h.mono.monotone hl).trans_lt (hx1 l)))
        (sub_neg.2 (h.mono (lt_of_le_of_lt hl Fin.castSucc_lt_succ)))
  -- moments through Lagrange interpolation
  have hlag : ∀ P : ℤ[X], ((P %ₘ minpoly ℤ μ).coeff e : ℝ) =
      ∑ j, aeval (r j) P / ∏ i ∈ univ.erase j, (r j - r i) := fun P => by
    have hdeg : ((P %ₘ minpoly ℤ μ).map (Int.castRingHom ℝ)).degree < #(univ : Finset (Fin (e + 1))) := by
      refine lt_of_le_of_lt degree_map_le ((degree_modByMonic_lt _ h.roots.monic).trans_le ?_)
      rw [degree_eq_natDegree h.roots.monic.ne_zero, h.roots.natDegree]; simp
    have h1 := Lagrange.coeff_eq_sum (s := univ) (v := r) h.mono.injective.injOn hdeg
    rw [Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel, coeff_map] at h1
    simp only [eq_intCast] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [eval_map, ← algebraMap_int_eq, ← aeval_def, aeval_modByMonic_eq_self_of_root (h.roots.root j)]
  refine ⟨fun j => aeval (r j) g / ∏ i ∈ univ.erase j, (r j - r i), fun j => (hpos j).le, ?_, ?_⟩
  · rw [← hlag, (modByMonic_eq_self_iff h.roots.monic).2 ?_]
    · rw [← hgd', hgm.coeff_natDegree, Int.cast_one]
    · rw [degree_eq_natDegree h.roots.monic.ne_zero, h.roots.natDegree,
        degree_eq_natDegree hgm.ne_zero, hgd']
      exact_mod_cast Nat.lt_succ_self e
  · intro k _
    refine ⟨(((g * X ^ k) %ₘ minpoly ℤ μ).coeff e), ?_⟩
    rw [hlag]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_pow, aeval_X]; ring

/-- There are no interlacing polynomials for `2 cos (2π / Q)` if `Q` has two distinct odd prime
factors, one of them at least `7`. -/
theorem interlacers_cosNum_eq_empty {Q p q : ℕ} (hQ : 0 < Q) (hp : p.Prime) (hq : q.Prime)
    (hp2 : p ≠ 2) (hq7 : 7 ≤ q) (hpq : p ≠ q) (hpQ : p ∣ Q) (hqQ : q ∣ Q) :
    Interlacers (cosNum Q) = ∅ := by
  obtain ⟨e, r, hr⟩ := (totallyRealInt_cosNum hQ).exists_conj
  rw [Set.eq_empty_iff_forall_notMem]
  intro g hg
  have := hr.exists_weights hg
  rw [weights_eq_empty hQ hp hq hp2 hq7 hpq hpQ hqQ hr] at this
  exact Set.not_nonempty_empty this

/-- **The family of Yatsyna.** If `Q > 20` is square-free, neither prime nor twice a prime, and
`Q ≠ 30`, there are no interlacing polynomials for `2 cos (2π / Q)`. -/
theorem interlacers_cosNum_of_squarefree {Q : ℕ} (hsq : Squarefree Q) (h20 : 20 < Q)
    (hprime : ¬ Q.Prime) (htwice : ∀ p : ℕ, p.Prime → Q ≠ 2 * p) (h30 : Q ≠ 30) :
    Interlacers (cosNum Q) = ∅ := by
  have hQ0 : Q ≠ 0 := by omega
  obtain ⟨q, hq, hq7, hqQ⟩ : ∃ q : ℕ, q.Prime ∧ 7 ≤ q ∧ q ∣ Q := by
    by_contra hcon
    push Not at hcon
    have h1 : Q.primeFactors ⊆ {2, 3, 5} := fun q hq => by
      have hqp := Nat.prime_of_mem_primeFactors hq
      have h2 : q < 7 := by
        by_contra h3
        exact hcon q hqp (by omega) (Nat.dvd_of_mem_primeFactors hq)
      interval_cases q <;> first | decide | (exfalso; revert hqp; norm_num)
    have h2 : Q ∣ 30 := by
      rw [← Nat.prod_primeFactors_of_squarefree hsq]
      have := Finset.prod_dvd_prod_of_subset _ _ (fun p : ℕ => p) h1
      simpa using this
    obtain ⟨k, hk⟩ := h2
    have : k = 0 ∨ k = 1 ∨ 2 ≤ k := by omega
    rcases this with rfl | rfl | h3
    · omega
    · omega
    · nlinarith
  obtain ⟨m, rfl⟩ := hqQ
  have hqm : ¬ q ∣ m := fun ⟨k, hk⟩ => by
    have := hsq q ⟨k, by rw [hk]; ring⟩
    exact hq.one_lt.ne' (Nat.isUnit_iff.1 this)
  rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd m with ⟨k, hk⟩ | ⟨p, hp, hpm, hodd⟩
  · exfalso
    have hk2 : k < 2 := by
      by_contra h2
      obtain ⟨t, rfl⟩ : ∃ t, k = 2 + t := ⟨k - 2, by omega⟩
      have := hsq 2 ⟨q * 2 ^ t, by rw [hk, pow_add]; ring⟩
      norm_num at this
    interval_cases k
    · rw [hk, pow_zero, mul_one] at hprime; exact hprime hq
    · exact htwice q hq (by rw [hk]; ring)
  · refine interlacers_cosNum_eq_empty (by omega) hp hq ?_ hq7 ?_ (hpm.mul_left q) (dvd_mul_right q m)
    · rintro rfl; exact absurd hodd (by decide)
    · rintro rfl; exact hqm hpm

/-- The deficit of `2 cos (2π / Q)` for the preceding `Q`. -/
theorem deficit_cosNum_isTheta {Q : ℕ} (hsq : Squarefree Q) (h20 : 20 < Q)
    (hprime : ¬ Q.Prime) (htwice : ∀ p : ℕ, p.Prime → Q ≠ 2 * p) (h30 : Q ≠ 30) :
    deficit (cosNum Q) =Θ[Filter.atTop] fun n : ℕ => (n : ℝ) / Real.log n :=
  deficit_isTheta_log_of_empty (totallyRealInt_cosNum (by omega))
    (interlacers_cosNum_of_squarefree hsq h20 hprime htwice h30)

/-- The degree of `2 cos (2π / Q)` is at least `φ(Q) / 2`. -/
theorem totient_le_two_mul_deg {Q : ℕ} (hQ : 0 < Q) : Q.totient ≤ 2 * deg (cosNum Q) := by
  set ζ := Complex.exp (2 * Real.pi * Complex.I / Q) with hζdef
  have hζ : IsPrimitiveRoot ζ Q := Complex.isPrimitiveRoot_exp Q hQ.ne'
  have hζ0 : ζ ≠ 0 := Complex.exp_ne_zero _
  set m := minpoly ℚ (cosNum Q) with hm
  have hmon : m.Monic := minpoly.monic (totallyRealInt_cosNum hQ).isIntegral_rat
  set d := m.natDegree with hd
  let R : ℚ[X] := ∑ k ∈ range (d + 1), C (m.coeff k) * ((X ^ 2 + 1) ^ k * X ^ (d - k))
  have hR0 : R.eval 0 = 1 := by
    simp only [R, eval_finsetSum]
    rw [Finset.sum_eq_single_of_mem d (by simp)]
    · simp [hd, hmon.coeff_natDegree]
    · intro k hk hkd
      have := mem_range.1 hk
      simp [zero_pow (show d - k ≠ 0 by omega)]
  have hRdeg : R.natDegree ≤ 2 * d := by
    refine natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
    have := mem_range.1 hk
    refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)
    have h1 : ((X ^ 2 + 1 : ℚ[X]) ^ k).natDegree ≤ k * 2 :=
      natDegree_pow_le.trans (Nat.mul_le_mul_left k (by compute_degree))
    rw [natDegree_X_pow]
    omega
  have hRζ : aeval ζ R = 0 := by
    have h1 : aeval ((cosNum Q : ℝ) : ℂ) m = 0 := by
      have h3 : ((cosNum Q : ℝ) : ℂ) = algebraMap ℝ ℂ (cosNum Q) := rfl
      rw [h3, aeval_algebraMap_apply, minpoly.aeval, map_zero]
    rw [aeval_eq_sum_range, cosNum_cast, ← hζdef] at h1
    have h2 : aeval ζ R = ζ ^ d * ∑ k ∈ range (d + 1), m.coeff k • (ζ + ζ⁻¹) ^ k := by
      simp only [R, map_sum, map_mul, map_pow, map_add, map_one, aeval_X, aeval_C, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkd : k + (d - k) = d := by have := mem_range.1 hk; omega
      have h4 : ζ ^ 2 + 1 = ζ * (ζ + ζ⁻¹) := by field_simp
      have h6 : ζ ^ d = ζ ^ k * ζ ^ (d - k) := by rw [← pow_add, hkd]
      rw [h4, mul_pow, Algebra.smul_def, h6]
      ring
    rw [h2, h1, mul_zero]
  have h5 := natDegree_le_of_dvd (minpoly.dvd ℚ ζ hRζ) fun h => by
    rw [h, eval_zero] at hR0; exact zero_ne_one hR0
  rw [← cyclotomic_eq_minpoly_rat hζ hQ, natDegree_cyclotomic] at h5
  exact h5.trans hRdeg

/-- The minimal polynomial of `2 cos (2π / 21)`. -/
theorem minpoly_cosNum_21 : minpoly ℚ (cosNum 21) =
    X ^ 6 - X ^ 5 - 6 * X ^ 4 + 6 * X ^ 3 + 8 * X ^ 2 - 8 * X + 1 := by
  set P : ℚ[X] := X ^ 6 - X ^ 5 - 6 * X ^ 4 + 6 * X ^ 3 + 8 * X ^ 2 - 8 * X + 1 with hP
  have hdeg : P.natDegree = 6 := by rw [hP]; compute_degree!
  have hmon : P.Monic := by rw [hP]; monicity!
  set ζ := Complex.exp (2 * Real.pi * Complex.I / (21 : ℕ)) with hζdef
  have hζ : IsPrimitiveRoot ζ 21 := Complex.isPrimitiveRoot_exp 21 (by norm_num)
  have hζ0 : ζ ≠ 0 := Complex.exp_ne_zero _
  have hcyc : ζ ^ 12 - ζ ^ 11 + ζ ^ 9 - ζ ^ 8 + ζ ^ 6 - ζ ^ 4 + ζ ^ 3 - ζ + 1 = 0 := by
    have h1 : ζ ^ 7 - 1 ≠ 0 := sub_ne_zero.2 (hζ.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num))
    have h2 : ζ ^ 2 + ζ + 1 ≠ 0 := fun h => by
      refine hζ.pow_ne_one_of_pos_of_lt (l := 3) (by norm_num) (by norm_num) ?_
      linear_combination (ζ - 1) * h
    refine (mul_eq_zero.1 ?_).resolve_left (mul_ne_zero h1 h2)
    linear_combination hζ.pow_eq_one
  have hroot : aeval (cosNum 21) P = 0 := by
    refine Complex.ofReal_injective ?_
    have h3 : (algebraMap ℝ ℂ) (aeval (cosNum 21) P) = aeval ((cosNum 21 : ℝ) : ℂ) P :=
      (aeval_algebraMap_apply ℂ (cosNum 21) P).symm
    change (algebraMap ℝ ℂ) (aeval (cosNum 21) P) = _
    rw [h3, cosNum_cast, ← hζdef, Complex.ofReal_zero, hP]
    simp only [map_add, map_sub, map_mul, map_pow, aeval_X, map_one, map_ofNat]
    refine (mul_eq_zero.1 (?_ : ζ ^ 6 * _ = 0)).resolve_left (pow_ne_zero 6 hζ0)
    rw [← hcyc]
    field_simp
    ring
  have hle := totient_le_two_mul_deg (Q := 21) (by norm_num)
  have htot : Nat.totient 21 = 12 := by decide
  refine (eq_of_monic_of_dvd_of_natDegree_le
    (minpoly.monic (totallyRealInt_cosNum (by norm_num)).isIntegral_rat) hmon
    (minpoly.dvd ℚ _ hroot) ?_).symm
  rw [hdeg]
  unfold deg at hle
  omega

theorem deg_cosNum_21 : deg (cosNum 21) = 6 := by
  rw [deg, minpoly_cosNum_21]; compute_degree!

/-- **The example.** `E_s(n, 2 cos (2π / 21)) = n / 6 - Θ(n / log n)`. -/
theorem Es_cos_21 : (fun n : ℕ => (n : ℝ) / 6 - Es n (2 * Real.cos (2 * Real.pi / 21)))
    =Θ[Filter.atTop] fun n : ℕ => (n : ℝ) / Real.log n := by
  have h := deficit_isTheta_log_of_empty (totallyRealInt_cosNum (Q := 21) (by norm_num))
    (interlacers_cosNum_eq_empty (p := 3) (q := 7) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num))
  have h1 : deficit (cosNum 21) =
      fun n : ℕ => (n : ℝ) / 6 - Es n (2 * Real.cos (2 * Real.pi / 21)) := by
    funext n
    rw [deficit, deg_cosNum_21, cosNum]; norm_num
  rwa [h1] at h

end BukhGraphMultiplicity
