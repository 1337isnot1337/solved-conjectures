import Conjectures.Erdos1194PerfectDifferences.Endpoints

/-!
# Erdős #1194: separation of the primary endpoints

* Two labels of the same level whose stored test squares agree for the letters `0` and `1`
  are equal (tag coordinate and pairwise coprime projection moduli).
* Consequently two endpoints of different rows of one level differ by more than
  `p^{k + 10M}` (`cross_big_pt`).
-/

set_option linter.unusedSectionVars false

open Finset Polynomial

namespace Erdos1194PerfectDifferences

/-! ## Polynomial facts -/

section Poly

variable {K : Type*} [Field K]

/-- Joint injectivity of two projections with distinct roots. -/
theorem eq_zero_of_two_mod {P : K[X]} {a b : K} (hab : a ≠ b) {r s : ℕ}
    (hdeg : P.degree < (r + s : ℕ)) (h1 : P %ₘ (X - C a) ^ r = 0)
    (h2 : P %ₘ (X - C b) ^ s = 0) : P = 0 := by
  have m1 : ((X - C a) ^ r).Monic := (monic_X_sub_C a).pow r
  have m2 : ((X - C b) ^ s).Monic := (monic_X_sub_C b).pow s
  have d1 := (modByMonic_eq_zero_iff_dvd m1).mp h1
  have d2 := (modByMonic_eq_zero_iff_dvd m2).mp h2
  have hc : IsCoprime ((X - C a) ^ r) ((X - C b) ^ s) :=
    IsCoprime.pow (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hab).isUnit)
  have d := hc.mul_dvd d1 d2
  by_contra hP
  have hle := degree_le_of_dvd d hP
  rw [degree_mul, degree_pow, degree_pow, degree_X_sub_C, degree_X_sub_C] at hle
  have : r • (1 : WithBot ℕ) + s • (1 : WithBot ℕ) = ((r + s : ℕ) : WithBot ℕ) := by
    simp only [nsmul_eq_mul, mul_one]; push_cast; ring
  rw [this] at hle
  exact absurd (lt_of_le_of_lt hle hdeg) (lt_irrefl _)

theorem modByMonic_eq_of_coeff {P Q G : K[X]} (hG : G.Monic)
    (h : ∀ j : ℕ, j < G.natDegree → (P %ₘ G).coeff j = (Q %ₘ G).coeff j) :
    P %ₘ G = Q %ₘ G := by
  ext j
  by_cases hj : j < G.natDegree
  · exact h j hj
  · push Not at hj
    have hd : ∀ R : K[X], (R %ₘ G).coeff j = 0 := by
      intro R
      apply coeff_eq_zero_of_degree_lt
      refine lt_of_lt_of_le (degree_modByMonic_lt R hG) ?_
      rw [degree_eq_natDegree hG.ne_zero]
      exact_mod_cast hj
    rw [hd, hd]

end Poly

/-! ## Field facts for the tests -/

section Tests

variable {q : ℕ} [hqp : Fact q.Prime]

theorem two_ne_zero_of_odd (hodd : q % 2 = 1) : (2 : ZMod q) ≠ 0 := by
  intro h
  have : ((2 : ℕ) : ZMod q) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at this
  have := Nat.le_of_dvd (by norm_num) this
  have := hqp.out.two_le
  have : q = 2 := by omega
  omega

theorem one_ne_neg_one_of_odd (hodd : q % 2 = 1) : (1 : ZMod q) ≠ -1 := by
  intro h
  apply two_ne_zero_of_odd hodd
  calc (2 : ZMod q) = 1 + 1 := by norm_num
    _ = 1 + -1 := by rw [← h]
    _ = 0 := by ring

set_option linter.unusedTactic false in
theorem cL_ne {i i' : ℕ} (hodd : q % 2 = 1) (h : i % 3 ≠ i' % 3) : cL q i ≠ cL q i' := by
  have h10 : (1 : ZMod q) ≠ 0 := one_ne_zero
  have hm : (-1 : ZMod q) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have h1m := one_ne_neg_one_of_odd hodd
  have hi : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
  have hi' : i' % 3 = 0 ∨ i' % 3 = 1 ∨ i' % 3 = 2 := by omega
  unfold cL
  rcases hi with a | a | a <;> rcases hi' with b | b | b <;>
    simp only [a, b, ite_true, ite_false, ne_eq,
      show (2 : ℕ) ≠ 0 by norm_num, show (2 : ℕ) ≠ 1 by norm_num,
      show (1 : ℕ) ≠ 0 by norm_num, show (0 : ℕ) ≠ 1 by norm_num, zero_ne_one] at h ⊢ <;>
    first | omega | exact h10.symm | exact h10 | exact hm.symm | exact hm | exact h1m | exact h1m.symm

theorem tR_lt_tM (i : ℕ) : tR i + 1 < tM i := by unfold tM tH; omega

theorem Gp_monic (i : ℕ) : (Gp q i).Monic := (monic_X_sub_C _).pow _

theorem Gp_natDegree (i : ℕ) : (Gp q i).natDegree = tR i := by
  unfold Gp; rw [natDegree_pow, natDegree_X_sub_C, mul_one]

/-- Equal squares with tag coordinate `1` are equal. -/
theorem eq_of_sq_eq (hodd : q % 2 = 1) (i : ℕ) {s s' : Fld q i} (h : s ^ 2 = s' ^ 2)
    (hc : (bas q i).equivFun s ⟨tR i, by have := tR_lt_tM i; omega⟩ = 1)
    (hc' : (bas q i).equivFun s' ⟨tR i, by have := tR_lt_tM i; omega⟩ = 1) : s = s' := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h1 | h1
  · exact h1
  · exfalso
    rw [h1, map_neg, Pi.neg_apply, hc'] at hc
    exact one_ne_neg_one_of_odd hodd hc.symm

theorem vin_tag (i k : ℕ) (y : ℕ → ZMod q) (P : (ZMod q)[X]) :
    (vinP q i P + vinS q i k y) ⟨tR i, by have := tR_lt_tM i; omega⟩ = 1 := by
  simp [vinP, vinS]

/-- Equal stored squares give equal projections. -/
theorem proj_eq_of_crd_eq (hodd : q % 2 = 1) (i k : ℕ) (y : ℕ → ZMod q) {P P' : (ZMod q)[X]}
    (h : crd q i k y P = crd q i k y P') : proj q i P = proj q i P' := by
  have h1 : sv q i k y P ^ 2 = sv q i k y P' ^ 2 := (bas q i).equivFun.injective h
  have h2 : sv q i k y P = sv q i k y P' := by
    refine eq_of_sq_eq hodd i h1 ?_ ?_ <;>
    · unfold sv; rw [LinearEquiv.apply_symm_apply]; exact vin_tag i k y _
  have h3 : vinP q i P + vinS q i k y = vinP q i P' + vinS q i k y :=
    (bas q i).equivFun.symm.injective h2
  have h4 : vinP q i P = vinP q i P' := add_right_cancel h3
  refine modByMonic_eq_of_coeff (Gp_monic i) fun j hj => ?_
  rw [Gp_natDegree] at hj
  have := congrFun h4 ⟨j, by have := tR_lt_tM i; omega⟩
  simpa [vinP, hj, proj] using this

end Tests

/-! ## Labels are determined by their stored squares -/

section Labels

variable {q : ℕ} [hqp : Fact q.Prime] (hq : 2 ^ Gq ≤ q)
include hq

/-- Two labels of level `k` whose stored squares agree for letters `0` and `1` are equal. -/
theorem lab_eq_of_crd {k : ℕ} (hk : k0s ≤ k) {n n' : ℕ} (hn : n ∈ Lab q k) (hn' : n' ∈ Lab q k)
    (y0 y1 : ℕ → ZMod q)
    (h0 : crd q (act k 0) k y0 (lp q n) = crd q (act k 0) k y0 (lp q n'))
    (h1 : crd q (act k 1) k y1 (lp q n) = crd q (act k 1) k y1 (lp q n')) : n = n' := by
  have hodd := q_odd hq
  have e0 := proj_eq_of_crd_eq hodd _ _ _ h0
  have e1 := proj_eq_of_crd_eq hodd _ _ _ h1
  have m0 := act_mod hk (show 0 < 3 by norm_num)
  have m1 := act_mod hk (show 1 < 3 by norm_num)
  have hc0 : cL q (act k 0) = 0 := by unfold cL; simp [m0]
  have hc1 : cL q (act k 1) = 1 := by unfold cL; simp [m1]
  have hdeg : (lp q n - lp q n').degree < ((tR (act k 0) + tR (act k 1) : ℕ) : WithBot ℕ) := by
    have a := degree_lp_lt hq hn
    have b := degree_lp_lt hq hn'
    have c := kap_le_two_tR_C hk
    have d := act_tR_C_le hk
    refine lt_of_le_of_lt (degree_sub_le _ _) (max_lt ?_ ?_)
    · exact lt_of_lt_of_le a (by exact_mod_cast (show kap k ≤ _ by omega))
    · exact lt_of_lt_of_le b (by exact_mod_cast (show kap k ≤ _ by omega))
  have hz : lp q n - lp q n' = 0 := by
    refine eq_zero_of_two_mod (a := 0) (b := 1) zero_ne_one hdeg ?_ ?_
    · have := e0; unfold proj Gp at this; rw [hc0] at this
      rw [sub_modByMonic, this, sub_self]
    · have := e1; unfold proj Gp at this; rw [hc1] at this
      rw [sub_modByMonic, this, sub_self]
  have := poly_injective (three_le_q hq) hodd (sub_eq_zero.mp hz)
  exact_mod_cast this

/-- Distinct labels of level `k` have a test slot in the window where their digits differ. -/
theorem exists_dig_ne {k : ℕ} (hk : k0s ≤ k) (ω : Om q k) {n n' : ℕ} (hn : n ∈ Lab q k)
    (hn' : n' ∈ Lab q k) (hne : n ≠ n') :
    ∃ i, bnd k ≤ i ∧ i < Hc k ∧ dig q ω n i ≠ dig q ω n' i := by
  by_contra hall
  push Not at hall
  have key : ∀ L, L < 3 →
      crd q (act k L) k (shift q ω L) (lp q n) = crd q (act k L) k (shift q ω L) (lp q n') := by
    intro L hL
    funext ⟨o, ho⟩
    have hw := act_window hk hL
    have hS : o < tS (act k L) := by unfold tS; omega
    have hm := mem_window.mp (show lo k ≤ tA (act k L) + o ∧ tA (act k L) + o < hi k by
      omega)
    have := hall _ hm.1 hm.2
    rw [dig_test hk hL ω n o hS, dig_test hk hL ω n' o hS] at this
    unfold testDig at this
    simp only [ho, ↓reduceDIte] at this
    exact ZMod.val_injective _ this
  exact hne (lab_eq_of_crd hq hk hn hn' _ _ (key 0 (by norm_num)) (key 1 (by norm_num)))

/-- `cross_big` for the primary endpoints of one level. -/
theorem cross_big_pt {k : ℕ} (hk : k0s ≤ k) (ω : Om q k) {n n' : ℕ} (hn : n ∈ Lab q k)
    (hn' : n' ∈ Lab q k) (hne : n ≠ n') {σ σ' : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (hσ' : σ' = 1 ∨ σ' = -1) :
    ((9 * q : ℕ) : ℤ) ^ (k + 10 * 20000) < |pt q ω n σ - pt q ω n' σ'| := by
  obtain ⟨i0, hi1, hi2, hne'⟩ := exists_dig_ne hq hk ω hn hn' hne
  by_contra hle
  push Not at hle
  set p : ℤ := ((9 * q : ℕ) : ℤ)
  have hp9 : (9 : ℤ) ≤ p := by
    have := q_pos hq
    show ((9 : ℕ) : ℤ) ≤ ((9 * q : ℕ) : ℤ)
    exact_mod_cast (show 9 ≤ 9 * q by omega)
  set Lw := lowPart (q : ℤ) (kap k) σ (tdig q n)
  set Lw' := lowPart (q : ℤ) (kap k) σ' (tdig q n')
  have hL := lowPart_lt hq hn hσ
  have hL' := lowPart_lt hq hn' hσ'
  set e : ℕ → ℤ := fun i => (dig q ω n i : ℤ) - (dig q ω n' i : ℤ)
  have he : ∀ i, 4 * |e i| ≤ p - 1 := by
    intro i
    have a := dig_lt hq ω n i
    have b := dig_lt hq ω n' i
    have a' : ((8 * dig q ω n i : ℕ) : ℤ) < ((9 * q : ℕ) : ℤ) := by exact_mod_cast a
    have b' : ((8 * dig q ω n' i : ℕ) : ℤ) < ((9 * q : ℕ) : ℤ) := by exact_mod_cast b
    have hb : -p < 8 * e i ∧ 8 * e i < p := by
      simp only [e, p]; push_cast at a' b' ⊢; constructor <;> omega
    have h8 : |8 * e i| < p := abs_lt.mpr hb
    rw [abs_mul] at h8
    norm_num at h8
    linarith
  set Λ : ℤ := (pt q ω n σ - pt q ω n' σ') - (Lw - Lw')
  have hsum : ∑ i ∈ range (Hc k), e i * p ^ i = Λ := by
    simp only [Λ, pt, endpoint, e, Lw, Lw', sub_mul, sum_sub_distrib, p]
    ring
  have hpk : (0 : ℤ) ≤ p ^ k := by positivity
  have hΛ : 2 * |Λ| < p ^ (k + 10 * 20000 + 1) := by
    have h1 : |Λ| ≤ |pt q ω n σ - pt q ω n' σ'| + (|Lw| + |Lw'|) := by
      have := abs_sub (pt q ω n σ - pt q ω n' σ') (Lw - Lw')
      have := abs_sub Lw Lw'
      simp only [Λ]; linarith
    have h2 : p ^ (k + 1) ≤ p ^ (k + 10 * 20000) := pow_le_pow_right₀ (by linarith) (by omega)
    have h2' : p ^ (k + 1) = p ^ k * p := pow_succ _ _
    have hLp : |Lw| < 2 * p ^ k := hL
    have hLp' : |Lw'| < 2 * p ^ k := hL'
    have h3 : p ^ (k + 10 * 20000 + 1) = p ^ (k + 10 * 20000) * p := pow_succ _ _
    have hX : (0 : ℤ) ≤ p ^ (k + 10 * 20000) := by positivity
    have e1 : 9 * p ^ k ≤ p ^ k * p := by nlinarith
    have e2 : 9 * p ^ (k + 10 * 20000) ≤ p ^ (k + 10 * 20000) * p := by nlinarith
    linarith
  have hv := digits_vanish_of_sum_eq p (by linarith) e he Λ _ hΛ (Hc k) hsum i0
    (by unfold bnd at hi1; have := B0_le_of_k0s hk; unfold B0 at this; omega) hi2
  apply hne'
  have : (dig q ω n i0 : ℤ) = dig q ω n' i0 := by simp only [e] at hv; linarith
  exact_mod_cast this

end Labels

end Erdos1194PerfectDifferences
