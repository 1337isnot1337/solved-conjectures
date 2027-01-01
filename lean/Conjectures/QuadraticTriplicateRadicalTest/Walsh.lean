import Conjectures.QuadraticTriplicateRadicalTest.Ext

/-!
# The Walsh-inversion count

For a nonzero `p ∈ W`, at least `Q/2 - q` nonzero inputs `y` have `p ∉ B(y, V)`
(`results/quadratic-triplicate-functions/RADICALS.md`, section "Ruling out the correction").
Here `Q = 4^m` and `q = 2^m`. The count is exact: twice the number of masks `a` with
`a(p) = 1`, weighted by the number of nonzero points of their radicals, is
`Q - (1 - 3·1_T(p)) (-2)^m`.
-/

set_option linter.unusedSectionVars false

namespace QuadraticTriplicateRadicalTest

open Finset Conjectures.QuadraticTriplicate

variable {V W : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]
  [AddCommGroup W] [Module (ZMod 2) W] [Fintype W] [DecidableEq W]

namespace RadTest

variable {F : V → W} {m : ℕ} (hF : Triplicate F m)
include hF

/-- For `y ≠ 0`, the kernel of `B(y, ·)` is `{0, y}`. -/
lemma card_ker_B {y : V} (hy : y ≠ 0) : (univ.filter fun d => hF.B y d = 0).card = 2 := by
  have : (univ.filter fun d => hF.B y d = 0) = {0, y} := by
    ext d
    rw [mem_filter]
    simp only [mem_univ, true_and, Triplicate.B_apply, mem_insert, mem_singleton]
    constructor
    · intro h; exact hF.apn hy h
    · rintro (rfl | rfl)
      · exact hF.polar_zero_right _
      · exact hF.polar_self _
  rw [this, card_pair (Ne.symm hy)]

/-- For `y ≠ 0`, exactly two masks kill `B(y, V)`. -/
lemma card_ann_B {y : V} (hy : y ≠ 0) :
    (univ.filter fun a : W →+ ZMod 2 => ∀ d, a (hF.B y d) = 0).card = 2 := by
  have h := card_ann (hF.B y)
  rw [card_ker_B hF hy, hF.cardV, hF.cardW] at h
  have : 0 < 4 ^ m := by positivity
  have h2 : (univ.filter fun a : W →+ ZMod 2 => ∀ d, a (hF.B y d) = 0).card * 4 ^ m = 2 * 4 ^ m := by
    rw [h, mul_comm]
  exact Nat.eq_of_mul_eq_mul_right this h2

/-- The Walsh-inversion count. -/
theorem walsh_count {P : W} (hP : P ≠ 0) :
    (4 : ℤ) ^ m ≤ 2 * 2 ^ m
      + 2 * ((univ.filter fun y : V => y ≠ 0 ∧ ∀ v, polar F y v ≠ P).card : ℤ) := by
  classical
  set N := (univ.filter fun y : V => y ≠ 0 ∧ ∀ v, polar F y v ≠ P).card with hN
  set A := univ.filter fun a : W →+ ZMod 2 => a P = 1 with hA
  set τ : ℤ := (-2) ^ m with hτ
  have hAne : ∀ a ∈ A, a ≠ 0 := by
    intro a ha h
    rw [hA, mem_filter, h, AddMonoidHom.zero_apply] at ha
    exact zero_ne_one ha.2
  have h0rad : ∀ a, (0 : V) ∈ rad F a := by
    intro a; simp [rad, hF.polar_zero_left]
  -- the radicals against the count `N`
  have hstep1 : ∑ a ∈ A, ((rad F a).erase 0).card ≤ N := by
    have hre : ∀ a, (rad F a).erase 0 = (univ.erase (0 : V)).filter fun y => y ∈ rad F a := by
      intro a; ext y; simp [and_comm]
    simp_rw [hre, card_filter]
    rw [Finset.sum_comm]
    have hN' : N = ∑ y ∈ univ.erase (0 : V), if ∀ v, polar F y v ≠ P then 1 else 0 := by
      rw [← card_filter, hN]
      congr 1
      ext y; simp
    rw [hN']
    refine Finset.sum_le_sum fun y hy => ?_
    have hy0 : y ≠ 0 := ne_of_mem_erase hy
    rw [← card_filter]
    split_ifs with hyP
    · have hsub : A.filter (fun a => y ∈ rad F a)
          ⊆ (univ.filter fun a : W →+ ZMod 2 => ∀ d, a (hF.B y d) = 0).erase 0 := by
        intro a ha
        rw [mem_filter] at ha
        refine mem_erase.2 ⟨hAne a ha.1, ?_⟩
        simp only [rad, mem_filter, mem_univ, true_and] at ha ⊢
        exact fun d => ha.2 d
      have := card_le_card hsub
      rw [card_erase_of_mem (by rw [mem_filter]; simp), card_ann_B hF hy0] at this
      exact this
    · push Not at hyP
      obtain ⟨v, hv⟩ := hyP
      rw [Nat.le_zero, card_eq_zero, filter_eq_empty_iff]
      intro a ha hr
      simp only [rad, mem_filter, mem_univ, true_and] at hr
      rw [hA, mem_filter] at ha
      have := hr v
      rw [hv, ha.2] at this
      exact one_ne_zero this
  -- each radical against the Walsh value
  have hstep2 : ∀ a ∈ A, τ * (((rad F a).erase 0).card : ℤ) = τ - walsh F a := by
    intro a ha
    rw [card_erase_of_mem (h0rad a)]
    rcases (hF.rad_spec (hAne a ha)).2 with ⟨hw, hc⟩ | ⟨hw, hc⟩
    · rw [hw, hc, hτ]; simp
    · rw [hw, hc]; push_cast; ring
  have hsum2 : τ * ((∑ a ∈ A, ((rad F a).erase 0).card : ℕ) : ℤ)
      = (A.card : ℤ) * τ - ∑ a ∈ A, walsh F a := by
    push_cast
    rw [Finset.mul_sum, Finset.sum_congr rfl hstep2, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul]
  -- the number of masks with `a P = 1`
  have hsgind : ∀ t : ZMod 2, sg t = 1 - 2 * (if t = 1 then 1 else 0) := by
    intro t; rcases zmod2_cases t with rfl | rfl <;> decide
  have hQ : (Fintype.card (W →+ ZMod 2) : ℤ) = 4 ^ m := by
    rw [card_fn, hF.cardW]; push_cast; ring
  have hstep3 : 2 * (A.card : ℤ) = 4 ^ m := by
    have h := sum_sg_fn P
    simp only [hP, ↓reduceIte] at h
    simp_rw [hsgind] at h
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole, Finset.sum_const,
      card_univ, nsmul_eq_mul, mul_one, hQ] at h
    rw [hA]
    linarith
  -- the Walsh sum over `A`
  set c3 := (univ.filter fun v : V => F v = P).card with hc3
  have hc3v : c3 = 0 ∨ c3 = 3 := by
    by_cases hex : ∃ v, F v = P
    · obtain ⟨v, hv⟩ := hex
      have hv0 : v ≠ 0 := by rintro rfl; exact hP (hv.symm.trans hF.F_zero)
      right
      rw [hc3, ← hv]
      exact hF.three v hv0
    · left
      push Not at hex
      rw [hc3, card_eq_zero, filter_eq_empty_iff]
      exact fun v _ => hex v
  have hstep4 : 2 * ∑ a ∈ A, walsh F a = 4 ^ m - 4 ^ m * (c3 : ℤ) := by
    have h1 : ∑ a : W →+ ZMod 2, walsh F a * sg (a P) = 4 ^ m * (c3 : ℤ) := by
      simp only [walsh, Finset.sum_mul]
      rw [Finset.sum_comm]
      simp_rw [← sg_add, ← map_add, sum_sg_fn]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hQ, mul_comm]
      congr 2
      rw [hc3]
      congr 1
      ext v
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun h => eq_iff_add_eq_zero.2 h, fun h => eq_iff_add_eq_zero.1 h⟩
    have h2 : ∑ a : W →+ ZMod 2, walsh F a * sg (a P)
        = ∑ a : W →+ ZMod 2, walsh F a - 2 * ∑ a ∈ A, walsh F a := by
      simp_rw [hsgind]
      rw [hA, Finset.sum_filter, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      split_ifs <;> ring
    rw [hF.sum_walsh] at h2
    linarith
  -- assembling
  set S := ∑ a ∈ A, ((rad F a).erase 0).card with hS
  have hτ2 : τ ^ 2 = 4 ^ m := tau_sq m
  have hτ0 : τ ≠ 0 := pow_ne_zero _ (by norm_num)
  have hkey : τ * (2 * (S : ℤ)) = τ * (4 ^ m - τ + τ * c3) := by
    linear_combination 2 * hsum2 + τ * hstep3 - hstep4 + (1 - (c3 : ℤ)) * hτ2
  have h2S := mul_left_cancel₀ hτ0 hkey
  have habs : |τ| = 2 ^ m := by rw [hτ, abs_pow]; norm_num
  have hlow : -(2 : ℤ) ^ m ≤ τ := by rw [← habs]; exact neg_abs_le τ
  have hup : τ ≤ (2 : ℤ) ^ m := by rw [← habs]; exact le_abs_self τ
  have hSN : (S : ℤ) ≤ N := by exact_mod_cast hstep1
  rcases hc3v with h | h <;> rw [h] at h2S <;> push_cast at h2S <;> linarith

end RadTest

end QuadraticTriplicateRadicalTest
