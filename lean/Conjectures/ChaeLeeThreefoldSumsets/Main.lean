import Conjectures.ChaeLeeThreefoldSumsets.Binary
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
Binary vector spaces: every set with few holes is an odd-fold sumset.
-/

namespace ChaeLeeThreefoldSumsets

open Finset
open scoped Classical

set_option linter.unusedSectionVars false

noncomputable section

/-- Polynomials lose against exponentials. -/
lemma eventually_poly_le (m c : ℕ) {b : ℝ} (hb : 0 < b) :
    ∃ N : ℕ, ∀ s ≥ N, ((s + c : ℕ) : ℝ) ^ m ≤ (2:ℝ) ^ (b * s) := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h := (isLittleO_pow_exp_pos_mul_atTop m (mul_pos hb hl)).bound
    (Real.exp_pos (-(b * Real.log 2 * c)))
  obtain ⟨a, ha⟩ := Filter.eventually_atTop.1 h
  refine ⟨⌈a⌉₊, fun s hs => ?_⟩
  have hx : a ≤ ((s + c : ℕ) : ℝ) := by
    have := Nat.le_ceil a
    have h2 : (⌈a⌉₊ : ℝ) ≤ s := by exact_mod_cast hs
    push_cast; linarith [(Nat.cast_nonneg c : (0:ℝ) ≤ c)]
  have h1 := ha _ hx
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), ← Real.exp_add] at h1
  refine h1.trans (le_of_eq ?_)
  rw [Real.rpow_def_of_pos (by norm_num)]; congr 1; push_cast; ring

lemma bin_load_hyp {G : Type*} [AddCommGroup G] [Fintype G] [ExpTwo G] {S : Finset G} (hS : Closed S)
    (T : Finset G) (r : ℕ) (x : G) : (T.filter fun τ => ∃ u ∈ foldSum r S, ∃ v ∈ foldSum r S, τ = x + u - v).card
      ≤ load T S x := by
  refine Finset.card_le_card fun τ hτ => ?_
  obtain ⟨h1, u, hu, v, hv, rfl⟩ := Finset.mem_filter.1 hτ
  refine Finset.mem_filter.2 ⟨h1, ?_⟩
  have e : x + u - v + x = u + v := by
    rw [bin_sub]
    have : x + u + v + x = (x + x) + (u + v) := by abel
    rw [this, bin_add_self, zero_add]
  rw [e]; exact hS.2 _ (foldSum_closed hS r hu) _ (foldSum_closed hS r hv)

/-- **Binary vector spaces.** For even `r ≥ 2` and all large `s`, every subset of `𝔽₂ˢ`
missing at most `2^(2s/(r+2)) / (s + c_r)^(e_r)` points is an `(r+1)`-fold sumset. -/
theorem binary_holes (r : ℕ) (hr : 2 ≤ r) (hev : Even r) : ∃ N : ℕ, ∀ s ≥ N,
    ∀ (G : Type*) [AddCommGroup G] [Fintype G] [ExpTwo G], Fintype.card G = 2 ^ s →
    ∀ T : Finset G,
    (T.card : ℝ) * ((s + uZero r : ℕ) : ℝ) ^ eT r ≤ (2:ℝ) ^ (2 * (s:ℝ) / (r + 2)) →
    ∃ A : Finset G, foldSum (r + 1) A = Tᶜ := by
  have hr2 : (0:ℝ) < r + 2 := by positivity
  obtain ⟨N, hN⟩ := eventually_poly_le (eN r) (uZero r) (b := 1 / (r + 2)) (by positivity)
  refine ⟨N, fun s hs G _ _ _ hG T hT => ?_⟩
  set U := s + uZero r with hUdef
  set H : ℝ := (2:ℝ) ^ ((s:ℝ) / (r + 2)) with hH
  have hU0 : 1 ≤ uZero r := by unfold uZero; generalize 3 ^ (4 * r + 3) = w; omega
  have hUn : 1 ≤ U := by omega
  have hU1 : (1:ℝ) ≤ U := by exact_mod_cast hUn
  have hUp : (0:ℝ) < U := by linarith
  have hH0 : 0 < H := by positivity
  have hHpow : ∀ j : ℕ, H ^ j = (2:ℝ) ^ ((s:ℝ) / (r + 2) * j) := fun j => by
    rw [hH, ← Real.rpow_mul_natCast (by norm_num)]
  have hn : H ^ (r + 2) = Fintype.card (G) := by
    rw [hHpow, hG]; push_cast
    rw [div_mul_cancel₀ _ hr2.ne', Real.rpow_natCast]
  have hH2 : H ^ 2 = (2:ℝ) ^ (2 * (s:ℝ) / (r + 2)) := by rw [hHpow]; congr 1; push_cast; ring
  -- dimension of `D`
  set d := s * r / (r + 2) with hd
  have hd1 : d * (r + 2) ≤ s * r := Nat.div_mul_le_self _ _
  have hd2 : s * r < (d + 1) * (r + 2) := by
    have := Nat.div_add_mod (s * r) (r + 2)
    have := Nat.mod_lt (s * r) (by omega : 0 < r + 2)
    rw [← hd] at *; nlinarith
  have hds : d ≤ s := by nlinarith
  have hDl : (2:ℝ) ^ d ≤ H ^ r := by
    rw [hHpow, ← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ hr2]; exact_mod_cast hd1
  have hDu : H ^ r < 2 * 2 ^ d := by
    rw [hHpow, ← pow_succ', ← Real.rpow_natCast]
    refine Real.rpow_lt_rpow_of_exponent_lt (by norm_num) ?_
    rw [div_mul_eq_mul_div, div_lt_iff₀ hr2]; push_cast; exact_mod_cast hd2
  have hHr2 : H ^ r * H ^ 2 = 2 ^ s := by
    rw [← pow_add, hn, hG]; push_cast; ring
  have hTH : (T.card : ℝ) ≤ H ^ 2 := by
    rw [hH2]
    refine le_trans ?_ hT
    exact le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ hU1)
  have hTd : T.card * 2 ^ d ≤ 2 ^ s := by
    have : (T.card : ℝ) * 2 ^ d ≤ 2 ^ s := by
      rw [← hHr2, mul_comm (H ^ r)]
      exact mul_le_mul hTH hDl (by positivity) (by positivity)
    exact_mod_cast this
  obtain ⟨S, hS, hSc, hSl⟩ := exists_subspace hG T d hds hTd
  have hU2 : (2:ℝ) ≤ U := by
    have : 2 ≤ uZero r := by unfold uZero; generalize 3 ^ (4 * r + 3) = w; omega
    have : 2 ≤ U := by omega
    exact_mod_cast this
  have hUH : (U : ℝ) ^ eN r ≤ H := by
    have := hN s hs
    rw [hH]; convert this using 2; ring
  have hDlow : H ^ r ≤ S.card * U := by
    rw [hSc]; push_cast
    calc H ^ r ≤ 2 * 2 ^ d := hDu.le
      _ ≤ (2:ℝ) ^ d * U := by rw [mul_comm]; gcongr
  have hDfold : ∀ j, ((foldSum j S).card : ℝ) ≤ H ^ r * U := by
    intro j
    have h1 : ((foldSum j S).card : ℝ) ≤ S.card := by
      exact_mod_cast Finset.card_le_card (foldSum_closed hS j)
    rw [hSc] at h1; push_cast at h1
    calc _ ≤ (2:ℝ) ^ d := h1
      _ ≤ H ^ r := hDl
      _ ≤ H ^ r * U := le_mul_of_one_le_right (by positivity) hU1
  refine (construction T S (r := r) (U := U) (H := H) hr (Nat.le_add_left _ _) hn hUH ?_ ?_ ?_ ?_ hDlow
      (fun j _ _ => hDfold j) ?_ ?_).elim
    fun A hA => ⟨A, hA⟩
  · -- `n ≤ exp U`
    rw [hG]; push_cast
    calc (2:ℝ) ^ s ≤ Real.exp 1 ^ s := by
          refine pow_le_pow_left₀ (by norm_num) ?_ _
          have := Real.exp_one_gt_d9; linarith
      _ = Real.exp s := by rw [← Real.exp_nat_mul, mul_one]
      _ ≤ Real.exp U := by rw [Real.exp_le_exp]; exact_mod_cast (by omega : s ≤ U)
  · intro a _ _
    by_cases ha : Even a
    · left; intro x; exact (bin_nsmul a x).trans (ite_eq_left ha)
    · right
      unfold ker
      have : (univ.filter fun x : G => a • x = 0) = {0} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        rw [bin_nsmul, ite_eq_right ha]
      rw [this, Finset.card_singleton]; exact hUn
  · intro x hx
    have : ¬ Even (r + 1) := by rw [Nat.even_add_one]; exact not_not.2 hev
    exact ((bin_nsmul (r + 1) x).trans (ite_eq_right this)).symm.trans hx
  · rw [← hH2] at hT; exact hT
  · intro x
    exact (bin_load_hyp hS T r x).trans ((hSl x).trans (by omega))
  · obtain ⟨hY, hYc⟩ := popular_large S (U := U) (H := H) hr (Nat.le_add_left _ _) hUH hDlow (hDfold r)
    generalize popular S r ((S.card : ℝ) ^ (r - 1) / (U : ℝ) ^ 3) = Y at hY hYc ⊢
    obtain ⟨P, hP, hPc, hSP⟩ := exists_complement hG hS d hSc (s - d) (by omega)
    refine ⟨P, fun j _ _ => ?_, ?_⟩
    · have h1 : ((foldSum j P).card : ℝ) ≤ P.card := by
        exact_mod_cast Finset.card_le_card (foldSum_closed hP j)
      rw [hPc] at h1; push_cast at h1
      have h2 : (2:ℝ) ^ (s - d) * 2 ^ d = 2 ^ s := by rw [← pow_add, Nat.sub_add_cancel hds]
      have h3 : (2:ℝ) ^ (s - d) < 2 * H ^ 2 := by
        have : (2:ℝ) ^ (s - d) * 2 ^ d < (2 * H ^ 2) * 2 ^ d := by
          rw [h2, ← hHr2]
          calc H ^ r * H ^ 2 < (2 * 2 ^ d) * H ^ 2 := by gcongr
            _ = _ := by ring
        exact lt_of_mul_lt_mul_right this (by positivity)
      calc _ ≤ (2:ℝ) ^ (s - d) := h1
        _ ≤ 2 * H ^ 2 := h3.le
        _ ≤ H ^ 2 * U := by rw [mul_comm]; gcongr
    · have hYS : Y ⊆ S := hY.trans (foldSum_closed hS r)
      rw [translates_card hS hP hSP hYS, hPc, hG, hSc] at *
      push_cast at hYc ⊢
      have h2 : (2:ℝ) ^ (s - d) * 2 ^ d = 2 ^ s := by rw [← pow_add, Nat.sub_add_cancel hds]
      calc (2:ℝ) ^ s = 2 ^ (s - d) * 2 ^ d := h2.symm
        _ ≤ 2 ^ (s - d) * (Y.card * U) := by gcongr
        _ ≤ 2 ^ (s - d) * Y.card * U * U := by
            rw [← mul_assoc]; exact le_mul_of_one_le_right (by positivity) hU1
        _ = _ := by ring

end

end ChaeLeeThreefoldSumsets
