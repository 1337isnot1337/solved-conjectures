import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! A translation argument for sparse congruences at arbitrary composite moduli. -/

noncomputable section
namespace Conjectures.Ruzsa
open Finset Filter Polynomial
open scoped BigOperators Topology

theorem degreeDifference {P : ℤ[X]} {s : ℕ} (hp : P.natDegree = s+1)
    {a b : ℤ} (hab : a ≠ b) :
    (taylor a P - taylor b P).natDegree = s ∧ taylor a P - taylor b P ≠ 0 := by
  have hl : (hasseDeriv s P).natDegree ≤ 1 :=
    (natDegree_hasseDeriv_le P s).trans (by omega)
  have hlc : P.coeff (s+1) ≠ 0 := by
    rw [← hp, ← leadingCoeff]
    exact leadingCoeff_ne_zero.mpr fun h => by simp [h] at hp
  have he : (hasseDeriv s P).coeff 1 ≠ 0 := by
    rw [hasseDeriv_coeff, add_comm, Nat.choose_succ_self_right]
    exact mul_ne_zero (by positivity) hlc
  have hc : (taylor a P - taylor b P).coeff s ≠ 0 := by
    rw [coeff_sub, taylor_coeff, taylor_coeff]
    have hh (x : ℤ) : eval x (hasseDeriv s P) =
        (hasseDeriv s P).coeff 1 * x + (hasseDeriv s P).coeff 0 := by
      conv_lhs => rw [eq_X_add_C_of_natDegree_le_one hl]
      simp
    rw [hh, hh, add_sub_add_right_eq_sub, ← mul_sub]
    exact mul_ne_zero he (sub_ne_zero.mpr hab)
  refine ⟨le_antisymm ?_ (le_natDegree_of_ne_zero hc), fun h => hc (by rw [h, coeff_zero])⟩
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [coeff_sub]
  rcases eq_or_lt_of_le (show s+1 ≤ j by omega) with rfl|h
  · rw [← hp, coeff_taylor_natDegree, coeff_taylor_natDegree, sub_self]
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [natDegree_taylor]; omega),
        coeff_eq_zero_of_natDegree_lt (by rw [natDegree_taylor]; omega), sub_self]

abbrev Cyclic (n : ℕ) := ZMod (n+1)

def hit {n : ℕ} (x : Cyclic n) : ℝ := if x = 0 then 1 else 0

theorem hit_nonneg {n : ℕ} (x : Cyclic n) : 0 ≤ hit x := by unfold hit; split <;> norm_num

private theorem hit_bound {n Q : ℕ} (f : Fin Q → Cyclic n) :
    (∑ i, hit (f i)) ≤ 1 + ∑ i, ∑ j ∈ univ.erase i, hit (f j - f i) := by
  by_cases h : ∃ i, f i = 0
  · obtain ⟨i, hi⟩ := h
    rw [← add_sum_erase _ _ (mem_univ i), hi, show hit (0 : Cyclic n) = 1 by simp [hit]]
    apply add_le_add_right
    have hu := single_le_sum (f := fun r => ∑ j ∈ univ.erase r, hit (f j - f r))
      (fun _ _ => sum_nonneg (fun _ _ => hit_nonneg _)) (mem_univ i)
    simpa only [hi, sub_zero] using hu
  · push Not at h
    rw [sum_eq_zero (fun i _ => by simp [hit, h i])]
    exact add_nonneg zero_le_one (sum_nonneg fun _ _ => sum_nonneg fun _ _ => hit_nonneg _)

/-- If collisions between every two fixed distinct translates have density
tending to zero, then so does the zero fiber. -/
theorem rare_of_differences {A : ℕ → Type*} [∀ n, Fintype (A n)] [∀ n, Nonempty (A n)]
    (f : ∀ n, A n → Cyclic n) (τ : ∀ n, ℕ → Equiv.Perm (A n))
    (hd : ∀ i j : ℕ, i ≠ j → Tendsto (fun n =>
      𝔼 x, hit (f n (τ n i x) - f n (τ n j x))) atTop (𝓝 0)) :
    Tendsto (fun n => 𝔼 x, hit (f n x)) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall fun n =>
    ha.trans_le (expect_nonneg fun _ _ => hit_nonneg _), fun ε hε => ?_⟩
  obtain ⟨Q, hQ⟩ := exists_nat_gt (1 / ε)
  have hQ' := (div_lt_iff₀ hε).mp hQ
  have hQ0 : (0 : ℝ) < Q := (by positivity : (0 : ℝ) < 1/ε).trans hQ
  let err (n : ℕ) (i j : Fin Q) := 𝔼 x, hit (f n (τ n j x) - f n (τ n i x))
  have e : Tendsto (fun n => ∑ i : Fin Q, ∑ j ∈ univ.erase i, err n i j) atTop (𝓝 0) := by
    simpa using (tendsto_finsetSum (f := fun i n => ∑ j ∈ univ.erase i, err n i j)
      (a := fun _ => (0 : ℝ)) univ (fun i _ => by
        simpa using (tendsto_finsetSum (f := fun j n => err n i j) (a := fun _ => (0 : ℝ))
          (univ.erase i) (fun j hj => hd j i fun he => (mem_erase.mp hj).1 (Fin.ext he)))))
  filter_upwards [e.eventually (gt_mem_nhds (sub_pos.mpr hQ'))] with n hn
  have h := expect_le_expect (s := univ) (fun x _ =>
    hit_bound (fun i : Fin Q => f n (τ n i x)))
  simp only [expect_sum_comm, expect_add_distrib, expect_const univ_nonempty] at h
  have he (i : Fin Q) : (𝔼 x, hit (f n (τ n i x))) = 𝔼 x, hit (f n x) :=
    Fintype.expect_equiv (τ n i) _ _ (fun _ => rfl)
  simp only [he, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  change (∑ i : Fin Q, ∑ j ∈ univ.erase i, err n i j) < _ at hn
  apply lt_of_mul_lt_mul_left _ hQ0.le
  exact h.trans_lt (by unfold err at hn; linarith)

end Conjectures.Ruzsa
