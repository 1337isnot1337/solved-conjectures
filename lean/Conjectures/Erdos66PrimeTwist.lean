module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/PrimeTwist.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66PrimeLValue
public import Mathlib.NumberTheory.Chebyshev

/-! The nonprincipal logarithmic sums are uniformly bounded. -/

@[expose] public section
noncomputable section
open Finset Filter Real DirichletCharacter
open ArithmeticFunction hiding log id
open scoped Topology Classical
namespace Erdos66.Progression
variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

theorem hyperbola_sum {R : Type*} [AddCommMonoid R] (N : ℕ) (f : ℕ → ℕ → R) :
    ∑ d ∈ Ioc 0 N, ∑ k ∈ Ioc 0 (N / d), f d k =
      ∑ n ∈ Ioc 0 N, ∑ d ∈ n.divisors, f d (n/d) := by
  rw [sum_sigma', sum_sigma']
  refine sum_bij' (fun p _ ↦ ⟨p.1*p.2,p.1⟩) (fun p _ ↦ ⟨p.2,p.1/p.2⟩)
    ?_ ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨h₁,h₂⟩ := mem_sigma.mp hp
    obtain ⟨hd,_⟩ := mem_Ioc.mp h₁
    obtain ⟨hk,hk'⟩ := mem_Ioc.mp h₂
    have h := Nat.mul_pos hd hk
    exact mem_sigma.mpr ⟨mem_Ioc.mpr ⟨h,by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd).mp hk'⟩,
      Nat.mem_divisors.mpr ⟨dvd_mul_right _ _,h.ne'⟩⟩
  · intro p hp
    obtain ⟨h₁,h₂⟩ := mem_sigma.mp hp
    obtain ⟨hn,hn'⟩ := mem_Ioc.mp h₁
    have hd := Nat.pos_of_mem_divisors h₂
    have hdn := Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors h₂)
    exact mem_sigma.mpr ⟨mem_Ioc.mpr ⟨hd,hdn.trans hn'⟩,mem_Ioc.mpr
      ⟨Nat.div_pos hdn hd, Nat.div_le_div_right hn'⟩⟩
  · intro p hp
    have hd := (mem_Ioc.mp (mem_sigma.mp hp).1).1
    simp only [Nat.mul_div_cancel_left _ hd]
  · intro p hp
    have hd := Nat.dvd_of_mem_divisors (mem_sigma.mp hp).2
    simp only [Nat.mul_div_cancel' hd]
  · intro p hp
    have hd := (mem_Ioc.mp (mem_sigma.mp hp).1).1
    simp only [Nat.mul_div_cancel_left _ hd]

def twist (χ : DirichletCharacter ℂ q) (n : ℕ) :=
  χ n * (vonMangoldt n : ℂ) / (n:ℂ)

omit [NeZero q] in
theorem twist_log_identity (χ : DirichletCharacter ℂ q) (N : ℕ) :
    ∑ d ∈ Ioc 0 N, twist χ d * (∑ k ∈ Ioc 0 (N/d), χ k / (k:ℂ)) =
      ∑ n ∈ Ioc 0 N, χ n * (log n : ℂ) / (n:ℂ) := by
  simp_rw [mul_sum]
  rw [hyperbola_sum]
  refine sum_congr rfl fun n _ ↦ ?_
  rw [← vonMangoldt_sum, Complex.ofReal_sum, mul_sum, sum_div]
  refine sum_congr rfl fun d hd ↦ ?_
  obtain ⟨k,hk⟩ := Nat.dvd_of_mem_divisors hd
  rw [hk, Nat.mul_div_cancel_left _ (Nat.pos_of_mem_divisors hd)]
  simp only [twist, Nat.cast_mul, map_mul, div_eq_mul_inv, mul_inv_rev]
  ring

theorem twist_error_term (hχ : χ ≠ 1) {d N : ℕ} (hd : 0 < d) (hN : 0 < N) :
    ‖twist χ d * (LFunction χ 1 - ∑ k ∈ Ioc 0 (N/d), χ k / (k:ℂ))‖ ≤
      (q:ℝ) / N * vonMangoldt d := by
  have he : ‖twist χ d‖ ≤ vonMangoldt d / (d:ℝ) := by
    rw [twist, norm_div, norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
       abs_of_nonneg vonMangoldt_nonneg]
    exact div_le_div_of_nonneg_right
      (mul_le_of_le_one_left vonMangoldt_nonneg (χ.norm_le_one _)) (by positivity)
  rw [norm_mul]
  refine le_trans (mul_le_mul he (L_one_tail hχ (N/d)) (norm_nonneg _)
    (div_nonneg vonMangoldt_nonneg (by positivity))) ?_
  have h₁ : (N:ℝ) < d * (((N/d : ℕ):ℝ)+1) := by exact_mod_cast Nat.lt_mul_div_succ N hd
  calc
    _ = (q:ℝ) / (d * (((N/d : ℕ):ℝ)+1)) * vonMangoldt d := by
      simp only [div_eq_mul_inv, mul_inv_rev]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left
      (Nat.cast_nonneg _) (by positivity) h₁.le) vonMangoldt_nonneg

theorem twist_error (hχ : χ ≠ 1) {N : ℕ} (hN : 0 < N) :
    ‖(∑ d ∈ Ioc 0 N, twist χ d) * LFunction χ 1 -
      ∑ n ∈ Ioc 0 N, χ n * (log n : ℂ) / (n:ℂ)‖ ≤ (q:ℝ) * (log 4+4) := by
  rw [← twist_log_identity, sum_mul, ← sum_sub_distrib]
  have h := Chebyshev.psi_le_const_mul_self (x := (N:ℝ)) (Nat.cast_nonneg _)
  rw [Chebyshev.psi, Nat.floor_natCast] at h
  calc
    _ ≤ ∑ d ∈ Ioc 0 N, (q:ℝ) / N * vonMangoldt d := by
      apply norm_sum_le_of_le
      intro d hd
      rw [← mul_sub]
      exact twist_error_term hχ (mem_Ioc.mp hd).1 hN
    _ = _ := (mul_sum _ _ _).symm
    _ ≤ (q:ℝ)/N * ((log 4+4)*N) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by field_simp

def twistBound (χ : DirichletCharacter ℂ q) :=
  ((q:ℝ) * (log 4+4) + 2*q) / ‖LFunction χ 1‖

theorem twist_bound (hχ : χ ≠ 1) (N : ℕ) :
    ‖∑ d ∈ Ioc 0 N, twist χ d‖ ≤ twistBound χ := by
  rw [twistBound, le_div_iff₀ (norm_pos_iff.mpr (LFunction_apply_one_ne_zero hχ)), ← norm_mul]
  by_cases hN : 0 < N
  · exact (norm_le_norm_sub_add _ _).trans (add_le_add (twist_error hχ hN)
      (weighted_log_bound hχ N))
  · have h := log_nonneg (by norm_num : (1:ℝ) ≤ 4)
    rw [show N = 0 by omega, Ioc_self, sum_empty, zero_mul, norm_zero]
    positivity

end Erdos66.Progression
