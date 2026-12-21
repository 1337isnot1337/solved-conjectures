module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/PrimeInterval.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66PrimePrincipal

/-! Bounded multiplicative gaps for primes in every fixed reduced residue class.
    No uniformity in the modulus is required. -/

@[expose] public section
noncomputable section
open Finset Filter Real DirichletCharacter
open ArithmeticFunction hiding log id
open ArithmeticFunction.vonMangoldt
open scoped Topology Classical
namespace Erdos66
namespace Progression
variable {q : ℕ} [NeZero q] {a : ZMod q}

theorem principal_term (ha : IsUnit a) (n : ℕ) :
    (1 : DirichletCharacter ℂ q) a⁻¹ * twist 1 (q := q) n = (principal q n : ℂ) := by
  have hi : IsUnit a⁻¹ := IsUnit.of_mul_eq_one a (ZMod.inv_mul_of_unit _ ha)
  rw [MulChar.one_apply hi, one_mul, twist, principal]
  split_ifs with hu
  · rw [MulChar.one_apply hu, one_mul, Complex.ofReal_div, Complex.ofReal_natCast]
  · rw [MulChar.map_nonunit _ hu, zero_mul, zero_div, Complex.ofReal_zero]

theorem orthogonal (ha : IsUnit a) (n : ℕ) :
    (↑(q.totient : ℝ) * ↑(residueClass a n / (n:ℝ)) : ℂ) - (principal q n : ℂ) =
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).erase 1, χ a⁻¹ * twist χ n := by
  apply sub_eq_iff_eq_add.mpr
  rw [← principal_term ha, sum_erase_add _ _ (mem_univ _), Complex.ofReal_div,
    Complex.ofReal_natCast, Complex.ofReal_natCast, residueClass_apply ha,
    ← mul_div_assoc, mul_inv_cancel_left₀ (by exact_mod_cast
      (Nat.totient_pos.mpr (NeZero.pos q)).ne' : (q.totient:ℂ) ≠ 0), sum_div]
  exact sum_congr rfl fun χ _ ↦ by unfold twist; ring

def characterError (q : ℕ) [NeZero q] : ℝ :=
  ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).erase 1, 2 * twistBound χ

theorem class_error (ha : IsUnit a) {N M : ℕ} (hne : N ≤ M) :
    |(q.totient:ℝ) * (∑ n ∈ Ioc N M, residueClass a n / n) -
      ∑ n ∈ Ioc N M, principal q n| ≤ characterError q := by
  rw [← Real.norm_eq_abs, ← Complex.norm_real, mul_sum, ← sum_sub_distrib, Complex.ofReal_sum]
  simp only [Complex.ofReal_sub, Complex.ofReal_mul, orthogonal ha]
  rw [sum_comm]
  apply norm_sum_le_of_le
  intro χ hχ
  have hne' := (mem_erase.mp hχ).1
  rw [← mul_sum, norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans ?_
  have he := sum_Ioc_consecutive (twist χ) (Nat.zero_le N) hne
  rw [show ∑ n ∈ Ioc N M, twist χ n = (∑ n ∈ Ioc 0 M, twist χ n) -
    ∑ n ∈ Ioc 0 N, twist χ n by rw [← he, add_sub_cancel_left], two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (twist_bound hne' M) (twist_bound hne' N))

def powerMass (a : ZMod q) : ℝ :=
  ∑' n : ℕ, (if n.Prime then 0 else residueClass a n) / n

omit [NeZero q] in
theorem class_mass_implies_prime {N M : ℕ}
    (h : powerMass a < ∑ n ∈ Ioc N M, residueClass a n / n) :
    ∃ p : ℕ, p.Prime ∧ N < p ∧ p ≤ M ∧ (p : ZMod q) = a := by
  by_contra! hno
  apply not_le_of_gt h
  have h0 : ∀ n : ℕ, 0 ≤ (if n.Prime then 0 else residueClass a n) / n := by
    intro n
    apply div_nonneg _ (Nat.cast_nonneg _)
    split_ifs
    · exact le_rfl
    · exact residueClass_nonneg _ _
  refine le_trans ?_ ((summable_residueClass_non_primes_div a).sum_le_tsum
    (Ioc N M) (fun n _ ↦ h0 n))
  apply sum_le_sum
  intro n hn
  split_ifs with hpr
  · have he := hno n hpr (mem_Ioc.mp hn).1 (mem_Ioc.mp hn).2
    simp [residueClass, he]
  · exact le_rfl

end Progression

open Progression in
theorem eventual_prime_AP_interval {q a : ℕ} (hq : 0 < q) (h : a.Coprime q) :
    ∃ C : ℕ, 1 < C ∧ ∀ᶠ N : ℕ in Filter.atTop,
      ∃ p : ℕ, p.Prime ∧ N < p ∧ p ≤ C * N ∧ p ≡ a [MOD q] := by
  let : NeZero q := ⟨hq.ne'⟩
  have hu := (ZMod.isUnit_iff_coprime a q).mpr h
  obtain ⟨C,hC,hh⟩ := principal_growth hq
    ((q.totient:ℝ) * powerMass (a : ZMod q) + characterError q)
  refine ⟨C,hC,?_⟩
  filter_upwards [hh] with N hN
  have he := (abs_le.mp (class_error hu (Nat.le_mul_of_pos_left N
    (show 0 < C by omega)))).1
  have hm : powerMass (a : ZMod q) < ∑ n ∈ Ioc N (C*N), residueClass (a : ZMod q) n / n := by
    apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg (α := ℝ) q.totient)
    linarith
  obtain ⟨p,hp,hp₁,hp₂,hp₃⟩ := class_mass_implies_prime hm
  exact ⟨p,hp,hp₁,hp₂,(ZMod.natCast_eq_natCast_iff p a q).mp hp₃⟩

end Erdos66
