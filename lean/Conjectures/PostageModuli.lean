import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace Postage
open Finset
noncomputable section

/-- Pairwise coprime coordinate moduli. -/
structure Moduli (I : Type) where
  m : I → ℕ
  pos : ∀ i, 0 < m i
  cop : ∀ {i j}, i ≠ j → Nat.Coprime (m i) (m j)

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
  {i j : I} {x y : ℤ} {u v p k D : ℕ}

namespace Moduli

variable (M : Moduli I)

def volume := ∏ i, M.m i

def co (i : I) := ∏ j ∈ univ.erase i, M.m j

omit [DecidableEq I] in
theorem vol_pos : 0 < M.volume := prod_pos fun i _ => M.pos i

theorem join (i : I) : M.m i * M.co i = M.volume :=
  mul_prod_erase _ _ (mem_univ i)

theorem sub (i : I) : M.m i ∣ M.volume := ⟨_,(M.join i).symm⟩

theorem other (h : i ≠ j) : M.m i ∣ M.co j :=
  dvd_prod_of_mem _ (mem_erase.mpr ⟨h,mem_univ _⟩)

theorem unit (i : I) : IsCoprime (M.m i:ℤ) (M.co i:ℤ) :=
  Nat.isCoprime_iff_coprime.mpr (Nat.coprime_prod_right_iff.mpr
    fun _ hj => M.cop (mem_erase.mp hj).1.symm)

omit [DecidableEq I] in
theorem all_dvd {x : ℤ} (h : ∀ i, (M.m i:ℤ) ∣ x) : (M.volume:ℤ) ∣ x := by
  rw [volume,Nat.cast_prod]
  exact Fintype.prod_dvd_of_coprime (fun _ _ hij =>
    Nat.isCoprime_iff_coprime.mpr (M.cop hij)) h

def pack (z : I → ℤ) : ℤ := ∑ i, (M.co i:ℤ)*z i

theorem isolate (i : I) (z : I → ℤ) : (M.m i:ℤ) ∣ M.pack z - (M.co i:ℤ)*z i := by
  rw [pack,← add_sum_erase _ _ (mem_univ i),add_sub_cancel_left]
  exact Finset.dvd_sum fun j hj =>
    dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr (M.other (mem_erase.mp hj).1.symm)) _

theorem unpack (z : I → ℤ) (h : (M.volume:ℤ) ∣ M.pack z) (i : I) :
    (M.m i:ℤ) ∣ z i := by
  have h₁ := (Int.natCast_dvd_natCast.mpr (M.sub i)).trans h
  have h₂ := M.isolate i z
  exact (M.unit i).dvd_of_dvd_mul_left (by simpa using dvd_sub h₁ h₂)

theorem represent (x : ℤ) :
    ∃ z : I → ℤ, (∀ i, 0 ≤ z i ∧ z i < M.m i) ∧ (M.volume:ℤ) ∣ x - M.pack z := by
  have one (i : I) : ∃ z : ℤ, (0 ≤ z ∧ z < M.m i) ∧ (M.m i:ℤ) ∣ x - M.co i*z := by
    obtain ⟨a,b,he⟩ := M.unit i
    have hp : 0 < (M.m i:ℤ) := Nat.cast_pos.mpr (M.pos i)
    refine ⟨b*x%M.m i,⟨Int.emod_nonneg _ hp.ne',Int.emod_lt_of_pos _ hp⟩,?_⟩
    refine ⟨a*x+M.co i*(b*x/M.m i),?_⟩
    rw [Int.emod_def]
    linear_combination -x * he
  choose z hz hd using one
  refine ⟨z,hz,M.all_dvd fun i => ?_⟩
  have hs := dvd_sub (hd i) (M.isolate i z)
  rwa [sub_sub_sub_cancel_right] at hs

end Moduli

end
end Postage
