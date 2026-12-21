import Conjectures.RohrbachAverage
import Conjectures.RohrbachSmoothed
import Conjectures.RohrbachProfile
import Conjectures.RohrbachSharp
import Conjectures.RohrbachAsymptotic

namespace Rohrbach
open Finset
noncomputable section

open Filter
open scoped ENNReal Topology Classical

variable {n m k t s j i z d h q r Q K N : ℕ} {C L c a b δ : ℝ}
  {u v w : ℕ → ℝ} {A B : Finset ℤ}

/-- Subprobabilities suffice: adding the unused mass to coordinate
zero only increases the coefficients. -/
structure Fits (n : ℕ) (w : ℕ → ℝ) (c : ℝ) : Prop where
  pos : ∀ i, 0 ≤ w i
  mass : total n w ≤ 1
  bound : ∀ i < n, c ≤ n * square w i

def levels (n : ℕ) := { c | ∃ w, Fits n w c }

def peak (n : ℕ) := sSup (levels n)

theorem zero_fits (n : ℕ) : Fits n (fun _ => 0) 0 := by
  constructor <;> simp [total,square]

theorem levels_nonempty (n : ℕ) : (levels n).Nonempty :=
  ⟨_,_,zero_fits n⟩

theorem padded_square (w : ℕ → ℝ) (hi : i < n) :
    square w i = ∑ j ∈ range n, w j * translate j w i := by
  rw [← sum_subset (range_mono (show i+1 ≤ n from hi)) (by
    intro j _ hj
    rw [mem_range] at hj
    rw [translate_zero w (by omega : i < j),mul_zero])]
  exact sum_congr rfl fun j hj => by
    have := mem_range.mp hj
    rw [translate,ite_eq_left (by omega : j ≤ i)]

theorem square_total (hu : ∀ i, 0 ≤ u i) (n : ℕ) :
    total n (square u) ≤ (total n u)^2 := by
  rw [total,sq,total,sum_mul,
    sum_congr rfl (fun i hi => padded_square u (mem_range.mp hi)),sum_comm]
  apply sum_le_sum
  intro j _
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (total_translate hu j _) (hu _)

theorem Fits.one (h : Fits n w c) (hn : 0 < n) : c ≤ 1 := by
  have hl := sum_le_sum (s:=range n) fun i hi => h.bound i (mem_range.mp hi)
  rw [sum_const,card_range,nsmul_eq_mul,← mul_sum] at hl
  have hm : 0 ≤ total n w := sum_nonneg fun i _ => h.pos _
  have hu := (square_total h.pos n).trans (pow_le_pow_left₀ hm h.mass 2)
  rw [one_pow] at hu
  exact ((mul_le_mul_iff_right₀ (by positivity : 0 < (n:ℝ))).mp hl).trans hu

theorem levels_bdd (hn : 0 < n) : BddAbove (levels n) := by
  refine ⟨1,?_⟩
  rintro b ⟨w,h⟩
  exact h.one hn

theorem Fits.le_peak (h : Fits n w c) (hn : 0 < n) : c ≤ peak n :=
  le_csSup (levels_bdd hn) (show c ∈ levels n from ⟨_,h⟩)

theorem peak_bounds (hn : 0 < n) : 0 ≤ peak n ∧ peak n ≤ 1 :=
  ⟨(zero_fits n).le_peak hn,csSup_le (levels_nonempty n)
    (by rintro c ⟨w,h⟩;exact h.one hn)⟩

end
end Rohrbach
