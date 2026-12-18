import Conjectures.SaxtonRestricted
import Conjectures.SaxtonBlocks

namespace Saxton
open Finset
noncomputable section

open MvPolynomial
variable {I J K : Type} [DecidableEq I] [DecidableEq J] [Field K]
  {R S : Finset I} {B D : Finset J} {a : I → ℕ} {c : I → J → K}

def Minor (c : I → J → K) (R : Finset I) (D : Finset J) (k : ℕ) :=
  ∃ S ⊆ R, S.card = k ∧ FullPermanent c S D

omit [DecidableEq I] [DecidableEq J] in
theorem double_product (c : I → J → K) (R : Finset I) (U : Finset (J ⊕ J)) :
    product (join c c) R U = product c R U.toLeft * product c R U.toRight := by
  calc
    _ = product (join c c) R (U.toLeft.disjSum U.toRight) := by rw [toLeft_disjSum_toRight]
    _ = _ := by rw [product,prod_disjSum]; rfl

omit [DecidableEq I] [DecidableEq J] in
theorem degree_bound {m : I →₀ ℕ} (h : (product c R B).coeff m ≠ 0) :
    m.degree ≤ B.card := (le_totalDegree (mem_support_iff.mpr h)).trans (deg_product _ _ _)

theorem from_factor {m n : I →₀ ℕ} (hB : B ⊆ D) (hc : m.degree = B.card)
    (he : m + n = target (fun _ => 1) R) (h : (product c R B).coeff m ≠ 0) :
    Minor c R D B.card := by
  obtain ⟨hs,hm⟩ := below_one he
  have hl : m.support.card = B.card := by
    calc
      _ = (target (fun _ => 1) m.support).degree := by simp [deg_target,budget]
      _ = _ := (congrArg Finsupp.degree hm.symm).trans hc
  refine ⟨m.support,hs,hl,permanent_iff.mpr ⟨B,hB,by simp [budget,hl],?_⟩⟩
  rw [← discard_rows hs,← hm]
  exact h

/-- Shader's bound. Each matching of size t yields a nonzero permanent
of order at least the ceiling of t/2 in the same matrix. -/
theorem half [CharZero K] (h : Matching c R D) :
    ∃ k, R.card ≤ 2*k ∧ Minor c R D k := by
  obtain ⟨U,hu,hc,hn⟩ := permanent_iff.mp (doubled h)
  simp only [budget,sum_const,smul_eq_mul,mul_one] at hc
  rw [weight,double_product,coeff_mul] at hn
  obtain ⟨⟨m,n⟩,he,hv⟩ := exists_ne_zero_of_sum_ne_zero hn
  have he' : m+n = target (fun _ => 1) R := mem_antidiagonal.mp he
  have hl : m.degree+n.degree = R.card := by rw [← map_add,he',deg_target];simp [budget]
  obtain ⟨hm,hn⟩ := mul_ne_zero_iff.mp hv
  have hm' : m.degree ≤ U.toLeft.card := degree_bound hm
  have hn' : n.degree ≤ U.toRight.card := degree_bound hn
  have htot := card_toLeft_add_card_toRight (u:=U)
  rcases le_total U.toLeft.card U.toRight.card with hle|hle
  · have hs : U.toRight ⊆ D := fun _ hj => inr_mem_disjSum.mp (hu (mem_toRight.mp hj))
    exact ⟨_,by omega,from_factor hs (by omega) ((add_comm n m).trans he') hn⟩
  · have hs : U.toLeft ⊆ D := fun _ hj => inl_mem_disjSum.mp (hu (mem_toLeft.mp hj))
    exact ⟨_,by omega,from_factor hs (by omega) he' hm⟩

end
end Saxton
