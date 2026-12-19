import Conjectures.SaxtonCover
import Conjectures.SaxtonSeparate

namespace Saxton
open Finset
noncomputable section

open MvPolynomial
variable {I J K : Type} [DecidableEq I] [DecidableEq J] [Field K]
  {R S : Finset I} {B D : Finset J} {a : I → ℕ} {c : I → J → K}

omit [DecidableEq I] [DecidableEq J] in
theorem used (f : B → R) (j : B) : 0 < index (fun k => (f k).val) (f j).val := by
  rw [index,Finsupp.finsetSum_apply]
  have h := single_le_sum (s:=univ)
    (f:=fun k : B => Finsupp.single (f k).val (1:ℕ) (f j).val) (fun _ _ => Nat.zero_le _)
    (mem_univ j)
  exact lt_of_lt_of_le (by simp) h

theorem discard_rows (hs : S ⊆ R) (c : I → J → K) (a : I → ℕ) (B : Finset J) :
    (product c R B).coeff (target a S) = weight c a S B := by
  rw [expand,coeff_sum,weight_sum]
  simp only [coeff_monomial]
  symm
  refine Fintype.sum_of_injective _ (lift_inj (B:=B) hs) _ _ ?_ ?_
  · intro f hf
    apply ite_eq_right
    intro he
    have hm (j : B) : (f j).val ∈ S := by
      by_contra hn
      have hh := used f j
      rw [he,target_apply,ite_eq_right hn] at hh
      exact lt_irrefl _ hh
    exact hf ⟨fun j => ⟨(f j).val,hm j⟩,rfl⟩
  · intro f
    rfl

omit [DecidableEq J] in
theorem below_one {m n : I →₀ ℕ} (he : m+n = target (fun _ => 1) R) :
    m.support ⊆ R ∧ m = target (fun _ => 1) m.support := by
  have hm (i : I) : m i + n i = if i ∈ R then 1 else 0 := by
    rw [← Finsupp.add_apply,he,target_apply]
  constructor
  · intro i hi
    by_contra hh
    have h := hm i
    rw [ite_eq_right hh] at h
    exact (Finsupp.mem_support_iff.mp hi) (by omega)
  · ext i
    rw [target_apply]
    have h := hm i
    split
    · next hi =>
      have := Finsupp.mem_support_iff.mp hi
      split at h <;> omega
    · next hi => exact not_ne_iff.mp (mt Finsupp.mem_support_iff.mpr hi)

end
end Saxton
