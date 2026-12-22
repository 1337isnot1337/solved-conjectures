import Conjectures.SaxtonTerms
import Mathlib.LinearAlgebra.Matrix.Permanent

namespace Saxton
open Finset
noncomputable section

variable {I J K : Type} [DecidableEq I] [DecidableEq J] [Field K]
  {R S : Finset I} {B D : Finset J} {a : I → ℕ} {c : I → J → K}

def regular (c : I → J → K) (R : Finset I) (D : Finset J) :=
  ∀ S ⊆ R, S.Nonempty → 2 * S.card ≤ (hits c D S).card + 1

omit [DecidableEq I] [DecidableEq J] in
theorem regular_iff : regular c R D ↔ Expands c (fun _ => 1) R D := by
  simp [regular,Expands,budget,two_mul]

omit [DecidableEq J] in
theorem bijective_of_index {f : B → R} (hc : B.card = R.card)
    (he : index (fun j => (f j).val) = target (fun _ => 1) R) : Function.Bijective f := by
  rw [Fintype.bijective_iff_surjective_and_card]
  refine ⟨?_,by simpa only [Fintype.card_coe] using hc⟩
  intro i
  by_contra! hh
  have hv := idx_zero (fun j => (f j).val) (i:=i.val) (fun j hj => hh j (Subtype.ext hj))
  simp [he,target_apply,i.property] at hv

omit [DecidableEq I] [DecidableEq J] in
theorem bij_index (e : B ≃ R) :
    index (fun j => (e j).val) = target (fun _ => 1) R := by
  rw [index,e.sum_comp (fun i : R => Finsupp.single i.val (1:ℕ)),target,← sum_attach R]
  rfl

def square (c : I → J → K) (R : Finset I) (B : Finset J) (e : R ≃ B) :
    Matrix R R K := Matrix.of fun i k => c i (e k)

/-- With exponent one in every row this is exactly Mathlib's permanent
on the selected columns, in any order. -/
theorem permanent_eq (c : I → J → K) (e : R ≃ B) :
    (square c R B e).permanent = weight c (fun _ => 1) R B := by
  let u : Equiv.Perm R → (B → R) := fun σ j => σ (e.symm j)
  have hu : Function.Injective u := by
    intro f g h
    apply Equiv.ext
    intro i
    simpa [u] using congrFun h (e i)
  rw [Matrix.permanent,weight_sum]
  refine Fintype.sum_of_injective u hu _ _ ?_ ?_
  · intro f hf
    apply ite_eq_right
    intro he
    have hc : B.card = R.card := by simpa using Fintype.card_congr e.symm
    let q := Equiv.ofBijective f (bijective_of_index hc he)
    exact hf ⟨e.trans q,funext fun j => by simp [u,q]⟩
  · intro σ
    have h : index (fun j => (u σ j).val) = target (fun _ => 1) R := bij_index (e.symm.trans σ)
    rw [ite_eq_left h]
    simpa [u,square,vector] using e.prod_comp (fun j => c (u σ j) j)

def FullPermanent (c : I → J → K) (R : Finset I) (D : Finset J) :=
  ∃ B ⊆ D, ∃ e : R ≃ B, (square c R B e).permanent ≠ 0

theorem permanent_iff :
    FullPermanent c R D ↔ Survives c (fun _ => 1) R D := by
  constructor
  · rintro ⟨B,hB,e,h⟩
    rw [permanent_eq] at h
    exact ⟨B,hB,by simpa [budget] using Fintype.card_congr e.symm,h⟩
  · rintro ⟨B,hB,hc,hw⟩
    let e : R ≃ B := Fintype.equivOfCardEq (by simpa [budget] using hc.symm)
    exact ⟨B,hB,e,by rwa [permanent_eq]⟩

end
end Saxton
