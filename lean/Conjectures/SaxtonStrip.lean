import Conjectures.SaxtonPairShift

namespace Saxton
open Finset
noncomputable section

open MvPolynomial
variable {I J K : Type} [DecidableEq I] [DecidableEq J] [Field K]
  {R S : Finset I} {B D : Finset J} {a : I → ℕ} {c : I → J → K}

variable {i k : I} {j : J} {u v : ℕ}

omit [DecidableEq I] in
theorem hit_erase (c : I → J → K) (R : Finset I) (D : Finset J) (j : J) :
    hits c (D.erase j) R = (hits c D R).erase j := by
  ext l;simp only [in_hits,mem_erase];tauto

omit [DecidableEq I] in
theorem hit_le (h : u+1 ≤ (hits c D {i}).card) (j : J) :
    u ≤ (hits c (D.erase j) {i}).card := by
  rw [hit_erase,card_erase_eq_ite];split <;> omega

omit [DecidableEq I] in
theorem hit_const (h : c i j = 0) (D : Finset J) :
    hits c (D.erase j) {i} = hits c D {i} := by
  rw [hit_erase,erase_eq_of_notMem (by simp [in_hits,h])]

theorem strip (hik : i ≠ k) (hj : j ∈ D) (hi : c i j ≠ 0) (hk : c k j = 0)
    (hz : Vanishes c {i,k} D (u+1+v) (pairExp i k (u+1) v)) :
    Vanishes c {i,k} (D.erase j) (u+v) (pairExp i k u v) := by
  intro B hb hn
  have hn' : j ∉ B := fun h => (mem_erase.mp (hb h)).1 rfl
  have hs := hz _ (insert_subset hj (hb.trans (erase_subset _ _))) (by rw [card_insert_of_notMem hn'];omega)
  have he : product c {i,k} (insert j B) = col c {i,k} j * product c {i,k} B := prod_insert hn'
  have h₁ : pairExp i k (u+1) v = Finsupp.single i 1 + pairExp i k u v := by
    rw [pairExp,pairExp,Finsupp.single_add];ac_rfl
  rw [he,pair_col hik,hk,map_zero,zero_mul,add_zero,mul_assoc,h₁,coeff_C_mul,coeff_X_mul] at hs
  exact (mul_eq_zero.mp hs).resolve_left hi

omit [DecidableEq J] in
theorem pair_symm (h : Vanishes c {i,k} D (u+v) (pairExp i k u v)) :
    Vanishes c {k,i} D (v+u) (pairExp k i v u) := by
  rw [pairExp,add_comm (Finsupp.single k v),add_comm v,Finset.pair_comm];exact h

theorem zero_y (h : u ≤ (hits c D {i}).card) :
    ¬ Vanishes c {i,k} D (u+0) (pairExp i k u 0) := by
  intro hz
  obtain ⟨B,hb,hn⟩ := exists_subset_card_eq h
  have he := hz B (hb.trans (hits_sub _ _ _)) hn
  rw [pairExp,Finsupp.single_zero,add_zero,← hn,pure_coefficient (mem_insert_self i {k})] at he
  exact (prod_ne_zero_iff.mpr fun j hj => by simpa using (in_hits.mp (hb hj)).2) he

end
end Saxton
