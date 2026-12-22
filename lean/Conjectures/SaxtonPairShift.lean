import Conjectures.SaxtonExtreme

namespace Saxton
open Finset
noncomputable section

open MvPolynomial
variable {I J K : Type} [DecidableEq I] [DecidableEq J] [Field K]
  {R S : Finset I} {B D : Finset J} {a : I → ℕ} {c : I → J → K}

variable [CharZero K] {i k : I} {u v : ℕ}

theorem shift (hik : i ≠ k) (hd : u + (v+1) < D.card)
    (hk : ∀ j ∈ D, c k j ≠ 0)
    (hz : Vanishes c {i,k} D (u+(v+1)) (pairExp i k u (v+1))) :
    Vanishes c {i,k} D ((u+1)+v) (pairExp i k (u+1) v) := by
  intro B hb hn
  obtain ⟨j,hj,hjb⟩ := exists_mem_notMem_of_card_lt_card (show B.card < D.card by omega)
  have hr := hz.raise (mem_insert_self i {k}) (insert j B) (insert_subset hj hb)
    (by rw [card_insert_of_notMem hjb];omega)
  have he : pairExp i k u (v+1) + Finsupp.single i 1 = pairExp i k (u+1) (v+1) := by
    rw [pairExp,pairExp,Finsupp.single_add i];ac_rfl
  rw [he,pair_step hik c hjb,hz B hb (by omega),mul_zero,zero_add] at hr
  exact (mul_eq_zero.mp hr).resolve_left (hk _ hj)

theorem dense_pair (hik : i ≠ k) (hd : u + v < D.card)
    (hi : ∀ j ∈ D, c i j ≠ 0) (hk : ∀ j ∈ D, c k j ≠ 0) :
    ¬ Vanishes c {i,k} D (u+v) (pairExp i k u v) := by
  induction v generalizing u with
  | zero =>
    intro hz
    obtain ⟨B,hb,hn⟩ := exists_subset_card_eq hd.le
    have hh := hz B hb hn
    rw [pairExp,Finsupp.single_zero,add_zero,← show B.card = u by omega,
      pure_coefficient (mem_insert_self i {k})] at hh
    exact (prod_ne_zero_iff.mpr (fun j hj => hi j (hb hj))) hh
  | succ v ih =>
    exact fun hz => ih (u:=u+1) (by omega) (shift hik hd hk hz)

end
end Saxton
