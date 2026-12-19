import Conjectures.SaxtonCore

namespace Saxton
open Finset
noncomputable section

variable {I J K : Type} [Field K]
  {R S : Finset I} {B D : Finset J} {a : I → ℕ} {c : I → J → K}

variable [DecidableEq J] {u : Finset J → K} {w : J → K} {m : ℕ}

def ZeroSum (D : Finset J) (m : ℕ) (w : J → K) (u : Finset J → K) :=
  ∀ T ⊆ D, T.card = m+1 → ∑ j ∈ T, w j * u (T.erase j) = 0

def contrast (w : J → K) (u : Finset J → K) (p q : J) (T : Finset J) :=
  w q * u (insert p T) - w p * u (insert q T)

theorem ZeroSum.insert_eq (h : ZeroSum D m w u) (hb : B ⊆ D) (hm : B.card = m)
    {p : J} (hp : p ∈ D) (hp' : p ∉ B) :
    (∑ j ∈ B, w j * u (insert p (B.erase j))) = -(w p * u B) := by
  have he := h (insert p B) (insert_subset hp hb) (by rw [card_insert_of_notMem hp',hm])
  rw [sum_insert hp',erase_insert hp'] at he
  refine Eq.trans ?_ (eq_neg_of_add_eq_zero_left ((add_comm _ _).trans he))
  refine sum_congr rfl fun j hj => ?_
  rw [erase_insert_of_ne (show p ≠ j from (ne_of_mem_of_not_mem hj hp').symm)]

theorem ZeroSum.reduce (h : ZeroSum D (m+1) w u) {p q : J} (hp : p ∈ D) (hq : q ∈ D) :
    ZeroSum ((D.erase p).erase q) m w (contrast w u p q) := by
  intro T ht hm
  have hd := ht.trans ((erase_subset _ _).trans (erase_subset _ _))
  have hp' : p ∉ T := fun h => (mem_erase.mp (mem_erase.mp (ht h)).2).1 rfl
  have hq' : q ∉ T := fun h => (mem_erase.mp (ht h)).1 rfl
  have h₁ := h.insert_eq hd hm hp hp'
  have h₂ := h.insert_eq hd hm hq hq'
  calc
    _ = w q * (∑ j ∈ T, w j * u (insert p (T.erase j))) -
        w p * (∑ j ∈ T, w j * u (insert q (T.erase j))) := by
          rw [mul_sum,mul_sum,← sum_sub_distrib]
          exact sum_congr rfl fun _ _ => by unfold contrast;ring
    _ = 0 := by rw [h₁,h₂];ring
end
end Saxton
