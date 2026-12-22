import Conjectures.UlamOddLocalWidth
import Conjectures.UlamOddFew

namespace Ulam.Odd
open Finset Function Real Filter
open scoped Classical
noncomputable section

variable {n m d r q h : ℕ} {V : Type} {H : Fin 2 → System V} {A B F : System V}
open Duo

namespace Low
variable [DecidableEq V] {C T U : Finset V} {G M : System V} {p i j : ℕ} {u : Equiv.Perm V}

variable {A B : System (Fin n)} {T U : Finset (Fin n)}

theorem cap (a : Uniform (arity d) A) (b : Uniform (arity d) B)
    (stop : Stop (arity d) p A B T) (pos : 0 < p)
    (len : U.card = d+1) (big : d*p*n^(d-1) < (outside B T U).card)
    (S : Finset (Fin n)) (size : S.card = d+1) :
    codegree A S ≤ (arity d*p)^d := by
  have u := out_uniform b T U
  rw [len,show arity d-(d+1) = d by unfold arity; omega] at u
  have miss (j : ℕ) (hj : j ∈ Ico S.card (arity d)) : j ∉ sizes A (arity d) p := by
    obtain ⟨lo,hi⟩ := mem_Ico.mp hj
    have eq : j-U.card + U.card = j := by omega
    intro hj
    exact stop.blocks (U := U) (i := j-U.card) pos (by omega)
      (by rw [eq]; exact (mem_sizes.mp hj).2)
      (dense_sizes u (by unfold arity at hi; omega) big)
  apply (branches a S (by unfold arity; omega) p).trans
  rw [prod_congr rfl (show ∀ j ∈ Ico S.card (arity d), _ from
    fun j hj => ite_eq_right (miss j hj)),prod_const,Nat.card_Ico,size,
    show arity d-(d+1) = d by unfold arity; omega]

theorem dense_avoid {J : System (Fin n)} (a : Uniform d J) (W : Finset (Fin n)) :
    J.card ≤ (avoid J W).card + W.card*n^(d-1) := by
  apply (avoid_loss J W).trans
  have cap (x) (_ : x ∈ W) : degree J x ≤ n^(d-1) := by
    have k := (a.around {x}).capacity
    rwa [around_card,single,Fintype.card_fin,card_singleton] at k
  apply Nat.add_le_add_left
  exact (sum_le_sum cap).trans (by rw [sum_const,smul_eq_mul])

end Low

end
end Ulam.Odd
