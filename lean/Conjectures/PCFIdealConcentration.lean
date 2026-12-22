import Conjectures.PCFIdealMGF
import Conjectures.PCFIdealSwap

/-! Exposing the test coordinates gives a moment bound in the
test size, even when the sampler uses many more coordinates. -/

namespace PCF
open Finset Real
noncomputable section

variable {V D : Type} [DecidableEq V] [DecidableEq D]

open scoped Classical
variable {Ω : Type} [Fintype Ω] {M : System V D} {F : Ω → V → Option D}
  {x y : V} {c d : D} {Q : ℕ}


theorem System.Law.moment [Nonempty Ω] (h : M.Law F) (U : Finset V)
    {t : ℝ} (ht : 0 ≤ t) (small : t*4 ≤ 1) :
    avg (fun ω => exp (t * lossCount F U ω)) ≤
      exp (t*avg (lossCount F U) + 16*t^2*U.card) := by
  let f := lossCount F U
  have bound (S : Finset V) : avg (fun ω => exp (t * exposed F S f ω)) ≤
      exp (t*avg f + 16*t^2*S.card) := by
    induction S using Finset.induction_on with
    | empty => simp [exposed_empty,avg_const]
    | @insert x S hx ih =>
      have sub : S ⊆ Insert.insert x S := subset_insert x S
      have inc := exposed_increment sub (fun _ _ eq => h.swap_exposed x U eq)
      refine (exposure_step sub inc ht small).trans ?_
      refine (mul_le_mul_of_nonneg_right ih (exp_pos _).le).trans_eq ?_
      rw [← exp_add,card_insert_of_notMem hx,Nat.cast_add,Nat.cast_one]
      congr 1
      ring
  have finish (ω : Ω) : exposed F U f ω = f ω := by
    apply exposed_fixed
    intro ν eq
    have a : (singles (F ω) U).card ≤ (singles (F ν) U).card := by
      simpa using singles_loss (X:=∅) (fun i hi _ => eq i hi)
    have b : (singles (F ν) U).card ≤ (singles (F ω) U).card := by
      simpa using singles_loss (X:=∅) (fun i hi _ => (eq i hi).symm)
    unfold f lossCount
    rw [le_antisymm a b]
  simpa only [finish] using bound U

end
end PCF
