import Conjectures.UlamSpread

namespace Ulam
open Finset Function
open scoped Classical
noncomputable section

variable {V : Type} {n k m r : ℕ}
variable {H K : Fin k → System V} {F : System V}

namespace Duo
open Ulam.Embed
variable [DecidableEq V] {Q R A B : System V} {T : Finset V} {z : ℕ} {p : Equiv.Perm V} {x y : V}

theorem forest [Fintype V] (q : Duo.Pairs Q) (r : Duo.Pairs R)
    (support : 2*z ≤ (supp Q).card) (many : 2*z*Fintype.card V < R.card) :
    Hit Q R z := by
  obtain ⟨A,sub,ne,d⟩ := prune many
  have family (i : ℕ) (le : i ≤ z) :
      ∃ F ⊆ Q, F.card = i ∧ ∃ p : Equiv.Perm V, Carries p F A := by
    induction i with
    | zero => exact ⟨∅,empty_subset _,card_empty,Equiv.refl _,by simp [Carries]⟩
    | succ i ih =>
      obtain ⟨F,f,card,p,c⟩ := ih (by omega)
      have sm : (supp F).card ≤ i*2 := by
        simpa only [card] using support_bound (fun e he => q e (f he))
      obtain ⟨x,y,fresh,diff,h⟩ := extra (F:=F) q (by omega)
      obtain ⟨g,into⟩ := spread (R:=A) (fun e he => r e (sub he)) ne
        (fun v hv => lt_of_le_of_lt (show (supp F).card ≤ 2*z by omega) (d v hv)) c fresh diff
      have free : ({x,y} : Finset V) ∉ F :=
        fun m => fresh (cover m (mem_insert_self _ _))
      exact ⟨_,insert_subset h f,by rw [card_insert_of_notMem free,card],g,into⟩
  obtain ⟨F,f,card,p,c⟩ := family z le_rfl
  exact ⟨F,f,p,fun e he => sub (c e he),by rw [card]⟩

end Duo

end
end Ulam
