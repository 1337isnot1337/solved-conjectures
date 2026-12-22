import Conjectures.UlamPrepareTrim

namespace Ulam.Moment
open Finset Function Filter Real Ulam.Many UnavoidablePartite UnavoidableBranching
open scoped Classical
noncomputable section

variable {n m k K : ℕ} {S T : Finset (Fin 3 → Fin n)} {Q : System (Fin n)}
    {z d : ℝ} {x y w : Fin n}

theorem orient {bad : Finset (Fin n) → Prop} [DecidablePred bad]
    (tr : Triple Q) (mass : m ≤ 2*Q.card) (few : 8*(Q.filter bad).card ≤ m)
    (P : (Fin 3 → Fin n) → Prop)
    (choice : ∀ e ∈ Q, ¬bad e → ∃ t, edge t = e ∧ P t) :
    ∃ S : Finset (Fin 3 → Fin n), InHost S Q ∧ m ≤ 108*S.card ∧ ∀ t ∈ S, P t := by
  let T := Q.filter fun e => ¬bad e
  have t : Triple T := fun e he => tr e (mem_filter.mp he).1
  obtain ⟨S,loss,part,good⟩ := roles t P
    (fun e he => choice e (mem_filter.mp he).1 (mem_filter.mp he).2)
  have sum : (Q.filter bad).card + T.card = Q.card := card_filter_add_card_filter_not _
  refine ⟨S,⟨part,fun e he => (mem_filter.mp (good e he).1).1⟩,by omega,
    fun e he => (good e he).2⟩

theorem trim_keeps (initial : m ≤ 108*S.card) (hz : 0 ≤ z)
    (cost : ((rows (row S)).card:ℝ)*z ≤ 3*c*m) :
    c*m ≤ ((trim S z).card:ℝ) := by
  have a : (m:ℝ) ≤ 108*S.card := by exact_mod_cast initial
  have b := trim_loss S hz
  unfold c at *
  linarith only [cost,a,b,Nat.cast_nonneg (α:=ℝ) m]

end
end Ulam.Moment
