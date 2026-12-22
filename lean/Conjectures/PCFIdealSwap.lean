import Conjectures.PCFIdealVariation
import Conjectures.PCFIdealExpose

/-! Pair the sample points compatible with two extensions of the
same observations. Their images differ on at most two vertices. -/

namespace PCF
open Finset Real
noncomputable section

variable {V D : Type} [DecidableEq V] [DecidableEq D]

open scoped Classical
variable {Ω : Type} [Fintype Ω] {M : System V D} {F : Ω → V → Option D}
  {x y : V} {c d : D} {Q : ℕ}


theorem System.Law.swap_exposed (h : M.Law F) {S : Finset V} {ω ν : Ω}
    (x : V) (U : Finset V) (eq : Agrees F S ω ν) :
    |exposed F (Insert.insert x S) (lossCount F U) ω - exposed F (Insert.insert x S) (lossCount F U) ν| ≤ 4 := by
  obtain ⟨c,hc⟩ := h.full ω x
  obtain ⟨d,hd⟩ := h.full ν x
  obtain ⟨e,he⟩ := h.swap x c ((h.valid ω).listed _ _ hc) d ((h.valid ν).listed _ _ hd)
  have extn : Agrees F (Insert.insert x S) (e ω) ν := by
    intro i hi
    rw [he]
    by_cases hx : i = x
    · subst i
      simp [M.member,hc,hd]
    have eh := eq i ((mem_insert.mp hi).resolve_left hx)
    by_cases m : i ∈ M.group x
    · obtain ⟨a,ha⟩ := h.full ω i
      have ac : a ≠ c := fun u =>
        hx ((h.valid ω).inj x i m c hc (ha.trans (congrArg some u)))
      have ad : a ≠ d := fun u =>
        hx ((h.valid ν).inj x i m d hd (eh.symm.trans (ha.trans (congrArg some u))))
      rw [ite_eq_left m,← eh,ha,Option.map_some,Equiv.swap_apply_of_ne_of_ne ac ad]
    rw [ite_eq_right m,eh]
  have perm (ρ : Ω) : ρ ∈ viewFiber F (Insert.insert x S) ω ↔ e ρ ∈ viewFiber F (Insert.insert x S) ν := by
    rw [← extn.fiber_eq,mem_fiber,mem_fiber]
    refine forall_congr' fun i => forall_congr' fun _ => ?_
    obtain ⟨a,ha⟩ := h.full ω i
    obtain ⟨b,hb⟩ := h.full ρ i
    rw [he,he,ha,hb]
    by_cases m : i ∈ M.group x <;> simp [m]
  have trans (f : Ω → ℝ) : exposed F (Insert.insert x S) (fun ρ => f (e ρ)) ω =
      exposed F (Insert.insert x S) f ν := by
    rw [exposed,exposed,card_equiv e perm]
    congr 1
    exact sum_equiv e perm (fun _ _ => rfl)
  rw [← trans]
  exact exposed_diff (fun ρ _ => h.swap_loss U (he ρ))

end
end PCF
