import Conjectures.ABSSLabelExcess
import Conjectures.ABSSLabelTail

/-! The event for one row block reads precisely the assignments used by its two estimates. -/

namespace ABSS.Label
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : Board V} {S : State G}
  {g : V → V} {b C B d Q p K : ℝ} {e : V → V → ℝ}
  {π : V → (V → V) → ℝ}

def event (S : State G) (g : V → V) (e : V → V → ℝ) (b C K : ℝ)
    (z : V) (ω : V → V → V) :=
  fail S g e z (ω (G.g z)) ∨ 2*level b C K < total S g b z ω

theorem event_rare (ready : Ready S B d Q p K e) (r : Rows S g b C e)
    (budget : Budget B d Q p K b C) (draw : Law S π) (z : V) :
    chance (law π) (event S g e b C K z) ≤ (4*B+1)*risk b C K := by
  have l := (law_coord (fun i => (draw i).one) (G.g z) (fail S g e z)).trans_le
    (failed ready r budget draw z)
  have h := overflow ready r budget draw z
  exact ((chance_or (law_nonneg (fun i => (draw i).nn)) _ _).trans (add_le_add l h)).trans_eq
    (by ring)

theorem event_reads (r : Rows S g b C e) (K : ℝ) (z : V) (ω η : V → V → V)
    (same : ∀ i ∈ read G (G.g z), ω i = η i) :
    event S g e b C K z ω ↔ event S g e b C K z η := by
  have home := same (G.g z) (by simp)
  have h : total S g b z ω = total S g b z η := by
    exact sum_congr rfl fun y hy => by rw [home,same _ (mem_read.mpr (Or.inr (r.link hy)))]
  rw [event,event,h,home]

end
end ABSS.Label
