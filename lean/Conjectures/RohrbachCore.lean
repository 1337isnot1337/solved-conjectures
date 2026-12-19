import Conjectures.PostagePlan
import Conjectures.PostageScale
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FinCases

namespace Rohrbach
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N : ℕ} {C L c a : ℝ}
  {w u v : ℕ → ℝ} {A B : Finset ℤ}


def total (n : ℕ) (w : ℕ → ℝ) : ℝ := ∑ i ∈ range n, w i

def square (w : ℕ → ℝ) (s : ℕ) : ℝ := ∑ i ∈ range (s+1), w i * w (s-i)

structure Weights (n : ℕ) (w : ℕ → ℝ) : Prop where
  pos : ∀ i, 0 ≤ w i
  rich : ∀ s < n, 2 ≤ square w s

abbrev Labels (n : ℕ) (a : ℕ → ℕ) := Σ i : Fin n, Fin (a i.val)

variable {α : Type} [Fintype α] {f : α → ℕ}

def ascending (p : α × α) : Prop := Fintype.equivFin α p.1 < Fintype.equivFin α p.2

def edge (f : α → ℕ) (z : ℕ) (p : α × α) :=
  f p.1 + f p.2 = z ∧ ascending p

def pairs (f : α → ℕ) (z : ℕ) (p : α × α) :=
  f p.1 + f p.2 = z ∧ p.1 ≠ p.2

theorem edge_ne {p : α × α} (h : edge f z p) : p.1 ≠ p.2 :=
  fun he => h.2.ne (congrArg _ he)

theorem ordered_bound (f : α → ℕ) (z : ℕ) :
    num (pairs f z) ≤ 2 * num (edge f z) := by
  have h : ∀ p, pairs f z p → edge f z p ∨ edge f z p.swap := by
    intro p hp
    have hn := (Fintype.equivFin α).injective.ne hp.2
    rcases lt_or_gt_of_ne hn with hl|hl
    · exact .inl ⟨hp.1,hl⟩
    exact .inr ⟨by rw [Prod.fst_swap,Prod.snd_swap,add_comm];exact hp.1,hl⟩
  have hi : num (fun p : α × α => edge f z p.swap) ≤ num (edge f z) :=
    num_inj Prod.swap (fun _ hp => hp) (fun _ _ _ _ he => Prod.swap_injective he)
  exact (num_mono h).trans ((num_or _ _).trans (by omega))

end
end Rohrbach
