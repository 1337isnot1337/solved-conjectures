import Conjectures.PathPairSwitch
import Conjectures.PathPairLayout
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace PathPair
open Finset Function SimpleGraph
open scoped Classical
noncomputable section

variable {I W : Type} [Fintype W] {b d n Q m : ℕ} {N : ℕ → W → W}

variable {q : Fin d → ℕ}

def cut (z : Word q) (k : ℕ) (w : Word q) : Word q :=
  fun j => if j.val = k then z j else w j

theorem cut_eq {k : ℕ} {z x y : Word q} :
    cut z k x = cut z k y ↔ ∀ j, j.val ≠ k → x j = y j := by
  constructor
  · intro h j hj
    simpa [cut,hj] using congrFun h j
  · intro h
    funext j
    by_cases e : j.val = k
    · simp [cut,e]
    simp [cut,e,h j e]

theorem cut_id (z : Word q) {k : ℕ} (h : d ≤ k) :
    cut z k = id := by
  funext w j
  have a : j.val ≠ k := by omega
  exact ite_eq_right a

theorem cut_link (z : Word q) {a c : ℕ} (h : a ≠ c ∨ d ≤ a) :
    Injective (fun x => (cut z a x,cut z c x)) := by
  intro x y e
  obtain ⟨u,v⟩ := Prod.mk.inj e
  funext j
  by_cases eq : j.val = a
  · exact cut_eq.mp v j (by omega)
  exact cut_eq.mp u j eq

theorem cut_cap (z : Word q) (h : ∀ k, q k ≤ Q) (hQ : 0 < Q) (a : ℕ) :
    Cap (cut z a) Q := by
  by_cases e : a < d
  · let k : Fin d := ⟨a,e⟩
    have u : Cap (cut z a) (q k) := by
      refine Cap.of_fin (u := fun w => w k) ?_
      intro x y eq
      funext j
      by_cases h : j.val = a
      · have e' : j = k := Fin.ext h
        subst j
        exact (Prod.mk.inj eq).2
      exact cut_eq.mp (Prod.mk.inj eq).1 j h
    exact fun x => (u x).trans (h k)
  rw [cut_id z (by omega)]
  have t : Cap (id : Word q → Word q) 1 :=
    Cap.of_fin (u := fun _ => 0) (fun _ _ r => (Prod.mk.inj r).1)
  exact fun x => (t x).trans hQ
end
end PathPair
