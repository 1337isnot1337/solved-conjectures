import Conjectures.CompoundTraceJSVOrbit

/-!
# Exchange the two colours on cycles meeting a chosen set of columns

Permutations take a column to its matched row. A pair of permutations
specifies alternating cycles, including common edges as fixed points.
Switching labels on any union of these cycles preserves product weights.
-/

namespace CompoundTrace.RandomTape.JSV
open Equiv Equiv.Perm Finset
open scoped Classical
noncomputable section

abbrev Matching (n : ℕ) := Perm (Fin n)
abbrev Duo (n : ℕ) := Matching n × Matching n

variable {n : ℕ}

def next (p : Duo n) := p.1⁻¹ * p.2

theorem next_edge (p : Duo n) (j : Fin n) : p.1 (next p j) = p.2 j := by
  simp [next]

theorem precede_edge (p : Duo n) (j : Fin n) : p.2 ((next p)⁻¹ j) = p.1 j := by
  simp [next]

def meet (s : Finset (Fin n)) (p : Duo n) (j : Fin n) :=
  ∃ i ∈ s, (next p).SameCycle i j

theorem meet_step (s : Finset (Fin n)) (p : Duo n) (j : Fin n) :
    meet s p (next p j) ↔ meet s p j := by
  simp only [meet,sameCycle_apply_right]

theorem meet_back (s : Finset (Fin n)) (p : Duo n) (j : Fin n) :
    meet s p ((next p)⁻¹ j) ↔ meet s p j := by
  simpa using (meet_step s p ((next p)⁻¹ j)).symm

private def choose (p : Duo n) (P : Fin n → Prop)
    (stable : ∀ j, P (next p j) ↔ P j) : Matching n where
  toFun j := if P j then p.2 j else p.1 j
  invFun i := if P (p.1.symm i) then p.2.symm i else p.1.symm i
  left_inv j := by
    have h : P (p.1.symm (p.2 j)) ↔ P j := stable j
    by_cases e : P j <;> simp [e,h]
  right_inv i := by
    have h : P (p.1.symm i) ↔ P (p.2.symm i) := by simpa [next] using stable (p.2.symm i)
    by_cases e : P (p.2.symm i) <;> simp [h,e]

def exchange (s : Finset (Fin n)) (p : Duo n) : Duo n :=
  (choose p (meet s p) (meet_step s p),choose p (fun j => ¬ meet s p j)
    (fun j => not_congr (meet_step s p j)))

theorem exchange_on {s : Finset (Fin n)} {p : Duo n} {j : Fin n} (h : meet s p j) :
    (exchange s p).1 j = p.2 j ∧ (exchange s p).2 j = p.1 j := by
  simp [exchange,choose,h]

theorem exchange_off {s : Finset (Fin n)} {p : Duo n} {j : Fin n} (h : ¬ meet s p j) :
    (exchange s p).1 j = p.1 j ∧ (exchange s p).2 j = p.2 j := by
  simp [exchange,choose,h]

theorem exchange_next (s : Finset (Fin n)) (p : Duo n) (j : Fin n) :
    (next (exchange s p)) j = if meet s p j then (next p)⁻¹ j else next p j := by
  apply (exchange s p).1.injective
  rw [next_edge]
  split
  · next h =>
    rw [(exchange_on h).2,(exchange_on ((meet_back s p j).mpr h)).1,precede_edge]
  · next h =>
    rw [(exchange_off h).2,(exchange_off (mt (meet_step s p j).mp h)).1,next_edge]

theorem exchange_same (s : Finset (Fin n)) (p : Duo n) (a b : Fin n) :
    (next (exchange s p)).SameCycle a b ↔ (next p).SameCycle a b := by
  constructor
  · intro h
    refine same_cycle_closed h (SameCycle.refl (next p) a) ?_
    intro j hj
    rw [exchange_next]
    split
    · exact hj.symm_apply_right
    exact hj.apply_right
  intro h
  refine same_cycle_closed h (SameCycle.refl (next (exchange s p)) a) ?_
  intro j hj
  by_cases e : meet s p j
  · rw [← sameCycle_apply_right,exchange_next,ite_eq_left ((meet_step s p j).mpr e),
      show (next p)⁻¹ (next p j) = j by simp]
    exact hj
  have hi := hj.apply_right
  rw [exchange_next,ite_eq_right e] at hi
  exact hi

theorem exchange_twice (s : Finset (Fin n)) : Function.Involutive (exchange s) := by
  intro p
  have h (j : Fin n) : meet s (exchange s p) j ↔ meet s p j := by
    simp only [meet,exchange_same]
  have at_j (j : Fin n) :
      (exchange s (exchange s p)).1 j = p.1 j ∧ (exchange s (exchange s p)).2 j = p.2 j := by
    by_cases e : meet s p j
    · obtain ⟨a,b⟩ := exchange_on ((h j).mpr e)
      exact ⟨a.trans (exchange_on e).2,b.trans (exchange_on e).1⟩
    obtain ⟨a,b⟩ := exchange_off (mt (h j).mp e)
    exact ⟨a.trans (exchange_off e).1,b.trans (exchange_off e).2⟩
  exact Prod.ext (Equiv.ext fun j => (at_j j).1) (Equiv.ext fun j => (at_j j).2)

end
end CompoundTrace.RandomTape.JSV
