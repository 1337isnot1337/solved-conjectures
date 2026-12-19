import Conjectures.JointWordTransport
import Conjectures.JointWordCircuits

/-! The equality case of the counting argument for a whole family of signed words.
Compare phases by following the same generator name without backtracking.
The traces can agree in the same orientation or in opposite orientations. -/

namespace FerayNonpower.Joint

open Finset
open scoped Classical
noncomputable section

namespace Circuits

variable {I A C : Type*} (c : Circuits I A)

/-- Forward periodic strings identify the starting phase, and no forward
string equals a backward string. The two tests apply across circuits too. -/
structure DistinctTraces : Prop where
  same : ∀ i j, (∀ k : ℕ, c.name ((c.next ^ k) i) = c.name ((c.next ^ k) j)) → i = j
  opposite : ∀ i j, ¬∀ k : ℕ, c.name ((c.next ^ k) i) = c.back ((c.next.symm ^ k) j)

variable [Fintype I] [Fintype C] {c} {p : (I → C) → ℝ}
  {r : A → I → Equiv.Perm C}

private theorem advances
    (hd : ∀ a, Factors p (fun k => decide (k ∈ c.port a)))
    (hm : ∀ a, Paired p (c.port a) (c.move a) (r a))
    {i j : I} (h : Together p i j) :
    c.name i = c.name j ∧ Together p (c.next i) (c.next j) ∨
    c.name i = c.back j ∧ Together p (c.next i) (c.next.symm j) := by
  have hi : i ∈ c.port (c.name i) := by simp
  have hj := (h.mem (hd _)).mp hi
  have hh := h.step (hd _) hi (hm _)
  rw [c.move_mem hi,c.go_name,c.move_mem hj] at hh
  rcases (c.mem_port _ _).mp hj with hj|hj
  · rw [← hj,c.go_name] at hh
    exact Or.inl ⟨hj.symm,hh⟩
  · rw [← hj,c.go_back] at hh
    exact Or.inr ⟨hj.symm,hh⟩

theorem separates
    (hd : ∀ a, Factors p (fun k => decide (k ∈ c.port a)))
    (hm : ∀ a, Paired p (c.port a) (c.move a) (r a))
    (hc : c.DistinctTraces) (i j : I) (h : Together p i j) : i = j := by
  rcases advances hd hm h with ⟨e,b⟩|⟨e,b⟩
  · apply hc.same i j
    have aux (k : ℕ) : c.name ((c.next ^ k) i) = c.name ((c.next ^ k) j) ∧
        Together p (c.next ((c.next ^ k) i)) (c.next ((c.next ^ k) j)) := by
      induction k with
      | zero => simpa using And.intro e b
      | succ k ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
        rcases advances hd hm ih.2 with ha|⟨he,_⟩
        · exact ha
        · have hf := c.reduced (c.next ((c.next ^ k) i))
          rw [c.back_next, ← ih.1, ← c.back_next] at he
          exact (hf he).elim
    exact fun k => (aux k).1
  · exfalso
    apply hc.opposite i j
    have aux (k : ℕ) : c.name ((c.next ^ k) i) = c.back ((c.next.symm ^ k) j) ∧
        Together p (c.next ((c.next ^ k) i)) (c.next.symm ((c.next.symm ^ k) j)) := by
      induction k with
      | zero => simpa using And.intro e b
      | succ k ih =>
        rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
        rcases advances hd hm ih.2 with ⟨he,_⟩|ha
        · have hf := c.reduced (c.next ((c.next ^ k) i))
          rw [c.name_prev, ← ih.1, ← c.back_next] at he
          exact (hf he).elim
        · exact ha
    exact fun k => (aux k).1

variable [Fintype A]

/-- A limiting row type has independent colors at all phases, even across
different words, as soon as paired projections agree and counting gives the
upper bound on the total entropy of the signed lists. -/
theorem phase_product (hp : totalMass p = 1) (h : ∀ x, 0 ≤ p x)
    (hc : c.DistinctTraces) (hm : ∀ a, Paired p (c.port a) (c.move a) (r a))
    (hu : ∑ a, projectedEntropy p (c.port a) ≤ 2 * projectedEntropy p univ)
    (x : I → C) : p x = ∏ i, cylinder p x {i} :=
  product_of_separation hp (separates (factors_of_cover hp h c.twofold hu) hm hc) x

end Circuits

end
end FerayNonpower.Joint
