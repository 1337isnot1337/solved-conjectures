import Conjectures.JointWordStability
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-! From finite tests on cyclically reduced representatives to the trace
separation required by the joint stability estimate. Both orientations
are considered, including the potential reflection of a circuit into itself. -/

namespace FerayNonpower.Joint

open Finset
open scoped Classical
noncomputable section

namespace Circuits

variable {I A : Type*} (c : Circuits I A)

def forward (i : I) (k : ℕ) := c.name ((c.next ^ k) i)
def backward (i : I) (k : ℕ) := c.back ((c.next.symm ^ k) i)

/-- Each circuit is a shortest root. Distinct circuits of equal length must
differ at some letter in both orientations, allowing all starting positions. -/
structure Roots (len : I → ℕ) : Prop where
  free : ∀ a, a ≠ c.flip a
  pos : ∀ i, 0 < len i
  closes : ∀ i, (c.next ^ len i) i = i
  least : ∀ i d, 0 < d → (c.next ^ d) i = i → len i ≤ d
  primitive : ∀ i j, c.next.SameCycle i j →
    (∀ k < len i, c.forward i k = c.forward j k) → i = j
  distinct : ∀ i j, len i = len j →
    (∀ k < len i, c.forward i k = c.forward j k) → c.next.SameCycle i j
  distinctInv : ∀ i j, len i = len j →
    (∀ k < len i, c.forward i k = c.backward j k) → c.next.SameCycle i j

variable {c} {len : I → ℕ}

theorem Roots.period (h : c.Roots len) (i : I) : Function.Periodic (c.forward i) (len i) := by
  intro k
  rw [forward, pow_add, Equiv.Perm.mul_apply, h.closes]
  rfl

theorem Roots.period_inv (h : c.Roots len) (i : I) :
    Function.Periodic (c.backward i) (len i) := by
  intro k
  have hr : (c.next.symm ^ len i) i = i := by
    rw [← Equiv.Perm.inv_def,inv_pow,Equiv.Perm.inv_def]
    rw [Equiv.symm_apply_eq,h.closes]
  rw [backward,pow_add,Equiv.Perm.mul_apply,hr]
  rfl

theorem Roots.shortest (h : c.Roots len) (i : I) {d : ℕ} (hd : 0 < d)
    (hp : Function.Periodic (c.forward i) d) : len i ≤ d := by
  apply h.least i d hd
  symm
  apply h.primitive i _ Equiv.Perm.SameCycle.rfl.pow_right
  intro k _
  have he := (hp k).symm
  simpa only [forward,pow_add,Equiv.Perm.mul_apply] using he

variable [Finite I]

theorem Roots.shortest_inv (h : c.Roots len) (i : I) {d : ℕ} (hd : 0 < d)
    (hp : Function.Periodic (c.backward i) d) : len i ≤ d := by
  apply h.shortest i hd
  intro k
  have hc : c.next.SameCycle i ((c.next ^ (k + d + 1)) i) :=
    Equiv.Perm.SameCycle.rfl.pow_right
  obtain ⟨m,hm⟩ := hc.inv.exists_nat_pow_eq
  rw [Equiv.Perm.inv_def] at hm
  have he := c.invol.injective (hp m)
  change c.name (c.next.symm ((c.next.symm ^ (m + d)) i)) =
    c.name (c.next.symm ((c.next.symm ^ m) i)) at he
  rw [Nat.add_comm m d, pow_add, Equiv.Perm.mul_apply,hm,
    pow_succ', Equiv.Perm.mul_apply, Equiv.symm_apply_apply] at he
  have hu : (c.next.symm ^ d) (c.next ((c.next ^ (k + d)) i)) =
      c.next ((c.next ^ k) i) := by
    rw [← Equiv.Perm.inv_def, inv_pow, Equiv.Perm.inv_def, Equiv.symm_apply_eq,
      ← Equiv.Perm.mul_apply, ← pow_succ', ← Equiv.Perm.mul_apply, ← pow_succ, ← Equiv.Perm.mul_apply, ← pow_add,
      show k + d + 1 = d + 1 + k by omega]
  rw [hu,Equiv.symm_apply_apply] at he
  exact he.symm

/-- A reflection would either fix a phase or reverse a single letter. -/
theorem Roots.no_reflection (h : c.Roots len) (i j : I)
    (hc : c.next.SameCycle i j) (he : ∀ k, c.forward i k = c.backward j k) : False := by
  obtain ⟨n,hn⟩ := hc.exists_nat_pow_eq
  clear hc
  induction n using Nat.twoStepInduction generalizing i j with
  | zero =>
    have hij : i = j := by simpa using hn
    subst j
    exact c.reduced i (by simpa [forward,backward,back] using he 0)
  | one =>
    have hij : c.next i = j := by simpa using hn
    subst j
    exact h.free (c.name i) (by simpa [forward,backward,c.back_next] using he 0)
  | more n ih _ =>
    apply ih (c.next i) (c.next.symm j)
    · intro k
      simpa only [forward,backward,pow_succ,Equiv.Perm.mul_apply] using he (k+1)
    · rw [← hn,pow_succ',Equiv.Perm.mul_apply,Equiv.symm_apply_apply,pow_succ,
        Equiv.Perm.mul_apply]

theorem Roots.traces (h : c.Roots len) : c.DistinctTraces := by
  constructor
  · intro i j he
    have heq : c.forward i = c.forward j := funext he
    have hn : len i = len j := by
      apply le_antisymm
      · exact h.shortest i (h.pos j) (by rw [heq]; exact h.period j)
      · exact h.shortest j (h.pos i) (by rw [← heq]; exact h.period i)
    exact h.primitive i j (h.distinct i j hn fun k _ => he k) (fun k _ => he k)
  · intro i j he
    have heq : c.forward i = c.backward j := funext he
    have hn : len i = len j := by
      apply le_antisymm
      · exact h.shortest i (h.pos j) (by rw [heq]; exact h.period_inv j)
      · exact h.shortest_inv j (h.pos i) (by rw [← heq]; exact h.period i)
    exact h.no_reflection i j (h.distinctInv i j hn fun k _ => he k) he

omit [Finite I] in
/-- Finite tests on the root circuits suffice for uniform stability. -/
theorem Roots.stability [Fintype I] [Fintype A] {C : Type*} [Fintype C] [Nonempty C]
    (h : c.Roots len) {target : A → Bool} (ht : ∀ a, target (c.flip a) = !target a)
    (r : A → I → Equiv.Perm C) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p : (I → C) → ℝ, totalMass p = 1 → (∀ x, 0 ≤ p x) →
      c.excess target p ≤ δ → c.Near r p δ → distance p < ε :=
  Circuits.stability h.traces ht r he

end Circuits

end
end FerayNonpower.Joint
