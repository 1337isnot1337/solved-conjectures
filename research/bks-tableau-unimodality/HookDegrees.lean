import HookCover
import HookVariables

/-!
# Missing degrees at a prime

The degrees admitting some surviving form are closed under addition.
Apply the hook bound to the missing degrees, truncated at the current step.
-/

namespace HookAudit.Forms
open MvPolynomial Finset Gaps

noncomputable section

variable {ι : Type} (w : ι → ℕ) (P : Ideal (Poly ι))

abbrev space := weightedHomogeneousSubmodule ℚ w

def missing (d : ℕ) := ∀ f ∈ space w d, f ∈ P

open Classical in
def absent (r : ℕ) := (range (r+1)).filter (missing w P)

theorem mem_absent {r d : ℕ} :
    d ∈ absent w P r ↔ d ≤ r ∧ missing w P d := by
  simp [absent]

theorem absent_closed [hp : P.IsPrime] (r : ℕ) : Closed (absent w P r) := by
  constructor
  · intro h
    exact hp.ne_top ((Ideal.eq_top_iff_one P).mpr
      (((mem_absent w P).mp h).2 1 (isWeightedHomogeneous_one ℚ w)))
  intro i hi j hj h
  obtain ⟨low,miss⟩ := (mem_absent w P).mp h
  have ni : ¬ ∀ f ∈ space w i, f ∈ P :=
    fun b => hi ((mem_absent w P).mpr ⟨by omega,b⟩)
  have nj : ¬ ∀ g ∈ space w j, g ∈ P :=
    fun b => hj ((mem_absent w P).mpr ⟨by omega,b⟩)
  push Not at ni nj
  obtain ⟨f,fi,nf⟩ := ni
  obtain ⟨g,gj,ng⟩ := nj
  exact (hp.mem_or_mem (miss (f*g) (IsWeightedHomogeneous.mul fi gj))).elim nf ng

open Classical in
theorem absent_next (r : ℕ) :
    (absent w P (r+1)).card = (absent w P r).card +
      (if missing w P (r+1) then 1 else 0) := by
  classical
  unfold absent
  rw [range_add_one,filter_insert]
  split
  · rw [card_insert_of_notMem]
    simp
  simp

variable [Fintype ι]

open Classical in
def lost := univ.filter (fun i : ι => (X i : Poly ι) ∈ P)

theorem lost_iff {i : ι} : i ∈ lost P ↔ (X i : Poly ι) ∈ P := by
  simp [lost]

theorem absent_bound [P.IsPrime] {k r : ℕ} (h : Cover w k) (hr : r ≤ k) :
    (absent w P r).card ≤ (lost P).card := by
  refine le_trans (h _ (absent_closed w P r)
    (fun _ m => ((mem_absent w P).mp m).1.trans hr)) (card_le_card ?_)
  intro i m
  have hi := ((mem_absent w P).mp (mem_filter.mp m).2).2
  exact (lost_iff P).mpr (hi _ (isWeightedHomogeneous_X ℚ w i))

end
end HookAudit.Forms
