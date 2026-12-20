import Conjectures.JointWordSameRoot

/-! Conjugation relabels the cycles, while inversion leaves them in place.
The label correspondence may depend on the input permutations. -/

namespace FerayNonpower.Joint

open Finset Equiv FerayConjugatePowerWord.Mixture
open scoped Classical
noncomputable section

variable {n N : ℕ}

theorem SameRoot.length_equiv {W V : Perm (Fin n)} (h : SameRoot W V) :
    ∃ e : Perm (Fin n), ∀ i, cycleLength W i = cycleLength V (e i) := by
  have aux {U : Perm (Fin n)} (hc : IsConj W U) :
      ∃ e : Perm (Fin n), ∀ i, cycleLength W i = cycleLength U (e i) := by
    obtain ⟨e,rfl⟩ := isConj_iff.mp hc
    exact ⟨e,fun i => (cycleLength_conjugate W e i).symm⟩
  rcases h with h | h
  · exact aux h
  obtain ⟨e,he⟩ := aux h
  refine ⟨e,fun i => (he i).trans ?_⟩
  simp only [cycleLength,Perm.sameCycle_inv]

theorem SameRoot.profile {W V : Perm (Fin n)} (h : SameRoot W V) :
    cycleProfile W = cycleProfile V := by
  obtain ⟨e,he⟩ := h.length_equiv
  funext t
  apply Fintype.sum_equiv e
  intro i
  rw [he]

variable {W V : Perm (Fin (N+1))}

theorem SameRoot.local_mean (h : SameRoot W V) (f : ℝ → ℝ) :
    (uniformMean fun i => f (localMass W i)) = uniformMean fun i => f (localMass V i) := by
  obtain ⟨e,he⟩ := h.length_equiv
  rw [← mean_equiv e (fun i => f (localMass V i))]
  simp only [localMass,he]

/-- The local averages recover all the separating power sums of the ranking. -/
theorem SameRoot.ranked (h : SameRoot W V) : rankedCycles N W = rankedCycles N V := by
  by_contra hne
  obtain ⟨k,hk⟩ := moment_separates (ranked_subPartition W) (ranked_subPartition V) hne
  have eqn (U : Perm (Fin (N+1))) :
      massMoment k (rankedCycles N U) = uniformMean (fun i => (localMass U i)^(k+1)) := by
    rw [local_average U (fun x => x^(k+1))]
    exact tsum_congr fun _ => pow_succ' _ (k+1)
  exact hk ((eqn W).trans ((h.local_mean (fun x => x^(k+1))).trans (eqn V).symm))

end
end FerayNonpower.Joint
