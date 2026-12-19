import Conjectures.JointWordDrawLimit

/-! Assign each cycle a different slot of the ranked list, including
cycles of equal length. The assignment itself need not be canonical. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open scoped Classical
noncomputable section

variable {P J G : Type} {k m N : ℕ}

theorem slot_count (W : Perm (Fin (N+1))) (a : ℝ) :
    ((firstLetters W).filter (fun i => localMass W i = a)).card =
    ((range (firstLetters W).card).filter (fun i => rankedCycles N W i = a)).card := by
  let g (t : ℕ) := if (t : ℝ) / (N+1) = a then (1 : ℝ) else 0
  let l := (firstLetters W).toList.map (cycleLength W)
  let s := l.mergeSort (· ≥ ·)
  have he : s.length = (firstLetters W).card := by simp [s,l]
  have hc : (∑ i ∈ firstLetters W, g (cycleLength W i)) =
      ∑ i ∈ range s.length, g (s[i]?.getD 0) := by
    rw [ranked_list_sum, ((List.mergeSort_perm l (· ≥ ·)).map g).sum_eq]
    have h := List.sum_toFinset (g ∘ cycleLength W) (firstLetters W).nodup_toList
    rw [Finset.toList_toFinset] at h
    unfold l
    rw [List.map_map]
    exact h
  change (∑ i ∈ firstLetters W, if localMass W i = a then (1 : ℝ) else 0) =
    ∑ i ∈ range s.length, if rankedCycles N W i = a then 1 else 0 at hc
  rw [he] at hc
  simp only [← sum_filter,sum_const,nsmul_eq_mul,mul_one] at hc
  exact_mod_cast hc

theorem filter_count {V : Type} (s : Finset V) (F : V → ℝ) (a : ℝ) :
    Fintype.card {u : s // F u = a} = (s.filter (fun v => F v = a)).card := by
  rw [← Fintype.card_coe]
  apply Fintype.card_congr
  exact ⟨fun u => ⟨u.val,mem_filter.mpr ⟨u.val.property,u.property⟩⟩,
    fun v => ⟨⟨v.val,(mem_filter.mp v.property).1⟩,(mem_filter.mp v.property).2⟩,
    fun _ => rfl, fun _ => rfl⟩

theorem cycle_slots (W : Perm (Fin (N+1))) :
    ∃ e : ↥(firstLetters W) ≃ ↥(range (firstLetters W).card),
      ∀ i, rankedCycles N W (e i) = localMass W i := by
  let F := fun i : ↥(firstLetters W) => localMass W i
  let G := fun r : ↥(range (firstLetters W).card) => rankedCycles N W r
  have hc (a) : Fintype.card {i // F i = a} = Fintype.card {j // G j = a} :=
    (filter_count _ _ _).trans ((slot_count W a).trans (filter_count _ _ _).symm)
  let e := fun a => Fintype.equivOfCardEq (hc a)
  exact ⟨Equiv.ofFiberEquiv e,fun i => Equiv.ofFiberEquiv_map e i⟩


end
end FerayNonpower.Joint
