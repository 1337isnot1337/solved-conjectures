import Conjectures.NonpowerWordMark

/-! Exact size bias at a uniform vertex. Any statistic of the normalized
length of that vertex's cycle can be evaluated from the existing ranked
list by weighting each entry by its own mass. -/

namespace FerayNonpower

open Equiv Equiv.Perm Finset FerayConjugatePowerWord.Mixture
open scoped Classical
noncomputable section

variable {N : ℕ}

theorem mass_by_first (W : Perm (Fin (N+1))) (f : ℝ → ℝ) (j : Fin (N+1)) :
    f (localMass W j) =
      ∑ i ∈ firstLetters W, if W.SameCycle i j then f (localMass W i) else 0 := by
  obtain ⟨x,hx,he,_⟩ := long_cycle_representative W j (le_refl _)
  rw [sum_eq_single_of_mem x hx, ite_eq_left he.symm]
  · have h : W.SameCycle j = W.SameCycle x := by
      funext y
      exact propext ⟨he.symm.trans,he.trans⟩
    unfold localMass
    rw [← cycle_fraction,← cycle_fraction,h]
  · intro i hi hne
    apply ite_eq_right
    intro hi'
    exact hne (le_antisymm ((mem_filter.mp hi).2 _ (hi'.trans he))
      ((mem_filter.mp hx).2 _ (he.symm.trans hi'.symm)))

theorem mean_by_first (W : Perm (Fin (N+1))) (f : ℝ → ℝ) :
    uniformMean (fun j => f (localMass W j)) =
      ∑ i ∈ firstLetters W, localMass W i * f (localMass W i) := by
  unfold uniformMean
  rw [sum_congr rfl (fun j _ => mass_by_first W f j)]
  rw [sum_comm, Finset.sum_div]
  apply sum_congr rfl
  intro i _
  rw [← sum_filter,sum_const,nsmul_eq_mul,Fintype.card_fin,Nat.cast_succ]
  change ((cycleLength W i : ℝ) * f (localMass W i)) / (N+1) = _
  unfold localMass
  rw [div_mul_eq_mul_div]

theorem ranked_list_sum (l : List ℕ) (f : ℕ → ℝ) :
    (∑ k ∈ range l.length, f (l[k]?.getD 0)) = (l.map f).sum := by
  rw [← Fin.sum_univ_eq_sum_range]
  have hl : (∑ i : Fin l.length, f (l.get i)) = (l.map f).sum := by
    change (∑ i, (f ∘ l.get) i) = _
    rw [← List.sum_ofFn,← List.map_ofFn,List.ofFn_get]
  refine Eq.trans (sum_congr rfl ?_) hl
  intro i _
  rw [List.getElem?_eq_getElem i.isLt]
  rfl

theorem mean_by_ranks (W : Perm (Fin (N+1))) (f : ℝ → ℝ) :
    uniformMean (fun j => f (localMass W j)) =
      ∑ i ∈ range (firstLetters W).card, rankedCycles N W i * f (rankedCycles N W i) := by
  let g (t : ℕ) := ((t : ℝ) / (N+1)) * f ((t : ℝ) / (N+1))
  let l := (firstLetters W).toList.map (cycleLength W)
  let s := l.mergeSort (· ≥ ·)
  have he : s.length = (firstLetters W).card := by simp [s,l]
  rw [mean_by_first,← he]
  change ∑ i ∈ firstLetters W, g (cycleLength W i) =
    ∑ i ∈ range s.length, g (s[i]?.getD 0)
  rw [ranked_list_sum, ((List.mergeSort_perm l (· ≥ ·)).map g).sum_eq]
  have h := List.sum_toFinset (g ∘ cycleLength W) (firstLetters W).nodup_toList
  rw [Finset.toList_toFinset] at h
  unfold l
  rw [List.map_map]
  exact h

theorem ranked_zero (W : Perm (Fin (N+1))) {k : ℕ} (hk : (firstLetters W).card ≤ k) :
    rankedCycles N W k = 0 := by
  let s := ((firstLetters W).toList.map (cycleLength W)).mergeSort (· ≥ ·)
  have he : s.length ≤ k := by simpa [s] using hk
  change ((s[k]?.getD 0 : ℝ) / (N+1)) = 0
  rw [List.getElem?_eq_none he]
  simp

end
end FerayNonpower
