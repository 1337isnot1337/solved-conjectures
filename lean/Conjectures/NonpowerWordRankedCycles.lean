import Conjectures.NonpowerWordRankedStationarity
import Conjectures.FerayWordRankedCycles

/-! Compatibility with the published Féray cycle statistic. The threshold
tests above count exactly the positive bins of the existing histogram,
including multiplicity. The already verified histogram theorem supplies
the equality with the sorted, zero-padded list. -/

namespace FerayNonpower

open Equiv Equiv.Perm Finset Filter Topology FerayConjugatePowerWord.Mixture
open scoped Classical
noncomputable section

variable {N n : ℕ}

theorem cycle_fraction (W : Perm (Fin (N+1))) (x : Fin (N+1)) :
    fraction (W.SameCycle x) = (cycleLength W x : ℝ) / (N+1) := by
  simp [fraction, Fintype.card_subtype, cycleLength]

theorem long_cycle_representative (W : Perm (Fin (N+1))) (x : Fin (N+1))
    {t : ℝ} (h : t ≤ fraction (W.SameCycle x)) :
    ∃ y ∈ firstLetters W, W.SameCycle x y ∧ t ≤ (cycleLength W y : ℝ) / (N+1) := by
  obtain ⟨y,hy,hmin⟩ := Set.exists_min_image {z | W.SameCycle x z} id
    (Set.toFinite _) ⟨x,SameCycle.refl _ _⟩
  have he : W.SameCycle x y := hy
  refine ⟨y,mem_filter.mpr ⟨mem_univ _,fun z hz => hmin z (he.trans hz)⟩,he,?_⟩
  have hr : W.SameCycle y = W.SameCycle x := by
    funext z
    exact propext ⟨he.trans,he.symm.trans⟩
  rwa [← cycle_fraction, hr]

theorem cycle_threshold (W : Perm (Fin (N+1))) (k : ℕ) {t : ℝ} (ht : 0 < t) :
    (∃ a : Fin (k+1) → Fin (N+1), (∀ i j, W.SameCycle (a i) (a j) → i = j) ∧
        ∀ i, t ≤ fraction (W.SameCycle (a i))) ↔
      k+1 ≤ thresholdCount N (cycleProfile W) t := by
  have hg (x : Fin (N+1)) (_ : x ∈ firstLetters W) : cycleLength W x ≤ N+1 := by
    unfold cycleLength
    simpa only [Fintype.card_fin] using card_le_univ (univ.filter (W.SameCycle x))
  rw [cycleProfile_firstLetters,thresholdCount_eq _ _ hg ht]
  let S := (firstLetters W).filter fun x => t ≤ (cycleLength W x : ℝ) / (N+1)
  change _ ↔ k+1 ≤ S.card
  conv => rhs; rw [← Fintype.card_coe, ← Fintype.card_fin (k+1)]
  constructor
  · rintro ⟨a,ha,hu⟩
    choose y hf hy hm using fun i => long_cycle_representative W (a i) (hu i)
    let g : Fin (k+1) → S := fun i => ⟨y i,mem_filter.mpr ⟨hf i,hm i⟩⟩
    refine Fintype.card_le_of_injective g ?_
    intro i j he
    have e : y i = y j := congrArg Subtype.val he
    exact ha i j ((hy i).trans (e.symm ▸ (hy j).symm))
  · intro hc
    obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le hc
    have first (i) : (g i).val ∈ firstLetters W := (mem_filter.mp (g i).property).1
    refine ⟨fun i => (g i).val,?_,?_⟩
    · intro i j h
      exact g.injective (Subtype.ext (le_antisymm ((mem_filter.mp (first i)).2 _ h)
        ((mem_filter.mp (first j)).2 _ h.symm)))
    · intro i
      rw [cycle_fraction]
      exact (mem_filter.mp (g i).property).2

theorem blockRanks_eq_rankedCycles (N : ℕ) (W : Perm (Fin (N+1))) :
    blockRanks W.SameCycle = rankedCycles N W := by
  rw [← histogramRanks_perm]
  funext k
  unfold blockRanks histogramRanks
  apply congrArg sSup
  ext t
  exact or_congr Iff.rfl (and_congr_right (fun h => cycle_threshold W k h))

/-- The original ranked-cycle test, evaluated on the general word in degree
N+1 before and after all independent switches of one selected letter. -/
theorem original_ranked_stationarity [NeZero n] {w : Fin n → Bool} (hw : NonPower w)
    (b : Bool) {F : (ℕ → ℝ) → ℝ} (hF : Continuous F) :
    Tendsto (fun N : ℕ => uniformMean (fun g : Bool → Perm (Fin (N+1)) =>
      (oneCut^[occurrences w b n] (fun W => F (rankedCycles N W))) (prefixPerm w g n) -
        F (rankedCycles N (prefixPerm w g n)))) atTop (𝓝 0) := by
  have ht : Tendsto (fun N : ℕ => N+1) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_succ _) tendsto_id
  have h := (ranked_stationarity hw b hF).comp ht
  have e (m : ℕ) : rankTest (N := m+1) F = fun W => F (rankedCycles m W) := by
    funext W
    rw [rankTest, blockRanks_eq_rankedCycles]
  simpa only [Function.comp_def,e] using h

end
end FerayNonpower
