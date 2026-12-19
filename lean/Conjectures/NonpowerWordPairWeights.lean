import Conjectures.NonpowerWordRankMoves

/-! Two independent hits in size-biased order. Treat the diagonal by
subtracting the entire same-cycle contribution before replacing it
with the conditional average over offsets. Equal sizes are allowed. -/

namespace FerayNonpower

open Equiv Equiv.Perm Finset Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open scoped Classical
noncomputable section

variable {N : ℕ}

def rankPairMean (m : ℕ) (x : ℕ → ℝ) (f : ℕ → ℕ → ℝ) :=
  ∑ i ∈ range m, x i * ∑ j ∈ range m, x j * f i j

def gridParts (N : ℕ) (a : ℝ) := ⌊a * (N+1)⌋₊

def offsetMean (l : ℕ) (f : ℕ → ℝ) := (∑ d ∈ range l, f d) / l

theorem local_grid (W : Perm (Fin (N+1))) (v : Fin (N+1)) :
    gridParts N (localMass W v) = cycleLength W v := by
  rw [gridParts,localMass,div_mul_cancel₀ _ (by positivity),Nat.floor_natCast]

theorem conditional_pair (W : Perm (Fin (N+1))) (v : Fin (N+1)) (g : ℝ → ℝ)
    (f : ℕ → ℝ) :
    ((∑ j ∈ range (cycleLength W v), f j) +
       ∑ u ∈ univ.filter (fun u => ¬ W.SameCycle v u), g (localMass W u)) / (N+1) =
    uniformMean (fun u => g (localMass W u)) +
      localMass W v * (offsetMean (cycleLength W v) f - g (localMass W v)) := by
  have h : (∑ u ∈ univ.filter (W.SameCycle v), g (localMass W u)) =
      (cycleLength W v : ℝ) * g (localMass W v) := by
    rw [sum_congr rfl (g := fun _ => g (localMass W v))
      (fun u hu => congrArg g (mass_within (mem_filter.mp hu).2).symm),
      sum_const,nsmul_eq_mul]
    rfl
  have hp : 0 < cycleLength W v :=
    card_pos.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,SameCycle.refl _ _⟩⟩
  unfold uniformMean offsetMean
  rw [Fintype.card_fin,Nat.cast_succ,
    ← sum_filter_add_sum_filter_not univ (W.SameCycle v),h]
  unfold localMass
  field_simp
  ring

theorem pair_by_ranks (W : Perm (Fin (N+1))) (g : ℝ → ℝ → ℝ) (f : ℝ → ℝ) :
    (uniformMean fun v => uniformMean (fun u => g (localMass W v) (localMass W u)) +
      localMass W v * (f (localMass W v) - g (localMass W v) (localMass W v))) =
    rankPairMean (firstLetters W).card (rankedCycles N W) (fun i j =>
      if i = j then f (rankedCycles N W i) else g (rankedCycles N W i) (rankedCycles N W j)) := by
  rw [mean_by_ranks W (fun a => uniformMean (fun u => g a (localMass W u)) +
      a * (f a - g a a)),rankPairMean]
  apply sum_congr rfl
  intro i hi
  rw [mean_by_ranks W (g (rankedCycles N W i))]
  apply congrArg (_ * ·)
  generalize rankedCycles N W = x
  have hd : x i * (f (x i) - g (x i) (x i)) =
      ∑ j ∈ range (firstLetters W).card, if i = j then x i * (f (x i) - g (x i) (x i))
        else 0 := by rw [sum_ite_eq,ite_eq_left hi]
  rw [hd,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : i = j
  · subst j
    rw [ite_eq_left rfl,ite_eq_left rfl]
    ring
  rw [ite_eq_right h,ite_eq_right h,add_zero]

end
end FerayNonpower
