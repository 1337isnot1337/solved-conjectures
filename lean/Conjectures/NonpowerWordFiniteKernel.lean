import Conjectures.NonpowerWordProfileStep

/-! Read back arbitrary tests of the original ranked statistic from the
joint profile of positive thresholds. This gives an exact finite formula
for the discrete transition before taking any limit. -/

namespace FerayNonpower

open Equiv Equiv.Perm Finset FerayConjugatePowerWord.Mixture
open scoped Classical
noncomputable section

variable {N : ℕ}

def reaches (t x : ℝ) : ℝ := if t ≤ x then 1 else 0

def readRanks (p : ℝ → ℝ) (k : ℕ) :=
  sSup {a : ℝ | a = 0 ∨ (0 < a ∧ ((k+1 : ℕ) : ℝ) ≤ p a)}

theorem additive_by_first (f : ℝ → ℝ) (W : Perm (Fin (N+1))) :
    additiveTest f W = ∑ i ∈ firstLetters W, f (localMass W i) := by
  unfold additiveTest localTest
  rw [mean_by_first W (fun t => f t / t)]
  exact sum_congr rfl fun i _ => mul_div_cancel₀ _ (localMass_bounds W i).1.ne'

theorem profile_threshold (W : Perm (Fin (N+1))) {t : ℝ} (ht : 0 < t) :
    profile reaches W t = (thresholdCount N (cycleProfile W) t : ℝ) := by
  have hg (x : Fin (N+1)) (_ : x ∈ firstLetters W) : cycleLength W x ≤ N+1 := by
    unfold cycleLength
    simpa only [Fintype.card_fin] using card_le_univ (univ.filter (W.SameCycle x))
  rw [profile,additive_by_first,cycleProfile_firstLetters,thresholdCount_eq _ _ hg ht]
  unfold reaches localMass
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]

theorem readRanks_exact (W : Perm (Fin (N+1))) :
    readRanks (profile reaches W) = rankedCycles N W := by
  rw [← histogramRanks_perm]
  funext k
  unfold readRanks histogramRanks
  apply congrArg sSup
  ext t
  exact or_congr Iff.rfl (and_congr_right (fun ht => by
    rw [profile_threshold W ht,Nat.cast_le]))

theorem oneCut_ranked (F : (ℕ → ℝ) → ℝ) (W : Perm (Fin (N+1))) :
    oneCut (fun P => F (rankedCycles N P)) W =
      uniformMean (cutAt reaches (fun p => F (readRanks p)) W) := by
  simpa only [readRanks_exact] using oneCut_profile reaches (fun p => F (readRanks p)) W

end
end FerayNonpower
