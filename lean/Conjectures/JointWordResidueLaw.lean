import Conjectures.JointWordRealization

/-! Identify the explicit CDF with independent uniform sampling on the
residues and the unit interval, including thresholds outside that interval. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open Circuits
open scoped Classical
noncomputable section

theorem interval_divisor (t c : ℝ) (hc : 0 < c) :
    (∫ u in Set.Icc (0 : ℝ) 1, atMost t (u / c)) = min 1 (max 0 (t * c)) := by
  have he : (fun u => atMost t (u / c)) =
      (Set.Iic (t * c)).indicator (fun _ => (1 : ℝ)) := by
    funext u
    simp [atMost, Set.indicator, div_le_iff₀ hc]
  have hi : Set.Icc (0 : ℝ) 1 ∩ Set.Iic (t*c) = Set.Icc 0 (min 1 (t*c)) := by
    ext
    simp [and_assoc]
  rw [he, setIntegral_indicator measurableSet_Iic, hi, setIntegral_const,
    Real.volume_real_Icc, smul_eq_mul, mul_one, sub_zero, max_comm, max_min_distrib_left,
    max_eq_right zero_le_one]

theorem powerCDF_uniform (d : ℕ) [NeZero d] (t : ℝ) :
    powerCDF d t = uniformMean fun a : ZMod d =>
      ∫ u in Set.Icc (0 : ℝ) 1, atMost t (u / (Nat.gcd a.val d : ℝ)) := by
  apply congrArg uniformMean
  funext a
  exact (interval_divisor t _ (by exact_mod_cast Nat.gcd_pos_of_pos_right a.val (NeZero.pos d))).symm

theorem square_CDF : powerCDF 2 (3/4) = 7/8 := by
  unfold powerCDF
  rw [← mean_equiv (ZMod.finEquiv 2).toEquiv, uniformMean, Fin.sum_univ_two]
  change (min 1 (max 0 ((3/4 : ℝ) * ↑(Nat.gcd 0 2))) +
    min 1 (max 0 ((3/4 : ℝ) * ↑(Nat.gcd 1 2)))) / (Fintype.card (Fin 2) : ℝ) = _
  norm_num

theorem fixedWord_above {α : Type} [Fintype α] (w : FreeGroup α) (t : ℝ)
    (N : ℕ) (j : Fin (N+1)) :
    (uniformMean fun g : α → Perm (Fin (N+1)) =>
      ticket (t < localMass (FreeGroup.lift g w) j)) = 1 - fixedWord w (atMost t) N j := by
  have h (x : ℝ) : ticket (t < x) = 1 - atMost t x := by
    by_cases hx : x ≤ t
    · simp [ticket,atMost,hx,not_lt.mpr hx]
    simp [ticket,atMost,hx,lt_of_not_ge hx]
  simp only [h,mean_sub,mean_const,fixedWord]

end
end FerayNonpower.Joint
