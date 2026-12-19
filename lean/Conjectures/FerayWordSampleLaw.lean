import Conjectures.FerayWordDiscreteCuts

/-! Exact law of the integer coupling. Induction with a cylinder of previously
read coordinates supplies the independence required for each residual draw. -/

namespace FerayConjugatePowerWord.Mixture

open MeasureTheory
open scoped Classical
noncomputable section

private def prefixEvent (p : ℕ) (s : ℕ → Set ℝ) : Set (ℕ → ℝ) :=
  (↑(Finset.range p) : Set ℕ).pi s

private def prefixMass (p : ℕ) (s : ℕ → Set ℝ) : ℝ :=
  ∏ i ∈ Finset.range p, unitUniform.real (s i)

private theorem prefix_extend (p : ℕ) (s : ℕ → Set ℝ) (b : Set ℝ) (u : ℕ → ℝ) :
    u ∈ prefixEvent (p+1) (Function.update s p b) ↔ u ∈ prefixEvent p s ∧ u p ∈ b := by
  simp only [prefixEvent, Set.mem_pi, Finset.mem_coe, Finset.mem_range]
  constructor
  · intro h
    exact ⟨fun i hi => by simpa [Function.update_of_ne hi.ne] using h i (by omega),
      by simpa using h p (by omega)⟩
  · rintro ⟨h, hp⟩ i hi
    by_cases e : i = p
    · simpa [e] using hp
    · rw [Function.update_of_ne e]
      exact h i (by omega)

private theorem mass_extend (p : ℕ) (s : ℕ → Set ℝ) (n : ℕ) (k : Fin (n+1)) :
    prefixMass (p+1) (Function.update s p (cutBin n k)) =
      prefixMass p s / ((n : ℝ)+1) := by
  unfold prefixMass
  rw [Finset.prod_range_succ, Function.update_self, cutBin_mass, ← mul_div_assoc, mul_one]
  congr 1
  exact Finset.prod_congr rfl (fun i hi => by
    rw [Function.update_of_ne (Finset.mem_range.mp hi).ne])

private def restrictedTest (N p : ℕ) (s : ℕ → Set ℝ) (f : (ℕ → ℕ) → ℝ) :=
  (prefixEvent p s).indicator (fun u => f (cutProfile N (fun j => u (p+j))))

local notation "μ" => Measure.infinitePi (fun _ : ℕ => unitUniform)

private theorem first_draw (n p : ℕ) (s : ℕ → Set ℝ) (f : (ℕ → ℕ) → ℝ) (u : ℕ → ℝ) :
    restrictedTest (n+1) p s f u =
      ∑ k : Fin (n+1), restrictedTest (n-k.val) (p+1) (Function.update s p (cutBin n k))
        (fun w => f (oneCycle (k.val+1) + w)) u := by
  obtain ⟨k, hk⟩ := exists_cutBin n (u p)
  rw [Finset.sum_eq_single k]
  · unfold restrictedTest
    by_cases h : u ∈ prefixEvent p s
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem ((prefix_extend _ _ _ _).mpr ⟨h, hk⟩),
        cutProfile_succ n _ k (by simpa [cutBin] using hk : cutSize (n+1) (u (p+0)) = k.val+1)]
      simp only [Nat.add_assoc, Nat.add_comm 1]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (fun e =>
        h ((prefix_extend _ _ _ _).mp e).1)]
  · intro j _ hj
    apply Set.indicator_of_notMem
    intro h
    have he : cutSize (n+1) (u p) = j.val+1 := ((prefix_extend _ _ _ _).mp h).2
    exact hj (Fin.ext (Nat.succ.inj (he.symm.trans hk)))
  · simp

private theorem restricted_law (N p : ℕ) (s : ℕ → Set ℝ)
    (hs : ∀ i, MeasurableSet (s i)) (f : (ℕ → ℕ) → ℝ) :
    Integrable (restrictedTest N p s f) μ ∧
    (∫ u, restrictedTest N p s f u ∂μ) = prefixMass p s * profileMean N f := by
  induction N using Nat.strong_induction_on generalizing p s f with
  | h N ih =>
    cases N with
    | zero =>
      have he : restrictedTest 0 p s f = (prefixEvent p s).indicator (fun _ => f 0) := by
        simp [restrictedTest, cutProfile]
      have hm : MeasurableSet (prefixEvent p s) :=
        MeasurableSet.pi (Finset.countable_toSet _) fun i _ => hs i
      have hz : profileMean 0 f = f 0 := by
        have hp (π : Equiv.Perm (Fin 0)) : cycleProfile π = 0 := by
          ext t
          simp [cycleProfile]
        simp [profileMean, hp]
      rw [he, integral_indicator_const _ hm, hz, smul_eq_mul, measureReal_def,
        prefixEvent, Measure.infinitePi_pi _ (fun i _ => hs i), ENNReal.toReal_prod]
      exact ⟨(integrable_const _).indicator hm, rfl⟩
    | succ n =>
      let g (k : Fin (n+1)) := restrictedTest (n-k.val) (p+1)
        (Function.update s p (cutBin n k)) (fun w => f (oneCycle (k.val+1) + w))
      have hstep (k : Fin (n+1)) :
          Integrable (g k) μ ∧
          (∫ u, g k u ∂μ) = prefixMass p s / ((n : ℝ)+1) *
            profileMean (n-k.val) (fun w => f (oneCycle (k.val+1) + w)) := by
        have hnew (i : ℕ) : MeasurableSet (Function.update s p (cutBin n k) i) := by
          by_cases h : i = p
          · simpa [h] using measurableSet_cutBin n k
          · simpa [Function.update_of_ne h] using hs i
        rw [← mass_extend p s n k]
        exact ih (n-k.val) (by omega) (p+1) _ hnew _
      have eq : restrictedTest (n+1) p s f = fun u => ∑ k, g k u :=
        funext (first_draw n p s f)
      rw [eq, integral_finsetSum _ (fun k _ => (hstep k).1)]
      refine ⟨integrable_finsetSum _ (fun k _ => (hstep k).1), ?_⟩
      simp_rw [fun k => (hstep k).2]
      rw [← Finset.mul_sum, profileMean_succ]
      ring

/-- The full histogram of the rounded stick lengths and that of a uniform
permutation agree in law, including the empty permutation. -/
theorem cutProfile_law (N : ℕ) (f : (ℕ → ℕ) → ℝ) :
    (∫ u, f (cutProfile N u) ∂μ) = profileMean N f := by
  simpa [restrictedTest, prefixEvent, prefixMass] using
    (restricted_law N 0 (fun _ => Set.univ) (fun _ => MeasurableSet.univ) f).2

end
end FerayConjugatePowerWord.Mixture
