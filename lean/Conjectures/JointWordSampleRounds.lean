import Conjectures.JointWordRepresented

/-! The stationary identity on finite samples iterates even when
different roots have different numbers of moves in a round. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open Circuits
open scoped Classical
noncomputable section

attribute [local instance] Circuits.compactRanks_space arrayBorel unitSecond
variable {J : Type} [Fintype J] {m : ℕ} [NeZero m]

variable {k : ℕ} {M : ℝ} {H : J → Reading (Fin k) m → ℝ}
    {μ : ProbabilityMeasure (Arrays J m)} {r : J → ℕ}

theorem array_expand (d : J → ℕ) (hM : 0 ≤ M) (hH : ∀ j a, |H j a| ≤ M) :
    ∃ n : ℕ, ∃ A : J → Reading (Fin n) m → ℝ, (∀ j a, |A j a| ≤ M) ∧
      ∀ (t : J → ℕ) (z : Arrays J m), CompleteArray z →
        arrayDraw (fun j => t j + d j) H z = arrayDraw t A z := by
  let n := k + univ.sup d * 2
  have get (j : J) :
      Represented n M ((slotKernel insertFront)^[d j] (draw (H j))) := by
    have base : Represented k M (P := ℕ) (draw (H j)) := ⟨H j,hH j,fun _ _ => rfl⟩
    exact (base.power insertFront hM (d j)).enlarge
      (Nat.add_le_add_left (Nat.mul_le_mul_right 2 (le_sup (f := d) (mem_univ j))) k)
  choose A hA he using get
  refine ⟨n,A,hA,fun t z hz => prod_congr rfl fun j _ => ?_⟩
  rw [Function.iterate_add_apply]
  exact slot_power_congr insertFront (he j) _ (hz j)

theorem SampleStationary.later (h : SampleStationary μ r) (hp : StickProjection μ)
    (d : J → ℕ) (hM : 1 ≤ M) (hH : ∀ j a, |H j a| ≤ M) :
    (∫ z, arrayDraw d H z ∂(μ : Measure (Arrays J m))) =
      ∫ z, arrayDraw (fun j => r j + d j) H z ∂(μ : Measure (Arrays J m)) := by
  obtain ⟨n,A,hA,he⟩ := array_expand d (zero_le_one.trans hM) hH
  refine Eq.trans ?_ ((h n A M hM hA).trans ?_)
  · apply integral_congr_ae
    filter_upwards [hp.complete] with z hz
    simpa only [zero_add] using he (fun _ => 0) z hz
  · exact integral_congr_ae (hp.complete.mono fun z hz => (he r z hz).symm)

theorem SampleStationary.rounds (h : SampleStationary μ r) (hp : StickProjection μ)
    (hM : 1 ≤ M) (hH : ∀ j a, |H j a| ≤ M) (n : ℕ) :
    (∫ z, arrayDraw (fun _ => 0) H z ∂(μ : Measure (Arrays J m))) =
      ∫ z, arrayDraw (fun j => n * r j) H z ∂(μ : Measure (Arrays J m)) := by
  induction n with
  | zero => simp only [zero_mul]
  | succ n ih =>
    refine ih.trans ?_
    simpa only [Nat.succ_mul,add_comm] using h.later hp (fun j => n * r j) hM hH


end
end FerayNonpower.Joint
