import Conjectures.RohrbachMeasure
import Conjectures.RohrbachCore
import Mathlib.MeasureTheory.Measure.WithDensity

namespace Rohrbach
open Finset
noncomputable section

open MeasureTheory Filter
open scoped ENNReal Topology Classical

variable {n m k t s j i z d h q r Q K N : ℕ} {C L c a b δ : ℝ}
  {u v w : ℕ → ℝ} {A B : Finset ℤ}

open Postage.Place

variable {α : Type} [Fintype α]

def raw (f : α → Point) : Measure Point := Measure.sum fun a => Measure.dirac (f a)

theorem raw_univ (f : α → Point) : raw f Set.univ = Fintype.card α := by
  simp [raw]

instance (f : α → Point) : IsFiniteMeasure (raw f) where
  measure_univ_lt_top := by rw [raw_univ];exact ENNReal.natCast_lt_top _

def sample (f : α → Point) (hp : 0 < Fintype.card α) : Dist :=
  ⟨(Fintype.card α : ℝ≥0∞)⁻¹ • raw f, ⟨by
    rw [Measure.smul_apply,smul_eq_mul,raw_univ,ENNReal.inv_mul_cancel]
    · exact_mod_cast hp.ne'
    exact ENNReal.natCast_ne_top _⟩⟩

theorem raw_prod (f : α → Point) {S : Set (Point × Point)} (hs : MeasurableSet S) :
    (raw f).prod (raw f) S = num (fun p : α × α => (f p.1,f p.2) ∈ S) := by
  rw [raw,Measure.prod_sum,Measure.sum_apply _ hs,tsum_fintype,num_sum,Nat.cast_sum]
  apply sum_congr rfl
  intro p _
  rw [Measure.dirac_prod_dirac,Measure.dirac_apply' _ hs]
  by_cases h : (f p.1,f p.2) ∈ S <;> simp [Set.indicator,h,Postage.Place.bit]

theorem sample_prod (f : α → Point) (hp : 0 < Fintype.card α)
    {S : Set ℝ} (hs : MeasurableSet S) :
    (sums (sample f hp)).real S =
      (num (fun p : α × α => addPair (f p.1,f p.2) ∈ S):ℝ) / (Fintype.card α:ℝ)^2 := by
  rw [Measure.real,sums_apply _ hs]
  let r := (Fintype.card α : ℝ≥0∞)⁻¹
  change (((r • raw f).prod (r • raw f)) (addPair ⁻¹' S)).toReal = _
  rw [Measure.prod_smul_left,Measure.prod_smul_right,Measure.smul_apply,Measure.smul_apply,
    smul_eq_mul,smul_eq_mul,raw_prod f (addPair_continuous.measurable hs)]
  simp only [r,ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_natCast,Set.mem_preimage]
  rw [div_eq_mul_inv,sq,mul_inv]
  ring

end
end Rohrbach
