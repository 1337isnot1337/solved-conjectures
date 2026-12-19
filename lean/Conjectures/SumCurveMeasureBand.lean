import Conjectures.SumCurveMeasureBins

namespace SumCurve
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N D P M x y u v : ℕ} {C L c a : ℝ}
  {w f g : ℕ → ℝ} {A B : Finset ℤ}

open MeasureTheory
open scoped ENNReal
open Rohrbach
variable {μ ν ξ : Measure ℝ} {S : Set ℝ}
variable {α : Type*}

/-- The last m cells up to index s, clipped at zero. -/
def band (f : ℕ → Set α) (m s : ℕ) := ⋃ i ∈ range (min m (s+1)), f (s-i)

theorem mem_band {f : ℕ → Set α} {x : α} :
    x ∈ band f m s ↔ ∃ i, i ≤ s ∧ s < i+m ∧ x ∈ f i := by
  simp only [band,Set.mem_iUnion,mem_range,lt_min_iff]
  constructor
  · rintro ⟨i,⟨hm,hi⟩,hx⟩
    exact ⟨s-i,by omega,by omega,hx⟩
  rintro ⟨i,hi,hm,hx⟩
  exact ⟨s-i,⟨by omega,by omega⟩,by rwa [show s-(s-i)=i by omega]⟩

theorem window_clip (w : ℕ → ℝ) (m s : ℕ) :
    window m w s = ∑ i ∈ range (min m (s+1)), w (s-i) := by
  rw [← window_formula w (min_le_right m (s+1))]
  symm
  refine sum_subset (range_mono (min_le_left _ _)) ?_
  intro i hi hh
  rw [mem_range] at hi hh
  exact translate_zero _ (by omega)

variable [MeasurableSpace α] {μ' : Measure α} [IsFiniteMeasure μ'] {f' : ℕ → Set α}

theorem band_measurable (hm : ∀ i, MeasurableSet (f' i)) (m s : ℕ) :
    MeasurableSet (band f' m s) :=
  MeasurableSet.biUnion (countable_toSet _) fun _ _ => hm _

theorem window_measure (hm : ∀ i, MeasurableSet (f' i))
    (hd : ∀ {i j x}, x ∈ f' i → x ∈ f' j → i=j) (m s : ℕ) :
    window m (fun i => μ'.real (f' i)) s = μ'.real (band f' m s) := by
  rw [window_clip,band,measureReal_biUnion_finset _ (fun i _ => hm _)]
  intro i hi j hj hn
  simp only [mem_coe,mem_range,lt_min_iff] at hi hj
  exact Set.disjoint_left.mpr fun x h₁ h₂ => hn (by have := hd h₁ h₂;omega)

end
end SumCurve
