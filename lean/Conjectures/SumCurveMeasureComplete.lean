import Conjectures.SumCurveMeasurePortion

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
theorem Profile.fill (h : Profile n w) (hn : 0 < n) (hc : 0 < c)
    (hw : total n w ≤ c * Real.sqrt n) :
    ∃ u, Law n u ∧ score n w ≤ score n (SumCurve.times (c * Real.sqrt n) u) := by
  let a := c * Real.sqrt n
  have hp : 0 < a := by unfold a;positivity
  let z := a - total n w
  have hz : 0 ≤ z := sub_nonneg.mpr hw
  have ha : Profile n (atom z w) := by
    constructor
    · intro i
      unfold atom
      exact add_nonneg (h.pos i) (by split <;> positivity)
    intro i hi
    simp [atom,h.stop i hi,show i ≠ 0 by omega]
  have he : total n (atom z w) = a := by
    rw [total_atom z w hn]
    unfold z
    ring
  refine ⟨_,⟨ha.shrink hp.le,hn,by rw [total_div,he,div_self hp.ne']⟩,?_⟩
  have hid : SumCurve.times a (fun i => atom z w i / a) = atom z w := by
    funext i
    rw [SumCurve.times,mul_div_cancel₀ _ hp.ne']
  change score n w ≤ score n (SumCurve.times a (fun i => atom z w i / a))
  rw [hid]
  apply sum_le_sum
  intro i _
  rw [capped,capped]
  have hh : Rohrbach.square w i ≤ Rohrbach.square (atom z w) i :=
    (le_add_of_nonneg_left
      (mul_nonneg (by positivity : 0 ≤ 2*z) (h.pos i))).trans (square_atom z w i)
  exact min_le_min le_rfl (div_le_div_of_nonneg_right hh (by norm_num))

def masses (c : ℝ) : Set ℝ :=
  {r | ∃ μ ν, ContinuousLaw μ ∧ Portion μ ν c ∧ r = ν.real Set.univ}

theorem Profile.realizes (h : Profile n w) (hn : 0 < n) (hc : 0 < c)
    (hw : total n w ≤ c * Real.sqrt n) :
    ∃ r ∈ masses c, score n w / n ≤ r := by
  obtain ⟨u,hu,hs⟩ := h.fill hn hc hw
  obtain ⟨ν,hν,he⟩ := hu.portion c
  exact ⟨_,⟨_,ν,hu.as_measure,hν,he.symm⟩,
    div_le_div_of_nonneg_right hs (by positivity)⟩

theorem curve_measures (hc : 0 < c) : IsLUB (masses c) (curve c) := by
  constructor
  · rintro _ ⟨μ,ν,hu,hν,rfl⟩
    exact hν.le_curve hu hc.le
  intro b hb
  refine csSup_le ⟨0,zero_mem hc.le⟩ ?_
  rintro _ ⟨n,w,hn,h,hw,rfl⟩
  obtain ⟨_,hr,he⟩ := h.realizes hn hc hw
  exact he.trans (hb hr)

end
end SumCurve
