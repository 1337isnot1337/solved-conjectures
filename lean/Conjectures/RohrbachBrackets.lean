import Conjectures.RohrbachMain
import Conjectures.RohrbachMeasureMax
import Conjectures.RohrbachBracketFill
import Conjectures.RohrbachBracketUpper

namespace Rohrbach
open Finset
noncomputable section

open MeasureTheory Filter
open scoped ENNReal Topology Classical

variable {n m k t s j i z d h q r Q K N : ℕ} {C L c a b δ : ℝ}
  {u v w : ℕ → ℝ} {A B : Finset ℤ}

variable {D : ℕ}

/-- Both finite optimizations attain their best value on probability
vectors. At denominator D the search uses just the D+1 mesh values. -/
theorem probability_vectors (hn : 0 < n) (hd : 0 < D) :
    (∃ w, Fits n w (peak n) ∧ total n w = 1) ∧
    (∃ w, Fits n w (discrete n D) ∧ total n w = 1 ∧ ∀ i < n, w i ∈ onMesh D) := by
  obtain ⟨w,hw⟩ := (peak_max hn).1
  obtain ⟨u,hu,hm⟩ := (discrete_max hn D).1
  exact ⟨⟨_,hw.fill_up hn⟩,⟨_,(hu.fill_up hn).1,(hu.fill_up hn).2,
    fun _ hi => fill_mesh hu hd hm hi⟩⟩

/-- Certified bounds on the variational constant. In the upper bound
one may use h = ceil(sqrt(2m)). The proof works for every m ≥ 2. -/
theorem brackets (hn : 0 < n) (hm : 1 < m) (hh : 2*m ≤ h^2) (hd : 0 < D) :
    0 ≤ peak n ∧ peak n ≤ 1 ∧
    peak n / (1+2/Real.sqrt n)^2 ≤ beta ∧
    beta ≤ (1+2*h/Real.sqrt n)^2 / (1-1/(m:ℝ)) * peak n ∧
    discrete n D ≤ peak n ∧ peak n ≤ discrete n D + 2*n/D := by
  obtain ⟨C,hc,hr⟩ := recovery
  obtain ⟨hx,hp,hu,_⟩ := hc.constants hr
  obtain ⟨μ,hμ⟩ := hx.1
  refine ⟨(peak_bounds hn).1,(peak_bounds hn).2,?_,
    bracket_upper (hμ.bands hp) hp hu hn hm hh,discrete_bracket hn hd⟩
  rw [beta,(hc.greatest hr).csSup_eq]
  exact bracket_lower hc hr hn

end
end Rohrbach
