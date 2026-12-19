import Conjectures.SumCurveMeasureBand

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
def row (n s : ℕ) := ⋃ i ∈ range (s+1), cell n i ×ˢ cell n (s-i)

theorem row_measurable (n s : ℕ) : MeasurableSet (row n s) :=
  MeasurableSet.biUnion (countable_toSet _) fun _ _ =>
    (cell_measurable _ _).prod (cell_measurable _ _)

variable {p : ℝ × ℝ}

theorem row_iff : p ∈ row n s ↔
    ∃ i j, i+j=s ∧ p.1 ∈ cell n i ∧ p.2 ∈ cell n j := by
  simp only [row,Set.mem_iUnion,mem_range,Set.mem_prod]
  constructor
  · rintro ⟨i,hi,hp⟩
    exact ⟨i,s-i,by omega,hp⟩
  rintro ⟨i,j,rfl,hi,hj⟩
  exact ⟨i,by omega,hi,by rwa [show i+j-i=j by omega]⟩

theorem row_unique (hn : 0 < n) (hi : p ∈ row n i) (hj : p ∈ row n j) : i=j := by
  obtain ⟨a,b,rfl,ha,hb⟩ := row_iff.mp hi
  obtain ⟨c,d,rfl,hc,hd⟩ := row_iff.mp hj
  rw [cell_unique hn ha hc,cell_unique hn hb hd]

theorem row_measure [IsFiniteMeasure μ] (hn : 0 < n) (s : ℕ) :
    Rohrbach.square (bins n μ) s = (μ.prod μ).real (row n s) := by
  rw [row,measureReal_biUnion_finset _ (fun _ _ =>
    (cell_measurable _ _).prod (cell_measurable _ _))]
  · simp [measureReal_prod_prod,Rohrbach.square,bins]
  intro i _ j _ hij
  exact Set.disjoint_left.mpr fun _ hi hj => hij (cell_unique hn hi.1 hj.1)

theorem row_window [IsFiniteMeasure μ] (hn : 0 < n) (m s : ℕ) :
    window m (Rohrbach.square (bins n μ)) s = (μ.prod μ).real (band (row n) m s) := by
  have he := funext (row_measure (μ:=μ) hn)
  rw [he]
  exact window_measure (row_measurable n) (fun hi hj => row_unique hn hi hj) _ _

theorem bin_window [IsFiniteMeasure μ] (hn : 0 < n) (m s : ℕ) :
    window m (bins n μ) s = μ.real (band (cell n) m s) :=
  window_measure (cell_measurable n) (fun hi hj => cell_unique hn hi hj) _ _

end
end SumCurve
