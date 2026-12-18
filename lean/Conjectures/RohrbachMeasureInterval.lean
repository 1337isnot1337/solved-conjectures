import Conjectures.RohrbachMeasureBins

namespace Rohrbach
open Finset
noncomputable section

open MeasureTheory Filter
open scoped ENNReal Topology Classical

variable {n m k t s j i z d h q r Q K N : ℕ} {C L c a b δ : ℝ}
  {u v w : ℕ → ℝ} {A B : Finset ℤ}

/-- Stay one cell away from the lower end: the two floor operations
remove strictly less than two units in the rescaled coordinate. -/
def strip (n m s : ℕ) :=
  Set.Ico (((s:ℝ)+2-m)/n) (((s:ℝ)+1)/n)

theorem strip_sub (hn : 0 < n) (hs : m ≤ s) (hs' : s < n) :
    strip n m s ⊆ Set.Icc 0 1 := by
  have hp : 0 < (n:ℝ) := by positivity
  have hm : (m:ℝ) ≤ s := by exact_mod_cast hs
  have hx : (s:ℝ)+1 ≤ n := by exact_mod_cast hs'
  intro x hx'
  exact ⟨le_trans (div_nonneg (by linarith) hp.le) hx'.1,
    hx'.2.le.trans ((div_le_iff₀ hp).mpr (by linarith))⟩

theorem strip_length (n m s : ℕ) :
    volume (strip n m s) = ENNReal.ofReal (((m:ℝ)-1)/n) := by
  rw [strip,Real.volume_Ico]
  congr 1
  ring

theorem strip_bounds {p : Point × Point} (hn : 0 < n)
    (h : addPair p ∈ strip n m s) :
    s < bucket n p.1 + bucket n p.2 + m ∧ bucket n p.1 + bucket n p.2 ≤ s := by
  have hp : 0 < (n:ℝ) := by positivity
  have hl := (div_le_iff₀ hp).mp h.1
  have hu := (lt_div_iff₀ hp).mp h.2
  rw [addPair] at hl hu
  have h₁ := Nat.floor_le (mul_nonneg hp.le p.1.property.1)
  have h₂ := Nat.floor_le (mul_nonneg hp.le p.2.property.1)
  have h₃ := Nat.lt_floor_add_one ((n:ℝ)*p.1.val)
  have h₄ := Nat.lt_floor_add_one ((n:ℝ)*p.2.val)
  unfold bucket
  refine ⟨?_,Nat.lt_succ_iff.mp ?_⟩
  · exact_mod_cast (show (s:ℝ) < (⌊(n:ℝ)*p.1.val⌋₊:ℝ) + ⌊(n:ℝ)*p.2.val⌋₊ + m by
      linarith)
  exact_mod_cast (show (⌊(n:ℝ)*p.1.val⌋₊:ℝ) + ⌊(n:ℝ)*p.2.val⌋₊ < (s:ℝ)+1 by linarith)

theorem strip_cover (hn : 0 < n) (m s : ℕ) :
    addPair ⁻¹' strip n m s ⊆ ⋃ t ∈ range m, boxes n (s-t) := by
  intro p hp
  obtain ⟨hl,hu⟩ := strip_bounds (p:=p) hn hp
  simp only [Set.mem_iUnion,mem_range]
  exact ⟨s-(bucket n p.1+bucket n p.2),by omega,mem_boxes (by omega)⟩

end
end Rohrbach
