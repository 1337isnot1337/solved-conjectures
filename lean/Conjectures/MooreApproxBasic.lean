import Conjectures.MooreFactorScale

/-! Approximation at a common sequence of integer scales. -/

namespace MooreGap.Approx
open Filter Topology
noncomputable section

def Good (u : Filter ℕ) (z : ℕ → ℕ) (x : ℝ) : Prop :=
  ∃ (D : ℕ) (_ : 0 < D) (a : ℕ → ℤ),
    Tendsto (fun n => (z n:ℝ) * ((a n:ℝ) - (D:ℝ)*z n*x)) u (𝓝 0)

theorem Good.zero (u : Filter ℕ) (z : ℕ → ℕ) : Good u z 0 := by
  refine ⟨1,one_pos,fun _ => 0,?_⟩
  simpa using (tendsto_const_nhds (x := (0:ℝ)) (f := u))

theorem Good.one (u : Filter ℕ) (z : ℕ → ℕ) : Good u z 1 := by
  refine ⟨1,one_pos,fun n => z n,?_⟩
  simpa using (tendsto_const_nhds (x := (0:ℝ)) (f := u))

end
end MooreGap.Approx
