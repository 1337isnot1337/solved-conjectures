import Conjectures.MooreLatticeBasic
import Conjectures.MooreLatticeTransfer
import Conjectures.MooreLatticeSmall

namespace MooreGap.Lattice
open Finset Filter Topology
noncomputable section

theorem obstruction {k : ℕ} {u : Filter ℕ} [u.NeBot] {t : ℕ → ℝ}
    {g : ℕ → Fin k → ℝ} {V : Set (Fin k → ℚ)} {c : Fin k → ℝ} {b e : ℝ}
    (ht : Tendsto t u atTop) (hg : ∀ v ∈ V, Good u t g v)
    (rat : ∀ i, ∃ q : ℚ, c i = (q:ℝ))
    (hc : c ∈ Submodule.span ℝ ((fun v : Fin k → ℚ => fun i => (v i:ℝ)) '' V))
    (eq : ∀ᶠ n in u, ∑ i, c i * g n i = b + e/t n^2) : e = 0 := by
  obtain ⟨w,hw,cast⟩ := rational_span rat hc
  obtain ⟨D,hD,a,lim⟩ := span hg hw
  apply correction (a:=a) (b:=b) ht (Nat.cast_pos.mpr hD)
  apply lim.congr'
  filter_upwards [eq] with n hn
  simp only [cast,hn]

end
end MooreGap.Lattice
