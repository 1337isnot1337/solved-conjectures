import Conjectures.PostageDirichlet
import Conjectures.PostageLifting
import Conjectures.PostagePlaces

namespace Postage
open Finset
noncomputable section


open Filter
open scoped Topology
variable {h : ℕ}

/-- The order is fixed before the range grows. The flag chooses the
nonnegative or the unrestricted integer problem. -/
theorem fixed_order (hh : 2 ≤ h) (pos : Bool) :
    ∃ L : ℝ, Tendsto (fun n : ℕ => (F pos h n : ℝ)^h/n) atTop (𝓝 L) :=
  from_placement (by omega) (Lift.lifting hh)
    (Place.places primes_in_progressions (by omega) pos)

/-- Faust–Tait, Conjecture 1.5, with arbitrary integer denominations. -/
theorem signed (hh : 2 ≤ h) :
    ∃ L : ℝ, Tendsto (ratio false h) atTop (𝓝 L) :=
  fixed_order hh false

/-- The same existence theorem for nonnegative denominations. -/
theorem nonnegative (hh : 2 ≤ h) :
    ∃ L : ℝ, Tendsto (ratio true h) atTop (𝓝 L) :=
  fixed_order hh true

theorem liminf_eq_limsup (hh : 2 ≤ h) (pos : Bool) :
    liminf (ratio pos h) atTop = limsup (ratio pos h) atTop := by
  obtain ⟨L,hL⟩ := fixed_order hh pos
  exact hL.liminf_eq.trans hL.limsup_eq.symm

end
end Postage
