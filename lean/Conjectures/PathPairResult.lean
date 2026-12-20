import Conjectures.PathPairFinish
import Conjectures.PathPairLimit

namespace PathPair
open Finset Function SimpleGraph
open scoped Classical
noncomputable section

variable {I V W : Type} {G H : SimpleGraph V} {x y a c : I → V}

open Filter Real
open scoped Topology

/-- The least maximum degree over path-pairable graphs on even orders. -/
theorem degree_asymptotic :
    Tendsto (fun n : ℕ => (deltaMin (2*n):ℝ)/D (2*n)) atTop (𝓝 1) :=
  degree_limit upper

/-- The greatest even order at degree at most k. -/
theorem order_asymptotic :
    Tendsto (fun k : ℕ => log (f k)/(k*log k)) atTop (𝓝 1) :=
  order_limit upper

theorem realizes_degree :
    ∀ᶠ k : ℕ in atTop, Even (f k) ∧
      ∃ G : SimpleGraph (Fin (f k)), PathPairable G ∧ G.maxDegree = k :=
  eventual_exact upper

end
end PathPair
