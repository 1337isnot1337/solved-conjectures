import Conjectures.MubayiShapes
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

/-! A distribution on tree, triple, and singleton blocks. For a fixed
triple mass the equal split attains the best internal and link values. -/

namespace LiuMubayiNonjump.Canopy

structure Profile (b a d : ℕ) where
  z : ℝ
  x : Fin b → ℝ
  u : Fin a → ℝ
  v : Fin d → ℝ
  t : Fin b → ℝ
  p : Fin b → ℝ

variable {b a d : ℕ}

noncomputable def Profile.score (s : Profile b a d) : ℝ :=
  s.z*((1-s.z)^2 - (∑ i, (s.x i)^2) - (∑ j, (s.u j)^2)/3 - ∑ j, (s.v j)^2)/2 +
    (∑ i, ((s.x i)^3*s.p i + s.z*(s.x i)^2*s.t i*(1-s.t i))) +
    (∑ j, (s.u j)^3/27)

structure Profile.OK (s : Profile b a d) (T : Tree) : Prop where
  apex : 0 ≤ s.z
  trees : ∀ i, 0 ≤ s.x i
  triples : ∀ i, 0 ≤ s.u i
  singles : ∀ i, 0 ≤ s.v i
  total : s.z + (∑ i, s.x i) + (∑ i, s.u i) + (∑ i, s.v i) = 1
  feasible : ∀ i, Feasible T (s.t i) (s.p i)

structure Profile.Optimal (s : Profile b a d) (T : Tree) : Prop extends s.OK T where
  best : ∀ q : Profile b a d, q.OK T → q.score ≤ s.score

end LiuMubayiNonjump.Canopy
