import Conjectures.PathPairAvoid

namespace PathPair.Packing
open Finset Function SimpleGraph Equiv
open scoped Classical
noncomputable section

variable {V : Type} {G H : SimpleGraph V} {x y z u v : V}

theorem Free.at_first (h : Free G H x y z) (a : G.Adj x v)
    (c : H.Adj (swap x z x) (swap x z v)) : H.Adj x v := by
  rw [swap_apply_left] at c
  by_cases hv : v = z
  · subst v
    rw [swap_apply_right] at c
    exact c.symm
  rw [swap_apply_of_ne_of_ne a.ne.symm hv] at c
  exact False.elim (h.first v a c)

theorem Free.at_second (h : Free G H x y z) (a : G.Adj z v)
    (c : H.Adj (swap x z z) (swap x z v)) : H.Adj z v := by
  rw [swap_apply_right] at c
  by_cases hv : v = x
  · subst v
    rw [swap_apply_left] at c
    exact c.symm
  rw [swap_apply_of_ne_of_ne hv a.ne.symm] at c
  exact False.elim (h.second v c a)

/-- Swapping the two labels creates no new common edge. -/
theorem Free.transfer (h : Free G H x y z) (a : G.Adj u v)
    (c : H.Adj (swap x z u) (swap x z v)) : H.Adj u v := by
  by_cases hu : u = x
  · subst u; exact h.at_first a c
  by_cases hu' : u = z
  · subst u; exact h.at_second a c
  by_cases hv : v = x
  · subst v; exact (h.at_first a.symm c.symm).symm
  by_cases hv' : v = z
  · subst v; exact (h.at_second a.symm c.symm).symm
  rwa [swap_apply_of_ne_of_ne hu hu',swap_apply_of_ne_of_ne hv hv'] at c

theorem Free.remove (h : Free G H x y z) (a : G.Adj x y) :
    ¬ H.Adj (swap x z x) (swap x z y) := by
  rw [swap_apply_left,swap_apply_of_ne_of_ne a.ne.symm h.right.symm]
  exact h.first y a

end
end PathPair.Packing
