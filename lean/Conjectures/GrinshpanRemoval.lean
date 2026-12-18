import Conjectures.GrinshpanAssign
import Conjectures.GrinshpanEndpoint

namespace Grinshpan.Flow
open Finset
noncomputable section

variable {a : Parameters} {r z v : ℕ → ℂ} {t : ℕ → ℝ} {l : ℂ} {m : ℕ}

variable {p j : ℕ} {B A : ℂ} {c e : PowerSeries ℂ} {u : ℕ → ℂ}

/-- Corrected local allocation in `4. The first nonzero penalty gives
three fifths to index zero. Each residual goes to its predecessor. -/
theorem allocation (hp : 3 ≤ p) (hm : Window p m) (h : Root.Hyp c e A)
    (hu : Root.Normal c (2*p-3) u) (hs : Source p l B A) (hv : ∀ j, v j = B*u j)
    (hr : Recurs (data hp) r z v l) :
    Payment (data hp) r z v (held (data hp) r z v B u) m := by
  have hn := Root.norm_le h (by omega) hu
  apply payment (fun j _ => held_le _ r z (hv j) hs.1 (hn j)) (fun j _ => gap hp j)
  intro j hj
  have hw : Window p (j+1) := by unfold Window at *; omega
  obtain ⟨x,y,hxy,hx,hy⟩ := compare hp h hu hs hv j
  refine ⟨terms (data hp) r z v x y j,coefs (data hp) p j,costs (data hp) r z v B u j,
    ?_,fun i => ⟨coef_pos _ hp _ i,cost_pos _ _ _ _ hs.1 hn j i⟩,
    pair_costs hr hx hy,coef_sum hp hw,(cost_sum _ _ _ (hv j)).le⟩
  simp [terms,Fin.sum_univ_succ]
  linarith [size_le hr j]

theorem removed_derivative (hp : 3 ≤ p) (hm : Window p m) (h : Root.Hyp c e A)
    (hu : Root.Normal c (2*p-3) u) (hs : Source p l B A) (hv : ∀ j, v j = B*u j)
    (hr : Recurs (data hp) r z v l) (ht : Weights t m) :
    0 ≤ ∑ j ∈ range (m+1), slope (data hp) r z t j :=
  paid hr ht (allocation hp hm h hu hs hv hr)

end
end Grinshpan.Flow
