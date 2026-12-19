import Conjectures.CostelloRoundBound

namespace Costello
open Finset
noncomputable section

open Filter
open scoped Topology
variable {I : Type} [Fintype I] [DecidableEq I] {n m : ℕ} {a : I → ℤ}

def source (a : I → ℤ) (n : ℕ) : Colors a n := push a (optimum a n)

theorem repeat_total (ha : Rich a) :
    Replicates (scale a) (Fintype.card I-1) (total a) := by
  intro u hu ε he
  obtain ⟨i,j,hij,h⟩ := transfer ha (scale_pos a) (scale_ready a) (source a) hu he
  refine ⟨i,j,hij,h.mono ?_⟩
  rintro t ⟨Q,_,hQ⟩
  rw [pull_mask ha,pull_mask ha] at hQ
  exact sub_le_iff_le_add'.mp (abs_le.mp hQ).2

theorem repeat_least (ha : Rich a) :
    Replicates (scale a) (Fintype.card I-1) (least a) := by
  intro u hu ε he
  have he' : 0 < ε/2 := half_pos he
  obtain ⟨i,j,hij,h⟩ := transfer ha (scale_pos a) (scale_ready a) (source a) hu he'
  have hh := ((penalty_zero a).comp (next_top (hu hij))).eventually (gt_mem_nhds he')
  refine ⟨i,j,hij,?_⟩
  filter_upwards [h,hh] with t ht hp
  obtain ⟨Q,hQ,_⟩ := ht
  rw [source,push_both ha] at hQ
  refine (round_bound ha Q).trans ?_
  change _ ≤ (score a (optimum a (u i)):ℝ)/denom a (u i) + ε
  change penalty a (nextN (u i) (u j) t) < ε/2 at hp
  linarith [(abs_le.mp hQ).2]

theorem total_limit (ha : Rich a) : ∃ L, Tendsto (normal a (total a)) atTop (𝓝 L) :=
  convergence (scale_pos a) (total_mono a) ha.total_le (repeat_total ha)

theorem least_limit (ha : Rich a) : ∃ L, Tendsto (normal a (least a)) atTop (𝓝 L) :=
  convergence (scale_pos a) (least_mono a)
    (fun n => (least_total a n).trans (ha.total_le n)) (repeat_least ha)

end
end Costello
