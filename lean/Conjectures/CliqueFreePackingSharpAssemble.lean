import Conjectures.CliqueFreePackingSharpDraw

/-! Choose maximal disjoint groups, suppress proposals there and use
the same finite law for both the raw and the tested multipliers. -/

namespace CliqueFreePacking.Sharp
open Finset Sampling
noncomputable section

variable {B V : Type} [Fintype B] [Fintype V] {k : ℕ}
    {G : SimpleGraph V} {D : B → Board k V} {f : Weights B k V} {a : Rates}
    {r U μ ε η p : ℝ} {F : Finset (Finset (Cell B k V))} {y : Cell B k V → ℝ}

variable [DecidableEq B] [DecidableEq V]

theorem Ready.assemble (h : Ready G D f a r U μ ε η p) :
    ∃ F y L, Draw G D f a r U μ ε η p F y L := by
  obtain ⟨y,hy⟩ := h.plan
  obtain ⟨F,hg⟩ := groups_exist (trimmed G D) f.x (r^5)⁻¹ (r^(1/4:ℝ))
  obtain ⟨L,hm⟩ := group_step h.cutoff h.scale hg h.graph.free h.live.nn h.cap h.rates.load
    h.rates.group.le h.update
  have e := h.offers hy F
  have hu := Dyadic.high_one h.cutoff
  refine ⟨F,y,L,hy,hg,e,h.safety e.dom,?_,
    e.variance hg h.scale h.graph h.live.nn h.cap h.base h.means.scale.weight.le h.tiny,
    L.reads h.live.nn h.means.scale.pos,?_⟩
  · exact ⟨h.rates,e.rare,h.graph,by rw [h.gain]; exact hm,h.live.nn,h.cap,h.count⟩
  exact ⟨L.nn,L.total,L.Z_bounds hg hu,L.member,L.Z_mean hg⟩

end
end CliqueFreePacking.Sharp
