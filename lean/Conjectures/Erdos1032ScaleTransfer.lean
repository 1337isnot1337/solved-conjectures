import Conjectures.Erdos1032Critical
import Conjectures.Erdos1032JoinDefs

/-! Relabel a certificate on the required initial segment, preserving its thickness. -/

namespace Erdos1032.Certificate
open Finset
open scoped Classical
noncomputable section

variable {V S W : Type} {f : S → V → Hue} {M : V → V → Prop} {m n : ℕ}

theorem relabel (h : Certificate f M m) (e : W ≃ V) :
    Certificate (fun s u => f s (e u)) (fun u v => M (e u) (e v)) m where
  distinct := fun _ _ xy eq => h.distinct _ _ xy (congrArg e eq)
  forced := by
    intro g hg
    have h' : Respects f (g ∘ e.symm) := by
      intro x y sep
      apply hg
      intro s
      simpa only [Equiv.apply_symm_apply] using sep s
    obtain ⟨x,y,xy,eq⟩ := h.forced _ h'
    exact ⟨e.symm x,e.symm y,by simpa only [Equiv.apply_symm_apply] using xy,eq⟩
  move := by
    intro x y xy
    obtain ⟨s,hs⟩ := h.move _ _ xy
    refine ⟨s,?_⟩
    intro u v uv eq
    obtain ⟨a,b⟩ := hs _ _ uv eq
    exact ⟨e.injective a,e.injective b⟩
  thick := by
    intro x
    obtain ⟨U,size,neigh⟩ := h.thick (e x)
    refine ⟨U.map e.symm.toEmbedding,by rwa [card_map],?_⟩
    intro y hy
    obtain ⟨u,hu,rfl⟩ := mem_map.mp hy
    simpa only [Equiv.toEmbedding_apply,Equiv.apply_symm_apply] using neigh u hu

theorem on_fin [Fintype V] [Nonempty S] (h : Certificate f M m)
    (size : Fintype.card V = n) : Join.Available m n :=
  (h.relabel (Fintype.equivFinOfCardEq size).symm).extract

end
end Erdos1032.Certificate
