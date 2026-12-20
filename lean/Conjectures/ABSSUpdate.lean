import Conjectures.ABSSAccept

namespace ABSS
open Finset Function
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : Board V}

namespace Round
variable {S : State G} (A : Round S)
variable (ω : V → Option V)

theorem update_x : (A.update ω).X = S.X \ A.fixed ω := by
  ext x
  change x ∈ (A.update ω).live false ↔ _
  rw [A.keep,mem_sdiff]
  refine and_congr_right fun _ => ⟨fun h t => h _ (A.on_fixed ω t) rfl,?_⟩
  intro h a t e
  change a.1 = x at e
  exact h (e ▸ (A.accepted ω t).1)

theorem update_i : (A.update ω).I = S.I \ (A.fixed ω).image (chosen ω) := by
  ext i
  change i ∈ (A.update ω).live true ↔ _
  rw [A.keep,mem_sdiff]
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · intro h t
    obtain ⟨x,hx,rfl⟩ := mem_image.mp t
    exact h _ (A.on_fixed ω hx) rfl
  · intro h a t e
    change a.2 = i at e
    obtain ⟨u,v⟩ := A.accepted ω t
    exact h (mem_image.mpr ⟨a.1,u,v.trans e⟩)

theorem step_back (sol : (A.update ω).solved) : S.solved := by
  refine State.extend (A.fits ω) ⟨A.update_x ω,A.update_i ω,?_⟩ sol
  intro x _ i _ h
  change 0 < (if ¬probed A.P (G.edge (x,i)) ω then A.clip (x,i) else 0) at h
  split at h
  next keep =>
    refine ⟨A.clip_pos h,fun y hy e => keep ⟨y,chosen ω y,(A.on_fixed ω hy).1,e⟩⟩
  exact False.elim (lt_irrefl _ h)

theorem update_entry {a : Cell V} (v : (A.update ω).allowed a) :
    ((A.update ω).w a = 0 ∨ 1 ≤ (A.update ω).w a) ∧ (A.update ω).w a ≤ A.K := by
  change (let w := if ¬probed A.P (G.edge a) ω then A.clip a else 0
          (w = 0 ∨ 1 ≤ w) ∧ w ≤ A.K)
  dsimp only
  split
  · exact A.bounds (A.update_valid ω v)
  exact ⟨Or.inl rfl,A.pk.le⟩

end Round

end
end ABSS
