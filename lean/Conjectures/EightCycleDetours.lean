import Conjectures.EightCycleNet

namespace EightCycle.Net
open Finset
noncomputable section

open scoped Classical
open Function
variable {C K F X Y U V M : Type*} {b n m k l D R L p q r t : ℕ}
open Base Shifts Copies
variable {Z I O : Type*} {N A Q : ℕ}
variable [Field F] [AddCommGroup M] [Module F M] [Fintype M]
  (P : Net C Z F M I O K D R) {z r₀ : Z} {i j h h' : C} {x y w : M × M} {u v : I}
  {a a' d d' e e' s s' : Node Z M O} {c : K} {H : SimpleGraph (Node Z M O)}

variable {P}

theorem detour (hle : H ≤ P.graph c) (ho : Ordinary H)
    (ha : live H a) (hd : live H d) (he : P.B.step i a.root = d.root) :
    P.S.Bridge i (P.hue a.root) c a.tag d.tag := by
  rcases (projections hle).backtrack ho ha hd he with ht|⟨x,y,j,h₁,h₂,h₃,hj|hi⟩
  · exact ⟨i,0,(P.S.line i).zero_mem,by rw [sub_zero];exact within hle ht he,
      Or.inl (by rw [sub_zero];exact (hle ht).2)⟩
  · obtain ⟨hx,hy,hi⟩ := hj
    have hv := System.chain (within hle h₁ hx) (within hle h₂ hy)
    have hr : a.root = y.root := by rw [← hy,← hx,P.B.turn]
    refine ⟨j,a.tag-y.tag,hv,?_,Or.inl ?_⟩
    · rw [sub_sub_sub_cancel_left]
      exact within hle h₃ hi
    · rw [sub_sub_cancel,hr]
      exact (hle h₃).2
  · obtain ⟨hi,hx,hy⟩ := hi
    have hv := System.chain (within hle h₂ hx) (within hle h₃ hy)
    refine ⟨j,x.tag-d.tag,hv,?_,Or.inr ?_⟩
    · rw [sub_sub_sub_cancel_right]
      exact within hle h₁ hi
    · rw [add_sub_cancel]
      exact (hle h₁).2

def over (P : Net C Z F M I O K D R) (H : SimpleGraph (Node Z M O))
    (z : Z) (i : C) (p : Node Z M O × Node Z M O) :=
  H.Adj p.1 p.2 ∧ p.1.root = z ∧ p.2.root = P.B.step i z

variable {E : Finset (Node Z M O × Node Z M O)}

theorem one_block (hle : H ≤ P.graph c) (ho : Ordinary H) (he : ∀ p ∈ E, P.over H z i p) :
    P.S.Block i (P.hue z) c (E.image fun p => (p.1.tag,p.2.tag)) := by
  constructor
  · intro q hq
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
    obtain ⟨h₁,ha,hb⟩ := he p hp
    exact within hle h₁ (by rw [ha,hb])
  · intro q hq t ht
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
    obtain ⟨r,hr,rfl⟩ := mem_image.mp ht
    obtain ⟨h₁,ha,_⟩ := he p hp
    obtain ⟨h₂,_,hb⟩ := he r hr
    rw [← ha]
    exact detour hle ho ⟨_,h₁⟩ ⟨_,h₂.symm⟩ (by rw [ha,hb])

end
end EightCycle.Net
