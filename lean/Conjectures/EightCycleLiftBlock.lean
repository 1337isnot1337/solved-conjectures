import Conjectures.EightCycleDetours
import Conjectures.EightCycleOverlap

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
variable {P} {E : Finset (Node Z M O × Node Z M O)} [Fintype I] [Fintype O]

theorem above_tag (hle : H ≤ P.graph c) (he : ∀ p ∈ E, P.over H z i p)
    (hd : Design I O N A Q b P.rel) (ht : ∀ p ∈ E, (p.1.tag,p.2.tag) = (x,y)) :
    E.card ≤ A^2 := by
  rcases E.eq_empty_or_nonempty with h|⟨p,hp⟩
  · simp [h]
  have hu {q} (hq : q ∈ E) : ∃ u, y = P.advance z i x u ∧ P.rel u q.1.copy ∧ P.rel u q.2.copy := by
    obtain ⟨ha,h₁,h₂⟩ := he q hq
    obtain ⟨hx,hy⟩ := Prod.mk.inj (ht q hq)
    rw [← hy]
    exact from_center hle ha h₁ hx h₂
  obtain ⟨u,h₁,_⟩ := hu hp
  calc
    _ ≤ #((neighbors P.rel u) ×ˢ (neighbors P.rel u)) := by
      refine pack (fun p => (p.1.copy,p.2.copy)) ?_ ?_
      · intro q hq
        obtain ⟨v,hv,hc,hc'⟩ := hu hq
        have ht := P.advance_inj z i x (hv.symm.trans h₁)
        subst v
        exact mem_product.mpr ⟨mem_neighbors.mpr hc,mem_neighbors.mpr hc'⟩
      · intro q hq r hr hm
        obtain ⟨_,ha,hb⟩ := he q hq
        obtain ⟨_,ha',hb'⟩ := he r hr
        obtain ⟨h₁,h₂⟩ := Prod.mk.inj ((ht q hq).trans (ht r hr).symm)
        exact Prod.ext (Node.eq (ha.trans ha'.symm) h₁ (Prod.mk.inj hm).1)
          (Node.eq (hb.trans hb'.symm) h₂ (Prod.mk.inj hm).2)
    _ = A^2 := by rw [card_product,hd.block,sq]

def cap (R n D A : ℕ) := (side (2*R) n + 1)*D^2*A^2

theorem base_bound [Fintype C] [Fintype F] (hle : H ≤ P.graph c) (ho : Ordinary H)
    (hd : Design I O N A Q b P.rel) (hg : rectangle_free n P.paint) (hn : 0 < n)
    (hs : (Fintype.card C)^2 ≤ Fintype.card F) (he : ∀ p ∈ E, P.over H z i p) :
    E.card ≤ cap R n D A := by
  have ht := (one_block hle ho he).bound (P.free_at hg z) hn hs
  refine le_trans ?_ (Nat.mul_le_mul_right (A^2) ht)
  refine fibers _ (fun p => (p.1.tag,p.2.tag)) (fun _ hp => mem_image_of_mem _ hp) ?_
  rintro ⟨x,y⟩ _ T hu hq
  exact above_tag hle (fun _ hp => he _ (hu hp)) hd hq

end
end EightCycle.Net
