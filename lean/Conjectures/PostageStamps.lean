import Conjectures.PostagePositive
import Conjectures.PostageHit

namespace Postage.Lift
open Finset
noncomputable section

variable {h p q s k D H : ℕ} {V E : Type} [Fintype E] [DecidableEq E]
  {G : Board h V E} {a : E} {e : Fin h → V} {o : Fin h}

variable {L : V → Cell h E} {M : Moduli (Row h E)} {pos : Bool} {u b : ℕ}

variable {n l : ℕ} {z : Row h E → ℤ} {x : Fin h → ℕ}

abbrev Choices (h p b q : ℕ) (V E : Type) :=
  V × Fin q × (Input h E → Fin (p+2*b+1))

def param (G : Board h V E) (o : Fin h) (L : V → Cell h E) (M : Moduli (Row h E))
    (q p b : ℕ) (f : Choices h p b q V E) :=
  value G o L M q f.1 f.2.1 (fun t => ((f.2.2 t).val:ℤ)-b)

variable [Fintype V]

def stamps (G : Board h V E) (o : Fin h) (L : V → Cell h E) (M : Moduli (Row h E))
    (q p b : ℕ) := univ.image (param G o L M q p b)

theorem stamps_card (G : Board h V E) (o : Fin h) (L : V → Cell h E) (M : Moduli (Row h E))
    (q p b : ℕ) :
    (stamps G o L M q p b).card ≤ Fintype.card V * (q * (p+2*b+1)^Fintype.card (Input h E)) := by
  refine card_image_le.trans ?_
  simp only [card_univ,Choices,Fintype.card_prod,Fintype.card_fin,Fintype.card_fun,le_refl]

theorem stamps_mem (hk : k < q) (v : V) {X : Input h E → ℤ}
    (hX : ∀ t, Window p b (X t)) :
    value G o L M q v k X ∈ stamps G o L M q p b := by
  let u : Input h E → Fin (p+2*b+1) := fun t => ⟨(X t + b).toNat,by
    have := hX t
    unfold Window at this
    omega⟩
  refine mem_image.mpr ⟨(v,⟨k,hk⟩,u),mem_univ _,?_⟩
  have hu : (fun t => ((u t).val:ℤ)-b) = X := by
    funext t
    have := hX t
    unfold Window at this
    dsimp [u]
    omega
  exact congrArg (value G o L M q v k) hu

theorem stamps_allowed (hl : Layout G o L) (hm : Room M s p q D) (hs : Suitable G pos s)
    (hp : ∀ v, barrier (L v) D b ≤ p) : Allowed pos (stamps G o L M q p b) := by
  intro hpos w hw
  obtain ⟨⟨v,j,f⟩,_,rfl⟩ := mem_image.mp hw
  refine hl.positive hm hs j.isLt (fun t => ?_) v (hp v) (hs.1 hpos v)
  change Window p b ((f t).val - (b:ℤ))
  unfold Window
  have := (f t).isLt
  omega

theorem Prepared.rep (hh : 2 ≤ h) (hl : Prepared G o L D H)
    (hm : Room M s p q D) (hs : Suitable G pos s) (hp : charge h E D ≤ p)
    (hg : Good G s (n/M.volume)) :
    Rep (stamps G o L M q p (width h E D H)) h n := by
  obtain ⟨e,x,X,hx,hX,he⟩ := hl.hit hh hm hs hp hg
  exact ⟨_,fun i => stamps_mem (hx i) (e i) (fun t => hX (some (i,t))),he⟩

end
end Postage.Lift
