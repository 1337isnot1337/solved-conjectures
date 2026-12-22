import Conjectures.EightCycleUpper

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

abbrev Seed (Z M C I : Type*) := Z × (M × M) × C × I

def color (p : Seed Z M C I) :=
  P.hue p.1 (p.2.1,P.advance p.1 p.2.2.1 p.2.1 p.2.2.2)

def emit (p : Seed Z M C I) (v : O × O) : Node Z M O × Node Z M O :=
  (⟨p.1,p.2.1,v.1⟩,
    ⟨P.B.step p.2.2.1 p.1,P.advance p.1 p.2.2.1 p.2.1 p.2.2.2,v.2⟩)

theorem emit_inj : Injective (fun p : Σ _ : Seed Z M C I, O × O => P.emit p.1 p.2) := by
  rintro ⟨⟨z,x,i,u⟩,a,b⟩ ⟨⟨z',y,j,v⟩,d,e⟩ h
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
  obtain ⟨hz,hx,ha⟩ := Node.mk.inj h₁
  obtain ⟨hj,hv,he⟩ := Node.mk.inj h₂
  change z = z' at hz
  change x = y at hx
  change a = d at ha
  change b = e at he
  subst z' y d e
  have hi : i = j := P.B.step_inj z hj
  subst j
  have hu : u = v := P.advance_inj z i x hv
  subst v
  rfl

variable [Fintype I] [Fintype O] [Fintype Z]

theorem emit_edges (hd : Design I O N A Q b P.rel) (T : Finset (Seed Z M C I))
    (ht : ∀ p ∈ T, P.color p = c) : T.card * A^2 ≤ #(darts (P.graph c)) := by
  let U := fun p : Seed Z M C I =>
    (neighbors P.rel p.2.2.2) ×ˢ (neighbors P.rel p.2.2.2)
  have hq : #(T.sigma (α:=fun _ => O × O) U) = T.card*A^2 := by
    rw [card_sigma]
    refine sum_const_nat ?_
    intro p _
    unfold U
    rw [card_product,hd.block,sq]
  rw [← hq]
  refine card_le_card_of_injOn _ ?_ P.emit_inj.injOn
  intro p hp
  obtain ⟨hp',hv⟩ := mem_sigma.mp hp
  obtain ⟨hx,hy⟩ := mem_product.mp hv
  exact mem_darts.mpr ⟨⟨p.1.2.2.1,p.1.2.2.2,rfl,rfl,
    mem_neighbors.mp hx,mem_neighbors.mp hy⟩,ht _ hp'⟩

end
end EightCycle.Net
