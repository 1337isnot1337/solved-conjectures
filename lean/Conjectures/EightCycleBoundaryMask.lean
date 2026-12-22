import Conjectures.EightCycleBoundaryChance

namespace EightCycle.Boundary
open Finset Quad
open scoped Classical
noncomputable section

variable {A B : Type} [Fintype A] [Fintype B] {R S : A → B → Prop}
  {a x y z : A} {b c d : B} {h k n t C D : ℕ}

open PCF Random

variable (X : Fin t → A) (Y : Fin t → B)
  (u v w : A × B → Fin ((t^64)^2))

theorem anchor (C : ℕ) (i : Fin t) (b : B) :
    draw C t (mix (mask X Y) u v) (X i) b ↔ draw C t u (X i) b := by
  have m : (X i,b) ∉ mask X Y := fun h => (mem_filter.mp h).2.1 i rfl
  simp [draw,mix,m]

theorem anchor' (C : ℕ) (j : Fin t) (a : A) :
    flip (draw C t (mix (mask X Y) u v)) (Y j) a ↔ flip (draw C t u) (Y j) a := by
  have m : (a,Y j) ∉ mask X Y := fun h => (mem_filter.mp h).2.2 j rfl
  change draw _ _ _ a (Y j) ↔ draw _ _ _ a (Y j)
  simp [draw,mix,m]

theorem stable (C : ℕ) (p : Fin t × Fin t) :
    cell (draw C t (mix (mask X Y) u v)) X Y p = cell (draw C t u) X Y p := by
  ext ⟨a,b⟩
  simp only [cell,mem_product,mem_own,anchor X Y u v,anchor' X Y u v]

theorem fresh (g : Grid (draw C t (mix (mask X Y) u v)) X Y) (p : Fin t × Fin t) :
    live C t (cell (draw C t (mix (mask X Y) u w)) X Y p) v := by
  rw [stable,← stable X Y u v]
  obtain ⟨a,h,b,k,m⟩ := g.2 p.1 p.2
  have mem : (a,b) ∈ cell (draw C t (mix (mask X Y) u v)) X Y p :=
    mem_product.mpr ⟨h,k⟩
  have hm := cell_mask g p mem
  intro n
  apply n (a,b) mem
  simpa only [draw,mix,hm,ite_true] using m

end
end EightCycle.Boundary
