import Conjectures.Erdos1032JoinGlue

/-! Relabel the second palette to agree at the shared vertex, then combine the colorings. -/

namespace Erdos1032.Join
open Finset Filter SimpleGraph Erdos917
open scoped Classical
noncomputable section

variable {V W D : Type} {G : SimpleGraph V} {H : SimpleGraph W} {K : SimpleGraph D}
  {x y a b : V} {u v : W}

namespace Glue
variable (s : Glue D x u)

theorem mix (h : K ≤ s.joined G H y v)
    (f : V → Fin 3) (g : W → Fin 3)
    (l : ∀ a b, (cut G x y).Adj a b → K.Adj (s.L a) (s.L b) → f a ≠ f b)
    (r : ∀ a b, (cut H u v).Adj a b → K.Adj (s.R a) (s.R b) → g a ≠ g b)
    (cross : K.Adj (s.L y) (s.R v) → f y ≠ Equiv.swap (g u) (f x) (g v)) :
    K.Colorable 3 := by
  let τ := Equiv.swap (g u) (f x)
  let c : D → Fin 3 := Function.extend s.L f (Function.extend s.R (τ ∘ g) (fun _ => 0))
  have left (a) : c (s.L a) = f a := s.L.injective.extend_apply _ _ _
  have right (b) : c (s.R b) = τ (g b) := by
    by_cases e : b = u
    · rw [e,← s.bond,left]
      exact (Equiv.swap_apply_left _ _).symm
    have out : ¬ ∃ a, s.L a = s.R b := by
      rintro ⟨a,ha⟩
      exact e (s.only _ _ ha).2
    unfold c
    rw [Function.extend_apply' _ _ _ out,s.R.injective.extend_apply]
    rfl
  apply colorable c
  intro p q edge
  rcases h edge with ⟨a,b,ok,rfl,rfl⟩ | ⟨a,b,ok,rfl,rfl⟩ | ⟨link,_⟩
  · rw [left,left]
    exact l a b ok edge
  · rw [right,right]
    exact τ.injective.ne (r a b ok edge)
  rcases link with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rw [left,right]
    exact cross edge
  rw [left,right]
  exact (cross edge.symm).symm

theorem blocked (left : Critical G 3) (right : Critical H 3) (e : G.Adj x y) :
    ¬ (s.joined G H y v).Colorable 3 := by
  rintro ⟨c⟩
  have a : c (s.L x) = c (s.L y) := force (f:=c ∘ s.L) left
    (fun _ _ h => c.valid (s.left h))
  have b : c (s.R u) = c (s.R v) := force (f:=c ∘ s.R) right
    (fun _ _ h => c.valid (s.right h))
  exact c.valid (s.bridge e.ne) (a.symm.trans ((congrArg c s.bond).trans b))

end Glue

end
end Erdos1032.Join
