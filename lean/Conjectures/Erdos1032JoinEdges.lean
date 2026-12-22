import Conjectures.Erdos1032JoinDefs

/-! Deleting one edge from a critical graph forces its endpoints to agree in every proper three-coloring. Conversely a single potentially monochromatic edge costs only one extra color. -/

namespace Erdos1032.Join
open Finset Filter SimpleGraph Erdos917
open scoped Classical
noncomputable section

variable {V W D : Type} {G : SimpleGraph V} {H : SimpleGraph W} {K : SimpleGraph D}
  {x y a b : V} {u v : W}

def samePair (x y a b : V) := a = x ∧ b = y ∨ a = y ∧ b = x

theorem samePair.swap (p : samePair x y a b) : samePair x y b a := by
  rcases p with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact Or.inr ⟨rfl,rfl⟩
  exact Or.inl ⟨rfl,rfl⟩

def cut (G : SimpleGraph V) (x y : V) : SimpleGraph V where
  Adj a b := G.Adj a b ∧ ¬ samePair x y a b
  symm := ⟨fun _ _ e => ⟨e.1.symm,fun s => e.2 s.swap⟩⟩
  loopless := ⟨fun _ e => e.1.ne rfl⟩

theorem cut_lt (e : G.Adj x y) : cut G x y < G := by
  refine lt_of_le_not_ge (fun _ _ a => a.1) ?_
  exact fun sub => (sub e).2 (Or.inl ⟨rfl,rfl⟩)

def Proper (G : SimpleGraph V) (f : V → Fin 3) :=
  ∀ ⦃x y⦄, G.Adj x y → f x ≠ f y

theorem colorable (f : V → Fin 3) (ok : Proper G f) : G.Colorable 3 :=
  ⟨Coloring.mk f (fun e => ok e)⟩

theorem precluded (critical : Critical G 3) : ¬ G.Colorable 3 :=
  (chromaticNumber_eq_iff_colorable_not_colorable.mp critical.1).2

theorem force (critical : Critical G 3) {f : V → Fin 3} (ok : Proper (cut G x y) f) :
    f x = f y := by
  by_contra ne
  apply precluded critical
  apply colorable f
  intro a b e
  by_cases p : samePair x y a b
  · rcases p with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ne
    exact Ne.symm ne
  exact ok ⟨e,p⟩

theorem witness (critical : Critical G 3) (e : G.Adj x y) :
    ∃ f : V → Fin 3, Proper (cut G x y) f ∧ f x = f y := by
  obtain ⟨c⟩ := critical.2 _ (cut_lt e)
  have ok : Proper (cut G x y) c := fun _ _ h => c.valid h
  exact ⟨c,ok,force critical ok⟩

theorem one_extra (c : (cut G x y).Colorable 3) : G.Colorable (3+1) := by
  obtain ⟨f⟩ := c
  let p : G.Coloring (Option (Fin 3)) := Coloring.mk
    (fun a => if a = x then none else some (f a)) (by
      intro a b e eq
      split_ifs at eq with a0 b0 b0
      · exact e.ne (a0.trans b0.symm)
      apply f.valid (show (cut G x y).Adj a b from ⟨e,?_⟩) (Option.some.inj eq)
      exact fun o => o.elim (fun s => a0 s.1) (fun s => b0 s.2))
  simpa using p.colorable

theorem minimal (edge : G.Adj x y) (no : ¬ G.Colorable 3)
    (less : ∀ K < G, K.Colorable 3) : Critical G 3 :=
  ⟨chromaticNumber_eq_iff_colorable_not_colorable.mpr
    ⟨one_extra (less _ (cut_lt edge)),no⟩,less⟩

end
end Erdos1032.Join
