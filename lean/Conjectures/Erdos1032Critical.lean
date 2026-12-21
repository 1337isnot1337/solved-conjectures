import Conjectures.Erdos1032Defs
import Conjectures.Erdos917Edges

namespace Erdos1032
open Finset Function
open scoped Classical
noncomputable section

open SimpleGraph

variable {V S : Type} [Nonempty S] {f : S → V → Hue}
  {M : V → V → Prop} {m : ℕ}

namespace Certificate

def graph (a : Certificate f M m) : SimpleGraph V where
  Adj x y := M x y ∨ M y x ∨ ∀ s, f s x ≠ f s y
  symm := by
    constructor
    rintro x y (h|h|h)
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    exact Or.inr (Or.inr (fun s => (h s).symm))
  loopless := by
    refine ⟨?_⟩
    rintro x (h|h|h)
    · exact a.distinct _ _ h rfl
    · exact a.distinct _ _ h rfl
    exact h (Classical.arbitrary S) rfl

theorem bad (a : Certificate f M m) : ¬a.graph.Colorable 3 := by
  rintro ⟨g⟩
  obtain ⟨x,y,h,eq⟩ := a.forced g (fun _ _ e => g.valid (Or.inr (Or.inr e)))
  exact g.valid (Or.inl h) eq

theorem holds (a : Certificate f M m) {H : SimpleGraph V} (sub : H ≤ a.graph)
    (no : ¬ H.Colorable 3) {x y} (xy : M x y) : H.Adj x y := by
  by_contra out
  obtain ⟨s,move⟩ := a.move _ _ xy
  refine no ⟨Coloring.mk (f s) ?_⟩
  intro u v h eq
  rcases sub h with e|e|e
  · obtain ⟨rfl,rfl⟩ := move u v e eq
    exact out h
  · obtain ⟨rfl,rfl⟩ := move v u e eq.symm
    exact out h.symm
  exact e s eq

theorem four (a : Certificate f M m) : a.graph.Colorable 4 := by
  obtain ⟨x,y,xy,_⟩ := a.forced (f (Classical.arbitrary S))
    (fun _ _ e => e _)
  obtain ⟨s,move⟩ := a.move _ _ xy
  let c (u : V) : Option Hue := if u = x then none else some (f s u)
  have sep : ∀ ⦃u v⦄, a.graph.Adj u v → c u ≠ c v := by
    intro u v h eq
    unfold c at eq
    split_ifs at eq with i j j
    · exact h.ne (i.trans j.symm)
    have r := Option.some.inj eq
    rcases h with e|e|e
    · exact i (move _ _ e r).1
    · exact j (move _ _ e r.symm).1
    exact e s r
  let col : a.graph.Coloring (Option Hue) := Coloring.mk c (fun h => sep h)
  simpa [Hue] using col.colorable

theorem extract [Fintype V] (a : Certificate f M m) :
    ∃ H : SimpleGraph V, Erdos917.Critical H 3 ∧ ∀ v, m ≤ 2*H.degree v := by
  let K := {H : SimpleGraph V | H ≤ a.graph ∧ ¬H.Colorable 3}
  obtain ⟨H,⟨sub,no⟩,least⟩ := K.toFinite.exists_minimal ⟨a.graph,le_rfl,a.bad⟩
  refine ⟨H,⟨chromaticNumber_eq_iff_colorable_not_colorable.mpr
    ⟨a.four.mono_left sub,no⟩,?_⟩,?_⟩
  · intro G lt
    by_contra h
    exact lt.not_ge (least ⟨lt.le.trans sub,h⟩ lt.le)
  intro x
  obtain ⟨U,size,get⟩ := a.thick x
  apply size.trans
  apply Nat.mul_le_mul_left
  rw [← card_neighborFinset_eq_degree]
  apply card_le_card
  intro y hy
  rw [mem_neighborFinset]
  exact (get y hy).elim (a.holds sub no) (fun h => (a.holds sub no h).symm)

end Certificate

end
end Erdos1032
