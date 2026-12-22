import Conjectures.Erdos1032TableGlue

namespace Erdos1032.Table
open Function
open scoped Classical
noncomputable section

variable {Choice Digit : Type}

variable {f : Ctl Choice Digit → Fin 3} {c : Choice} {i j : Copy} {d e : Digit}
    {σ τ : Equiv.Perm (Fin 3)} {u v : Slot Choice}

theorem separate {T : Type} {x y : T} (h : ∀ g : T → Fin 3, g x = g y) : x = y := by
  by_contra ne
  simpa [ne] using h (fun z => if z = y then 0 else 1)

theorem read_role (c : Choice) (i : Copy) (d : Digit) (s : State Choice Digit) :
    (read c i d s).1 = s.1 := by unfold read; split <;> rfl

theorem Knows.common (a : Knows f c i d σ u) (b : Knows f c j e τ v)
    (p : ∀ x y, Edge x y → f x ≠ f y) : σ = τ ∧ u.1 = v.1 := by
  have agree (g : Copy → Fin 3) : σ (g u.1) = τ (g v.1) := by
    let l (y : Slot Choice) := g y.1
    refine (a.apply p (program c j e l) l ?_).symm.trans (b l)
    intro s
    simp only [program_eval,l,read_role]
  have eq : σ = τ := Equiv.ext (fun x => agree (fun _ => x))
  refine ⟨eq,separate ?_⟩
  intro g
  exact σ.injective ((agree g).trans (congrArg (fun t : Equiv.Perm (Fin 3) => t (g v.1))
    eq.symm))

theorem Knows.choice (a : Knows f c i d σ u) (b : Knows f c i e σ v)
    (p : ∀ x y, Edge x y → f x ≠ f y) : u.2.1 = v.2.1 := by
  apply separate
  intro g
  let l (y : Slot Choice) := g y.2.1
  apply σ.injective
  refine (a.apply p (program c i e l) l ?_).symm.trans (b l)
  intro s
  by_cases h : i = s.1 <;> simp [program_eval,l,read,h]

theorem Knows.color (a : Knows f c i d σ u)
    (p : ∀ x y, Edge x y → f x ≠ f y) (g : Copy → Fin 3) (h : Choice → Bool → Fin 3) :
    f (i,d,g,h) = σ (if i = u.1 then h u.2.1 u.2.2 else g u.1) := by
  refine a.apply p (i,d,g,h)
    (fun v => if i = v.1 then h v.2.1 v.2.2 else g v.1) ?_
  intro s
  by_cases e : i = s.1 <;> simp [eval,read,e]

end
end Erdos1032.Table
