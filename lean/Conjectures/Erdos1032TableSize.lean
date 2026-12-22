import Conjectures.Erdos1032TableRoles

namespace Erdos1032.Table
open Function
open scoped Classical
noncomputable section

/-- Each control has one reserved index. Fill other indices with any
control whose inactive colors fit that slot. -/
theorem slots {D : Type} [Fintype D] [Nonempty D] {H : ℕ}
    (bound : Fintype.card (Ctl Mode D) ≤ H) : Nonempty (Slots D H) := by
  obtain ⟨d⟩ := ‹Nonempty D›
  have _ : Nonempty (Ctl Mode D) := ⟨filler d 0 (0,0,0)⟩
  obtain ⟨r⟩ : Nonempty (Ctl Mode D ↪ Fin H) :=
    Embedding.nonempty_of_card_le (bound.trans_eq (Fintype.card_fin H).symm)
  let x := invFun r
  have hx : LeftInverse x r := leftInverse_invFun r.injective
  let put (i : Copy) (p : Pad) (j : Fin H) :=
    if (x j).1 = i ∧ triple (x j) = p then x j else filler d i p
  have ok (i p j) : (put i p j).1 = i ∧ triple (put i p j) = p := by
    unfold put
    split
    · assumption
    exact ⟨rfl,filler_triple d i p⟩
  refine ⟨⟨put,fun i p j => (ok i p j).1,?_,?_,?_,?_⟩⟩
  · intro i p j s h
    rw [role_eval _ s (j:=1) (by decide) (by rwa [(ok i p j).1])]
    exact congrArg Prod.fst (ok i p j).2
  · intro i p j s h
    rw [role_eval _ s (j:=2) (by decide) (by rwa [(ok i p j).1])]
    exact congrArg (fun a : Pad => a.2.1) (ok i p j).2
  · intro i p j s h
    rw [role_eval _ s (j:=3) (by decide) (by rwa [(ok i p j).1])]
    exact congrArg (fun a : Pad => a.2.2) (ok i p j).2
  intro a
  exact ⟨triple a,r a,by simp [put,hx a]⟩

end
end Erdos1032.Table
