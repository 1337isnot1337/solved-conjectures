import Conjectures.UlamOddHighFix

/-! Choose a kernel that supports a fresh link after any deletion of bounded size. -/

namespace Ulam.Odd.High
open Finset Filter
open scoped Classical
noncomputable section

open Ulam.Duo Real
variable {V : Type} [DecidableEq V] {n m d r j k i h b : ℕ} {A B J : System V}
  {S T I U : Finset V} {x : V} {t z : ℝ}

variable [Fintype V]

theorem fresh (a : Uniform (arity d) A)
    (eq : sizes A (arity d) h = range d) (small : i < d)
    (room : 2*(k*(Fintype.card V)^(d-1)*(arity d*h)^(d+1)) ≤ A.card)
    (G : System V → Prop)
    (rich : ∀ E ⊆ A, A.card ≤ 2*E.card → ∃ S : Finset V, S.card = d ∧
      G (around E S)) :
    ∃ I : Finset V, I.card = i ∧ ∀ W : Finset V, W.card ≤ k →
      ∃ T : Finset V, T.card = d-i ∧ ∃ Q ⊆ around (avoid (around A I) W) T, G Q := by
  by_contra! no
  have bad (I : Finset V) : ∃ W : Finset V, W.card ≤ k ∧
      (I.card = i → ∀ T : Finset V, T.card = d-i →
        ∀ Q ⊆ around (avoid (around A I) W) T, ¬ G Q) := by
    by_cases good : I.card = i
    · obtain ⟨W,cap,h⟩ := no I good
      exact ⟨W,cap,fun _ => h⟩
    exact ⟨∅,by simp,fun e => False.elim (good e)⟩
  choose W cap miss using bad
  obtain ⟨E,sub,cnt,safe⟩ := delete_lists a eq small W (fun I _ => cap I)
  obtain ⟨S,len,ok⟩ := rich E sub (by omega)
  obtain ⟨I,part,size⟩ := exists_subset_card_eq (show i ≤ S.card by omega)
  let T := S \ I
  have st : T.card = d-i := by rw [show T = S \ I from rfl,card_sdiff_of_subset part,len,size]
  apply miss I size T st _ _ ok
  intro e he
  obtain ⟨dis,all⟩ := mem_around.mp he
  have out := safe _ all I size (part.trans subset_union_right)
  have sep : Disjoint e I := Disjoint.mono_right part dis
  have eT : e ∪ T = (e ∪ S) \ I := by
    rw [union_sdiff_distrib,sdiff_eq_self_of_disjoint sep]
  have add : (e ∪ T) ∪ I = e ∪ S := by rw [union_assoc,sdiff_union_of_subset part]
  refine mem_around.mpr ⟨Disjoint.mono_right sdiff_subset dis,mem_avoid.mpr
    ⟨mem_around.mpr ⟨?_,add.symm ▸ sub all⟩,eT.symm ▸ out⟩⟩
  exact eT.symm ▸ sdiff_disjoint

end
end Ulam.Odd.High
