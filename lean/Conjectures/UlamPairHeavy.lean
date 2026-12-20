import Conjectures.UlamPairFans

namespace Ulam
open Finset Function
open scoped Classical
noncomputable section

variable {V : Type} {n k m r : ℕ}
variable {H K : Fin k → System V} {F : System V}

namespace Pairs
open Duo Real Filter
variable [DecidableEq V] {A B Q R : System V} {T U : Finset V} {g : Finset V → Finset V}
  {s h d j b : ℕ} {p : Equiv.Perm V}

variable [Fintype V]

/-- Either r disjoint pairs with s fresh completions each can be chosen,
or deleting at most r(s+2) vertices bounds every remaining codegree. -/
theorem peel (B : System V) (t : Triple B) (r : ℕ) (ps : 0 < s) :
    (∃ R g, Fans B R g s ∧ R.card = r) ∨
      ∃ T : Finset V, T.card ≤ r*(s+2) ∧
        ∀ e : Finset V, e.card = 2 → codegree (avoid B T) e ≤ s := by
  induction r with
  | zero =>
    left
    refine ⟨∅,fun _ => ∅,⟨?_,?_,?_,?_⟩,card_empty⟩ <;> simp [Fan,Matching]
  | succ r ih =>
    rcases ih with ⟨R,g,a,card⟩|⟨U,b,c⟩
    · let T := used R g
      by_cases light : ∀ e : Finset V, e.card = 2 → codegree (avoid B T) e ≤ s
      · right
        refine ⟨T,a.cost.trans ?_,light⟩
        rw [card,add_comm 2]
        exact Nat.mul_le_mul_right _ (by omega)
      push Not at light
      obtain ⟨e,he,large⟩ := light
      have tr : Triple (avoid B T) := fun b hb => t b (mem_avoid.mp hb).1
      rw [tr.codegree_eq he] at large
      obtain ⟨U,sub,len⟩ := exists_subset_card_eq large.le
      have ok (x) (hx : x ∈ U) : x ∉ e ∧ insert x e ∈ B ∧ Disjoint (insert x e) T := by
        obtain ⟨o,m⟩ := mem_link.mp (mem_filter.mp (sub hx)).2
        exact ⟨o,mem_avoid.mp m⟩
      obtain ⟨x,hx⟩ := card_pos.mp (ps.trans_eq len.symm)
      have fresh : Disjoint e T := (ok x hx).2.2.mono_left (subset_insert _ _)
      obtain ⟨nc,new⟩ := a.add he fresh len fun y hy => ⟨(ok y hy).1,
        disjoint_left.mp (ok y hy).2.2 (mem_insert_self _ _),(ok y hy).2.1⟩
      exact Or.inl ⟨_,_,new,by rw [nc,card]⟩
    exact Or.inr ⟨U,b.trans (Nat.mul_le_mul_right _ (by omega)),c⟩

end Pairs

end
end Ulam
