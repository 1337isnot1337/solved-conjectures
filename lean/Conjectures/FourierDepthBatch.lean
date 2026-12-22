import Conjectures.FourierDepthBasic

/-! A finite family of queries may be followed by a separate subtree
for each consistent assignment. Unreachable branches can be filled by leaves. -/

namespace FourierDim.Depth
open Finset Project
noncomputable section

variable {G : Type} [AddCommGroup G] [Module (ZMod 2) G]

def Computes (T : Tree G) (f : Input G → ℝ) := ∀ x, T.run x = f x

theorem batch_aux (A : Finset G) (p : Input G → Prop) (f : Input G → ℝ)
    {c : ℝ} (hc : 0 ≤ c)
    (next : ∀ x, p x → ∃ T : Tree G, (T.depth:ℝ) ≤ c ∧
      ∀ y, p y → (∀ a ∈ A, y a = x a) → T.run y = f y) :
    ∃ T : Tree G, (T.depth:ℝ) ≤ A.card + c ∧ ∀ x, p x → T.run x = f x := by
  classical
  induction A using Finset.induction_on generalizing p with
  | empty =>
    by_cases h : ∃ x, p x
    · obtain ⟨x,hx⟩ := h
      obtain ⟨T,size,ok⟩ := next x hx
      exact ⟨T,by simpa using size,fun y hy => ok y hy (by simp)⟩
    exact ⟨.leaf 0,by simpa [Tree.depth] using hc,fun x hx => (h ⟨x,hx⟩).elim⟩
  | @insert a A ha ih =>
    have branch (i : ZMod 2) := ih (fun x => p x ∧ x a = i) (by
      intro x hx
      obtain ⟨T,small,ok⟩ := next x hx.1
      refine ⟨T,small,fun y hy h => ok y hy.1 ?_⟩
      intro u hu
      rcases mem_insert.mp hu with rfl|m
      · exact hy.2.trans hx.2.symm
      exact h _ m)
    choose T small ok using branch
    refine ⟨.query a T,?_,fun x hx => ?_⟩
    · rw [card_insert_of_notMem ha,Nat.cast_add,Nat.cast_one,add_comm (A.card:ℝ),add_assoc]
      exact Tree.query_depth small
    rw [Tree.run]
    exact ok _ _ ⟨hx,rfl⟩

theorem batch (A : Finset G) (f : Input G → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (next : ∀ x : Input G, ∃ T : Tree G, (T.depth:ℝ) ≤ c ∧
      ∀ y : Input G, (∀ a ∈ A, y a = x a) → T.run y = f y) :
    ∃ T : Tree G, (T.depth:ℝ) ≤ A.card + c ∧ Computes T f := by
  obtain ⟨T,size,ok⟩ := batch_aux A (fun _ => True) f hc (fun x _ => by
    obtain ⟨T,size,ok⟩ := next x
    exact ⟨T,size,fun y _ => ok y⟩)
  exact ⟨T,size,fun x => ok x trivial⟩

end
end FourierDim.Depth
