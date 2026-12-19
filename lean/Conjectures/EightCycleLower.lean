import Conjectures.EightCycleEmit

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

variable [Fintype I] [Fintype O] [Fintype Z] [Fintype C]

omit [Fintype I] [Fintype C] in
theorem bipartite (c : K) : Bipartite (P.graph c) := by
  let f := fun x : Node Z M O => P.B.tint x.root
  refine ⟨event (fun x => f x = true),event (fun x => f x = false),?_,?_⟩
  · rw [disjoint_left]
    intro x hx hy
    simp only [mem_event] at hx hy
    simp [hx] at hy
  · rintro x y ⟨⟨i,u,h⟩,_⟩
    have ht : f y ≠ f x := by unfold f; rw [← h.1];exact P.B.color i _
    simp only [mem_event]
    cases hx : f x <;> cases hy : f y <;> simp_all

theorem lower [Fintype K] [Nonempty K] (hd : Design I O N A Q b P.rel) :
    ∃ c, Fintype.card (Node Z M O) * (Fintype.card C * N * A) ≤
      2 * Fintype.card K * (P.graph c).edgeFinset.card := by
  obtain ⟨c,_,hq⟩ := frequent univ univ_nonempty P.color (fun _ _ => mem_univ _)
  rw [card_univ,card_univ] at hq
  have hs := P.emit_edges (c:=c) hd (univ.filter fun p => P.color p = c)
    (fun _ hp => (mem_filter.mp hp).2)
  rw [count_darts] at hs
  refine ⟨c,?_⟩
  calc
    _ = Fintype.card (Seed Z M C I) * A^2 := by
      rw [Node.count]
      unfold Seed
      simp only [Fintype.card_prod,hd.indices,hd.size]
      ring
    _ ≤ _ := by
      apply (Nat.mul_le_mul_right _ hq).trans
      rw [mul_assoc,mul_comm 2,mul_assoc]
      exact Nat.mul_le_mul_left _ hs

end
end EightCycle.Net
