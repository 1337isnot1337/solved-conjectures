import Conjectures.EightCycleBlock

namespace EightCycle.Shifts.System
open Finset
noncomputable section

open scoped Classical
open Function
variable {C K F X Y U V M : Type*} {b n m k l D R L p q r t : ℕ}
variable [Field F] [AddCommGroup M] [Module F M] [Fintype M]
  (S : System C F M D R) {i j h : C} {x y z : M × M} {a b' : M}
variable {S} {g : (M × M) × (M × M) → K} {c : K}
  {A B : Finset (M × M)} {E : Finset ((M × M) × (M × M))}
  {T V' : Finset ((M × M) × (M × M))}

theorem Block.exception (h : S.Block i g c E) (hg : rectangle_free n g) (hn : 0 < n) :
    ∃ a : M, ∀ b : M, ∀ T ⊆ E, (∀ e ∈ T, S.proj i e.1 = b) →
      side (2*R) n * D < T.card → a = b := by
  by_cases ha : ∃ a : M, ∃ T ⊆ E, (∀ e ∈ T, S.proj i e.1 = a) ∧ side (2*R) n * D < T.card
  · obtain ⟨a,T,ht,hp,hc⟩ := ha
    exact ⟨a,fun _ _ hu hq hd => h.dense hg hn ht hu hp hq hc hd⟩
  · exact ⟨0,fun b U hu hq hd => (ha ⟨b,U,hu,hq,hd⟩).elim⟩

theorem Block.bound [Fintype C] [Fintype F] (h : S.Block i g c E)
    (hg : rectangle_free n g) (hn : 0 < n) (hc : (Fintype.card C)^2 ≤ Fintype.card F) :
    E.card ≤ (side (2*R) n + 1)*D^2 := by
  obtain ⟨a,ha⟩ := h.exception hg hn
  let f := fun e : (M × M) × (M × M) => S.proj i e.1
  let P := fun e => f e = a
  have hA : #(E.filter P) ≤ D^2 :=
    (h.smaller (filter_subset _ _)).capacity (a:=a) (fun _ he => (mem_filter.mp he).2)
  have hB : #(E.filter (fun e => ¬P e)) ≤ D * (side (2*R) n * D) := by
    refine le_trans ?_ (Nat.mul_le_mul_right _ (h.spots hc))
    refine fibers (E.image f) f (fun _ he => mem_image_of_mem _ (mem_filter.mp he).1) ?_
    intro b _ T ht hp
    by_contra! hd
    have he := ha b T (ht.trans (filter_subset _ _)) hp hd
    obtain ⟨e,hem⟩ := card_pos.mp ((Nat.zero_le _).trans_lt hd)
    exact (mem_filter.mp (ht hem)).2 ((hp e hem).trans he.symm)
  rw [← card_filter_add_card_filter_not P]
  apply (Nat.add_le_add hA hB).trans
  exact le_of_eq (by ring)

end
end EightCycle.Shifts.System
