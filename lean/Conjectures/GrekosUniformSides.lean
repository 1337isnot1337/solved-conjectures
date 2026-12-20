import Conjectures.GrekosUniformArray

/-! Growing pairwise disjoint sides costs only one side of
additional elements in the pool at each extension. -/

namespace GrekosOrderGrowth.Uniform
open GrekosGroupOrders (Sums ent npos Wseq Wseq_card)
open Pointwise
universe u
noncomputable section

variable {G : Type*} [AddCommGroup G] {T A : Set G} {m : ℕ} {pool : Finset G}

theorem GoodSides.extend [DecidableEq G] {n N : ℕ} {S : Fin n → Finset G}
    (hS : GoodSides T A m n N S) (H : Hyp T A m pool) (size : (n+1)*N ≤ pool.card) :
    ∃ V : Finset G, GoodSides T A m (n + 1) N (Fin.cons V S) := by
  obtain ⟨hc, hb, hd⟩ := hS
  have used : (Finset.univ.biUnion S).card ≤ n * N := by
    simpa using Finset.card_biUnion_le_card_mul Finset.univ S N (fun i _ => (hc i).le)
  have space : N ≤ (pool \ Finset.univ.biUnion S).card := by
    rw [Nat.succ_mul] at size
    exact (show N ≤ pool.card - (Finset.univ.biUnion S).card by omega).trans
      (Finset.le_card_sdiff _ _)
  obtain ⟨V,hVC,hVcard⟩ := Finset.exists_subset_card_eq space
  have hVb : ∀ x ∈ V, Bad T A m x := fun x hx => H.bad x (Finset.mem_sdiff.mp (hVC hx)).1
  have hVd : ∀ j, Disjoint V (S j) := fun j => Finset.disjoint_left.2 fun x hx hxS =>
    (Finset.mem_sdiff.mp (hVC hx)).2 (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, hxS⟩)
  refine ⟨V, fun i => ?_, fun i => ?_, fun i j hij => ?_⟩
  · refine Fin.cases ?_ (fun j => ?_) i
    · simp [hVcard]
    · simpa using hc j
  · refine Fin.cases ?_ (fun j => ?_) i
    · simpa using hVb
    · simpa using hb j
  · induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact absurd rfl hij
      | succ j => simpa using hVd j
    | succ i =>
      induction j using Fin.cases with
      | zero => simpa using (hVd i).symm
      | succ j => simpa using hd i j (fun h => hij (by rw [h]))

theorem Hyp.sides [DecidableEq G] (H : Hyp T A m pool) (n N : ℕ) (size : n*N ≤ pool.card) :
    ∃ S : Fin n → Finset G, GoodSides T A m n N S := by
  induction n with
  | zero => exact ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨S, hS⟩ := ih ((Nat.mul_le_mul_right _ (Nat.le_succ n)).trans size)
    obtain ⟨V, hV⟩ := hS.extend H size
    exact ⟨_, hV⟩

end
end GrekosOrderGrowth.Uniform
