import Conjectures.PCFHighSplit

/-! Double counting after deleting the edges chosen in earlier rounds. -/

namespace PCF

open Finset

variable {V : Type} [Fintype V] [DecidableEq V] {N : V → Finset V}
  {Δ L : ℕ} {Y : Finset V}

omit [Fintype V] in
theorem edge_count {I : Type} (A : Finset I) (D : I → Finset V) :
    ∑ i ∈ A, (D i).card = ∑ x ∈ A.biUnion D, (A.filter fun i => x ∈ D i).card := by
  have sub (i : I) (hi : i ∈ A) : (A.biUnion D).filter (fun x => x ∈ D i) = D i := by
    ext x
    exact ⟨fun h => (mem_filter.mp h).2,fun h =>
      mem_filter.mpr ⟨mem_biUnion.mpr ⟨i,hi,h⟩,h⟩⟩
  calc
    _ = ∑ i ∈ A, ∑ x ∈ A.biUnion D, if x ∈ D i then 1 else 0 := by
      apply sum_congr rfl
      intro i hi
      rw [← sum_filter,sub i hi]
      simp
    _ = _ := by rw [sum_comm]; simp

omit [DecidableEq V] in
theorem low_degree {x : V} (hx : x ∉ high N Δ) : 4*(N x).card ≤ Δ :=
  le_of_not_gt fun h => hx (mem_filter.mpr ⟨mem_univ _,h⟩)

theorem expansion (sn : Simple N) (pos : 0 < Δ)
    (D : ↥Y → Finset V) (sub : ∀ i, D i ⊆ N i.val \ high N Δ)
    (large : ∀ i, Δ ≤ 8*(D i).card) (A : Finset ↥Y) :
    A.card ≤ 2*(A.biUnion D).card := by
  have lower : A.card * Δ ≤ 8 * ∑ i ∈ A, (D i).card := by
    rw [mul_sum]
    simpa using sum_le_sum (s := A) (fun i _ => large i)
  rw [edge_count] at lower
  have upper : 4 * (∑ x ∈ A.biUnion D, (A.filter fun i => x ∈ D i).card)
      ≤ (A.biUnion D).card * Δ := by
    rw [mul_sum,← smul_eq_mul,← sum_const]
    apply sum_le_sum
    intro x hx
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
    have card : (A.filter fun i => x ∈ D i).card ≤ (N x).card := by
      apply card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
      intro j hj
      exact sn.symm (mem_sdiff.mp (sub j (mem_filter.mp hj).2)).1
    exact (Nat.mul_le_mul_left 4 card).trans (low_degree (mem_sdiff.mp (sub i hi)).2)
  apply Nat.le_of_mul_le_mul_right _ pos
  rw [mul_assoc]
  omega

theorem residual {h : ℕ} (room : 8*(L+h) ≤ Δ)
    (i : ↥(exceptions N (high N Δ) L)) (W : Finset V) (size : W.card ≤ h) :
    Δ ≤ 8*((N i.val \ high N Δ) \ W).card := by
  obtain ⟨large,small⟩ := mem_filter.mp i.property
  have hi := (mem_filter.mp large).2
  unfold front at small
  have eq := card_sdiff_add_card_inter (N i.val) (high N Δ)
  have eq' := card_sdiff_add_card_inter (N i.val \ high N Δ) W
  have sub : ((N i.val \ high N Δ) ∩ W).card ≤ W.card := card_le_card inter_subset_right
  omega

end PCF
