import WildRedrawClasses
import WildRedrawCross

/-!
# The ordinary edge estimate for ten redrawn colours

On each ordinary four-set, charge one for each redrawn matching
pairing it internally. Deduct the alignments of two edges of the
same old colour, and all charges on sets containing an old block.
Extra squares are paid for by old, nonroot squares.
-/

namespace WildFour.Factorization.Rooted.Design.Redraw
open Finset

variable {V C : Type*} [DecidableEq V] [Fintype V] [Fintype C] [DecidableEq C]
  (G : Factorization V C) (z : V) (S : Finset C)

theorem onSet_total (nv : Fintype.card V = 34) :
    (∑ Q ∈ quads z, onSet G S Q) = S.card * 120 := by
  simp only [onSet,← filter_mem_eq_inter,card_filter]
  rw [sum_comm]
  refine sum_const_nat fun d _ => ?_
  rw [← card_filter, ← ordinary_pairs G z nv d]
  apply congrArg Finset.card
  ext Q
  rw [mem_filter,pairs,mem_filter]
  refine and_congr_right fun hq => ?_
  have four := (mem_powersetCard.mp hq).2
  simp [doubles,ends,← four,card_filter_eq_iff,filter_eq_self]

omit [Fintype V] in
theorem onSet_split (Q : Finset V) :
    onSet G S Q + onSet G (univ \ S) Q = (G.doubles Q).card := by
  have eq : (univ \ S) ∩ G.doubles Q = G.doubles Q \ S := by ext; simp [and_comm]
  rw [onSet,onSet,eq,inter_comm,card_inter_add_card_sdiff]

private theorem four_bound {Q : Finset V} (four : Q.card = 4) : (G.doubles Q).card ≤ 3 := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < Q.card by omega)
  have ok : Q.erase x ∈ (pool x).powersetCard 3 := mem_powersetCard.mpr
    ⟨erase_subset_erase _ (subset_univ _),by rw [card_erase_of_mem hx,four]⟩
  simpa [wt,insert_erase hx] using wt_le G x ok

private theorem charge (k u a o : ℕ) (cap : k+u ≤ 3) (ak : a ≤ k) (ao : a ≤ o) :
    k*u + a ≤ k + u.choose 2 + o*u := by
  by_cases zero : u = 0
  · simpa [zero] using ak
  have kcost : k*u ≤ k + u.choose 2 := by
    rcases (show u = 1 ∨ u = 2 ∨ u = 3 by omega) with e|e|e <;>
      rw [e] <;> simp [Nat.choose] <;> omega
  exact Nat.add_le_add kcost (ao.trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero zero)))

variable {F G : Factorization V C} {z : V} {S : Finset C} (h : FromSteiner F G z S)
include h

private theorem row {Q : Finset V} (hq : Q ∈ quads z) :
    onSet G S Q * onSet G (univ \ S) Q + (aligned F G z S Q).card +
      (faces F z Q).card * (G.doubles Q).card ≤
    onSet G S Q + (onSet F (univ \ S) Q).choose 2 +
      onSet F S Q * onSet F (univ \ S) Q := by
  have split := onSet_split G S Q
  obtain ⟨a,b⟩ := aligned_bound (F := F) (G := G) (S := S) hq
  have cap := four_bound G (mem_powersetCard.mp hq).2
  by_cases pos : (faces F z Q).Nonempty
  · have empty := h.no_old hq pos
    have one : (faces F z Q).card = 1 :=
      Nat.le_antisymm (h.unique_face hq) (card_pos.mpr pos)
    have old := onSet_split F S Q
    change (aligned F G z S Q).card ≤ onSet F S Q at b
    rw [h.same_retained] at split ⊢
    rw [one,show onSet F (univ \ S) Q = 0 by omega,mul_zero,one_mul]
    omega
  rw [not_nonempty_iff_eq_empty.mp pos,card_empty,zero_mul,add_zero,← h.same_retained]
  exact charge _ _ _ _ (split.le.trans cap) a b

/-- The ordinary mixed square estimate for any number of redrawn colours. -/
theorem FromSteiner.cross_bound :
    cross G z S ≤ 88 * S.card + S.card * (S.card - 1) + 2 * unchanged F G z S +
      nonroot F z S + cross F z S := by
  have all := sum_le_sum (s := quads z) fun Q hQ => row h hQ
  simp only [sum_add_distrib,← cross_count,← nonroot_count,onSet_total G z S h.size] at all
  have a := h.aligned_total
  have b := h.face_count
  omega

/-- The second square bound, including the root squares. -/
theorem FromSteiner.edge_estimate :
    let r := S.card
    allSquares G ≤ r.choose 2 * 7 + (33-r).choose 2 + 88*r + r*(r-1) +
      4 * unchanged F G z S + 2 * nonroot F z S + cross F z S := by
  have a := h.aggregate
  have b := h.mixed_split
  have c := h.cross_bound
  dsimp only at a ⊢
  omega

theorem FromSteiner.ten (r : S.card = 10) :
    allSquares G ≤ 1538 + 4 * unchanged F G z S + 2 * nonroot F z S + cross F z S := by
  have le := h.edge_estimate
  dsimp only at le
  rw [r,show Nat.choose 10 2 = 45 by decide,
    show Nat.choose (33-10) 2 = 253 by decide] at le
  omega

end WildFour.Factorization.Rooted.Design.Redraw
