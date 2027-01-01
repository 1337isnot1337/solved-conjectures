import WildNearNested

/-!
# At maximum degree 22 the cut is balanced

A common neighbourhood of an edge in the remaining part would
be too large for an independent set in N. The maximum degree then
forces all three parts to have size 11.
-/

namespace WildFour.Factorization.Rooted.Design.Tight.Near
open Finset

variable {C : Type*} [DecidableEq C] (G : Finset C → Prop) [DecidablePred G]
  {A B L N S : Finset C} {x y : C}

theorem across_union (A : Finset C) (dis : Disjoint B L) :
    across G A (B ∪ L) = across G A B + across G A L := by
  rw [across_symm,across_symm G A B,across_symm G A L]
  exact sum_union dis

theorem balanced (sz : S.card = 33) (free : Free G S 4) (many : 359 ≤ (edges G S).card)
    (mx : MaxAt G S x) (n : N = nbr G S x) (my : MaxAt G N y) (l : L = nbr G N y)
    (b : B = N \ L) (a : A = S \ N) (k : N.card = 22) :
    A.card = 11 ∧ B.card = 11 ∧ L.card = 11 ∧
    359 ≤ across G A B + across G A L + across G B L := by
  obtain ⟨rs,tot,hb,hl,e⟩ := nested G sz free many mx n my l b
  have ns : N ⊆ S := n.symm ▸ filter_subset ..
  have ln : L ⊆ N := l.symm ▸ filter_subset ..
  have ac : A.card = 11 := by rw [a,card_sdiff_of_subset ns,sz,k]
  have bc : B.card = 22-L.card := by rw [b,card_sdiff_of_subset ln,k]
  have sep : Disjoint A N := a.symm ▸ sdiff_disjoint
  have more : Disjoint B L := b.symm ▸ sdiff_disjoint
  have eq : A ∪ N = S := by rw [a,sdiff_union_of_subset ns]
  have eq' : B ∪ L = N := by rw [b,sdiff_union_of_subset ln]
  have lim := max_cut G sep eq mx n
  rw [ac,k] at lim
  have le := cross_cap G B L
  rw [k] at tot
  unfold Regime at rs
  have ha : Blank G A := by
    intro i hi j hj ne h
    have cut := common G hi hj ne sep
    rw [ac,k] at cut
    have sub : A ⊆ S := by rw [a]; exact sdiff_subset
    have no := common_independent G h (sub hi) (sub hj) ne ns free
    have few := small_blank G no (inter_subset_left.trans (filter_subset ..)) my
    rw [← l,k] at few
    have r := few.trans (Nat.mul_le_mul_left _ (show L.card ≤ 13 by omega))
    omega
  have w := split_edges G sep
  rw [eq,blank_edges G ha,e,← eq',across_union G A more] at w
  have sum : 359 ≤ across G A B + across G A L + across G B L := by omega
  have ab : Disjoint A B := sep.mono_right (by rw [← eq']; exact subset_union_left)
  have al : Disjoint A L := sep.mono_right ln
  have dis : Disjoint B (A ∪ L) := disjoint_union_right.mpr ⟨ab.symm,more⟩
  have u : B ∪ (A ∪ L) = S := by rw [union_left_comm,eq',eq]
  have s : B ⊆ S := by rw [← u]; exact subset_union_left
  have d := sum_le_sum (s := B) fun i hi => mx.2 i (s hi)
  rw [sum_const_nat (fun _ _ => rfl),← n,k,← u,cut_degree G dis,blank_edges G hb,
    across_union G B al,across_symm G B A] at d
  have r := cross_cap G A L
  rw [ac] at r
  omega

end WildFour.Factorization.Rooted.Design.Tight.Near
