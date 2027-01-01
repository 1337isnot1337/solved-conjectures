import WildRedrawLoss

/-!
# The ordinary four-sets containing an old block

A four-set contains at most one old block. If it contains one, no old
colour pairs the four-set internally. The total number of new colours
pairing these four-sets is exactly the number of lost labels.
-/

namespace WildFour.Factorization.Rooted.Design.Redraw
open Finset

variable {V C : Type*} [DecidableEq V] [Fintype V] [Fintype C] [DecidableEq C]
  (F G : Factorization V C) (z : V)

abbrev quads := (pool z).powersetCard 4

/-- Apply the pair law with a vertex of the triple as temporary root.
The three extensions include those by the original root. -/
theorem extensions {T : Finset V} (ht : T ∈ (pool z).powersetCard 3) :
    (∑ a ∈ pool z \ T, (F.doubles (insert a T)).card) + wt F z T = 3 := by
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp ht
  have fresh : z ∈ univ \ T :=
    mem_sdiff.mpr ⟨mem_univ _,fun hz => notMem_erase z univ (sub hz)⟩
  rw [pool,erase_sdiff_comm,wt,sum_erase_add _ (fun a => (F.doubles (insert a T)).card) fresh]
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < T.card by omega)
  have pair : T.erase x ∈ (pool x).powersetCard 2 := mem_powersetCard.mpr
    ⟨erase_subset_erase _ (subset_univ _),by rw [card_erase_of_mem hx,sz]⟩
  have comp : pool x \ T.erase x = univ \ T := by
    ext a
    simp [pool]
    grind
  have eq := pair_mass F x pair
  rw [comp] at eq
  simp_rw [wt,insert_comm x,insert_erase hx] at eq
  exact eq

variable {F G z} {S : Finset C} (h : FromSteiner F G z S)
include h

theorem FromSteiner.unique_face {Q : Finset V} (hq : Q ∈ quads z) :
    (faces F z Q).card ≤ 1 := by
  obtain ⟨sub,four⟩ := mem_powersetCard.mp hq
  have lift {T} (ht : T ∈ faces F z Q) : T ∈ blocks F z :=
    mem_filter.mpr ⟨powersetCard_mono sub (mem_filter.mp ht).1,(mem_filter.mp ht).2⟩
  refine card_le_one.mpr fun T ht U hu => ?_
  obtain ⟨a,ta⟩ := mem_powersetCard.mp (mem_filter.mp ht).1
  obtain ⟨b,tb⟩ := mem_powersetCard.mp (mem_filter.mp hu).1
  have le := card_le_card (union_subset a b)
  have := card_union_add_card_inter T U
  obtain ⟨P,both,sz⟩ := exists_subset_card_eq (show 2 ≤ (T ∩ U).card by omega)
  have pi : P ∈ (pool z).powersetCard 2 := mem_powersetCard.mpr ⟨(both.trans inter_subset_left).trans
    (a.trans sub),sz⟩
  have one := ((steiner_iff F z h.size).mp h.old P pi).le
  exact card_le_one.mp one T (mem_filter.mpr ⟨lift ht,both.trans inter_subset_left⟩)
    U (mem_filter.mpr ⟨lift hu,both.trans inter_subset_right⟩)

theorem FromSteiner.no_old {Q : Finset V} (hq : Q ∈ quads z) (face : (faces F z Q).Nonempty) :
    (F.doubles Q).card = 0 := by
  obtain ⟨T,ht⟩ := face
  obtain ⟨sub,four⟩ := mem_powersetCard.mp hq
  obtain ⟨inQ,three⟩ := mem_powersetCard.mp (mem_filter.mp ht).1
  have poolT := powersetCard_mono sub (mem_filter.mp ht).1
  have old : T ∈ blocks F z := mem_filter.mpr ⟨poolT,(mem_filter.mp ht).2⟩
  obtain ⟨a,ha,out⟩ := exists_mem_notMem_of_card_lt_card (show T.card < Q.card by omega)
  have eq : insert a T = Q := eq_of_subset_of_card_le (insert_subset ha inQ)
    (by rw [card_insert_of_notMem out,three,four])
  have bound := single_le_sum (s := pool z \ T)
    (f := fun a => (F.doubles (insert a T)).card) (fun _ _ => Nat.zero_le _)
    (mem_sdiff.mpr ⟨sub ha,out⟩)
  rw [eq] at bound
  have all := extensions F z poolT
  rw [(all_three F z h.size).mp h.old T old] at all
  omega

theorem FromSteiner.face_count :
    (∑ Q ∈ quads z, (faces F z Q).card * (G.doubles Q).card) + unchanged F G z S =
      16 * S.card := by
  rw [← h.loss_total]
  refine congrArg (· + unchanged F G z S) ?_
  let w := fun Q T => if 0 < wt F z T then (G.doubles Q).card else 0
  calc
    _ = ∑ Q ∈ quads z, ∑ T ∈ Q.powersetCard 3, w Q T := by
      refine sum_congr rfl fun Q _ => ?_
      simp only [w,← sum_filter,faces,sum_const,Nat.nsmul_eq_mul]
    _ = _ := by
      rw [face_sum (S := pool z) 3 w]
      simp only [w,sum_ite_irrel,sum_const_zero,← sum_filter]
      refine sum_congr rfl fun T ht => ?_
      have a := h.loss ht
      have b := extensions G z (mem_filter.mp ht).1
      omega

end WildFour.Factorization.Rooted.Design.Redraw
