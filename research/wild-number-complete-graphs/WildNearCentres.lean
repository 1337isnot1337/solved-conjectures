import WildNearDense
import WildNearJoint
import WildNearBalanced

/-!
# Two adjacent centres in a balanced partition
-/

namespace WildFour.Factorization.Rooted.Design.Tight.Near
open Finset

variable {V C : Type*} [DecidableEq V] [Fintype V] [Fintype C] [DecidableEq C]
  {F : Factorization V C} {a b c d : C} {x : V}

variable {A B L : Finset C}

private theorem full (F : Factorization V C) (ac : A.card = 11)
    (sep : Disjoint A B) (lossy : loss F A B ≤ 4) : ∃ a ∈ A, Close F a B := by
  by_contra! no
  have count : A.card*1 ≤ loss F A B := by
    rw [loss,← sum_const_nat (m := 1) (f := fun _ => 1) (s := A) (fun _ _ => rfl)]
    apply sum_le_sum
    intro a ha
    by_contra! small
    apply no a ha
    intro b hb
    refine ⟨fun e => disjoint_left.mp sep ha (e ▸ hb),?_⟩
    by_contra bad
    exact small.not_ge (card_pos.mpr ⟨b,mem_filter.mpr ⟨hb,bad⟩⟩)
  omega

private theorem loss_union (F : Factorization V C) (A : Finset C) (dis : Disjoint B L) :
    loss F A (B ∪ L) = loss F A B + loss F A L := by
  have e := loss_eq F A (B ∪ L)
  rw [card_union_of_disjoint dis,across_union _ A dis,Nat.mul_add] at e
  have b := loss_eq F A B
  have c := loss_eq F A L
  omega

private theorem incompatible (nv : Fintype.card V = 34)
    (ac : A.card = 11) (bc : B.card = 11) (lc : L.card = 11)
    (ab : Disjoint A B) (al : Disjoint A L) (bl : Disjoint B L)
    (all : loss F A B + loss F A L + loss F B L ≤ 4)
    (u : loss F B L ≤ 2) (v : loss F A L ≤ 2) : False := by
  obtain ⟨a,ha,ca⟩ := full F ac (disjoint_union_right.mpr ⟨ab,al⟩)
    (by rw [loss_union F _ bl]; omega)
  obtain ⟨b,hb,cb⟩ := full F bc (disjoint_union_right.mpr ⟨ab.symm,bl⟩)
    (by rw [loss_union F _ al,loss_symm F B A]; omega)
  have p : Close F a B := fun _ h => ca _ (mem_union_left _ h)
  have q : Close F b A := fun _ h => cb _ (mem_union_left _ h)
  have r : Close F a L := fun _ h => ca _ (mem_union_right _ h)
  have s : Close F b L := fun _ h => cb _ (mem_union_right _ h)
  obtain ⟨x,hx⟩ := (dense_neighbours nv p r bl (Or.inl ⟨bc,lc,u⟩)).2.2
  obtain ⟨y,hy⟩ := (dense_neighbours nv q s al (Or.inl ⟨ac,lc,v⟩)).2.2
  have i : insert b L ⊆ B ∪ L := insert_subset (mem_union_left _ hb) subset_union_right
  have j : insert a L ⊆ A ∪ L := insert_subset (mem_union_left _ ha) subset_union_right
  have := joint nv (p _ hb) r s ⟨x,fun _ h => hx _ (i h)⟩ ⟨y,fun _ h => hy _ (j h)⟩
  omega

theorem balanced_impossible (nv : Fintype.card V = 34)
    (ac : A.card = 11) (bc : B.card = 11) (lc : L.card = 11)
    (ab : Disjoint A B) (al : Disjoint A L) (bl : Disjoint B L)
    (sum : 359 ≤ across (tight F) A B + across (tight F) A L + across (tight F) B L) :
    False := by
  have i := loss_eq F A B
  have j := loss_eq F A L
  have k := loss_eq F B L
  rw [ac,bc] at i
  rw [ac,lc] at j
  rw [bc,lc] at k
  by_cases h : 2 < loss F A L
  · exact incompatible (F := F) nv ac lc bc al ab bl.symm
      (by rw [loss_symm F L B]; omega) (by rw [loss_symm F L B]; omega) (by omega)
  by_cases q : 2 < loss F B L
  · exact incompatible (F := F) nv bc lc ac bl ab.symm al.symm
      (by rw [loss_symm F B A,loss_symm F L A]; omega)
      (by rw [loss_symm F L A]; omega) (by rw [loss_symm F B A]; omega)
  exact incompatible (F := F) nv ac bc lc ab al bl (by omega) (by omega) (by omega)

end WildFour.Factorization.Rooted.Design.Tight.Near
