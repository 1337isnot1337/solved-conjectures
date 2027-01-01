import WildNearCutoffs

/-!
# Reserving a square for each small hexagon intersection

Two colours b and c tight with a intersect in two, four or six
points on the respective ab- and ac-hexagons when bc is tight.
An intersection of size two forces b to preserve an ac-square.
-/

namespace WildFour.Factorization.Rooted.Design.Tight.Near
open Finset

variable {V C : Type*} [DecidableEq V] [Fintype V] [Fintype C] [DecidableEq C]
  {F : Factorization V C} {a b c d : C} {x : V}

variable {B L : Finset C}

def across {A : Type*} [DecidableEq A] (G : Finset A → Prop) [DecidablePred G]
    (B L : Finset A) := ∑ b ∈ B, links G L b

omit [Fintype C] in
theorem across_symm (G : Finset C → Prop) [DecidablePred G] (B L : Finset C) :
    across G B L = across G L B := by
  simp only [across,links,card_filter]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by rw [pair_comm]

theorem overlap_symm (F : Factorization V C) (a : C) (B L : Finset C) :
    overlap F a B L = overlap F a L B := by
  unfold overlap
  exact sum_congr rfl fun _ _ => Nat.mul_comm ..

theorem overlap_eq (F : Factorization V C) (a : C) (B L : Finset C) :
    overlap F a B L =
      ∑ b ∈ B, ∑ c ∈ L, (hole F a b ∩ hole F a c).card := by
  simp_rw [← restricted]
  unfold overlap
  simp_rw [load,card_filter,sum_mul,ite_mul,one_mul,zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_ite_mem,univ_inter]

def otherColour (F : Factorization V C) (a c : C) (w : V) :=
  F.colour w (F.mate a (F.mate c w))

def reserve (F : Factorization V C) (a c : C) (D : Finset C) :=
  (univ \ hole F a c).filter fun w => otherColour F a c w ∈ D

def diagAt (F : Factorization V C) (a c b : C) :=
  (univ \ hole F a c).filter fun w => otherColour F a c w = b

theorem keep_four (nv : Fintype.card V = 34)
    (ac : Good F a c) (ab : Good F a b) (cb : Good F c b)
    (odd : (pivot F a c b).card % 2 = 0) :
    4 ≤ (diagAt F a c b).card := by
  have ex : ∃ Q ∈ regular F a c b, Q.image (F.mate b) = Q := by
    by_contra! no
    have even := parity (fun Q : Finset V => Q.image (F.mate b)) (regular F a c b)
      (fun Q h => ⟨send_regular ab cb h,twice_image F b Q,no Q h⟩)
    have := regular_card nv ac ab cb
    omega
  obtain ⟨Q,hq,fix⟩ := ex
  have q := (mem_filter.mp hq).1
  have st (y) (hy : y ∈ Q) : F.mate b y ∈ Q := by
    have v := mem_image_of_mem (F.mate b) hy
    rwa [fix] at v
  rw [← (piece_iff.mp q).1]
  apply card_le_card
  intro y hy
  refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,piece_out q hy⟩,?_⟩
  rw [otherColour,← piece_diag ac ab cb q st hy,F.mate_colour]

theorem reserve_eq (F : Factorization V C) (a c : C) (B : Finset C) :
    (reserve F a c B).card = ∑ b ∈ B, (diagAt F a c b).card := by
  simp only [reserve,diagAt,card_filter]
  rw [sum_comm]
  simp

def unused (F : Factorization V C) (a : C) (L : Finset C) :=
  ∑ c ∈ L, (reserve F a c L).card

theorem square_cost (nv : Fintype.card V = 34) (u : Close F a B)
    (v : Close F a L) (sep : Disjoint B L) :
    8*across (tight F) B L + unused F a B ≤ 28*B.card + 2*overlap F a B L := by
  rw [across,unused,overlap_eq,mul_sum,mul_sum,← sum_add_distrib,
    mul_comm 28,← sum_const_nat (s := B) (f := fun _ => 28) (m := 28) (fun _ _ => rfl),
    ← sum_add_distrib]
  apply sum_le_sum
  intro b hb
  have ab := u b hb
  have cap : (reserve F a b L).card + (reserve F a b B).card ≤ 28 := by
    have sub : reserve F a b L ∪ reserve F a b B ⊆ univ \ hole F a b :=
      union_subset (filter_subset ..) (filter_subset ..)
    have dis : Disjoint (reserve F a b L) (reserve F a b B) :=
      disjoint_left.mpr fun _ r t =>
        disjoint_left.mp sep (mem_filter.mp t).2 (mem_filter.mp r).2
    have g := card_le_card sub
    rw [card_union_of_disjoint dis,card_sdiff_of_subset (subset_univ _),card_univ,nv,
      ab.six nv] at g
    exact g
  have pay : 8*links (tight F) L b ≤ (reserve F a b L).card +
      2*∑ c ∈ L, (hole F a b ∩ hole F a c).card := by
    rw [links,card_filter,reserve_eq,mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro c hc
    split
    next edge =>
      have bc : Good F b c := ⟨fun eq => disjoint_left.mp sep hb (eq ▸ hc),edge⟩
      have ac := v c hc
      obtain ⟨bound,h,_⟩ := intersections nv ab ac bc
      by_cases small : (pivot F a b c).card = 2
      · have := keep_four nv ab ac bc (by omega)
        omega
      omega
    simp
  omega

end WildFour.Factorization.Rooted.Design.Tight.Near
