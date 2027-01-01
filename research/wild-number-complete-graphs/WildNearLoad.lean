import WildTightFinish
import WildFiveCollision

/-!
# How often can a point lie in an exceptional hexagon?

Fix one colour a. For the tight neighbours in D, count their
exceptional hexagons at a point. A level set H of the count is
automatically paired by a. Count the available edges in H twice,
using both the size and the parity of each intersection.
-/

namespace WildFour.Factorization.Rooted.Design.Tight.Near
open Finset

variable {V C : Type*} [DecidableEq V] [Fintype V] [Fintype C] [DecidableEq C]
  {F : Factorization V C} {a b c d : C} {x : V}

variable {D B L : Finset C}

def Close (F : Factorization V C) (a : C) (D : Finset C) : Prop :=
  ∀ b ∈ D, Good F a b

def load (F : Factorization V C) (a : C) (D : Finset C) (x : V) : ℕ :=
  (D.filter fun b => x ∈ hole F a b).card

theorem load_le (F : Factorization V C) (a : C) (D : Finset C) (x : V) :
    load F a D x ≤ D.card := card_filter_le ..

theorem load_union (F : Factorization V C) (a : C) (sep : Disjoint B L) (x : V) :
    load F a (B ∪ L) x = load F a B x + load F a L x := by
  unfold load
  rw [filter_union,card_union_of_disjoint (sep.mono (filter_subset ..) (filter_subset ..))]

theorem load_mate (h : Close F a D) (x : V) :
    load F a D (F.mate a x) = load F a D x := by
  unfold load
  exact congrArg card (filter_congr fun b hb => (h b hb).step)

theorem restricted (F : Factorization V C) (a : C) (D : Finset C) (H : Finset V) :
    ∑ x ∈ H, load F a D x = ∑ b ∈ D, (H ∩ hole F a b).card := by
  unfold load
  simp_rw [card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [← card_filter,filter_mem_eq_inter]

theorem load_total (nv : Fintype.card V = 34) (h : Close F a D) :
    ∑ x, load F a D x = D.card * 6 := by
  rw [restricted]
  exact sum_const_nat fun b hb => by rw [univ_inter,(h b hb).six nv]

variable {H : Finset V}

omit [Fintype V] [Fintype C] [DecidableEq C] in
private theorem stable_count (st : ∀ x ∈ H, F.mate a x ∈ H) :
    (F.ends H a).card = H.card := card_filter_eq_iff.mpr st

private theorem row_cap (nv : Fintype.card V = 34) (ab : Good F a b)
    (st : ∀ x ∈ H, F.mate a x ∈ H) :
    (H ∩ hole F a b).card ≤ (F.ends H b).card + 2 ∧
    2*(H ∩ hole F a b).card ≤ (F.ends H b).card + 6 := by
  let X := hole F a b
  have even := F.endpoints_even (H ∩ X) a
  have act : ∀ x ∈ H ∩ X, F.mate a x ∈ H ∩ X := by
    intro x hx
    exact mem_inter.mpr ⟨st _ (mem_inter.mp hx).1,ab.step.mpr (mem_inter.mp hx).2⟩
  rw [stable_count act] at even
  have sub : (H ∩ X) ⊆ X := inter_subset_right
  have bad : ((H ∩ X) \ F.ends H b).card ≤ (X \ (H ∩ X)).card := by
    refine card_le_card_of_injOn (F.mate b) ?_ (F.mate_inj b).injOn
    intro x hx
    obtain ⟨u,v⟩ := mem_sdiff.mp hx
    obtain ⟨m,n⟩ := mem_inter.mp u
    exact mem_sdiff.mpr ⟨ab.step'.mpr n,fun z => v (mem_filter.mpr ⟨m,(mem_inter.mp z).1⟩)⟩
  have e := card_sdiff_add_card_eq_card sub
  have l := card_sdiff_add_card_inter (H ∩ X) (F.ends H b)
  have r := card_le_card (show ((H ∩ X) ∩ F.ends H b) ⊆ F.ends H b from inter_subset_right)
  have six : X.card = 6 := ab.six nv
  change (H ∩ X).card ≤ _ ∧ 2*(H ∩ X).card ≤ _
  omega

theorem load_cap (nv : Fintype.card V = 34) (h : Close F a D)
    (st : ∀ x ∈ H, F.mate a x ∈ H) :
    let z := ∑ x ∈ H, load F a D x
    z ≤ D.card*2 + H.card*(H.card-2) ∧
    2*z ≤ D.card*6 + H.card*(H.card-2) := by
  have u : a ∉ D := fun m => (h _ m).ne rfl
  have lim : ∑ b ∈ D, (F.ends H b).card ≤ H.card*(H.card-2) := by
    have v := sum_le_sum_of_subset (f := fun i => (F.ends H i).card)
      (subset_univ (insert a D))
    rw [sum_insert u,F.mass,stable_count st] at v
    by_cases hh : 2 ≤ H.card
    · rw [show H.card-1 = H.card-2+1 by omega,Nat.mul_add,Nat.mul_one] at v
      omega
    rw [show H.card-1 = 0 by omega,mul_zero] at v
    omega
  have l := sum_le_sum (s := D) fun b hb => (row_cap nv (h b hb) st).1
  have r := sum_le_sum (s := D) fun b hb => (row_cap nv (h b hb) st).2
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,← mul_sum] at l r
  dsimp
  rw [restricted]
  omega

end WildFour.Factorization.Rooted.Design.Tight.Near
