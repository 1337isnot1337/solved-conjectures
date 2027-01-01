import WildNearArrival

/-!
# Total cost of degrees above six and above three

For b in B sum the bounds over the points off its ab-hexagon.
In the second bound a reserved diagonal at w charged to the same
colour class L can be used only when the c-mate of w is exceptional
for b. We sum over b after applying the involution b.
-/

namespace WildFour.Factorization.Rooted.Design.Tight.Near
open Finset

variable {V C : Type*} [DecidableEq V] [Fintype V] [Fintype C] [DecidableEq C]
  {F : Factorization V C} {a b c d : C} {x : V}

variable {B L : Finset C}

def loss (F : Factorization V C) (B L : Finset C) :=
  ∑ b ∈ B, (absent F L b).card

theorem loss_eq (F : Factorization V C) (B L : Finset C) :
    loss F B L + across (tight F) B L = B.card*L.card := by
  unfold loss across
  rw [← sum_add_distrib]
  refine sum_const_nat fun b _ => ?_
  rw [add_comm]
  exact card_filter_add_card_filter_not (fun c => tight F {b,c})

theorem high (nv : Fintype.card V = 34) (u : Close F a B)
    (v : Close F a L) (sep : Disjoint B L) (x : V) :
    (B.card-load F a B x)*(load F a L x-6) ≤ loss F B L := by
  let T := B.filter fun b => x ∉ hole F a b
  have count : T.card = B.card-load F a B x := by
    have := card_filter_add_card_filter_not (s := B) fun b => x ∈ hole F a b
    unfold T load
    omega
  rw [← count]
  refine le_trans ?_ (sum_le_sum_of_subset (f := fun b => (absent F L b).card)
    (show T ⊆ B from filter_subset ..))
  rw [← sum_const_nat (f := fun _ => load F a L x-6) (s := T) (m := load F a L x-6)
    (fun _ _ => rfl)]
  apply sum_le_sum
  intro b hb
  obtain ⟨mem,no⟩ := mem_filter.mp hb
  have g := (arrival_bound nv (u b mem) v (disjoint_left.mp sep mem) no).1
  unfold missAt at g
  exact le_trans (by omega : load F a L x-6 ≤ load F a (absent F L b) x) (load_le ..)

private theorem costs (F : Factorization V C) (a b : C) (L : Finset C) :
    (∑ x, (arrivals F a b L (F.mate b x)).card) =
      ∑ c ∈ L, ∑ w ∈ reserve F a c L, if F.mate c w ∈ hole F a b then 1 else 0 := by
  have e : ∑ x, (arrivals F a b L (F.mate b x)).card =
      ∑ w, (arrivals F a b L w).card := by
    exact sum_bij (fun x _ => F.mate b x) (fun _ _ => mem_univ _)
      (fun _ _ _ _ k => F.mate_inj b k) (fun w _ => ⟨_,mem_univ _,F.invol b w⟩) (fun _ _ => rfl)
  rw [e]
  simp only [arrivals,card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  rw [← univ_inter (reserve F a c L),← sum_ite_mem]
  exact sum_congr rfl fun x _ => by simp [ite_and]

def extra (F : Factorization V C) (a : C) (B L : Finset C) :=
  ∑ x, (B.card-load F a B x)*(load F a L x-3)

private theorem charge (F : Factorization V C) (a : C) (B L : Finset C)
    (cap : ∀ x, load F a B x ≤ 6) :
    ∑ b ∈ B, ∑ x, (arrivals F a b L (F.mate b x)).card ≤ 6*unused F a L := by
  simp_rw [costs]
  rw [sum_comm,unused,mul_sum]
  apply sum_le_sum
  intro c _
  rw [sum_comm,mul_comm]
  refine le_trans (sum_le_sum (g := fun _ => 6) ?_) (sum_const_nat (fun _ _ => rfl)).le
  intro w _
  rw [← card_filter]
  exact cap (F.mate c w)

private theorem extra_eq (F : Factorization V C) (a : C) (B L : Finset C) :
    extra F a B L = ∑ b ∈ B, ∑ x, if x ∈ hole F a b then 0 else load F a L x-3 := by
  rw [extra,sum_comm (s := B) (t := univ)]
  apply sum_congr rfl
  intro x _
  have cnt := card_filter_add_card_filter_not (s := B) fun b => x ∈ hole F a b
  have eq : B.card-load F a B x = (B.filter fun b => x ∉ hole F a b).card := by
    unfold load
    omega
  rw [eq,← sum_const_nat (f := fun _ => load F a L x-3) (m := load F a L x-3)
    (s := B.filter fun b => x ∉ hole F a b) (fun _ _ => rfl),sum_filter]
  exact sum_congr rfl fun b _ => by simp

theorem extra_bound (nv : Fintype.card V = 34)
    (u : Close F a B) (v : Close F a L) (sep : Disjoint B L)
    (cap : ∀ x, load F a B x ≤ 6) :
    2*extra F a B L ≤ 12*loss F B L + 6*unused F a L := by
  refine le_trans ?_ (Nat.add_le_add_left (charge F a B L cap) (12*loss F B L))
  rw [extra_eq,loss,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro b hb
  have row : Close F a (absent F L b) := fun c hc => v c (mem_filter.mp hc).1
  have eq : 12*(absent F L b).card = ∑ x, 2*missAt F a b L x := by
    rw [← mul_sum]
    unfold missAt
    rw [load_total nv row]
    ring
  rw [eq,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro x _
  split
  · simp
  next out => exact (arrival_bound nv (u b hb) v (disjoint_left.mp sep hb) out).2

theorem loss_symm (F : Factorization V C) (B L : Finset C) :
    loss F B L = loss F L B := by
  have x := loss_eq F B L
  have y := loss_eq F L B
  rw [across_symm,Nat.mul_comm] at y
  omega

end WildFour.Factorization.Rooted.Design.Tight.Near
