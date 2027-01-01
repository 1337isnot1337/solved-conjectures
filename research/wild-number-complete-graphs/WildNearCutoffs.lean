import WildNearLoad

/-!
# Six odd cutoffs bound cross intersections of hexagons

If two families have loads r and s at a point and r+s ≤ 12, then
rs is bounded by the sum of (r+s−t)₊ at t = 1,3,5,7,9,11.
Each sum over the vertices is a cut count.
-/

namespace WildFour.Factorization.Rooted.Design.Tight.Near
open Finset

variable {V C : Type*} [DecidableEq V] [Fintype V] [Fintype C] [DecidableEq C]
  {F : Factorization V C} {a b c d : C} {x : V}

variable {D B L : Finset C}

/-- The three rows correspond to 22, 23 and 24 tight neighbours. -/
def budget (k t : ℕ) : ℕ :=
  if k = 22 then
    match t with
    | 1 => 118 | 3 => 90 | 5 => 66 | 7 => 42 | 9 => 18 | _ => 4
  else if k = 23 then
    match t with
    | 1 => 124 | 3 => 96 | 5 => 69 | 7 => 45 | 9 => 21 | _ => 5
  else
    match t with
    | 1 => 130 | 3 => 102 | 5 => 74 | 7 => 48 | 9 => 24 | _ => 8

set_option maxHeartbeats 1000000 in
private theorem small_table : ∀ (k : Fin 3) (t : Fin 6) (q : Fin 18),
    let m := k.val+22
    let i := 2*t.val+1
    let z := 2*q.val
    let e := z*(z-2)
    min (min (2*m+e) ((6*m+e)/2)) (min (6*m) (12*z)) ≤ i*z + budget m i :=
  by decide +kernel

theorem cutoff_bound (nv : Fintype.card V = 34) (h : Close F a D)
    (lo : 22 ≤ D.card) (hi : D.card ≤ 24) (cap : ∀ x, load F a D x ≤ 12)
    (t : ℕ) (six : t < 6) :
    ∑ x, (load F a D x - (2*t+1)) ≤ budget D.card (2*t+1) := by
  let i := 2*t+1
  let H := univ.filter (fun x => i < load F a D x)
  have st : ∀ x ∈ H, F.mate a x ∈ H := by
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _,by rw [load_mate h]; exact (mem_filter.mp hx).2⟩
  have even := F.endpoints_even H a
  have eq : F.ends H a = H := by
    ext x
    exact mem_filter.trans ⟨fun d => d.1,fun u => ⟨u,st x u⟩⟩
  rw [eq] at even
  have hs : H.card ≤ 34 := (card_le_univ _).trans_eq nv
  have cut := small_table ⟨D.card-22,by omega⟩ ⟨t,six⟩ ⟨H.card/2,by omega⟩
  dsimp only at cut
  rw [show D.card-22+22 = D.card by omega,show 2*(H.card/2) = H.card by omega] at cut
  obtain ⟨l,r⟩ := load_cap nv h st
  have small := sum_le_sum_of_subset (f := load F a D) (subset_univ H)
  rw [load_total nv h] at small
  have tiny := sum_le_card_nsmul H (load F a D) 12 (fun x _ => cap x)
  simp only [nsmul_eq_mul,Nat.cast_id] at tiny
  rw [mul_comm] at tiny
  have val :
      (∑ x, (load F a D x - i)) + i * H.card = ∑ x ∈ H, load F a D x := by
    rw [mul_comm,← sum_const_nat (s := H) (m := i) (f := fun _ => i) (fun _ _ => rfl)]
    simp only [H,sum_filter,← sum_add_distrib]
    exact sum_congr rfl fun x _ => by split <;> omega
  have short : ∑ x ∈ H, load F a D x ≤ 12*H.card := tiny
  have total : ∑ x ∈ H, load F a D x ≤ 6*D.card := by rw [mul_comm]; exact small
  have chosen := (le_min (le_min (show (∑ x ∈ H, load F a D x) ≤
    2*D.card+H.card*(H.card-2) by omega) (show (∑ x ∈ H, load F a D x) ≤
    (6*D.card+H.card*(H.card-2))/2 by omega)) (le_min total short)).trans cut
  rw [← val] at chosen
  unfold i at chosen
  omega

def overlap (F : Factorization V C) (a : C) (B L : Finset C) :=
  ∑ x, load F a B x * load F a L x

def ceiling (k : ℕ) := if k = 22 then 338 else if k = 23 then 360 else 386

private theorem scalar (u v : ℕ) (le : u+v ≤ 12) :
    u*v ≤ u+v-1 + (u+v-3) + (u+v-5) + (u+v-7) + (u+v-9) + (u+v-11) := by
  have h : ∀ r s : Fin 13, r.val+s.val ≤ 12 →
      r.val*s.val ≤ r.val+s.val-1 + (r.val+s.val-3) + (r.val+s.val-5) +
        (r.val+s.val-7) + (r.val+s.val-9) + (r.val+s.val-11) := by decide +kernel
  exact h ⟨u,by omega⟩ ⟨v,by omega⟩ le

theorem overlap_bound (nv : Fintype.card V = 34) (h : Close F a (B ∪ L))
    (sep : Disjoint B L)
    (lo : 22 ≤ (B ∪ L).card) (hi : (B ∪ L).card ≤ 24)
    (cap : ∀ x, load F a (B ∪ L) x ≤ 12) :
    overlap F a B L ≤ ceiling (B ∪ L).card := by
  let v (i : ℕ) (x : V) := load F a (B ∪ L) x - (2*i+1)
  have row (x : V) : load F a B x * load F a L x ≤
      v 0 x + v 1 x + v 2 x + v 3 x + v 4 x + v 5 x := by
    simp only [v,load_union F a sep]
    exact scalar _ _ ((load_union F a sep x).symm.le.trans (cap _))
  have l := sum_le_sum (s := univ) fun x _ => row x
  simp only [sum_add_distrib] at l
  have test (i : ℕ) (j : i < 6) : ∑ x, v i x ≤ budget (B ∪ L).card (2*i+1) :=
    cutoff_bound nv h lo hi cap i j
  have a₀ := test 0 (by decide)
  have a₁ := test 1 (by decide)
  have a₂ := test 2 (by decide)
  have a₃ := test 3 (by decide)
  have a₄ := test 4 (by decide)
  have a₅ := test 5 (by decide)
  unfold overlap
  rcases (show (B ∪ L).card = 22 ∨ (B ∪ L).card = 23 ∨ (B ∪ L).card = 24 by omega)
    with e|e|e <;> simp [e,ceiling,budget] at a₀ a₁ a₂ a₃ a₄ a₅ ⊢ <;> omega

end WildFour.Factorization.Rooted.Design.Tight.Near
