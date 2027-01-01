import WildNearLoad

/-!
# A point common to all exceptional hexagons

A second disjoint edge of the fixed colour can occur in at most
four of the same hexagons. The exceptional loads therefore have a
simple product bound away from the first edge.
-/

namespace WildFour.Factorization.Rooted.Design.Tight.Near
open Finset

variable {V C : Type*} [DecidableEq V] [Fintype V] [Fintype C] [DecidableEq C]
  {F : Factorization V C} {a b c d : C} {x : V}

variable {D B L : Finset C}

def Central (F : Factorization V C) (a : C) (D : Finset C) :=
  ∃ x, ∀ b ∈ D, x ∈ hole F a b

theorem close_union (u : Close F a B) (v : Close F a L) : Close F a (B ∪ L) := by
  intro b hb
  exact (mem_union.mp hb).elim (u b) (v b)

private theorem four (nv : Fintype.card V = 34) (h : Close F a D)
    (all : ∀ b ∈ D, x ∈ hole F a b) (y : V) (out : y ∉ ({x,F.mate a x} : Finset V)) :
    load F a D y ≤ 4 := by
  let H : Finset V := {x,F.mate a x,y,F.mate a y}
  let R := D.filter fun b => y ∈ hole F a b
  have size : H.card = 4 := by
    simp only [mem_insert,mem_singleton] at out
    have no : x ≠ F.mate a y := by
      intro e
      exact out (.inr (by rw [e,F.invol]))
    exact card_eq_four.mpr ⟨_,_,_,_,(F.ne a x).symm,fun e => out (.inl e.symm),
      no,fun e => out (.inr e.symm),(F.mate_inj a).ne (fun e => out (.inl e.symm)),
      (F.ne a y).symm,rfl⟩
  have st : ∀ z ∈ H, F.mate a z ∈ H := by
    intro z hz
    simp only [H,mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl|rfl|rfl <;> simp [H,F.invol]
  have cap := (load_cap nv (show Close F a R from fun b hb =>
    h b (mem_filter.mp hb).1) st).1
  rw [restricted,size,sum_const_nat (m := 4) (fun b hb => ?_)] at cap
  · change R.card ≤ 4
    omega
  obtain ⟨m,n⟩ := mem_filter.mp hb
  have sub : H ⊆ hole F a b := by
    simp only [H,insert_subset_iff,singleton_subset_iff]
    exact ⟨all b m,(h b m).step.mpr (all b m),n,(h b m).step.mpr n⟩
  rw [inter_eq_left.mpr sub,size]

theorem central_bound (nv : Fintype.card V = 34)
    (h : Close F a (B ∪ L)) (sep : Disjoint B L) (mid : Central F a (B ∪ L)) :
    (∑ y, load F a B y * load F a L y) ≤ 2*(B.card*L.card) + 4*(B ∪ L).card := by
  obtain ⟨x,all⟩ := mid
  let H : Finset V := {x,F.mate a x}
  have size : H.card = 2 := card_pair (F.ne a x).symm
  have z (y : V) (hy : y ∈ H) : load F a (B ∪ L) y = (B ∪ L).card := by
    apply card_filter_eq_iff.mpr
    intro b hb
    rcases mem_insert.mp hy with rfl | hm
    · exact all b hb
    rw [mem_singleton.mp hm]
    exact (h b hb).step.mpr (all b hb)
  have big : ∑ y ∈ H, load F a (B ∪ L) y = 2*(B ∪ L).card := by
    rw [sum_const_nat z,size]
  have tot := load_total nv h
  have tail := sum_sdiff (f := load F a (B ∪ L)) (subset_univ H)
  rw [← sum_sdiff (subset_univ H)]
  have l := sum_le_sum (s := H) fun y _ => Nat.mul_le_mul
    (load_le F a B y) (load_le F a L y)
  rw [sum_const_nat (fun _ _ => rfl),size] at l
  have r : ∑ y ∈ univ \ H, load F a B y * load F a L y ≤
      ∑ y ∈ univ \ H, load F a (B ∪ L) y := by
    apply sum_le_sum
    intro y hy
    have u := four nv h all y (mem_sdiff.mp hy).2
    rw [load_union F a sep] at u ⊢
    have small : ∀ i j : Fin 5, i.val+j.val ≤ 4 → i.val*j.val ≤ i.val+j.val :=
      by decide +kernel
    exact small ⟨load F a B y,by omega⟩ ⟨load F a L y,by omega⟩ u
  omega

end WildFour.Factorization.Rooted.Design.Tight.Near
