import GPTouchUpper

/-!
# Paths with an induced three-vertex end

If a path omits d vertices and begins with an induced three-vertex
path, every score from d + 4 up to the maximum occurs. In fact
the capacity of the omitted set can replace d.
-/

namespace GPInterval.Rank
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {U : Arcs V}
    {B : Finset V} {r : V → ℕ} {a b c : V}

/-- The end triple stays in the remainder as the rest of the path
is added. Initially the triple has cost at most three. -/
theorem path_triple_upper (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (ord : PathOrder U B r) (ha : a ∈ B) (hb : b ∈ B) (hc : c ∈ B)
    (ra : r a = 0) (rb : r b = 1) (rc : r c = 2) (gap : ¬ U a c)
    (t : ℕ) (lo : cap U (univ \ B) + 4 ≤ t) (hi : t ≤ cap U univ) :
    ∃ D, Orients U D ∧ score D = t := by
  have ab := ord.next a ha b hb (by omega)
  have bc := ord.next b hb c hc (by omega)
  have ba : b ≠ a := fun h => by rw [h,ra] at rb; contradiction
  have ca : c ≠ a := fun h => by rw [h,ra] at rc; contradiction
  have cb : c ≠ b := fun h => by rw [h,rb] at rc; contradiction
  have hb' : b ∈ B.erase a := mem_erase.mpr ⟨ba,hb⟩
  have hc' : c ∈ (B.erase a).erase b := mem_erase.mpr ⟨cb,mem_erase.mpr ⟨ca,hc⟩⟩
  have tail := Pair.Top.drop_start ord ha ra
  have tail' := Pair.Top.drop_start tail hb' (by simp [rb])
  have path := Pair.Top.drop_start tail' hc' (by simp [rc])
  let A := ((B.erase a).erase b).erase c
  have size : A.card + 3 = B.card := by
    have := card_erase_add_one ha
    have := card_erase_add_one hb'
    have := card_erase_add_one hc'
    unfold A
    omega
  have smaller : A ⊆ B :=
    (erase_subset _ _).trans ((erase_subset _ _).trans (erase_subset _ _))
  have incl : univ \ B ⊆ univ \ A := sdiff_subset_sdiff (Subset.refl _) smaller
  obtain ⟨D,o⟩ := simple_orientation U sym loopless
  have bound := cap_growth U D o _ _ incl
  rw [card_sdiff_of_subset incl, card_sdiff_of_subset (subset_univ A),
    card_sdiff_of_subset (subset_univ B)] at bound
  have small : cap U (univ \ A) < t := by omega
  have ne : A.Nonempty := by
    by_contra empty
    rw [not_nonempty_iff_eq_empty.mp empty, sdiff_empty] at small
    exact hi.not_gt small
  obtain ⟨d,hd,rd⟩ := path.onto 0 (card_pos.mpr ne)
  have cd := tail'.next c hc' d (mem_of_mem_erase hd) (by
    have pos : r d - 1 - 1 ≠ 0 := fun h => ne_of_mem_erase hd
      (tail'.inj d (mem_of_mem_erase hd) c hc' (by omega))
    omega)
  have single : ¬ DisconnectedOn U {c} := by
    rintro ⟨C,x,hx,y,hy,xc,yc,_⟩
    exact yc (((mem_singleton.mp hx).trans (mem_singleton.mp hy).symm) ▸ xc)
  have two := touch_connected single ⟨c,mem_singleton_self _,bc⟩
  have three := touch_connected two ⟨b,mem_insert_self _ _,ab⟩
  have sub : {a,b,c} ⊆ univ \ A := by
    intro v hv
    rcases mem_insert.mp hv with rfl | hv
    · simp [A]
    rcases mem_insert.mp hv with rfl | hv
    · simp [A]
    have := mem_singleton.mp hv
    simp [A,this]
  have seed : ContainsP3 U {a,b,c} :=
    ⟨a,by simp,b,by simp,c,by simp,ab,bc,ca.symm,gap⟩
  exact path_touch_upper sym loopless path hd rd sub three seed
    ⟨c,by simp,(sym c d).mp cd⟩ t small hi

end GPInterval.Rank
