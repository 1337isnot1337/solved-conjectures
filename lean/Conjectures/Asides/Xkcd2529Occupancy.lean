import Conjectures.Asides.Xkcd2529Visits

/-! # From a fully occupied box to a safe pattern insertion -/

namespace MarbleWalk.Patterns
open Finset Slots
open scoped Classical
noncomputable section

variable {w : Path} {x : Point} {a b i j m n r : ℕ} {f : Bool}

private theorem endpoints (hab : a ≤ b) (hb : b < w.length) :
    let u := piece w a (b-a+1)
    u.length = b-a+1 ∧ u.head? = some (site w a) ∧ u.getLast? = some (site w b) := by
  let u := piece w a (b-a+1)
  have len : u.length = b-a+1 := by
    unfold u
    rw [piece,List.length_take,List.length_drop]
    omega
  refine ⟨len,?_,?_⟩
  · rw [List.head?_eq_getElem?,List.getElem?_eq_some_iff]
    refine ⟨by change 0 < u.length; omega,?_⟩
    rw [site_eq (by omega : a < w.length)]
    simp only [piece,List.getElem_take,List.getElem_drop,Nat.add_zero]
  · change u.getLast? = _
    rw [List.getLast?_eq_getElem?,len,List.getElem?_eq_some_iff]
    refine ⟨by omega,?_⟩
    rw [site_eq hb]
    simp only [u,piece,List.getElem_take,List.getElem_drop,Nat.add_sub_cancel,Nat.add_sub_of_le hab]

private theorem adj_sites (hw : SAW n w) (hi : i+1 < w.length) :
    Adj (site w i) (site w (i+1)) := by
  rw [site_eq (by omega : i < w.length),site_eq hi]
  exact hw.chain.getElem i hi

theorem make_room (hw : SAW n w) (hi : 0 < i) (hm : i+m < n)
    (hc : 1 < (visits w x).card) (he : ∀ j ∈ visits w x, i ≤ j ∧ j < i+(m+1)) (f : Bool) :
    ∃ a, i ≤ a ∧ a < i+m ∧ site w a ∈ room f (m+96) w := by
  let T := visits w x
  have ht : T.Nonempty := card_pos.mp (by change 0 < (visits w x).card; omega)
  let a := T.min' ht
  let b := T.max' ht
  have ha : a ∈ visits w x := min'_mem T ht
  have hb : b ∈ visits w x := max'_mem T ht
  have bounds (j : ℕ) (hj : j ∈ visits w x) : a ≤ j ∧ j ≤ b :=
    ⟨min'_le _ j hj,le_max' _ j hj⟩
  have hab : a < b := by
    by_contra h
    apply hc.not_ge
    exact card_le_one.mpr fun j hj k hk => by have := bounds j hj; have := bounds k hk; omega
  have lo := (he a ha).1
  have up := (he b hb).2
  have len := hw.1
  have ha' := mem_visits.mp ha
  have hb' := mem_visits.mp hb
  have h₁ : -x + site w a ∈ border := by
    have hh := adj_sites (i := a-1) hw (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ a)] at hh
    apply boundary ha'.2 _ (hh.symm.shift (-x))
    intro h
    have := bounds (a-1) (mem_visits.mpr ⟨by omega,h⟩)
    omega
  have h₂ : -x + site w b ∈ border := by
    apply boundary hb'.2 _ ((adj_sites (i := b) hw (by omega)).shift (-x))
    intro h
    have := bounds (b+1) (mem_visits.mpr ⟨by omega,h⟩)
    omega
  obtain ⟨v,hv⟩ := route h₁ h₂ (fun e => hab.ne (site_inj hw.2.2 ha'.1 hb'.1 e)) f
  obtain ⟨hu,hp,hq⟩ := endpoints hab.le hb'.1
  refine ⟨a,lo,by omega,Patch.mem (u := piece w a (b-a+1)) (v := v)
    ⟨piece_infix _ _ _,hp,hv.first.trans hp.symm,hv.last.trans hq.symm,by omega,
      hv.short.trans (by omega),hv.simple,hv.chain,?_,hv.pat⟩⟩
  intro y hy hy'
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hy'
  have hj' : j ∈ visits w x := mem_visits.mpr ⟨hj,by rw [site_eq hj]; exact hv.inside _ hy⟩
  have e := bounds _ hj'
  rw [← site_eq hj]
  exact site_mem e.1 (by omega) hj

end
end MarbleWalk.Patterns
