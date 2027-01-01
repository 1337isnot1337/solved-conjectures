import WildTightImage

/-! # Counting squares preserved by the third colour -/

namespace WildFour.Factorization.Rooted.Design.Tight
open Finset

variable {V C : Type*} [DecidableEq V] [Fintype V] [Fintype C] [DecidableEq C]
  {F : Factorization V C} {a b c d : C} {x : V} {Q : Finset V}

def regular (F : Factorization V C) (a b c : C) :=
  (pieces F {a,b}).filter fun Q => ∀ x ∈ Q, x ∉ hole F a c ∧ x ∉ hole F b c

theorem pivot_mem {x : V} :
    x ∈ pivot F a b c ↔ (x ∈ hole F a c ∧ x ∈ hole F b c) ∧ x ∉ hole F a b := by
  simp [pivot]

theorem disrupted (nv : Fintype.card V = 34) (ab : Good F a b)
    (ac : Good F a c) (bc : Good F b c) (q : Q ∈ pieces F {a,b})
    (bad : Q ∉ regular F a b c) : ∃ x ∈ Q, x ∈ pivot F a b c := by
  by_contra! no
  apply bad
  refine mem_filter.mpr ⟨q,fun x hx => ?_⟩
  have out := piece_out q hx
  have st := (piece_iff.mp q).2
  have rev : x ∉ hole F b a := by rw [reverse_hole]; exact out
  have hg : x ∉ hole F a c := by
    intro h
    have k : x ∉ hole F b c := fun t => no x hx (pivot_mem.mpr ⟨⟨h,t⟩,out⟩)
    have ax := st a (by simp) _ hx
    exact no _ ax (pivot_mem.mpr ⟨⟨ac.step.mpr h,(toggle nv ab ac bc h out).mpr k⟩,
      piece_out q ax⟩)
  refine ⟨hg,fun k => ?_⟩
  have bx := st b (by simp) _ hx
  exact no _ bx (pivot_mem.mpr ⟨⟨(toggle nv ab.flip bc ac k rev).mpr hg,
    bc.step.mpr k⟩,piece_out q bx⟩)

private theorem unique (nv : Fintype.card V = 34) (ab : Good F a b)
    (ac : Good F a c) (bc : Good F b c) {y : V} (hx : x ∈ pivot F a b c)
    (hy : y ∈ pivot F a b c) (h : y ∈ quad (F.mate a) (F.mate b) x) : y = x := by
  obtain ⟨⟨p,q⟩,r⟩ := pivot_mem.mp hx
  obtain ⟨⟨u,v⟩,_⟩ := pivot_mem.mp hy
  have rev : x ∉ hole F b a := by rw [reverse_hole]; exact r
  have no : F.mate b x ∉ hole F a c :=
    fun h => (toggle nv ab.flip bc ac q rev).mp h p
  simp only [quad,mem_insert,mem_singleton] at h
  rcases h with e|e|e|e
  · exact e
  · exact ((toggle nv ab ac bc p r).mp (e ▸ v) q).elim
  · exact (no (e ▸ u)).elim
  · exact (no (ac.step.mp (e ▸ u))).elim

theorem regular_card (nv : Fintype.card V = 34) (ab : Good F a b)
    (ac : Good F a c) (bc : Good F b c) :
    (regular F a b c).card + (pivot F a b c).card = 7 := by
  let S := pieces F {a,b}
  let A := regular F a b c
  have count : (pivot F a b c).card = (S \ A).card := by
    refine card_bij (fun x _ => quad (F.mate a) (F.mate b) x) ?_ ?_ ?_
    · intro x hx
      obtain ⟨⟨p,_⟩,r⟩ := pivot_mem.mp hx
      exact mem_sdiff.mpr ⟨quad_piece ab.ne (ab.square.mp r),
        fun u => ((mem_filter.mp u).2 x (by simp [quad])).1 p⟩
    · intro x hx y hy eq
      exact unique nv ab ac bc hy hx (by rw [← eq]; simp [quad])
    · intro Q hq
      obtain ⟨q,bad⟩ := mem_sdiff.mp hq
      obtain ⟨x,hx,u⟩ := disrupted nv ab ac bc q bad
      exact ⟨x,u,(piece_corner ab q hx).symm⟩
  have sub : A ⊆ S := filter_subset ..
  rw [count,Nat.add_comm,card_sdiff_add_card_eq_card sub]
  exact ab.full

omit [Fintype V] [Fintype C] [DecidableEq C] in
theorem twice_image (F : Factorization V C) (c : C) (Q : Finset V) :
    (Q.image (F.mate c)).image (F.mate c) = Q := by
  simp [image_image,Function.comp_def,F.invol]

theorem send_piece (q : Q ∈ pieces F {a,b})
    (ha : ∀ x ∈ Q, F.mate a (F.mate c x) = F.mate c (F.mate a x))
    (hb : ∀ x ∈ Q, F.mate b (F.mate c x) = F.mate c (F.mate b x)) :
    Q.image (F.mate c) ∈ pieces F {a,b} := by
  obtain ⟨size,h⟩ := piece_iff.mp q
  refine piece_iff.mpr ⟨by rw [card_image_of_injective _ (F.mate_inj c),size],?_⟩
  intro i hi y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  refine mem_image.mpr ⟨_,h i hi _ hx,?_⟩
  simp only [mem_insert,mem_singleton] at hi
  rcases hi with rfl|rfl
  · exact (ha _ hx).symm
  · exact (hb _ hx).symm

theorem send_regular (ac : Good F a c) (bc : Good F b c)
    (q : Q ∈ regular F a b c) : Q.image (F.mate c) ∈ regular F a b c := by
  obtain ⟨piece,h⟩ := mem_filter.mp q
  refine mem_filter.mpr ⟨send_piece piece (fun x hx => ac.square.mp (h _ hx).1)
    (fun x hx => bc.square.mp (h _ hx).2),?_⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  rw [ac.step',bc.step']
  exact h _ hx

end WildFour.Factorization.Rooted.Design.Tight
