import WildTightCore

/-!
# Intersections of two ten-point regions

If two ten-point regions meet only on the hexagon for their common
pair of colours, there would be four different matching colours
appearing on the edges of three vertices.
-/

namespace WildFour.Factorization.Rooted.Design.Tight
open Finset

variable {V C : Type*} [DecidableEq V] [DecidableEq C]
  {F : Factorization V C} {a b c d : C} {H J T : Finset V}

def guards (F : Factorization V C) (a : C) (T : Finset V) :=
  ∃ U, U.card = 4 ∧ T ⊆ U ∧ ∀ x ∈ U, F.mate a x ∈ U

omit [DecidableEq C] in
private theorem internal (three : T.card = 3) (h : guards F a T) : 2 ≤ (F.ends T a).card := by
  obtain ⟨U,four,sub,paired⟩ := h
  have incl : (T \ F.ends T a).image (F.mate a) ⊆ U \ T := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨xT,no⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨paired _ (sub xT),fun mem => no (mem_filter.mpr ⟨xT,mem⟩)⟩
  have bound := card_le_card incl
  have es : F.ends T a ⊆ T := filter_subset ..
  rw [card_image_of_injective _ (F.mate_inj a),card_sdiff_of_subset es,
    card_sdiff_of_subset sub] at bound
  omega

omit [DecidableEq C] in
private theorem impossible {K : Finset C} (ks : K.card = 4) (three : T.card = 3)
    (all : ∀ i ∈ K, guards F i T) : False := by
  have row (x) (hx : x ∈ T) : (K.filter (fun i => F.mate i x ∈ T)).card ≤ 2 := by
    have incl : ((K.filter fun i => F.mate i x ∈ T).image (fun i => F.mate i x))
        ⊆ T.erase x := by
      intro y hy
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
      exact mem_erase.mpr ⟨F.ne i x,(mem_filter.mp hi).2⟩
    have h := card_le_card incl
    rw [card_image_of_injective _ (F.colour_mate_inj x),card_erase_of_mem hx,three] at h
    exact h
  have hi := sum_le_sum row
  have lo := sum_le_sum (s := K) fun i hi => internal three (all i hi)
  rw [sum_const_nat (fun _ _ => rfl),three] at hi
  rw [sum_const_nat (fun _ _ => rfl),ks] at lo
  simp only [ends,card_filter] at lo hi
  rw [sum_comm] at hi
  omega

private theorem cap (ne : H ≠ J) (ten : H.card = 10) (small : J.card ≤ 10)
    (ab : a ≠ b) (left : Stable F {a,b} H) (right : Stable F {a,b} J) :
    (H ∩ J).card ≤ 7 := by
  have pos : 0 < (H \ J).card := by
    by_contra! zero
    have sub : H ⊆ J := by
      intro x hx
      by_contra no
      exact (Nat.not_lt.mpr zero) (card_pos.mpr ⟨x,mem_sdiff.mpr ⟨hx,no⟩⟩)
    exact ne (eq_of_subset_of_card_le sub (by omega))
  have bound := (left.diff right).large pos
  rw [card_pair ab] at bound
  have := card_sdiff_add_card_inter H J
  omega

variable [Fintype C] [Fintype V]

private theorem same_hex (nv : Fintype.card V = 34) (ab : Good F a b)
    (ne : H ≠ J) (ten : H.card = 10) (ten' : J.card = 10)
    (left : Stable F {a,b} H) (right : Stable F {a,b} J) :
    H ∩ J = hole F a b := by
  have t := card_pair ab.ne
  have sub := subset_inter (leftover_subset nv t ab.full ten left)
    (leftover_subset nv t ab.full ten' right)
  have less := cap ne ten ten'.le ab.ne left right
  have count := card_sdiff_add_card_eq_card sub
  have sz := leftover_size nv t ab.full
  symm
  apply eq_of_subset_of_card_le sub
  by_contra! more
  have pos : 0 < ((H ∩ J) \ leftover F {a,b}).card := by omega
  have b := ((left.inter right).diff (leftover_stable t)).large pos
  omega

omit [Fintype V] in
private theorem keep_overlap {X Y Z : Finset V} (eq : H ∩ J = X)
    (yh : Y ⊆ H) (zj : Z ⊆ J) (four : (X ∩ Y).card = 4)
    (many : 4 ≤ (Y ∩ Z).card) : X ∩ Y ⊆ Z := by
  have sub : Y ∩ Z ⊆ X ∩ Y := by
    rw [← eq]
    exact subset_inter (inter_subset_inter yh zj) inter_subset_left
  rw [← eq_of_subset_of_card_le sub (by omega)]
  exact inter_subset_right

theorem ten_agree (nv : Fintype.card V = 34)
    (ab : Good F a b) (ac : Good F a c) (bc : Good F b c)
    (ad : Good F a d) (bd : Good F b d) (cd : Good F c d)
    (one : (pivot F a b c).card = 1) (two : (pivot F a b d).card = 1) :
    region F a b c = region F a b d := by
  have ten : (region F a b c).card = 10 := by rw [region_size nv ab ac bc,one]
  have ten' : (region F a b d).card = 10 := by rw [region_size nv ab ad bd,two]
  have left : Stable F {a,b} (region F a b c) :=
    (region_stable ac bc).restrict (by simp [insert_subset_iff])
  have right : Stable F {a,b} (region F a b d) :=
    (region_stable ad bd).restrict (by simp [insert_subset_iff])
  by_contra ne
  have h := same_hex nv ab ne ten ten' left right
  obtain ⟨_,xy,xz,yz,t⟩ := intersections nv ab ac bc
  rw [one] at xy xz yz t
  have yz' := (intersections nv ab ad bd).2.2.2.1
  rw [two] at yz'
  have y := keep_overlap h (second_subset ..) (second_subset ..) (by omega)
    (overlap nv ac ad cd ab bc.flip bd.flip)
  have z := keep_overlap h (third_subset ..) (third_subset ..) (by omega)
    (overlap nv bc bd cd ab.flip ac.flip ad.flip)
  let T := hole F a b ∩ hole F a c ∩ hole F b c
  have sub : T ⊆ hole F a b ∩ hole F b c :=
    subset_inter (inter_subset_left.trans inter_subset_left) inter_subset_right
  have sz : ({a,b,c,d} : Finset C).card = 4 :=
    card_eq_four.mpr ⟨_,_,_,_,ab.ne,ac.ne,ad.ne,bc.ne,bd.ne,cd.ne,rfl⟩
  refine impossible (F := F) sz (show T.card = 3 by unfold T; omega) ?_
  intro i hi
  simp only [mem_insert,mem_singleton] at hi
  rcases hi with e|e|e|e <;> subst i
  · refine ⟨hole F a b ∩ hole F a c,by omega,inter_subset_left,?_⟩
    intro x hx
    rwa [mem_inter,ab.step,ac.step,← mem_inter]
  · refine ⟨hole F a b ∩ hole F b c,by omega,sub,?_⟩
    intro x hx
    rwa [mem_inter,ab.step',bc.step,← mem_inter]
  · refine ⟨hole F a c ∩ hole F b c,by omega,subset_inter
      (inter_subset_left.trans inter_subset_right) inter_subset_right,?_⟩
    intro x hx
    rwa [mem_inter,ac.step',bc.step',← mem_inter]
  · refine ⟨hole F a d ∩ hole F b d,by omega,subset_inter
      (inter_subset_left.trans y) (sub.trans z),?_⟩
    intro x hx
    rwa [mem_inter,ad.step',bd.step',← mem_inter]

theorem six_agree (nv : Fintype.card V = 34)
    (ab : Good F a b) (ac : Good F a c) (bc : Good F b c)
    (ad : Good F a d) (bd : Good F b d) (cd : Good F c d)
    (one : (pivot F a b c).card = 1) (zero : (pivot F a b d).card = 0) :
    region F a b c = region F a c d := by
  have ten : (region F a b c).card = 10 := by rw [region_size nv ab ac bc,one]
  have small : (region F a c d).card ≤ 10 := by
    rw [region_size nv ac ad cd]
    have := at_most_one nv ac ad cd ab bc.flip bd.flip
    omega
  have left : Stable F {a,c} (region F a b c) :=
    (region_stable ac bc).restrict (by simp [insert_subset_iff])
  have right : Stable F {a,c} (region F a c d) :=
    (region_stable ad cd).restrict (by simp [insert_subset_iff])
  have same : hole F a d = hole F a b := by
    rw [six_region nv ab ad bd zero]
    exact eq_of_subset_of_card_le (second_subset ..)
      (by rw [ad.six nv,region_size nv ab ad bd,zero])
  have incl : hole F a b ⊆ region F a c d := by rw [← same]; exact second_subset ..
  have sub : hole F a b ∪ hole F a c ⊆ region F a b c ∩ region F a c d :=
    subset_inter (union_subset (first_subset ..) (second_subset ..))
      (union_subset incl (first_subset ..))
  by_contra ne
  have h := (card_le_card sub).trans (cap ne ten small ac.ne left right)
  have eq := card_union_add_card_inter (hole F a b) (hole F a c)
  rw [ab.six nv,ac.six nv] at eq
  have := (intersections nv ab ac bc).2.1
  omega

end WildFour.Factorization.Rooted.Design.Tight
