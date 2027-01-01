import WildNearTriangle

/-!
# Adjacent colours cannot both have a common exceptional point

At most nine other colours can share the two prescribed exceptional
edges. When the edges meet, count edges inside the six-set. Otherwise
use the seven squares for even pivot sizes and the two possible
values from the common triangle for odd pivot sizes.
-/

namespace WildFour.Factorization.Rooted.Design.Tight.Near
open Finset

variable {V C : Type*} [DecidableEq V] [Fintype V] [Fintype C] [DecidableEq C]
  {F : Factorization V C} {a b c d : C} {x : V}

variable {D : Finset C}

private theorem inside (nv : Fintype.card V = 34) (ab : Good F a b)
    (ac : Good F a c) (bc : Good F b c) (hit : x ∈ points F a b c) :
    2 ≤ (F.ends (hole F a b) c).card := by
  have h := card_pos.mpr ⟨x,hit⟩
  unfold points at h
  obtain ⟨_,_,_,_,t⟩ := intersections nv ab ac bc
  by_cases z : (pivot F a b c).card = 0
  · have st : ∀ y ∈ hole F a b, F.mate c y ∈ hole F a b := by
      rw [six_region nv ab ac bc z]
      exact region_stable ac bc c (by simp)
    rw [ends,card_filter_eq_iff.mpr st,ab.six nv]
    decide
  obtain ⟨sz,_,_,g⟩ := guarded nv ab ac bc (by omega)
  refine le_trans (internal sz g) (card_le_card ?_)
  have sub : points F a b c ⊆ hole F a b := inter_subset_left.trans inter_subset_left
  intro y hy
  exact mem_filter.mpr ⟨sub (mem_filter.mp hy).1,sub (mem_filter.mp hy).2⟩

private theorem meet_cap (nv : Fintype.card V = 34) (ab : Good F a b)
    (h : Close F a D) (k : Close F b D) (m : ∀ c ∈ D, x ∈ points F a b c) :
    D.card ≤ 9 := by
  let X := hole F a b
  have l := sum_le_sum (s := D) fun c hc => inside nv ab (h _ hc) (k _ hc) (m _ hc)
  rw [sum_const_nat (fun _ _ => rfl)] at l
  have r := sum_le_sum_of_subset (f := fun i => (F.ends X i).card)
    (subset_univ (insert a (insert b D)))
  have aout : a ∉ insert b D := by
    intro u
    exact (mem_insert.mp u).elim ab.ne (fun e => (h a e).ne rfl)
  have bout : b ∉ D := fun e => (k b e).ne rfl
  have sz : X.card = 6 := ab.six nv
  have A : (F.ends X a).card = X.card := card_filter_eq_iff.mpr fun _ hy => ab.step.mpr hy
  have B : (F.ends X b).card = X.card := card_filter_eq_iff.mpr fun _ hy => ab.step'.mpr hy
  rw [sum_insert aout,sum_insert bout,F.mass,A,B,sz] at r
  unfold X at r
  omega

private theorem apart_cap (nv : Fintype.card V = 34) (ab : Good F a b)
    (h : Close F a D) (k : Close F b D) {P Q : Finset V}
    (sep : Disjoint P Q) (p : P.card = 2) (q : Q.card = 2)
    (ap : ∀ z ∈ P, F.mate a z ∈ P) (bq : ∀ w ∈ Q, F.mate b w ∈ Q)
    (u : ∀ c ∈ D, P ⊆ hole F a b ∩ hole F a c)
    (v : ∀ c ∈ D, Q ⊆ hole F a b ∩ hole F b c) : D.card ≤ 9 := by
  let R := D.filter fun c => (pivot F a b c).card = 1
  have incl : R ⊆ P.image (otherColour F a b) := by
    intro c hc
    obtain ⟨hc,one⟩ := mem_filter.mp hc
    exact determine nv ab (h _ hc) (k _ hc) one sep p q ap bq (u _ hc) (v _ hc)
  have two := (card_le_card incl).trans card_image_le
  have sq : (D \ R).card * 4 ≤ (reserve F a b (D \ R)).card := by
    rw [reserve_eq,← sum_const_nat (s := D \ R) (f := fun _ => 4) (m := 4)
      (fun _ _ => rfl)]
    apply sum_le_sum
    intro c hc
    obtain ⟨i,j⟩ := mem_sdiff.mp hc
    have ne : (pivot F a b c).card ≠ 1 := fun e => j (mem_filter.mpr ⟨i,e⟩)
    have := (intersections nv ab (h _ i) (k _ i)).1
    exact keep_four nv ab (h _ i) (k _ i) (by omega)
  have cap := sq.trans (card_filter_le ..)
  rw [card_sdiff_of_subset (subset_univ _),card_univ,nv,ab.six nv] at cap
  have := card_sdiff_add_card_eq_card (show R ⊆ D from filter_subset ..)
  omega

theorem joint (nv : Fintype.card V = 34) (ab : Good F a b)
    (h : Close F a D) (k : Close F b D)
    (m : Central F a (insert b D)) (n : Central F b (insert a D)) : D.card ≤ 9 := by
  obtain ⟨x,m⟩ := m
  obtain ⟨y,n⟩ := n
  let P : Finset V := {x,F.mate a x}
  let Q : Finset V := {y,F.mate b y}
  have ap : ∀ z ∈ P, F.mate a z ∈ P := by
    intro z hz
    simp only [P,mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl <;> simp [P,F.invol]
  have bq : ∀ z ∈ Q, F.mate b z ∈ Q := by
    intro z hz
    simp only [Q,mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl <;> simp [Q,F.invol]
  have xp := m b (mem_insert_self ..)
  have yq := n a (mem_insert_self ..)
  rw [reverse_hole] at yq
  have u (c) (hc : c ∈ D) : P ⊆ hole F a b ∩ hole F a c := by
    have xc := m c (mem_insert_of_mem hc)
    simp [P,insert_subset_iff,xp,xc,ab.step.mpr xp,(h _ hc).step.mpr xc]
  have v (c) (hc : c ∈ D) : Q ⊆ hole F a b ∩ hole F b c := by
    have yc := n c (mem_insert_of_mem hc)
    simp [Q,insert_subset_iff,yq,yc,ab.step'.mpr yq,(k _ hc).step.mpr yc]
  by_cases sep : Disjoint P Q
  · exact apart_cap nv ab h k sep (card_pair (F.ne a x).symm) (card_pair (F.ne b y).symm)
      ap bq u v
  obtain ⟨z,pz,qz⟩ := not_disjoint_iff.mp sep
  exact meet_cap nv ab h k (x := z) fun c hc =>
    mem_inter.mpr ⟨u c hc pz,(mem_inter.mp (v c hc qz)).2⟩

end WildFour.Factorization.Rooted.Design.Tight.Near
