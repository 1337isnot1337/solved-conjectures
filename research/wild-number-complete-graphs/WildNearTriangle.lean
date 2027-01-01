import WildNearCentral
import WildNearReserve

/-!
# The common triangle of three exceptional hexagons

Suppose the ab-hexagon contains two disjoint edges P of a and
Q of b. If the ac- and bc-hexagons contain P and Q respectively
and the triple intersection has size three, one vertex z of P
determines c by c(z) = a(b(z)).
-/

namespace WildFour.Factorization.Rooted.Design.Tight.Near
open Finset

variable {V C : Type*} [DecidableEq V] [Fintype V] [Fintype C] [DecidableEq C]
  {F : Factorization V C} {a b c d : C} {x : V}

variable {T P Q : Finset V}

omit [Fintype V] [Fintype C] [DecidableEq C] in
private theorem on_three {z w t : V} (three : T.card = 3)
    (eq : T = {z,w,t}) (g : guards F a T) :
    F.mate a z = w ∨ F.mate a z = t ∨ F.mate a w = t := by
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (F.ends T a).card from
    lt_of_lt_of_le (by decide : 0 < 2) (internal three g))
  obtain ⟨m,n⟩ := mem_filter.mp hy
  simp only [eq,mem_insert,mem_singleton] at m n
  have f := F.invol a y
  have h := F.ne a y
  grind

omit [Fintype V] [Fintype C] [DecidableEq C] in
private theorem meeting {U : Finset V} (two : P.card = 2) (three : T.card = 3)
    (four : U.card = 4) (u : P ⊆ U) (v : T ⊆ U) : ∃ x ∈ P, x ∈ T := by
  have h := card_le_card (union_subset u v)
  have s := card_union_add_card_inter P T
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (P ∩ T).card by omega)
  exact ⟨x,mem_inter.mp hx⟩

omit [Fintype V] [Fintype C] [DecidableEq C] in
private theorem triangle {z w : V} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (three : T.card = 3) (ga : guards F a T) (gb : guards F b T) (gc : guards F c T)
    (zt : z ∈ T) (wt : w ∈ T) (p : z ∈ P) (q : w ∈ Q)
    (pz : F.mate a z ∈ P) (qw : F.mate b w ∈ Q) (sep : Disjoint P Q) :
    F.mate c z = F.mate a (F.mate b z) := by
  have dis := disjoint_left.mp sep
  have ne : z ≠ w := fun e => dis p (e ▸ q)
  have ex : ∃ t ∈ T, t ∉ ({z,w} : Finset V) := by
    by_contra! h
    have v := card_le_card (show T ⊆ ({z,w} : Finset V) from fun t ht => h t ht)
    rw [three,card_pair ne] at v
    omega
  obtain ⟨t,ht,no⟩ := ex
  have eq : T = {z,w,t} := by
    symm
    exact eq_of_subset_of_card_le (by simp [insert_subset_iff,zt,wt,ht])
      (by simp only [mem_insert,mem_singleton] at no
          rw [three,card_eq_three.mpr ⟨_,_,_,ne,fun e => no (.inl e.symm),
            fun e => no (.inr e.symm),rfl⟩])
  have azw : F.mate a z ≠ w := fun e => dis pz (e ▸ q)
  have bzw : F.mate b z ≠ w := by
    intro e
    rw [← e,F.invol] at qw
    exact dis p qw
  have A := (on_three three eq ga).resolve_left azw
  have B := (on_three three eq gb).resolve_left bzw
  have diff := (F.colour_mate_inj z).ne ab
  have together : F.mate a z ≠ F.mate b w := fun e => dis pz (e ▸ qw)
  have wt' : F.mate a w = t := A.resolve_left (by grind)
  have eq' := (F.colour_mate_inj w).ne ab
  have zt' : F.mate b z = t := B.resolve_right (by grind)
  have edge := on_three three eq gc
  have l := (F.colour_mate_inj z).ne bc
  have r := (F.colour_mate_inj w).ne ac
  have zw : F.mate c z = w := by grind
  rw [zw,zt',← wt',F.invol]

def points (F : Factorization V C) (a b c : C) :=
  hole F a b ∩ hole F a c ∩ hole F b c

theorem guarded (nv : Fintype.card V = 34)
    (ab : Good F a b) (ac : Good F a c) (bc : Good F b c)
    (one : (pivot F a b c).card = 1) :
    (points F a b c).card = 3 ∧ guards F a (points F a b c) ∧
      guards F b (points F a b c) ∧ guards F c (points F a b c) := by
  obtain ⟨_,xy,xz,yz,t⟩ := intersections nv ab ac bc
  rw [one] at xy xz yz t
  unfold points
  refine ⟨by omega,⟨hole F a b ∩ hole F a c,by omega,inter_subset_left,?_⟩,
    ⟨hole F a b ∩ hole F b c,by omega,subset_inter (inter_subset_left.trans inter_subset_left)
      inter_subset_right,?_⟩,⟨hole F a c ∩ hole F b c,by omega,subset_inter
      (inter_subset_left.trans inter_subset_right) inter_subset_right,?_⟩⟩
  · intro x hx
    rwa [mem_inter,ab.step,ac.step,← mem_inter]
  · intro x hx
    rwa [mem_inter,ab.step',bc.step,← mem_inter]
  · intro x hx
    rwa [mem_inter,ac.step',bc.step',← mem_inter]

theorem determine (nv : Fintype.card V = 34)
    (ab : Good F a b) (ac : Good F a c) (bc : Good F b c)
    (one : (pivot F a b c).card = 1) (sep : Disjoint P Q)
    (p : P.card = 2) (q : Q.card = 2)
    (ap : ∀ z ∈ P, F.mate a z ∈ P) (bq : ∀ w ∈ Q, F.mate b w ∈ Q)
    (u : P ⊆ hole F a b ∩ hole F a c) (v : Q ⊆ hole F a b ∩ hole F b c) :
    c ∈ P.image (otherColour F a b) := by
  obtain ⟨sz,g,h,i⟩ := guarded nv ab ac bc one
  obtain ⟨_,xy,xz,_,_⟩ := intersections nv ab ac bc
  rw [one] at xy xz
  obtain ⟨z,pz,zt⟩ := meeting p sz (by omega) u inter_subset_left
  obtain ⟨w,qw,wt⟩ := meeting q sz (by omega) v
    (subset_inter (inter_subset_left.trans inter_subset_left) inter_subset_right)
  have e := triangle ab.ne ac.ne bc.ne sz g h i zt wt pz qw (ap _ pz) (bq _ qw) sep
  exact mem_image.mpr ⟨z,pz,by rw [otherColour,← e,F.mate_colour]⟩

end WildFour.Factorization.Rooted.Design.Tight.Near
