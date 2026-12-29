import WildThreePartition
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators

/-! # Labelled fillings of the six rows outside the seed -/

namespace WildFour.Factorization
open Finset

/-- A team contributes two points to each of two rows of one kind
and one point to each of two rows of another kind. -/
abbrev ThreeSlot := Sum (Fin 2 × Fin 2) (Fin 2)

variable {V : Type*} {A B D : Finset V}

/-- The three arguments are the teams after removing the seed. -/
abbrev ThreeFill (A B D : Finset V) :=
  (ThreeSlot ≃ ↥A) × (ThreeSlot ≃ ↥B) × (ThreeSlot ≃ ↥D)

variable [DecidableEq V]

def threeRow (a : ThreeSlot ≃ ↥A) (d : ThreeSlot ≃ ↥D) (i : Fin 2) : Finset V :=
  {↑(a (.inl (i,0))), ↑(a (.inl (i,1))), ↑(d (.inr i))}

def threeRows (w : ThreeFill A B D) : Finset (Finset V) :=
  (univ.image (threeRow w.1 w.2.2) ∪ univ.image (threeRow w.2.1 w.1)) ∪
    univ.image (threeRow w.2.2 w.2.1)

end WildFour.Factorization

/-!
## Forgetting the labels on the six rows

In each of the three row types one may swap the two rows and also
swap the two like slots in either row. These three permutations per
type determine the filling once a reference filling is fixed.
-/

namespace WildFour.Factorization
open Finset

variable {V : Type*} [DecidableEq V] {A B D : Finset V}

private theorem team_card (h : A.card = 6) :
    Fintype.card (ThreeSlot ≃ ↥A) = 720 := by
  have n : Fintype.card ThreeSlot = 6 := by
    simp [ThreeSlot,Fintype.card_sum,Fintype.card_prod]
  have e := Fintype.equivOfCardEq (α := ThreeSlot) (β := ↥A) (by rw [n,Fintype.card_coe,h])
  rw [Fintype.card_equiv e,n]
  decide

theorem threeFill_card (sa : A.card = 6) (sb : B.card = 6) (sd : D.card = 6) :
    Fintype.card (ThreeFill A B D) = 373248000 := by
  unfold ThreeFill
  rw [Fintype.card_prod,Fintype.card_prod,team_card sa,team_card sb,team_card sd]

def rotThree (w : ThreeFill A B D) : ThreeFill B D A := (w.2.1,w.2.2,w.1)

theorem threeRows_rot (w : ThreeFill A B D) : threeRows (rotThree w) = threeRows w := by
  unfold threeRows rotThree
  dsimp only
  ac_rfl

theorem threeRow_sub (a : ThreeSlot ≃ ↥A) (d : ThreeSlot ≃ ↥D) (i : Fin 2) :
    threeRow a d i ⊆ A ∪ D := by
  simp [threeRow,insert_subset_iff]

/-- A row meeting A twice and D once cannot be of either other type. -/
private theorem row_kind (ab : Disjoint A B) (ad : Disjoint A D) (bd : Disjoint B D)
    (u v : ThreeFill A B D) (eq : threeRows u = threeRows v) (i : Fin 2) :
    ∃ j, threeRow u.1 u.2.2 i = threeRow v.1 v.2.2 j := by
  let T := threeRow u.1 u.2.2 i
  have h : T ∈ threeRows v := by
    rw [← eq]
    exact mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨i,mem_univ _,rfl⟩))
  rcases mem_union.mp h with pair | db
  · rcases mem_union.mp pair with aa | ba
    · obtain ⟨j,_,hj⟩ := mem_image.mp aa
      exact ⟨j,hj.symm⟩
    obtain ⟨j,_,hj⟩ := mem_image.mp ba
    have sub : T ⊆ B ∪ A := hj ▸ threeRow_sub v.2.1 v.1 j
    have out : Disjoint D (B ∪ A) := disjoint_union_right.mpr ⟨bd.symm,ad.symm⟩
    exact (disjoint_left.mp out (u.2.2 (.inr i)).property (sub (by simp [T,threeRow]))).elim
  obtain ⟨j,_,hj⟩ := mem_image.mp db
  have sub : T ⊆ D ∪ B := hj ▸ threeRow_sub v.2.2 v.2.1 j
  have out : Disjoint A (D ∪ B) := disjoint_union_right.mpr ⟨ad,ab⟩
  exact (disjoint_left.mp out (u.1 (.inl (i,0))).property (sub (by simp [T,threeRow]))).elim

private abbrev Code := Equiv.Perm (Fin 2) × (Fin 2 → Equiv.Perm (Fin 2))

private def Aligns (a a' : ThreeSlot ≃ ↥A) (d d' : ThreeSlot ≃ ↥D) (p : Code) : Prop :=
  (∀ i j, a (.inl (i,j)) = a' (.inl (p.1 i,p.2 i j))) ∧
  (∀ i, d (.inr i) = d' (.inr (p.1 i)))

private theorem slot_perm (ad : Disjoint A D) (a a' : ThreeSlot ≃ ↥A) (d d' : ThreeSlot ≃ ↥D)
    {i j : Fin 2} (same : threeRow a d i = threeRow a' d' j) :
    ∃ p : Equiv.Perm (Fin 2), (∀ b, a (.inl (i,b)) = a' (.inl (j,p b))) ∧
      d (.inr i) = d' (.inr j) := by
  have inside (v : V) (hv : v ∈ threeRow a d i) :
      v = a' (.inl (j,0)) ∨ v = a' (.inl (j,1)) ∨ v = d' (.inr j) := by
    rw [same] at hv
    simpa only [threeRow,mem_insert,mem_singleton] using hv
  have neq (x : ↥A) (y : ↥D) : (x : V) ≠ y :=
    fun e => disjoint_left.mp ad x.property (e.symm ▸ y.property)
  have assign (b : Fin 2) : ∃ k : Fin 2, a (.inl (i,b)) = a' (.inl (j,k)) := by
    have mem : (a (.inl (i,b)) : V) ∈ threeRow a d i := by
      rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl <;> simp [threeRow]
    rcases inside _ mem with h | h | h
    · exact ⟨0,Subtype.ext h⟩
    · exact ⟨1,Subtype.ext h⟩
    exact (neq _ _ h).elim
  choose p hp using assign
  have inj : Function.Injective p := by
    intro b c eq
    have h := a.injective ((hp b).trans (by rw [eq,hp c]))
    exact congrArg Prod.snd (Sum.inl.inj h)
  refine ⟨Equiv.ofBijective p ⟨inj,Finite.surjective_of_injective inj⟩,hp,?_⟩
  have h := inside (d (.inr i)) (by simp [threeRow])
  exact Subtype.ext ((h.resolve_left (neq _ _).symm).resolve_left (neq _ _).symm)

private theorem align (ab : Disjoint A B) (ad : Disjoint A D) (bd : Disjoint B D)
    (u v : ThreeFill A B D) (eq : threeRows u = threeRows v) :
    ∃ p : Code, Aligns u.1 v.1 u.2.2 v.2.2 p := by
  choose f hf using row_kind ab ad bd u v eq
  choose p hp using fun i => slot_perm ad _ _ _ _ (hf i)
  have inj : Function.Injective f := by
    intro i j eq
    exact Sum.inr.inj (u.2.2.injective ((hp i).2.trans (by rw [eq,(hp j).2])))
  exact ⟨⟨Equiv.ofBijective f ⟨inj,Finite.surjective_of_injective inj⟩,p⟩,
    fun i => (hp i).1,fun i => (hp i).2⟩

omit [DecidableEq V] in
private theorem recover {a a' a₀ : ThreeSlot ≃ ↥A} {b b' b₀ : ThreeSlot ≃ ↥B}
    {d d' d₀ : ThreeSlot ≃ ↥D} {p q : Code}
    (ha : Aligns a a₀ d d₀ p) (ha' : Aligns a' a₀ d' d₀ p)
    (hb : Aligns b b₀ a a₀ q) (hb' : Aligns b' b₀ a' a₀ q) : a = a' := by
  apply Equiv.ext
  rintro (⟨i,j⟩ | i)
  · exact (ha.1 i j).trans (ha'.1 i j).symm
  exact (hb.2 i).trans (hb'.2 i).symm

/-- Any collection of labelled fillings projects to at least one
distinct collection of six triples per 512 fillings. -/
theorem threeRows_bound (ab : Disjoint A B) (ad : Disjoint A D) (bd : Disjoint B D)
    (L : Finset (ThreeFill A B D)) : L.card ≤ 512 * (L.image threeRows).card := by
  apply card_le_mul_card_image
  intro P hp
  obtain ⟨v,_,rfl⟩ := mem_image.mp hp
  let W := L.filter (fun w => threeRows w = threeRows v)
  have coded (w : ↥W) : ∃ t : Code × Code × Code,
      Aligns w.val.1 v.1 w.val.2.2 v.2.2 t.1 ∧
      Aligns w.val.2.1 v.2.1 w.val.1 v.1 t.2.1 ∧
      Aligns w.val.2.2 v.2.2 w.val.2.1 v.2.1 t.2.2 := by
    have eq := (mem_filter.mp w.property).2
    obtain ⟨p,hp⟩ := align ab ad bd w.val v eq
    obtain ⟨q,hq⟩ := align bd ab.symm ad.symm (rotThree w.val) (rotThree v)
      (by rw [threeRows_rot,threeRows_rot,eq])
    obtain ⟨r,hr⟩ := align ad.symm bd.symm ab (rotThree (rotThree w.val)) (rotThree (rotThree v))
      (by simp only [threeRows_rot,eq])
    exact ⟨⟨p,q,r⟩,hp,hq,hr⟩
  choose code hc using coded
  have inj : Function.Injective code := by
    intro w w' eq
    have h := hc w
    rw [eq] at h
    have k := hc w'
    exact Subtype.ext (Prod.ext (recover h.1 k.1 h.2.1 k.2.1)
      (Prod.ext (recover h.2.1 k.2.1 h.2.2 k.2.2) (recover h.2.2 k.2.2 h.1 k.1)))
  have count : Fintype.card Code = 8 := by
    unfold Code
    rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_perm,Fintype.card_fin]
    decide
  have le := Fintype.card_le_of_injective code inj
  rw [Fintype.card_coe,Fintype.card_prod Code (Code × Code),Fintype.card_prod Code Code,count] at le
  exact le

end WildFour.Factorization

/-!
## Turning a filling into a partition

Each of the three teams contributes all six of its remaining vertices.
The seven candidate triples thus cover all 21 points. Counting shows
that every triple occurs once and that distinct triples are disjoint.
The seed can be recovered as the only transversal.
-/

namespace WildFour.Factorization
open Finset

variable {V : Type*} [DecidableEq V] {A B D : Finset V} {z a b d : V}

/-- The three coordinates are determined by the unique transversal. -/
def ThreeSeedAt (A B D : Finset V) (a b d : V) (P : Finset (Finset V)) : Prop :=
  ∀ u ∈ A, ∀ v ∈ B, ∀ w ∈ D, ({u,v,w} : Finset V) ∈ P ↔ (u,v,w) = (a,b,d)

private theorem first_covered (f : ThreeFill A B D) :
    A ⊆ (threeRows f).biUnion id := by
  intro x hx
  obtain ⟨s,hs⟩ := f.1.surjective ⟨x,hx⟩
  have eq : (f.1 s : V) = x := congrArg Subtype.val hs
  rw [← eq]
  rcases s with ⟨i,j⟩ | i
  · refine mem_biUnion.mpr ⟨threeRow f.1 f.2.2 i,mem_union_left _ (mem_union_left _
      (mem_image.mpr ⟨i,mem_univ _,rfl⟩)),?_⟩
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> simp [threeRow]
  exact mem_biUnion.mpr ⟨threeRow f.2.1 f.1 i,mem_union_left _ (mem_union_right _
    (mem_image.mpr ⟨i,mem_univ _,rfl⟩)),by simp [threeRow]⟩

theorem threeRows_cover (f : ThreeFill A B D) :
    (threeRows f).biUnion id = A ∪ B ∪ D := by
  apply Subset.antisymm
  · intro x hx
    obtain ⟨T,ht,xt⟩ := mem_biUnion.mp hx
    rcases mem_union.mp ht with left | right
    · rcases mem_union.mp left with l | r
      · obtain ⟨i,_,rfl⟩ := mem_image.mp l
        exact mem_union.mpr ((mem_union.mp (threeRow_sub _ _ _ xt)).imp_left (mem_union_left _))
      obtain ⟨i,_,rfl⟩ := mem_image.mp r
      exact mem_union_left _ (mem_union.mpr (mem_union.mp (threeRow_sub _ _ _ xt)).symm)
    obtain ⟨i,_,rfl⟩ := mem_image.mp right
    exact mem_union.mpr ((mem_union.mp (threeRow_sub _ _ _ xt)).symm.imp_left (mem_union_right _))
  refine union_subset (union_subset (first_covered f) ?_) ?_
  · simpa only [threeRows_rot] using first_covered (rotThree f)
  simpa only [threeRows_rot] using first_covered (rotThree (rotThree f))

private theorem at_most_six (f : ThreeFill A B D) : (threeRows f).card ≤ 6 := by
  have two (u : Fin 2 → Finset V) : (univ.image u).card ≤ 2 := card_image_le.trans (by simp)
  exact (card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add (two _) (two _))) (two _))

private theorem at_most_three (f : ThreeFill A B D) {T : Finset V} (ht : T ∈ threeRows f) :
    T.card ≤ 3 := by
  simp only [threeRows,mem_union,mem_image] at ht
  rcases ht with (⟨i,_,rfl⟩ | ⟨i,_,rfl⟩) | ⟨i,_,rfl⟩ <;> exact card_le_three

/-- A cover of the 21 ordinary vertices by at most seven sets, each
of size at most three, is necessarily a partition into triples. -/
private theorem tight_cover (h : ThreeTeams z A B D) {P : Finset (Finset V)}
    (few : P.card ≤ 7) (small : ∀ T ∈ P, T.card ≤ 3)
    (cover : P.biUnion id = A ∪ B ∪ D) : SevenTriples z P := by
  have total : (P.biUnion id).card = 21 := by
    rw [cover,card_union_of_disjoint (disjoint_union_left.mpr ⟨h.ad,h.bd⟩),
      card_union_of_disjoint h.ab,h.sizeA,h.sizeB,h.sizeD]
  have upper (Q : Finset (Finset V)) (sub : Q ⊆ P) : (∑ T ∈ Q, T.card) ≤ Q.card * 3 :=
    (sum_le_sum (s := Q) (g := fun _ => 3) fun T ht => small T (sub ht)).trans_eq
      (sum_const_nat fun _ _ => rfl)
  have lo : (P.biUnion id).card ≤ ∑ T ∈ P, T.card := card_biUnion_le
  have hi := upper P (Subset.refl _)
  have num : P.card = 7 := by omega
  have three := (sum_eq_sum_iff_of_le (g := fun _ => 3) small).mp (by
    rw [sum_const_nat (fun _ _ => rfl : ∀ _ ∈ P, (3 : ℕ) = 3)]; omega)
  have all (x : V) : x ≠ z ↔ x ∈ P.biUnion id := by rw [cover]; exact h.cover x
  refine ⟨num,three,?_,?_,fun x hx => mem_biUnion.mp ((all x).mp hx)⟩
  · exact fun T ht hz => (all z).mpr (mem_biUnion.mpr ⟨T,ht,hz⟩) rfl
  intro T ht U hu ne
  have eq : T ∪ (P.erase T).biUnion id = P.biUnion id := by
    change id T ∪ (P.erase T).biUnion id = _
    rw [← biUnion_insert,insert_erase ht]
  have rest : ((P.erase T).biUnion id).card ≤ (P.erase T).card * 3 :=
    card_biUnion_le.trans (upper _ (erase_subset _ _))
  rw [card_erase_of_mem ht,num] at rest
  have count := card_union_add_card_inter T ((P.erase T).biUnion id)
  rw [eq,total,three T ht] at count
  have dis : Disjoint T ((P.erase T).biUnion id) :=
    disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
  exact dis.mono_right fun _ hx => mem_biUnion.mpr ⟨U,mem_erase.mpr ⟨ne.symm,hu⟩,hx⟩

private theorem no_transversal (h : ThreeTeams z A B D)
    (f : ThreeFill (A.erase a) (B.erase b) (D.erase d))
    {u v w : V} (hu : u ∈ A) (hv : v ∈ B) (hw : w ∈ D) :
    ({u,v,w} : Finset V) ∉ threeRows f := by
  have miss {E G : Finset V} {x : V} (hx : x ∈ ({u,v,w} : Finset V))
      (xe : x ∉ E) (xg : x ∉ G) {e g : V} (i : Fin 2)
      {t : ThreeSlot ≃ ↥(E.erase e)} {s : ThreeSlot ≃ ↥(G.erase g)}
      (eq : threeRow t s i = {u,v,w}) : False := by
    rw [← eq] at hx
    exact (mem_union.mp (threeRow_sub _ _ _ hx)).elim
      (fun h => xe (mem_of_mem_erase h)) (fun h => xg (mem_of_mem_erase h))
  simp only [threeRows,mem_union,mem_image]
  rintro ((⟨i,_,eq⟩ | ⟨i,_,eq⟩) | ⟨i,_,eq⟩)
  · exact miss (by simp) (disjoint_right.mp h.ab hv) (disjoint_left.mp h.bd hv) i eq
  · exact miss (by simp) (disjoint_right.mp h.bd hw) (disjoint_right.mp h.ad hw) i eq
  exact miss (by simp) (disjoint_left.mp h.ad hu) (disjoint_left.mp h.ab hu) i eq

/-- A filling yields six triples, each missing at least one of the
three teams. Reinsert the seed to recover a partition with exactly one
transversal, whose coordinates recover the original ordered seed. -/
theorem three_layout (h : ThreeTeams z A B D) (ha : a ∈ A) (hb : b ∈ B) (hd : d ∈ D)
    (f : ThreeFill (A.erase a) (B.erase b) (D.erase d)) :
    SevenTriples z (insert {a,b,d} (threeRows f)) ∧
    ({a,b,d} : Finset V) ∉ threeRows f ∧
    ThreeSeedAt A B D a b d (insert {a,b,d} (threeRows f)) := by
  refine ⟨tight_cover h ?_ ?_ ?_,no_transversal h f ha hb hd,?_⟩
  · exact (card_insert_le _ _).trans (Nat.add_le_add_right (at_most_six f) 1)
  · intro T hT
    rcases mem_insert.mp hT with rfl | ht
    · exact card_le_three
    exact at_most_three f ht
  · rw [biUnion_insert,id_eq,threeRows_cover]
    ext x
    by_cases xa : x = a
    · simp [xa,ha]
    by_cases xb : x = b
    · simp [xb,hb]
    by_cases xd : x = d
    · simp [xd,hd]
    simp [xa,xb,xd]
  intro u hu v hv w hw
  rw [mem_insert,or_iff_left (no_transversal h f hu hv hw)]
  simp only [Prod.mk.injEq]
  constructor
  · intro eq
    have us : u ∈ ({a,b,d} : Finset V) := eq ▸ (show u ∈ ({u,v,w} : Finset V) by simp)
    have vs : v ∈ ({a,b,d} : Finset V) := eq ▸ (show v ∈ ({u,v,w} : Finset V) by simp)
    have ws : w ∈ ({a,b,d} : Finset V) := eq ▸ (show w ∈ ({u,v,w} : Finset V) by simp)
    have neq {X Y : Finset V} {x y : V} (dis : Disjoint X Y) (hx : x ∈ X) (hy : y ∈ Y) :
        x ≠ y := fun e => disjoint_left.mp dis hx (e.symm ▸ hy)
    simp only [mem_insert,mem_singleton,neq h.ab hu hb,neq h.ad hu hd,
      neq h.ab.symm hv ha,neq h.bd hv hd,neq h.ad.symm hw ha,neq h.bd.symm hw hb,
      false_or,or_false] at us vs ws
    exact ⟨us,vs,ws⟩
  rintro ⟨rfl,rfl,rfl⟩
  rfl

theorem ThreeSeedAt.swap {P : Finset (Finset V)} (h : ThreeSeedAt B A D b a d P) :
    ThreeSeedAt A B D a b d P := by
  intro u hu v hv w hw
  rw [insert_comm u v, h _ hv _ hu _ hw]
  simp only [Prod.mk.injEq]
  exact and_left_comm

end WildFour.Factorization
