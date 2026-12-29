import WildThreeFills
import WildProjectionPrice
import WildThreeIncidence

/-!
# Multiplicity after fixing the first team

Relabel the two rows containing a pair in A, both of those pairs,
and the two rows containing a singleton in A. This gives sixteen
distinct first-team assignments without changing the rows. The bound
of 512 for unrestricted fillings therefore gives a bound of 32 here.
-/

namespace WildFour.Factorization
open Finset

variable {V : Type*} {A B D : Finset V}

private abbrev Perm2 := Equiv.Perm (Fin 2)
private abbrev Switch := Perm2 × (Fin 2 → Perm2) × Perm2

private def firstSlots (t : Switch) : Equiv.Perm ThreeSlot :=
  Equiv.sumCongr ((Equiv.prodCongrRight t.2.1).trans
    (Equiv.prodCongr t.1 (Equiv.refl _))) t.2.2

private def secondSlots (t : Switch) : Equiv.Perm ThreeSlot :=
  Equiv.sumCongr (Equiv.prodCongr t.2.2 (Equiv.refl _)) (Equiv.refl _)

private def thirdSlots (t : Switch) : Equiv.Perm ThreeSlot :=
  Equiv.sumCongr (Equiv.refl _) t.1

private abbrev Rest (B D : Finset V) := (ThreeSlot ≃ ↥B) × (ThreeSlot ≃ ↥D)

private def relabel (p : ThreeSlot ≃ ↥A) (x : Switch × Rest B D) : ThreeFill A B D :=
  ((firstSlots x.1).trans p, (secondSlots x.1).trans x.2.1, (thirdSlots x.1).trans x.2.2)

private theorem relabel_inj (p : ThreeSlot ≃ ↥A) :
    Function.Injective (relabel (B := B) (D := D) p) := by
  rintro ⟨t,b,d⟩ ⟨u,b',d'⟩ eq
  have same (x : ThreeSlot) : firstSlots t x = firstSlots u x :=
    p.injective (congrArg (fun v : ThreeFill A B D => v.1 x) eq)
  have inside (i j : Fin 2) : (t.1 i,t.2.1 i j) = (u.1 i,u.2.1 i j) :=
    Sum.inl.inj (same (.inl (i,j)))
  have tu : t = u := Prod.ext
    (Equiv.ext (fun i => congrArg Prod.fst (inside i 0)))
    (Prod.ext (funext fun i => Equiv.ext (fun j => congrArg Prod.snd (inside i j)))
      (Equiv.ext (fun i => Sum.inr.inj (same (.inr i)))))
  subst u
  refine Prod.ext rfl (Prod.ext (Equiv.ext ?_) (Equiv.ext ?_))
  · intro i
    obtain ⟨j,rfl⟩ := (secondSlots t).surjective i
    exact congrArg (fun v : ThreeFill A B D => v.2.1 j) eq
  intro i
  obtain ⟨j,rfl⟩ := (thirdSlots t).surjective i
  exact congrArg (fun v : ThreeFill A B D => v.2.2 j) eq

variable [DecidableEq V]

private theorem relabel_rows (p : ThreeSlot ≃ ↥A) (t : Switch) (q : Rest B D) :
    threeRows (relabel p (t,q)) = threeRows (p,q) := by
  have same (i : Fin 2) : threeRow ((firstSlots t).trans p) ((thirdSlots t).trans q.2) i =
      threeRow p q.2 (t.1 i) := by
    change ({↑(p (.inl (t.1 i,t.2.1 i 0))), ↑(p (.inl (t.1 i,t.2.1 i 1))),
      ↑(q.2 (.inr (t.1 i)))} : Finset V) = _
    have ne := (t.2.1 i).injective.ne (show (0 : Fin 2) ≠ 1 by decide)
    rcases (show (t.2.1 i 0 = 0 ∧ t.2.1 i 1 = 1) ∨
        (t.2.1 i 0 = 1 ∧ t.2.1 i 1 = 0) by omega) with h | h
    · rw [h.1,h.2]
      rfl
    rw [h.1,h.2,insert_comm]
    rfl
  have perm (r : Perm2) (f : Fin 2 → Finset V) :
      univ.image (fun i => f (r i)) = univ.image f := by
    change univ.image (f ∘ r) = _
    rw [← image_image,image_univ_of_surjective r.surjective]
  exact congrArg (fun T => T ∪ univ.image (threeRow q.2 q.1))
    (congrArg₂ (· ∪ ·) ((image_congr (fun i _ => same i)).trans (perm t.1 (threeRow p q.2)))
      (perm t.2.2 (threeRow q.1 p)))

/-- At most 32 fillings give the same six rows when p is fixed. -/
theorem projection_multiplicity (ab : Disjoint A B) (ad : Disjoint A D) (bd : Disjoint B D)
    (p : ThreeSlot ≃ ↥A) (L : Finset ((ThreeSlot ≃ ↥B) × (ThreeSlot ≃ ↥D))) :
    L.card ≤ 32 * (L.image (fun q => threeRows (p,q))).card := by
  let all := ((univ : Finset Switch) ×ˢ L).image (relabel p)
  have labels : Fintype.card Switch = 16 := by
    unfold Switch Perm2
    rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fun,Fintype.card_perm,Fintype.card_fin]
    decide
  have count : all.card = 16 * L.card := by
    unfold all
    rw [card_image_of_injective _ (relabel_inj p),card_product,card_univ,labels]
  have sub : all.image threeRows ⊆ L.image (fun q => threeRows (p,q)) := by
    intro P hP
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hP
    obtain ⟨⟨t,q⟩,hq,rfl⟩ := mem_image.mp hv
    exact mem_image.mpr ⟨q,(mem_product.mp hq).2,(relabel_rows p t q).symm⟩
  have := threeRows_bound ab ad bd all
  have := card_le_card sub
  omega

private theorem slot_count (size : A.card = 6) :
    Fintype.card (ThreeSlot ≃ ↥A) = 720 := by
  have n : Fintype.card ThreeSlot = 6 := by
    simp [ThreeSlot,Fintype.card_sum,Fintype.card_prod]
  have e := Fintype.equivOfCardEq (α := ThreeSlot) (β := ↥A) (by rw [n,Fintype.card_coe,size])
  rw [Fintype.card_equiv e,n]
  decide

theorem projection_fillings (sb : B.card = 6) (sd : D.card = 6) :
    Fintype.card ((ThreeSlot ≃ ↥B) × (ThreeSlot ≃ ↥D)) = 518400 := by
  rw [Fintype.card_prod,slot_count sb,slot_count sd]

end WildFour.Factorization

/-!
# Adding conditional counts over distinct layouts

Read the doubled pairs of the fixed team back from the six rows.
This separates different layouts even if they use different cyclic
orders for the other two teams. The bound on failed fillings need
only give positive savings after summing over the whole list.
-/

namespace WildFour.Factorization
open Finset
open scoped Classical

variable {V C ι : Type*} [DecidableEq V] {A B D : Finset V} {z a b d : V}

/-- Select the intersections with A of size two. -/
private def readPairs (A : Finset V) (P : Finset (Finset V)) : Finset (Finset V) :=
  (P.image (fun T => T ∩ A)).filter (fun X => X.card = 2)

private theorem read_pairs (ab : Disjoint A B) (ad : Disjoint A D)
    (p : ThreeSlot ≃ ↥A) (q : (ThreeSlot ≃ ↥B) × (ThreeSlot ≃ ↥D)) :
    readPairs A (threeRows (p, q)) = doublePairs p := by
  let pair (i : Fin 2) : Finset V := {↑(p (.inl (i, 0))), ↑(p (.inl (i, 1)))}
  have eq (i : Fin 2) : threeRow p q.2 i ∩ A = pair i := by
    ext x
    simp only [mem_inter, threeRow, pair, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hx|hx|hx, hA⟩
      · exact .inl hx
      · exact .inr hx
      exact (disjoint_left.mp ad hA (hx.symm ▸ (q.2 (.inr i)).property)).elim
    rintro (rfl | rfl) <;> simp
  have size (i : Fin 2) : (pair i).card = 2 := by
    apply card_pair
    intro same
    have := p.injective (Subtype.ext same)
    simp at this
  ext X
  simp only [readPairs, mem_filter, doublePairs, mem_image]
  constructor
  · rintro ⟨hx, two⟩
    obtain ⟨T, ht, rfl⟩ := hx
    simp only [threeRows, mem_union, mem_image] at ht
    rcases ht with (⟨i, _, rfl⟩ | ⟨i, _, rfl⟩) | ⟨i, _, rfl⟩
    · exact ⟨i, mem_univ _, (eq i).symm⟩
    · have sub : threeRow q.1 p i ∩ A ⊆ {(p (.inr i) : V)} := by
        intro x hx
        obtain ⟨row, hA⟩ := mem_inter.mp hx
        simp only [threeRow, mem_insert, mem_singleton] at row
        rcases row with h | h | h
        · exact (disjoint_left.mp ab hA (h.symm ▸ (q.1 (.inl (i, 0))).property)).elim
        · exact (disjoint_left.mp ab hA (h.symm ▸ (q.1 (.inl (i, 1))).property)).elim
        exact mem_singleton.mpr h
      have := card_le_card sub
      rw [two, card_singleton] at this
      contradiction
    have out : Disjoint (threeRow q.2 q.1 i) A :=
      (disjoint_union_left.mpr ⟨ad.symm, ab.symm⟩).mono_left (threeRow_sub _ _ _)
    rw [disjoint_iff_inter_eq_empty.mp out, card_empty] at two
    contradiction
  rintro ⟨i, _, rfl⟩
  exact ⟨⟨threeRow p q.2 i,
    mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨i, mem_univ _, rfl⟩)), eq i⟩, size i⟩

variable (F : Factorization V C)

/-- The count for one layout is left as a linear inequality so the
bad-filling budget is allowed to exceed the number of fillings. -/
private theorem one_layout (teams : ThreeTeams z A B D) (ha : a ∈ A) (hb : b ∈ B)
    (hd : d ∈ D) (p : ThreeSlot ≃ ↥(A.erase a)) :
    ∃ W : Finset (Finset (Finset V)),
      518400 ≤ 32 * W.card + F.projectionLost z (A.erase a) (B.erase b) (D.erase d) p ∧
      ∀ P ∈ W, F.SurvivingSeven z P ∧
        readPairs (A.erase a) (P.erase {a, b, d}) = doublePairs p := by
  have ab : Disjoint (A.erase a) (B.erase b) :=
    teams.ab.mono (erase_subset _ _) (erase_subset _ _)
  have ad : Disjoint (A.erase a) (D.erase d) :=
    teams.ad.mono (erase_subset _ _) (erase_subset _ _)
  have bd : Disjoint (B.erase b) (D.erase d) :=
    teams.bd.mono (erase_subset _ _) (erase_subset _ _)
  let bad := univ.filter fun q : (ThreeSlot ≃ ↥(B.erase b)) × (ThreeSlot ≃ ↥(D.erase d)) =>
    ∃ c, F.SpoiledSeven z (threeRows (p, q)) c
  let good := univ \ bad
  have size : good.card + bad.card = 518400 := by
    unfold good
    rw [card_sdiff_add_card_eq_card (subset_univ _), card_univ]
    exact projection_fillings (by rw [card_erase_of_mem hb, teams.sizeB])
      (by rw [card_erase_of_mem hd, teams.sizeD])
  let R := good.image (fun q => threeRows (p, q))
  let T : Finset V := {a, b, d}
  have each (U) (hu : U ∈ R) : T ∉ U ∧ F.SurvivingSeven z (insert T U) ∧
      readPairs (A.erase a) ((insert T U).erase T) = doublePairs p := by
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hu
    obtain ⟨part, out, _⟩ := three_layout teams ha hb hd (p, q)
    have erase : (insert T (threeRows (p, q))).erase T = threeRows (p, q) := erase_insert out
    refine ⟨out, ⟨part, T, mem_insert_self _ _, ?_⟩, ?_⟩
    · rw [erase]
      intro c fail
      exact (mem_sdiff.mp hq).2 (mem_filter.mpr ⟨mem_univ _, c, fail⟩)
    rw [erase]
    exact read_pairs ab ad p q
  refine ⟨R.image (insert T), ?_, ?_⟩
  · have eq : (R.image (insert T)).card = R.card := by
      apply card_image_iff.mpr
      intro U hu U' hu' same
      have e := congrArg (fun Q : Finset (Finset V) => Q.erase T) same
      simpa only [erase_insert (each _ hu).1, erase_insert (each _ hu').1] using e
    rw [eq, ← size]
    exact Nat.add_le_add_right (projection_multiplicity ab ad bd p good) _
  intro P hp
  obtain ⟨U, hu, rfl⟩ := mem_image.mp hp
  exact (each U hu).2

private theorem add_layouts {α β : Type*} [DecidableEq α]
    (layout : ι → β) (key : α → β) (ok : α → Prop) (budget : ι → ℕ) (W : List ι)
    (distinct : W.Pairwise fun i j => layout i ≠ layout j)
    (supply : ∀ i ∈ W, ∃ L : Finset α, 518400 ≤ 32 * L.card + budget i ∧
      ∀ P ∈ L, ok P ∧ key P = layout i) :
    ∃ L : Finset α, W.length * 518400 ≤ 32 * L.card + (W.map budget).sum ∧
      ∀ P ∈ L, ok P ∧ ∃ i ∈ W, key P = layout i := by
  induction W with
  | nil => exact ⟨∅, by simp, by simp⟩
  | cons i W ih =>
    obtain ⟨apart, tail⟩ := List.pairwise_cons.mp distinct
    obtain ⟨X, sx, hx⟩ := supply i (List.mem_cons_self ..)
    obtain ⟨Y, sy, hy⟩ := ih tail (fun j hj => supply j (List.mem_cons_of_mem i hj))
    have dis : Disjoint X Y := by
      refine disjoint_left.mpr ?_
      intro P px py
      obtain ⟨_, j, hj, eq⟩ := hy P py
      exact apart j hj ((hx P px).2.symm.trans eq)
    refine ⟨X ∪ Y, ?_, ?_⟩
    · rw [card_union_of_disjoint dis, List.length_cons, List.map_cons, List.sum_cons,
        Nat.add_mul, Nat.one_mul, Nat.mul_add, add_add_add_comm, Nat.add_comm (W.length * 518400)]
      exact Nat.add_le_add sx sy
    intro P hp
    rcases mem_union.mp hp with px | py
    · exact ⟨(hx P px).1, i, List.mem_cons_self .., (hx P px).2⟩
    obtain ⟨yes, j, hj, eq⟩ := hy P py
    exact ⟨yes, j, List.mem_cons_of_mem i hj, eq⟩

/-- Count distinct surviving partitions from any list of first-team
layouts. The cyclic order and the bad-filling bound may vary by layout.
The bound on the sum pays for all failures before forgetting labels. -/
theorem projection_many {n : ℕ} (teams : ThreeTeams z A B D) (ha : a ∈ A) (hb : b ∈ B)
    (hd : d ∈ D) (W : List ι) (layout : ι → ThreeSlot ≃ ↥(A.erase a))
    (flip : ι → Bool) (budget : ι → ℕ)
    (distinct : W.Pairwise fun i j => doublePairs (layout i) ≠ doublePairs (layout j))
    (loss : ∀ i ∈ W, (if flip i then
      F.projectionLost z (A.erase a) (D.erase d) (B.erase b) (layout i)
      else F.projectionLost z (A.erase a) (B.erase b) (D.erase d) (layout i)) ≤ budget i)
    (total : 32 * n + (W.map budget).sum ≤ W.length * 518400) : F.ManySeven z n := by
  let key (P : Finset (Finset V)) := readPairs (A.erase a) (P.erase {a, b, d})
  have supply (i) (hi : i ∈ W) :
      ∃ L : Finset (Finset (Finset V)), 518400 ≤ 32 * L.card + budget i ∧
        ∀ P ∈ L, F.SurvivingSeven z P ∧ key P = doublePairs (layout i) := by
    have le := loss i hi
    split at le
    · obtain ⟨L, num, good⟩ := F.one_layout teams.swapped.rotate ha hd hb (layout i)
      refine ⟨L, num.trans (Nat.add_le_add_left le _), ?_⟩
      intro P hp
      unfold key
      rw [pair_comm b d]
      exact good P hp
    obtain ⟨L, num, good⟩ := F.one_layout teams ha hb hd (layout i)
    exact ⟨L, num.trans (Nat.add_le_add_left le _), good⟩
  obtain ⟨L, num, good⟩ := add_layouts (fun i => doublePairs (layout i)) key
    (F.SurvivingSeven z) budget W distinct supply
  exact ⟨L, by omega, fun P hp => (good P hp).1⟩

end WildFour.Factorization

/-! # A margin of 224 units gives 1008 surviving partitions -/

namespace WildFour.Factorization
open Finset

variable {V C ι : Type*} [DecidableEq V] {A B D : Finset V} {z a b d : V}
  (F : Factorization V C)

/-- The cost units represent 144 labelled fillings each. Each partition
accounts for at most 32 fillings in its layout, so a surplus of 224
units guarantees at least 1008 different partitions. -/
theorem projection_1008 (teams : ThreeTeams z A B D) (ha : a ∈ A) (hb : b ∈ B)
    (hd : d ∈ D) (ix : ↥(A.erase a) ≃ Fin 6) (W : Finset ι)
    (π : ι → ThreeSlot ≃ Fin 6) (flip : ι → Bool) (cost : ι → ℕ)
    (inj : Set.InjOn (fun i => projectionPairs (π i)) W)
    (le : ∀ i ∈ W, (if flip i then
      F.projectionLost z (A.erase a) (D.erase d) (B.erase b) ((π i).trans ix.symm)
      else F.projectionLost z (A.erase a) (B.erase b) (D.erase d) ((π i).trans ix.symm)) ≤
        144 * cost i)
    (total : 224 + (∑ i ∈ W, cost i) ≤ W.card * 3600) : F.ManySeven z 1008 := by
  classical
  refine F.projection_many teams ha hb hd W.toList (fun i => (π i).trans ix.symm)
    flip (fun i => 144 * cost i) ?_ (fun i hi => le i (mem_toList.mp hi)) ?_
  · refine List.Pairwise.imp_of_mem ?_ W.nodup_toList
    intro i j hi hj ne
    exact doublePairs_transport ix (π i) (π j)
      (fun eq => ne (inj (mem_toList.mp hi) (mem_toList.mp hj) eq))
  rw [← List.sum_toFinset _ W.nodup_toList, toList_toFinset, length_toList, ← mul_sum]
  omega

end WildFour.Factorization

/-! # Combining the regular and exceptional failure counts -/

namespace WildFour.Factorization
open Finset
open scoped Classical

variable {V C : Type*} [DecidableEq V] [Fintype C] {A B D : Finset V}
  {z : V} {F : Factorization V C}

private theorem lost_le_sum (p : ThreeSlot ≃ ↥A) :
    F.projectionLost z A B D p ≤ ∑ c, (univ.filter fun w : (ThreeSlot ≃ ↥B) ×
      (ThreeSlot ≃ ↥D) => F.SpoiledSeven z (threeRows (p,w)) c).card := by
  let lost (c : C) := univ.filter fun w : (ThreeSlot ≃ ↥B) × (ThreeSlot ≃ ↥D) =>
    F.SpoiledSeven z (threeRows (p,w)) c
  unfold projectionLost
  refine (card_le_card (t := univ.biUnion lost) ?_).trans card_biUnion_le
  intro w hw
  simp only [mem_filter] at hw
  obtain ⟨_, c, bad⟩ := hw
  exact mem_biUnion.mpr ⟨c, mem_univ _, mem_filter.mpr ⟨mem_univ _, bad⟩⟩

private theorem lost_by_colour (M : Fin 3 → Finset V) (ix : ↥(M 0) ≃ Fin 6) (i : ProjMove) :
    (if i.2 then F.projectionLost z (M 0) (M 2) (M 1) ((chargeLayout i.1).trans ix.symm)
      else F.projectionLost z (M 0) (M 1) (M 2) ((chargeLayout i.1).trans ix.symm)) ≤
    ∑ c, F.projFailures z M ix i c := by
  rcases i with ⟨j,dir⟩
  cases dir
  · exact lost_le_sum (F := F) (z := z) (B := M 1) (D := M 2) ((chargeLayout j).trans ix.symm)
  exact lost_le_sum (F := F) (z := z) (B := M 2) (D := M 1) ((chargeLayout j).trans ix.symm)

variable [DecidableEq C] {M : Fin 3 → Finset V} {E : Fin 3 → C}
  {a : Fin 3 → V} {s : ProjSigs}

private theorem separate_costs (E : Fin 3 → C) (f : C → ℕ) :
    (∑ c, f c) ≤ (∑ c ∈ univ.filter (fun c => c ≠ E 0 ∧ c ≠ E 1 ∧ c ≠ E 2), f c) +
      (f (E 0) + f (E 1) + f (E 2)) := by
  let special (j : Fin 3) (c : C) := if c = E j then f c else 0
  have one (j : Fin 3) : (∑ c, special j c) = f (E j) := by simp [special]
  rw [sum_filter, ← one 0, ← one 1, ← one 2, ← sum_add_distrib, ← sum_add_distrib,
    ← sum_add_distrib]
  apply sum_le_sum
  intro c _
  unfold special
  by_cases h0 : c = E 0
  · rw [ite_eq_left h0]
    omega
  by_cases h1 : c = E 1
  · rw [ite_eq_left h1]
    omega
  by_cases h2 : c = E 2
  · rw [ite_eq_left h2]
    omega
  rw [ite_eq_left (show c ≠ E 0 ∧ c ≠ E 1 ∧ c ≠ E 2 from ⟨h0,h1,h2⟩)]
  omega

/-- The surplus after charging ordinary and exceptional colours is
enough to recover 1008 distinct winning partitions. -/
theorem ThreeHomes.from_budget (h : F.ThreeHomes z M E) (seed : F.ProjSeed z M E a s)
    (ix : ↥(projErase M a 0) ≃ Fin 6) {q : ProjPlacement} {T : ProjProfiles}
    {W : Finset ProjMove} {H K : ℕ} (inj : Set.InjOn (Prod.fst : ProjMove → Fin 45) W)
    (total : 224 + 240 * H + 2160 * K + (∑ i ∈ W, (projBase i + projExtras T q i)) ≤
      W.card * 3600)
    (reg : ∃ cost : ProjMove → ℕ, (∀ i ∈ W,
      (∑ c ∈ univ.filter (fun c => c ≠ E 0 ∧ c ≠ E 1 ∧ c ≠ E 2),
        F.projFailures z (projErase M a) ix i c) ≤ 144 * cost i) ∧
      (∑ i ∈ W, cost i) ≤ (∑ i ∈ W, projBase i) + 240 * H + 2160 * K)
    (exc : ∀ i ∈ W, ∀ j, F.projFailures z (projErase M a) ix i (E j) ≤
      144 * projExtra T q i j) : F.ManySeven z 1008 := by
  obtain ⟨cost,regular,sum⟩ := reg
  refine F.projection_1008 h.teams (seed.mem 0) (seed.mem 1) (seed.mem 2)
    ix W (fun i => chargeLayout i.1) Prod.snd (fun i => cost i + projExtras T q i) ?_ ?_ ?_
  · intro i hi j hj eq
    exact inj hi hj (chargePairs_injective eq)
  · intro i hi
    refine (lost_by_colour (F := F) (z := z) (projErase M a) ix i).trans
      ((separate_costs E _).trans ?_)
    rw [Nat.mul_add, projExtras, Nat.mul_add, Nat.mul_add]
    exact Nat.add_le_add (regular i hi)
      (Nat.add_le_add (Nat.add_le_add (exc i hi 0) (exc i hi 1)) (exc i hi 2))
  rw [sum_add_distrib] at total ⊢
  omega

end WildFour.Factorization

/-!
# Normalizing a labelled home matching

Each of the 45 choices of two disjoint pairs supports sixteen orders.
One may swap the pairs, swap either pair's members, and swap the last
two labels. These 720 orders are distinct, so every labelling occurs.
-/

namespace WildFour.Factorization
open Finset

private abbrev Changes := Bool × Bool × Bool × Bool

private def changeOrder (t : Changes) : Fin 6 → Fin 6 :=
  let a : Fin 6 := if t.2.1 then 1 else 0
  let b : Fin 6 := if t.2.1 then 0 else 1
  let c : Fin 6 := if t.2.2.1 then 3 else 2
  let d : Fin 6 := if t.2.2.1 then 2 else 3
  let e : Fin 6 := if t.2.2.2 then 5 else 4
  let f : Fin 6 := if t.2.2.2 then 4 else 5
  if t.1 then ![c,d,a,b,e,f] else ![a,b,c,d,e,f]

private theorem order_inj : Function.Injective changeOrder := by decide

private def pairsOf (σ : Fin 6 → Fin 6) : Finset (Finset (Fin 6)) :=
  {{σ 0,σ 1},{σ 2,σ 3}}

private theorem keep_pairs (σ : Fin 6 → Fin 6) (t : Changes) :
    pairsOf (σ ∘ changeOrder t) = pairsOf σ := by
  rcases t with ⟨u,v,w,o⟩
  cases u <;> cases v <;> cases w <;> simp [pairsOf, changeOrder, pair_comm]

private theorem listed_pairs (j : Fin 45) :
    pairsOf (chargeRows j) = projectionPairs (chargeLayout j) := by
  have h : (univ : Finset (Fin 2)) = {0,1} := by decide
  rw [projectionPairs, h, image_insert, image_singleton]
  rfl

private theorem orders_cover (σ : Equiv.Perm (Fin 6)) :
    ∃ j : Fin 45, ∃ t : Changes, (σ : Fin 6 → Fin 6) = chargeRows j ∘ changeOrder t := by
  have one (j : Fin 45) : Function.Bijective (chargeRows j) := by revert j; decide
  have two (t : Changes) : Function.Bijective (changeOrder t) := by revert t; decide
  let order (x : Fin 45 × Changes) : Equiv.Perm (Fin 6) :=
    Equiv.ofBijective (chargeRows x.1 ∘ changeOrder x.2) ((one x.1).comp (two x.2))
  have inj : Function.Injective order := by
    rintro ⟨i,t⟩ ⟨j,u⟩ same
    have eq : chargeRows i ∘ changeOrder t = chargeRows j ∘ changeOrder u :=
      congrArg (fun e : Equiv.Perm (Fin 6) => (e : Fin 6 → Fin 6)) same
    have ij : i = j := by
      apply chargePairs_injective
      change projectionPairs (chargeLayout i) = projectionPairs (chargeLayout j)
      rw [← listed_pairs, ← listed_pairs, ← keep_pairs (chargeRows i) t, eq, keep_pairs]
    subst j
    exact Prod.ext rfl (order_inj (funext fun x => (one i).1 (congrFun eq x)))
  have size : Fintype.card (Fin 45 × Changes) = Fintype.card (Equiv.Perm (Fin 6)) := by
    unfold Changes
    simp [Fintype.card_perm, Fintype.card_prod]
    decide
  obtain ⟨⟨j,t⟩,eq⟩ := ((Fintype.bijective_iff_injective_and_card order).mpr ⟨inj,size⟩).2 σ
  exact ⟨j,t,congrArg (fun e : Equiv.Perm (Fin 6) => (e : Fin 6 → Fin 6)) eq.symm⟩

private theorem single_positions (j : Fin 45) (t : Changes) :
    (chargeRows j ∘ changeOrder t) 4 = chargeD j t.2.2.2 ∧
    (chargeRows j ∘ changeOrder t) 5 = chargeE j t.2.2.2 := by
  rcases t with ⟨u,v,w,o⟩
  cases u <;> exact ⟨rfl,rfl⟩

theorem charge_normal_form (σ : Equiv.Perm (Fin 6)) :
    ∃ j : Fin 45, ∃ o : Bool,
      ({{σ 0,σ 1},{σ 2,σ 3}} : Finset (Finset (Fin 6))) = projectionPairs (chargeLayout j) ∧
      σ 4 = chargeD j o ∧ σ 5 = chargeE j o := by
  obtain ⟨j,t,eq⟩ := orders_cover σ
  refine ⟨j,t.2.2.2,?_,?_⟩
  · change pairsOf σ = _
    rw [eq,keep_pairs,listed_pairs]
  rw [eq]
  exact single_positions j t

private def twoWords (σ : Fin 6 → Fin 6) : List (ℕ × ℕ × ℕ) :=
  [(2^(σ 0).val + 2^(σ 1).val,0,0),(2^(σ 2).val + 2^(σ 3).val,0,0)]

private theorem keep_words (σ : Fin 6 → Fin 6) (t : Changes) :
    (twoWords (σ ∘ changeOrder t)).Perm (twoWords σ) := by
  rcases t with ⟨u,v,w,o⟩
  cases u <;> cases v <;> cases w <;>
    simp [twoWords, changeOrder, Nat.add_comm] <;> exact List.Perm.swap _ _ _

theorem charge_normal_words (σ : Equiv.Perm (Fin 6)) (v : Fin 2) :
    ∃ j : Fin 45, ∃ o : Bool, σ 4 = chargeD j o ∧ σ 5 = chargeE j o ∧
      ([(2^(σ 0).val + 2^(σ 1).val,0,0), (2^(σ 2).val + 2^(σ 3).val,0,0),
         (2^(σ 4).val,0,0)] ++ List.replicate (5+v.val) (0,1,1) : List (ℕ × ℕ × ℕ)).Perm
        (chargeHomeWordsAt j o v) := by
  obtain ⟨j,t,eq⟩ := orders_cover σ
  obtain ⟨d,e⟩ := single_positions j t
  refine ⟨j,t.2.2.2,?_,?_,?_⟩
  · rw [eq,d]
  · rw [eq,e]
  rw [eq,d]
  exact (keep_words (chargeRows j) t).append_right
    ((2^(chargeD j t.2.2.2).val,0,0) :: List.replicate (5+v.val) (0,1,1))

end WildFour.Factorization
