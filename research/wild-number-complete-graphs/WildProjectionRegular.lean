import WildThreeBudget
import WildProjectionSides
import Mathlib.Tactic.FinCases

namespace WildFour.Factorization
open Finset ThreeProfile
variable {V C : Type*} [DecidableEq V]
variable {F : Factorization V C} {z a b d : V} {A B D : Finset V} {c : C}

private theorem ends_none {X Y : Finset V} {x : V} (hxy : Disjoint X Y)
    (mate : ∀ y ∈ X, F.mate c y ∈ Y) :
    (F.ends (X.erase x) c).card = 0 := by
  refine card_eq_zero.mpr (eq_empty_of_forall_notMem ?_)
  intro y hy
  obtain ⟨hx, hm⟩ := mem_filter.mp hy
  exact disjoint_left.mp hxy (mem_of_mem_erase hm) (mate y (mem_of_mem_erase hx))

private theorem cross_none {X Y Z : Finset V} {x y : V} (hxz : Disjoint X Z)
    (mate : ∀ w ∈ Y, F.mate c w ∈ Z) :
    (F.between (X.erase x) (Y.erase y) c).card = 0 := by
  rw [F.between_symm]
  refine card_eq_zero.mpr (eq_empty_of_forall_notMem ?_)
  intro w hw
  obtain ⟨hy, hm⟩ := mem_filter.mp hw
  exact disjoint_left.mp hxz (mem_of_mem_erase hm) (mate w (mem_of_mem_erase hy))

section
variable [DecidableEq C]

theorem regularHome_profile (t : ThreeTeams z A B D) (ha : a ∈ A) (hb : b ∈ B) (hd : d ∈ D)
    (home : F.RegularHome z A B D c) (ma : F.mate c z ∈ A) (cle : F.CleanThree z a b d) :
    let u := F.rootWeight z a b d c
    let v := F.edgeWeight a b d c
    u + v ≤ 1 ∧
    F.ProfileMatches z (A.erase a) (B.erase b) (D.erase d) c (regA u v) := by
  have nz {x : V} {X : Finset V} (hx : x ∈ X) (hz : z ∉ X) : z ≠ x :=
    fun e => hz (e.symm ▸ hx)
  have ma0 : F.mate c z ∉ B := disjoint_left.mp t.ab ma
  have ma1 : F.mate c z ∉ D := disjoint_left.mp t.ad ma
  have zb : F.colour z b ≠ c :=
    fun h => ma0 (((F.edge c _ _ (nz hb t.rootB)).mp h).symm ▸ hb)
  have zd : F.colour z d ≠ c :=
    fun h => ma1 (((F.edge c _ _ (nz hd t.rootD)).mp h).symm ▸ hd)
  have ab : F.colour a b ≠ c := by
    rw [ne_eq, F.symm, F.edge c b a (fun e => disjoint_left.mp t.ab ha (e ▸ hb))]
    exact fun h => disjoint_left.mp t.ad ha (h ▸ home.2.1 b hb)
  have ad : F.colour a d ≠ c := by
    rw [ne_eq, F.symm, F.edge c d a (fun e => disjoint_left.mp t.ad ha (e ▸ hd))]
    exact fun h => disjoint_left.mp t.ab ha (h ▸ home.2.2 d hd)
  have internal : F.ends A c = A.erase (F.mate c z) := by
    ext x
    rw [ends, mem_filter, mem_erase]
    refine ⟨fun h => ⟨?_, h.1⟩, fun h => ⟨h.2, ?_⟩⟩
    · intro eq
      exact t.rootA (by simpa only [eq, F.invol] using h.2)
    · refine (mem_insert.mp (home.1 x (mem_insert_of_mem h.2))).resolve_left ?_
      intro eq
      exact h.1 (F.mate_inj c (eq.trans (F.invol c z).symm))
  have aa := F.ends_erase ha c
  rw [internal, card_erase_of_mem ma, t.sizeA] at aa
  have cross : F.between B D c = B :=
    filter_eq_self.mpr (fun x hx => home.2.1 x hx)
  have bd := F.between_erase hb hd c
  rw [cross, t.sizeB, ite_eq_left (home.2.1 _ hb), ite_eq_left (home.2.2 _ hd)] at bd
  have hv : F.colour b d = c ↔ F.mate c b = d :=
    F.edge _ _ _ (fun e => disjoint_left.mp t.bd hb (e.symm ▸ hd))
  have hu : F.colour z a = c ↔ F.mate c z = a := F.edge _ _ _ (nz ha t.rootA)
  have he : F.mate c a ∈ A ↔ F.mate c z ≠ a := by
    have heq : a ∈ F.ends A c ↔ F.mate c a ∈ A := by
      rw [ends, mem_filter, and_iff_right ha]
    rw [← heq, internal, mem_erase, and_iff_left ha, ne_comm]
  simp only [rootWeight, edgeWeight, threeHit, ite_eq_right zb, ite_eq_right zd, ite_eq_right ab, ite_eq_right ad,
    add_zero, zero_add, hu, hv]
  constructor
  · split <;> split <;> try omega
    next x y => exact False.elim (cle.1 ((hu.mpr x).trans (hv.mpr y).symm))
  refine ⟨?_, ends_none t.bd home.2.1, ends_none t.bd.symm home.2.2,
    cross_none t.ad home.2.1, cross_none t.ab home.2.2, ?_, ?_, ?_, ?_⟩
  · simp only [regA]
    by_cases eq : F.mate c z = a <;> simp [he, eq] at aa ⊢ <;> omega
  · simp only [regA]
    omega
  · simp only [regA, mem_erase, ma, and_true]
    by_cases eq : F.mate c z = a <;> simp [eq]
  · simp [regA, ma0]
  · simp [regA, ma1]


end

/-- Residual atoms of one specified team-count type. -/
def regularAtoms (z : V) (A B D : Finset V) (c : C) (t : ℕ × ℕ × ℕ) : Finset (Finset V) :=
  (F.residual z c (A ∪ B ∪ D)).filter (fun P => threeSizes A B D P = t)

theorem regularAtoms_card {L : ThreeProfile}
    (ab : Disjoint A B) (ad : Disjoint A D) (bd : Disjoint B D)
    (hz : z ∉ A ∪ B ∪ D) (h : F.ProfileMatches z A B D c L) (t : ℕ × ℕ × ℕ) :
    (F.regularAtoms z A B D c t).card = (L.words : Multiset (ℕ × ℕ × ℕ)).count t := by
  rw [← F.residual_words ab ad bd hz h, Multiset.count_map]
  simp only [regularAtoms, Finset.card, filter_val]
  congr 1
  exact Multiset.filter_congr (fun _ _ => eq_comm)

theorem regularHome_support {u v : ℕ}
    (ab : Disjoint A B) (ad : Disjoint A D) (bd : Disjoint B D)
    (hz : z ∉ A ∪ B ∪ D) (h : F.ProfileMatches z A B D c (regA u v))
    {P : Finset V} (hP : P ∈ F.residual z c (A ∪ B ∪ D)) :
    threeSizes A B D P = (2,0,0) ∨ threeSizes A B D P = (0,1,1) ∨
      threeSizes A B D P = (1,0,0) := by
  have mem : threeSizes A B D P ∈
      (F.residual z c (A ∪ B ∪ D)).val.map (threeSizes A B D) :=
    Multiset.mem_map.mpr ⟨P,hP,rfl⟩
  rw [F.residual_words ab ad bd hz h] at mem
  simp only [regA, ThreeProfile.words, List.replicate_zero, List.append_nil,
    Multiset.mem_coe, List.mem_append, List.mem_replicate] at mem
  rcases mem with (h | h) | h
  · exact .inl h.2
  · exact .inr (.inl h.2)
  · exact .inr (.inr h.2)

theorem regularHome_atoms {u v : ℕ}
    (ab : Disjoint A B) (ad : Disjoint A D) (bd : Disjoint B D)
    (hz : z ∉ A ∪ B ∪ D) (h : F.ProfileMatches z A B D c (regA u v)) :
    F.residual z c (A ∪ B ∪ D) =
      F.regularAtoms z A B D c (2,0,0) ∪ F.regularAtoms z A B D c (0,1,1) ∪
        F.regularAtoms z A B D c (1,0,0) := by
  ext P
  simp only [regularAtoms, mem_union, mem_filter]
  constructor
  · intro hP
    rcases regularHome_support ab ad bd hz h hP with ha | hb | hd
    · exact .inl (.inl ⟨hP,ha⟩)
    · exact .inl (.inr ⟨hP,hb⟩)
    · exact .inr ⟨hP,hd⟩
  · rintro ((h | h) | h) <;> exact h.1

theorem regularAtoms_disjoint {r s : ℕ × ℕ × ℕ} (hrs : r ≠ s) :
    Disjoint (F.regularAtoms z A B D c r) (F.regularAtoms z A B D c s) := by
  apply disjoint_left.mpr
  intro P hP hQ
  exact hrs ((mem_filter.mp hP).2.symm.trans (mem_filter.mp hQ).2)

theorem regularHome_atom_counts {u v : ℕ}
    (ab : Disjoint A B) (ad : Disjoint A D) (bd : Disjoint B D)
    (hz : z ∉ A ∪ B ∪ D) (h : F.ProfileMatches z A B D c (regA u v)) :
    (F.regularAtoms z A B D c (2,0,0)).card = 2+u ∧
    (F.regularAtoms z A B D c (0,1,1)).card = 5+v ∧
    (F.regularAtoms z A B D c (1,0,0)).card = 1-u := by
  simp only [F.regularAtoms_card ab ad bd hz h, regA, ThreeProfile.words,
    ← Multiset.coe_add, Multiset.count_add, Multiset.coe_replicate,
    Multiset.count_replicate]
  simp

/-- The A part of each atom retains its actual positional mask. -/
noncomputable def regularMasks (z : V) (A B D : Finset V) (c : C)
    (y : V → ℕ) (t : ℕ × ℕ × ℕ) : List ℕ :=
  ((F.regularAtoms z A B D c t).val.map (fun P => ∑ x ∈ P, y x)).toList

theorem regularMasks_length (y : V → ℕ) (t : ℕ × ℕ × ℕ) :
    (F.regularMasks z A B D c y t).length = (F.regularAtoms z A B D c t).card := by
  simp [regularMasks]

theorem regularAtoms_projected (y : V → ℕ) (t : ℕ × ℕ × ℕ) :
    (F.regularAtoms z A B D c t).val.map (projectedSize y B D) =
      ((F.regularMasks z A B D c y t).map (fun m => (m,t.2.1,t.2.2)) :
        Multiset (ℕ × ℕ × ℕ)) := by
  simp only [regularMasks, ← Multiset.map_coe, Multiset.coe_toList, Multiset.map_map]
  apply Multiset.map_congr rfl
  intro P hP
  have ht := (mem_filter.mp hP).2
  exact Prod.ext rfl (show ((P ∩ B).card, (P ∩ D).card) = t.2 from congrArg Prod.snd ht)

theorem regularAtoms_zero_projected (y : V → ℕ) (outside : ∀ x, x ∉ A → y x = 0)
    (q r : ℕ) :
    (F.regularAtoms z A B D c (0,q,r)).val.map (projectedSize y B D) =
      Multiset.replicate (F.regularAtoms z A B D c (0,q,r)).card (0,q,r) := by
  have eq : (F.regularAtoms z A B D c (0,q,r)).val.map (projectedSize y B D) =
      (F.regularAtoms z A B D c (0,q,r)).val.map (fun _ => (0,q,r)) := by
    apply Multiset.map_congr rfl
    intro P hP
    have ht := (mem_filter.mp hP).2
    have empty : P ∩ A = ∅ := card_eq_zero.mp (congrArg Prod.fst ht)
    have zero : ∑ x ∈ P, y x = 0 := by
      apply sum_eq_zero
      intro x hx
      apply outside x
      intro ha
      have hit : x ∈ P ∩ A := mem_inter.mpr ⟨hx,ha⟩
      rw [empty] at hit
      exact (Finset.notMem_empty x) hit
    exact Prod.ext zero (show ((P ∩ B).card, (P ∩ D).card) = (q,r) from congrArg Prod.snd ht)
  rw [eq]
  change Multiset.map (Function.const _ (0,q,r)) _ = _
  rw [Multiset.map_const]
  rfl

/-- Exact regular-home projected words, before choosing names for the two
internal pairs and the unmatched point. The lists retain the actual labels. -/
theorem regularHome_projected {u v : ℕ}
    (ab : Disjoint A B) (ad : Disjoint A D) (bd : Disjoint B D)
    (hz : z ∉ A ∪ B ∪ D) (h : F.ProfileMatches z A B D c (regA u v))
    (y : V → ℕ) (outside : ∀ x, x ∉ A → y x = 0) :
    (F.residual z c (A ∪ B ∪ D)).val.map (projectedSize y B D) =
      ((F.regularMasks z A B D c y (2,0,0)).map (fun m => (m,0,0)) ++
        List.replicate (5+v) (0,1,1) ++
        (F.regularMasks z A B D c y (1,0,0)).map (fun m => (m,0,0)) :
          List (ℕ × ℕ × ℕ)) := by
  have ab' : Disjoint (F.regularAtoms z A B D c (2,0,0))
      (F.regularAtoms z A B D c (0,1,1)) := regularAtoms_disjoint (by decide)
  have ac' : Disjoint (F.regularAtoms z A B D c (2,0,0))
      (F.regularAtoms z A B D c (1,0,0)) := regularAtoms_disjoint (by decide)
  have bc' : Disjoint (F.regularAtoms z A B D c (0,1,1))
      (F.regularAtoms z A B D c (1,0,0)) := regularAtoms_disjoint (by decide)
  have vu (X Y : Finset (Finset V)) (hXY : Disjoint X Y) :
      (X ∪ Y).val = X.val + Y.val := by
    exact congrArg Finset.val (disjUnion_eq_union X Y hXY).symm
  rw [regularHome_atoms ab ad bd hz h, vu _ _ (disjoint_union_left.mpr ⟨ac',bc'⟩),
    vu _ _ ab', Multiset.map_add, Multiset.map_add,
    regularAtoms_projected y (2,0,0), regularAtoms_projected y (1,0,0),
    regularAtoms_zero_projected y outside, (regularHome_atom_counts ab ad bd hz h).2.1]
  simp only [← Multiset.coe_add, Multiset.coe_replicate]

/-- An atom with no B or D points lies entirely in A. -/
theorem regularAtoms_home_subset {n : ℕ} {P : Finset V}
    (hP : P ∈ F.regularAtoms z A B D c (n,0,0)) : P ⊆ A := by
  have hsize := (mem_filter.mp hP).2
  have hb : P ∩ B = ∅ := card_eq_zero.mp (congrArg (fun t => t.2.1) hsize)
  have hd : P ∩ D = ∅ := card_eq_zero.mp (congrArg (fun t => t.2.2) hsize)
  intro x hx
  have hu := F.residual_subset (mem_filter.mp hP).1 hx
  rcases mem_union.mp hu with h | h
  · rcases mem_union.mp h with ha | h
    · exact ha
    · have hit := mem_inter.mpr ⟨hx,h⟩
      rw [hb] at hit
      exact False.elim (Finset.notMem_empty x hit)
  · have hit := mem_inter.mpr ⟨hx,h⟩
    rw [hd] at hit
    exact False.elim (Finset.notMem_empty x hit)

theorem regularAtoms_home_card {n : ℕ} {P : Finset V}
    (hP : P ∈ F.regularAtoms z A B D c (n,0,0)) : P.card = n := by
  have hsize := congrArg Prod.fst (mem_filter.mp hP).2
  change (P ∩ A).card = n at hsize
  rwa [inter_eq_left.mpr (regularAtoms_home_subset hP)] at hsize

/-- Each pair mask records two distinct actual first-team positions. -/
theorem regularMasks_pair (ix : ↥A ≃ Fin 6) {m : ℕ}
    (hm : m ∈ F.regularMasks z A B D c (projectionMask ix) (2,0,0)) :
    ∃ i j : Fin 6, i ≠ j ∧ m = 2^i.val + 2^j.val := by
  simp only [regularMasks, Multiset.mem_toList, Multiset.mem_map] at hm
  obtain ⟨P,hP,rfl⟩ := hm
  obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp (regularAtoms_home_card hP)
  have sub := regularAtoms_home_subset hP
  have hx : x ∈ A := sub (mem_insert_self _ _)
  have hy : y ∈ A := sub (mem_insert_of_mem (mem_singleton_self _))
  refine ⟨ix ⟨x,hx⟩,ix ⟨y,hy⟩,?_,?_⟩
  · intro heq
    exact hxy (congrArg Subtype.val (ix.injective heq))
  · rw [sum_pair hxy]
    simp only [projectionMask, dite_eq_left hx, dite_eq_left hy]

/-- A singleton mask records the actual unmatched first-team position. -/
theorem regularMasks_singleton (ix : ↥A ≃ Fin 6) {m : ℕ}
    (hm : m ∈ F.regularMasks z A B D c (projectionMask ix) (1,0,0)) :
    ∃ i : Fin 6, m = 2^i.val := by
  simp only [regularMasks, Multiset.mem_toList, Multiset.mem_map] at hm
  obtain ⟨P,hP,rfl⟩ := hm
  obtain ⟨x,rfl⟩ := card_eq_one.mp (regularAtoms_home_card hP)
  have hx : x ∈ A := regularAtoms_home_subset hP (mem_singleton_self _)
  exact ⟨ix ⟨x,hx⟩,by simp [projectionMask,hx]⟩

/-- The point paired to the root is the singleton residual atom. -/
theorem regularAtoms_root (ab : Disjoint A B) (ad : Disjoint A D)
    (ma : F.mate c z ∈ A) :
    {F.mate c z} ∈ F.regularAtoms z A B D c (1,0,0) := by
  have mem : F.mate c z ∈ A ∪ B ∪ D := mem_union_left _ (mem_union_left _ ma)
  have atom : F.threeAtom z c (F.mate c z) = {F.mate c z} := by
    simp [threeAtom,oddMate,F.invol]
  have hm : F.oddMate z c (F.mate c z) ∈ A ∪ B ∪ D := by
    simpa only [oddMate,F.invol,ite_true] using mem
  refine mem_filter.mpr ⟨?_,?_⟩
  · rw [← atom]
    exact F.residual_of_mem mem hm
  · simp [threeSizes,ma,disjoint_left.mp ab ma,disjoint_left.mp ad ma]

/-- A point paired to a removed non-root vertex occurs in no residual atom. -/
theorem residual_exposed {U : Finset V} (hz : z ∉ U) (ha : a ∉ U) (az : a ≠ z)
    {P : Finset V} (hP : P ∈ F.residual z c U) : F.mate c a ∉ P := by
  intro he
  have atom := F.residual_eq_atom hz hP he
  have amem : a ∈ F.threeAtom z c (F.mate c a) := by
    simp [threeAtom,oddMate,F.invol,az]
  exact ha (F.residual_subset hP (atom ▸ amem))

private theorem six_labels (x y w t p e : Fin 6) (h : [x,y,w,t,p,e].Nodup) :
    ∃ σ : Equiv.Perm (Fin 6), σ 0 = x ∧ σ 1 = y ∧ σ 2 = w ∧
      σ 3 = t ∧ σ 4 = p ∧ σ 5 = e := by
  let g : Fin 6 → Fin 6 := fun i =>
    if i = 0 then x else if i = 1 then y else if i = 2 then w else
      if i = 3 then t else if i = 4 then p else e
  have inj : Function.Injective g := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [g]
  refine ⟨Equiv.ofBijective g ⟨inj,Finite.surjective_of_injective inj⟩,?_⟩
  change g 0 = x ∧ g 1 = y ∧ g 2 = w ∧ g 3 = t ∧ g 4 = p ∧ g 5 = e
  simp [g]


/-- Name the actual two internal pairs, unmatched point and exposed point by
six distinct positions. No choice of internal regular matching is assumed. -/
theorem regularHome_active_permutation {v : ℕ}
    (ab : Disjoint A B) (ad : Disjoint A D) (bd : Disjoint B D)
    (hz : z ∉ A ∪ B ∪ D) (h : F.ProfileMatches z A B D c (regA 0 v))
    (ix : ↥A ≃ Fin 6) (ma : F.mate c z ∈ A) (e : V) (he : e ∈ A)
    (outside : ∀ P ∈ F.residual z c (A ∪ B ∪ D), e ∉ P) :
    ∃ σ : Equiv.Perm (Fin 6),
      σ 4 = ix ⟨F.mate c z,ma⟩ ∧ σ 5 = ix ⟨e,he⟩ ∧
      F.regularAtoms z A B D c (2,0,0) =
        {{(ix.symm (σ 0)).val,(ix.symm (σ 1)).val},
          {(ix.symm (σ 2)).val,(ix.symm (σ 3)).val}} := by
  have count := regularHome_atom_counts ab ad bd hz h
  obtain ⟨P,Q,hPQ,eqP⟩ := card_eq_two.mp (by simpa using count.1)
  have hp : P ∈ F.regularAtoms z A B D c (2,0,0) := by rw [eqP]; simp
  have hq : Q ∈ F.regularAtoms z A B D c (2,0,0) := by rw [eqP]; simp
  have hpR := (mem_filter.mp hp).1
  have hqR := (mem_filter.mp hq).1
  have disj : Disjoint P Q := (F.residual_disjoint hz (Subset.refl _)) hpR hqR hPQ
  have notroot (R : Finset V) (hR : R ∈ F.regularAtoms z A B D c (2,0,0)) :
      F.mate c z ∉ R := by
    intro hr
    have eq := F.residual_eq_atom hz (mem_filter.mp hR).1 hr
    have size := regularAtoms_home_card hR
    rw [← eq] at size
    simp [threeAtom,oddMate,F.invol] at size
  have np := notroot P hp
  have nq := notroot Q hq
  have ep := outside P hpR
  have eq := outside Q hqR
  have rootmem := regularAtoms_root ab ad ma
  have pe : F.mate c z ≠ e := by
    intro eq'
    have no := outside {F.mate c z} (mem_filter.mp rootmem).1
    apply no
    simp [eq']
  have subP := regularAtoms_home_subset hp
  have subQ := regularAtoms_home_subset hq
  obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp (regularAtoms_home_card hp)
  obtain ⟨w,t,hwt,rfl⟩ := card_eq_two.mp (regularAtoms_home_card hq)
  have hx : x ∈ A := subP (mem_insert_self _ _)
  have hy : y ∈ A := subP (mem_insert_of_mem (mem_singleton_self _))
  have hw : w ∈ A := subQ (mem_insert_self _ _)
  have ht : t ∈ A := subQ (mem_insert_of_mem (mem_singleton_self _))
  have points : [x,y,w,t,F.mate c z,e].Nodup := by
    simp only [disjoint_insert_left,disjoint_singleton_left,mem_insert,mem_singleton,not_or] at disj
    simp only [mem_insert,mem_singleton,not_or] at np nq ep eq
    simp_all
    exact ⟨⟨Ne.symm np.1,Ne.symm ep.1⟩,⟨Ne.symm np.2,Ne.symm ep.2⟩,
      ⟨Ne.symm nq.1,Ne.symm eq.1⟩,Ne.symm nq.2,Ne.symm eq.2⟩
  have labels : [ix ⟨x,hx⟩,ix ⟨y,hy⟩,ix ⟨w,hw⟩,ix ⟨t,ht⟩,
      ix ⟨F.mate c z,ma⟩,ix ⟨e,he⟩].Nodup := by simpa using points
  obtain ⟨σ,h0,h1,h2,h3,h4,h5⟩ := six_labels _ _ _ _ _ _ labels
  refine ⟨σ,h4,h5,?_⟩
  rw [h0,h1,h2,h3]
  simpa only [Equiv.symm_apply_apply] using eqP

/-- Explicit words for an active regular colour, with the last two labels
recording the unmatched and exposed first-team points. -/
theorem regularHome_active_words {v : ℕ}
    (ab : Disjoint A B) (ad : Disjoint A D) (bd : Disjoint B D)
    (hz : z ∉ A ∪ B ∪ D) (h : F.ProfileMatches z A B D c (regA 0 v))
    (ix : ↥A ≃ Fin 6) (ma : F.mate c z ∈ A) (e : V) (he : e ∈ A)
    (outside : ∀ P ∈ F.residual z c (A ∪ B ∪ D), e ∉ P) :
    ∃ σ : Equiv.Perm (Fin 6),
      σ 4 = ix ⟨F.mate c z,ma⟩ ∧ σ 5 = ix ⟨e,he⟩ ∧
      (F.residual z c (A ∪ B ∪ D)).val.map (projectedSize (projectionMask ix) B D) =
        ([(2^(σ 0).val+2^(σ 1).val,0,0),
          (2^(σ 2).val+2^(σ 3).val,0,0),(2^(σ 4).val,0,0)] ++
          List.replicate (5+v) (0,1,1) : List (ℕ × ℕ × ℕ)) := by
  obtain ⟨σ,h4,h5,pairs⟩ := regularHome_active_permutation ab ad bd hz h ix ma e he outside
  have count := regularHome_atom_counts ab ad bd hz h
  have single : F.regularAtoms z A B D c (1,0,0) = {{F.mate c z}} := by
    obtain ⟨P,hP⟩ := card_eq_one.mp (by simpa using count.2.2)
    have eq : {F.mate c z} = P := by simpa only [hP,mem_singleton] using regularAtoms_root ab ad ma
    rwa [← eq] at hP
  let x (i : Fin 6) : V := (ix.symm (σ i)).val
  have xm (i : Fin 6) : x i ∈ A := (ix.symm (σ i)).property
  have xin : Function.Injective x := by
    intro i j hij
    apply σ.injective
    apply ix.symm.injective
    exact Subtype.ext hij
  have label (i : Fin 6) : projectionMask ix (x i) = 2^(σ i).val := by
    simp only [projectionMask,dite_eq_left (xm i)]
    have eq : (⟨x i,xm i⟩ : ↥A) = ix.symm (σ i) := rfl
    rw [eq,Equiv.apply_symm_apply]
  have distinct : ({x 0,x 1} : Finset V) ≠ {x 2,x 3} := by
    intro eq
    have mem : x 0 ∈ ({x 2,x 3} : Finset V) := by rw [← eq]; simp
    rcases mem_insert.mp mem with h | h
    · have := xin h
      contradiction
    · have := xin (mem_singleton.mp h)
      contradiction
  have pairMask : (F.regularMasks z A B D c (projectionMask ix) (2,0,0) : Multiset ℕ) =
      {2^(σ 0).val+2^(σ 1).val} + {2^(σ 2).val+2^(σ 3).val} := by
    rw [regularMasks,Multiset.coe_toList,pairs]
    change Multiset.map (fun P => ∑ j ∈ P, projectionMask ix j)
      ({({x 0,x 1} : Finset V),{x 2,x 3}} : Finset (Finset V)).val = _
    rw [insert_val_of_notMem (by simpa only [mem_singleton] using distinct),singleton_val,
      Multiset.map_cons,Multiset.map_singleton,
      sum_pair (fun eq => by have := xin eq; contradiction),
      sum_pair (fun eq => by have := xin eq; contradiction),label,label,label,label]
    rfl
  have singleMask : (F.regularMasks z A B D c (projectionMask ix) (1,0,0) : Multiset ℕ) =
      {2^(σ 4).val} := by
    rw [regularMasks,Multiset.coe_toList,single,singleton_val,Multiset.map_singleton,sum_singleton]
    rw [h4]
    simp only [projectionMask,dite_eq_left ma]
  refine ⟨σ,h4,h5,?_⟩
  rw [regularHome_projected ab ad bd hz h (projectionMask ix)
    (fun x hx => by simp [projectionMask,hx])]
  have cons (a : ℕ × ℕ × ℕ) (s : Multiset (ℕ × ℕ × ℕ)) : a ::ₘ s = {a} + s := rfl
  simp only [← Multiset.coe_add,← Multiset.map_coe,pairMask,singleMask,
    Multiset.map_add,Multiset.map_singleton,Multiset.coe_replicate,
    ← Multiset.cons_coe,Multiset.coe_nil,cons,add_zero]
  ac_rfl

/-- An actual active regular home gives the canonical labelled word family.
The two exceptional labels are identified, so later sums over colours can
use the root and seed incidence bijections. -/
theorem regularHome_seed_words [DecidableEq C]
    (t : ThreeTeams z A B D) (ha : a ∈ A) (hb : b ∈ B) (hd : d ∈ D)
    (cle : F.CleanThree z a b d) (home : F.RegularHome z A B D c)
    (ma : F.mate c z ∈ A) (active : F.mate c z ≠ a)
    (ix : ↥(A.erase a) ≃ Fin 6) :
    ∃ v : Fin 2, ∃ σ : Equiv.Perm (Fin 6),
      v.val = F.edgeWeight a b d c ∧
      (ix.symm (σ 4)).val = F.mate c z ∧ (ix.symm (σ 5)).val = F.mate c a ∧
      (F.residual z c (A.erase a ∪ B.erase b ∪ D.erase d)).val.map
        (projectedSize (projectionMask ix) (B.erase b) (D.erase d)) =
        ([(2^(σ 0).val+2^(σ 1).val,0,0),
          (2^(σ 2).val+2^(σ 3).val,0,0),(2^(σ 4).val,0,0)] ++
          List.replicate (5+v.val) (0,1,1) : List (ℕ × ℕ × ℕ)) := by
  have za : z ≠ a := fun eq => t.rootA (eq.symm ▸ ha)
  have zb : z ≠ b := fun eq => t.rootB (eq.symm ▸ hb)
  have zd : z ≠ d := fun eq => t.rootD (eq.symm ▸ hd)
  have ca : F.colour z a ≠ c := fun eq => active ((F.edge c z a za).mp eq)
  have cb : F.colour z b ≠ c := by
    intro eq
    have hit := (F.edge c z b zb).mp eq
    exact disjoint_left.mp t.ab ma (hit.symm ▸ hb)
  have cd : F.colour z d ≠ c := by
    intro eq
    have hit := (F.edge c z d zd).mp eq
    exact disjoint_left.mp t.ad ma (hit.symm ▸ hd)
  have root : F.rootWeight z a b d c = 0 := by
    simp [rootWeight,threeHit,ca,cb,cd]
  obtain ⟨bound,profile⟩ := regularHome_profile t ha hb hd home ma cle
  rw [root] at bound profile
  simp only [zero_add] at bound
  let v : Fin 2 := ⟨F.edgeWeight a b d c,by omega⟩
  have mar : F.mate c z ∈ A.erase a := mem_erase.mpr ⟨active,ma⟩
  have noRoot : F.mate c a ≠ z := by
    intro eq
    exact active ((congrArg (F.mate c) eq).symm.trans (F.invol c a))
  have ea : F.mate c a ∈ A :=
    (mem_insert.mp (home.1 a (mem_insert_of_mem ha))).resolve_left noRoot
  have ear : F.mate c a ∈ A.erase a := mem_erase.mpr ⟨F.ne c a,ea⟩
  have abr := t.ab.mono (erase_subset a A) (erase_subset b B)
  have adr := t.ad.mono (erase_subset a A) (erase_subset d D)
  have bdr := t.bd.mono (erase_subset b B) (erase_subset d D)
  have hz : z ∉ A.erase a ∪ B.erase b ∪ D.erase d := by
    simp only [mem_union,not_or]
    exact ⟨⟨fun h => t.rootA (mem_of_mem_erase h),
      fun h => t.rootB (mem_of_mem_erase h)⟩,fun h => t.rootD (mem_of_mem_erase h)⟩
  have removed : a ∉ A.erase a ∪ B.erase b ∪ D.erase d := by
    simp [disjoint_left.mp t.ab ha,disjoint_left.mp t.ad ha]
  have exposed : ∀ P ∈ F.residual z c (A.erase a ∪ B.erase b ∪ D.erase d), F.mate c a ∉ P :=
    fun _ hp => residual_exposed hz removed (Ne.symm za) hp
  obtain ⟨σ,h4,h5,words⟩ := regularHome_active_words abr adr bdr hz profile ix mar
    (F.mate c a) ear exposed
  refine ⟨v,σ,rfl,?_,?_,words⟩
  · rw [h4,Equiv.symm_apply_apply]
  · rw [h5,Equiv.symm_apply_apply]

end WildFour.Factorization
