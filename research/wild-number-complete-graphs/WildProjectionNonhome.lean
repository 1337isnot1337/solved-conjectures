import WildProjectionPrice
import WildProjectionRegular
import Mathlib.Tactic.FinCases
import WildProjectionSides
import WildProjectionDefs

namespace WildFour.Factorization
open Finset ThreeProfile
open ProjPlacement

variable {V C : Type*} [DecidableEq V] {F : Factorization V C}
variable {z : V} {A B D : Finset V} {c : C}

/-- The labels of first-team endpoints whose partners remain in a given set. -/
def projectionCross (F : Factorization V C) (ix : ↥A ≃ Fin 6) (T : Finset V) (c : C) :
    Finset (Fin 6) := univ.filter fun k => F.mate c (projLabel ix k) ∈ T

theorem projectionCross_card (ix : ↥A ≃ Fin 6) (T : Finset V) :
    (F.projectionCross ix T c).card = (F.between A T c).card := by
  apply card_bij (fun k _ => projLabel ix k)
  · intro k hk
    exact mem_filter.mpr ⟨(ix.symm k).property,(mem_filter.mp hk).2⟩
  · intro i _ j _ eq
    exact ix.symm.injective (Subtype.ext eq)
  · intro x hx
    obtain ⟨ha,hm⟩ := mem_filter.mp hx
    refine ⟨ix ⟨x,ha⟩,?_,?_⟩
    · exact mem_filter.mpr ⟨mem_univ _,by simpa [projLabel] using hm⟩
    · simp [projLabel]

/-- A subset of six labels with size five or six omits at most one label. -/
theorem projectionCross_form {S : Finset (Fin 6)} {v : ℕ}
    (hv : v ≤ 1) (hc : S.card = 5+v) :
    ∃ e : Fin 6, S = if v = 0 then univ.erase e else univ := by
  by_cases vz : v = 0
  · have one : (univ \ S).card = 1 := by rw [card_sdiff_of_subset (subset_univ _),card_univ]; simp [hc,vz]
    obtain ⟨e,he⟩ := card_eq_one.mp one
    refine ⟨e,?_⟩
    rw [ite_eq_left vz]
    ext k
    have eq : k ∈ univ \ S ↔ k = e := by rw [he,mem_singleton]
    simpa using not_congr eq
  · have ve : v = 1 := by omega
    refine ⟨0,?_⟩
    rw [ite_eq_right vz]
    exact eq_of_subset_of_card_le (subset_univ _) (by simp [hc,ve])

theorem regularB_projected_words {u v : ℕ}
    (ab : Disjoint A B) (ad : Disjoint A D) (bd : Disjoint B D)
    (hz : z ∉ A ∪ B ∪ D) (h : F.ProfileMatches z A B D c (regB u v))
    (uv : u+v ≤ 1) (ix : ↥A ≃ Fin 6) :
    ∃ e : Fin 6,
      (F.residual z c (A ∪ B ∪ D)).val.map (projectedSize (projectionMask ix) B D) =
        ((crossMasks (if v = 0 then univ.erase e else univ) 0 1 ++
          List.replicate (2+u) (0,2,0) ++ List.replicate (1-u) (0,1,0) : List ProjAtom) : Multiset _) := by
  let S := F.projectionCross ix D c
  have card : S.card = 5+v := (projectionCross_card ix D).trans h.ad
  have words := F.projected_refine ab ad bd hz h ix (crossMasks S 0 1)
    (nodup_crossMasks _ _ _)
    (by simpa only [length_crossMasks,regB,zero_add,add_zero] using card)
    (by
      intro w hw
      obtain ⟨k,hk,rfl⟩ := (mem_crossMasks S 0 1 w).mp hw
      have hm : F.mate c (projLabel ix k) ∈ D := (mem_filter.mp hk).2
      obtain ⟨P,hP,hA,eq⟩ := F.projected_pair ab ad hz ix k (mem_union_right _ hm) rfl
      refine ⟨P,hP,hA,?_⟩
      have na : F.mate c (projLabel ix k) ∉ A := fun ha => disjoint_left.mp ad ha hm
      have nb : F.mate c (projLabel ix k) ∉ B := fun hb => disjoint_left.mp bd hb hm
      simpa only [projectionMask_outside ix na,add_zero,ite_eq_right nb,ite_eq_left hm] using eq)
  obtain ⟨e,he⟩ := projectionCross_form (by omega : v ≤ 1) card
  refine ⟨e,?_⟩
  simpa only [regB,List.replicate_zero,List.append_nil,he] using words

theorem regularD_projected_words {u v : ℕ}
    (ab : Disjoint A B) (ad : Disjoint A D) (bd : Disjoint B D)
    (hz : z ∉ A ∪ B ∪ D) (h : F.ProfileMatches z A B D c (regD u v))
    (uv : u+v ≤ 1) (ix : ↥A ≃ Fin 6) :
    ∃ e : Fin 6,
      (F.residual z c (A ∪ B ∪ D)).val.map (projectedSize (projectionMask ix) B D) =
        ((crossMasks (if v = 0 then univ.erase e else univ) 1 0 ++
          List.replicate (2+u) (0,0,2) ++ List.replicate (1-u) (0,0,1) : List ProjAtom) : Multiset _) := by
  let S := F.projectionCross ix B c
  have card : S.card = 5+v := (projectionCross_card ix B).trans h.ab
  have words := F.projected_refine ab ad bd hz h ix (crossMasks S 1 0)
    (nodup_crossMasks _ _ _)
    (by simpa only [length_crossMasks,regD,zero_add,add_zero] using card)
    (by
      intro w hw
      obtain ⟨k,hk,rfl⟩ := (mem_crossMasks S 1 0 w).mp hw
      have hm : F.mate c (projLabel ix k) ∈ B := (mem_filter.mp hk).2
      obtain ⟨P,hP,hA,eq⟩ := F.projected_pair ab ad hz ix k (mem_union_left _ (mem_union_right _ hm)) rfl
      refine ⟨P,hP,hA,?_⟩
      have na : F.mate c (projLabel ix k) ∉ A := fun ha => disjoint_left.mp ab ha hm
      have nd : F.mate c (projLabel ix k) ∉ D := disjoint_left.mp bd hm
      simpa only [projectionMask_outside ix na,add_zero,ite_eq_left hm,ite_eq_right nd] using eq)
  obtain ⟨e,he⟩ := projectionCross_form (by omega : v ≤ 1) card
  refine ⟨e,?_⟩
  simpa only [regD,List.replicate_zero,List.append_nil,he] using words

end WildFour.Factorization

namespace WildFour.Factorization
open Finset ThreeProfile ProjPlacement

private theorem nonhomeWordsB (e : Fin 6) (t : Fin 3) :
    crossMasks (if (if t = 2 then 1 else 0 : ℕ) = 0 then univ.erase e else univ) 0 1 ++
      List.replicate (2+(if t = 1 then 1 else 0 : ℕ)) (0,2,0) ++
      List.replicate (1-(if t = 1 then 1 else 0 : ℕ)) (0,1,0) = chargeNonhomeWords e t false := by
  revert e t
  decide

private theorem nonhomeWordsD (e : Fin 6) (t : Fin 3) :
    crossMasks (if (if t = 2 then 1 else 0 : ℕ) = 0 then univ.erase e else univ) 1 0 ++
      List.replicate (2+(if t = 1 then 1 else 0 : ℕ)) (0,0,2) ++
      List.replicate (1-(if t = 1 then 1 else 0 : ℕ)) (0,0,1) = chargeNonhomeWords e t true := by
  revert e t
  decide

variable {V C : Type*} [DecidableEq V] {F : Factorization V C}
variable {z : V} {A B D : Finset V} {c : C}

theorem regularB_chargeWords (t : Fin 3)
    (ab : Disjoint A B) (ad : Disjoint A D) (bd : Disjoint B D)
    (hz : z ∉ A ∪ B ∪ D)
    (h : F.ProfileMatches z A B D c (regB (if t = 1 then 1 else 0) (if t = 2 then 1 else 0)))
    (ix : ↥A ≃ Fin 6) :
    ∃ e : Fin 6, (F.residual z c (A ∪ B ∪ D)).val.map
      (projectedSize (projectionMask ix) B D) = (chargeNonhomeWords e t false : Multiset _) := by
  obtain ⟨e,he⟩ := regularB_projected_words ab ad bd hz h
    (by fin_cases t <;> decide) ix
  exact ⟨e,he.trans (congrArg (fun w : List ProjAtom => (w : Multiset ProjAtom)) (nonhomeWordsB e t))⟩

theorem regularD_chargeWords (t : Fin 3)
    (ab : Disjoint A B) (ad : Disjoint A D) (bd : Disjoint B D)
    (hz : z ∉ A ∪ B ∪ D)
    (h : F.ProfileMatches z A B D c (regD (if t = 1 then 1 else 0) (if t = 2 then 1 else 0)))
    (ix : ↥A ≃ Fin 6) :
    ∃ e : Fin 6, (F.residual z c (A ∪ B ∪ D)).val.map
      (projectedSize (projectionMask ix) B D) = (chargeNonhomeWords e t true : Multiset _) := by
  obtain ⟨e,he⟩ := regularD_projected_words ab ad bd hz h
    (by fin_cases t <;> decide) ix
  exact ⟨e,he.trans (congrArg (fun w : List ProjAtom => (w : Multiset ProjAtom)) (nonhomeWordsD e t))⟩

end WildFour.Factorization

namespace WildFour.Factorization
open Finset ThreeProfile

/-- The three allowable regular profiles have the three tabulated costs. -/
theorem projection_nonhome_index {u v : ℕ} (uv : u+v ≤ 1) :
    ∃ t : Fin 3, u = (if t = 1 then 1 else 0) ∧ v = (if t = 2 then 1 else 0) ∧
      chargeNonhomeCost t = 152*(1-u+v) := by
  by_cases hu : u = 0
  · by_cases hv : v = 0
    · exact ⟨0,by simp [hu],by simp [hv],by simp [chargeNonhomeCost,hu,hv]⟩
    · have hv' : v = 1 := by omega
      exact ⟨2,by simp [hu],by simp [hv'],by simp [chargeNonhomeCost,hu,hv']⟩
  · have hu' : u = 1 := by omega
    have hv : v = 0 := by omega
    exact ⟨1,by simp [hu'],by simp [hv],by simp [chargeNonhomeCost,hu',hv]⟩

variable {V C : Type*} [DecidableEq V] {F : Factorization V C}
variable {z : V} {A B D : Finset V} {c : C}

theorem regularB_paidWords {u v : ℕ}
    (ab : Disjoint A B) (ad : Disjoint A D) (bd : Disjoint B D)
    (hz : z ∉ A ∪ B ∪ D) (h : F.ProfileMatches z A B D c (regB u v))
    (uv : u+v ≤ 1) (ix : ↥A ≃ Fin 6) :
    ∃ (e : Fin 6) (t : Fin 3),
      (F.residual z c (A ∪ B ∪ D)).val.map (projectedSize (projectionMask ix) B D) =
        (chargeNonhomeWords e t false : Multiset _) ∧ chargeNonhomeCost t = 152*(1-u+v) := by
  obtain ⟨t,hu,hv,cost⟩ := projection_nonhome_index uv
  have hp : F.ProfileMatches z A B D c
      (regB (if t = 1 then 1 else 0) (if t = 2 then 1 else 0)) := by rwa [← hu,← hv]
  obtain ⟨e,words⟩ := regularB_chargeWords t ab ad bd hz hp ix
  exact ⟨e,t,words,cost⟩

theorem regularD_paidWords {u v : ℕ}
    (ab : Disjoint A B) (ad : Disjoint A D) (bd : Disjoint B D)
    (hz : z ∉ A ∪ B ∪ D) (h : F.ProfileMatches z A B D c (regD u v))
    (uv : u+v ≤ 1) (ix : ↥A ≃ Fin 6) :
    ∃ (e : Fin 6) (t : Fin 3),
      (F.residual z c (A ∪ B ∪ D)).val.map (projectedSize (projectionMask ix) B D) =
        (chargeNonhomeWords e t true : Multiset _) ∧ chargeNonhomeCost t = 152*(1-u+v) := by
  obtain ⟨t,hu,hv,cost⟩ := projection_nonhome_index uv
  have hp : F.ProfileMatches z A B D c
      (regD (if t = 1 then 1 else 0) (if t = 2 then 1 else 0)) := by rwa [← hu,← hv]
  obtain ⟨e,words⟩ := regularD_chargeWords t ab ad bd hz hp ix
  exact ⟨e,t,words,cost⟩

end WildFour.Factorization

namespace WildFour.Factorization
open Finset ThreeProfile

variable {V C : Type*} [DecidableEq V] [DecidableEq C] {F : Factorization V C}
variable {z a b d : V} {A B D : Finset V} {c : C}

/-- Exact projected words and the invariant conditional cost for any
regular colour of either of the two other homes. -/
theorem regular_nonhome_paidWords (teams : ThreeTeams z A B D)
    (ha : a ∈ A) (hb : b ∈ B) (hd : d ∈ D) (clean : F.CleanThree z a b d)
    (reg : F.RegularThree z A B D c) (away : F.mate c z ∉ A)
    (ix : ↥(A.erase a) ≃ Fin 6) :
    ∃ (e : Fin 6) (t : Fin 3) (swap : Bool),
      (F.residual z c (A.erase a ∪ B.erase b ∪ D.erase d)).val.map
        (projectedSize (projectionMask ix) (B.erase b) (D.erase d)) =
          (chargeNonhomeWords e t swap : Multiset _) ∧
      chargeNonhomeCost t = 152*(1-F.rootWeight z a b d c+F.edgeWeight a b d c) := by
  have ab := teams.ab.mono (erase_subset a A) (erase_subset b B)
  have ad := teams.ad.mono (erase_subset a A) (erase_subset d D)
  have bd := teams.bd.mono (erase_subset b B) (erase_subset d D)
  have hz : z ∉ A.erase a ∪ B.erase b ∪ D.erase d := by
    simp only [mem_union,not_or]
    exact ⟨⟨fun h => teams.rootA (mem_of_mem_erase h),
      fun h => teams.rootB (mem_of_mem_erase h)⟩,fun h => teams.rootD (mem_of_mem_erase h)⟩
  have cycle {x y q : V} (h : F.CleanThree z x y q) : F.CleanThree z y q x := by
    unfold CleanThree
    rw [F.symm q x,F.symm y x]
    exact ⟨h.2.1,h.2.2,h.1⟩
  rcases teams.cases (F.mate c z) with root | home | home | home
  · exact False.elim (F.ne c z root)
  · exact False.elim (away home)
  · obtain ⟨uv,pro⟩ := regularHome_profile teams.rotate hb hd ha (reg.2.1 home) home (cycle clean)
    have ru : F.rootWeight z b d a c = F.rootWeight z a b d c := by unfold rootWeight; omega
    have ev : F.edgeWeight b d a c = F.edgeWeight a b d c := by
      unfold edgeWeight threeHit
      rw [F.symm d a,F.symm b a]
      omega
    have pro' : F.ProfileMatches z (A.erase a) (B.erase b) (D.erase d) c
        (regB (F.rootWeight z a b d c) (F.edgeWeight a b d c)) := by
      simpa only [regA,regB,ru,ev] using pro.back
    have uv' : F.rootWeight z a b d c + F.edgeWeight a b d c ≤ 1 := by rwa [ru,ev] at uv
    obtain ⟨e,t,words,cost⟩ := regularB_paidWords ab ad bd hz pro' uv' ix
    exact ⟨e,t,false,words,cost⟩
  · obtain ⟨uv,pro⟩ := regularHome_profile teams.rotate.rotate hd ha hb
      (reg.2.2 home) home (cycle (cycle clean))
    have ru : F.rootWeight z d a b c = F.rootWeight z a b d c := by unfold rootWeight; omega
    have ev : F.edgeWeight d a b c = F.edgeWeight a b d c := by
      unfold edgeWeight threeHit
      rw [F.symm d a,F.symm d b]
      omega
    have pro' : F.ProfileMatches z (A.erase a) (B.erase b) (D.erase d) c
        (regD (F.rootWeight z a b d c) (F.edgeWeight a b d c)) := by
      simpa only [regA,regD,ru,ev] using pro.back.back
    have uv' : F.rootWeight z a b d c + F.edgeWeight a b d c ≤ 1 := by rwa [ru,ev] at uv
    obtain ⟨e,t,words,cost⟩ := regularD_paidWords ab ad bd hz pro' uv' ix
    exact ⟨e,t,true,words,cost⟩

end WildFour.Factorization

namespace WildFour.Factorization
open Finset

variable {V C : Type*} [DecidableEq V] [Fintype C] [DecidableEq C]
variable (F : Factorization V C)

def projHomeColours (z : V) (A : Finset V) (e : C) : Finset C :=
  univ.filter (fun c => F.mate c z ∈ A ∧ c ≠ e)

def projNonhome (z : V) (M : Fin 3 → Finset V) (E : Fin 3 → C) : Finset C :=
  univ.filter (fun c => c ≠ E 0 ∧ c ≠ E 1 ∧ c ≠ E 2 ∧ F.mate c z ∉ M 0)

variable {F} {z : V} {M : Fin 3 → Finset V} {E : Fin 3 → C}
variable {a : Fin 3 → V} {s : ProjSigs}

theorem projHomeColours_card {A : Finset V} {e : C} (hz : z ∉ A)
    (size : A.card = 7) (he : F.mate e z ∈ A) :
    (F.projHomeColours z A e).card = 6 := by
  have img : (F.projHomeColours z A e).image (fun c => F.mate c z) =
      A.erase (F.mate e z) := by
    ext x
    constructor
    · intro hx
      obtain ⟨c,hc,rfl⟩ := mem_image.mp hx
      obtain ⟨_,ha,hc⟩ := mem_filter.mp hc
      exact mem_erase.mpr ⟨fun eq => hc (F.colour_mate_inj z eq),ha⟩
    · intro hx
      obtain ⟨hn,ha⟩ := mem_erase.mp hx
      have nz : z ≠ x := fun eq => hz (eq.symm ▸ ha)
      have mx : F.mate (F.colour z x) z = x := (F.edge _ _ _ nz).mp rfl
      refine mem_image.mpr ⟨F.colour z x, mem_filter.mpr ⟨mem_univ _,?_,?_⟩,mx⟩
      · exact mx.symm ▸ ha
      · exact fun eq => hn (by rw [← mx,eq])
  have eq := congrArg Finset.card img
  rw [card_image_iff.mpr (F.colour_mate_inj z).injOn, card_erase_of_mem he, size] at eq
  exact eq

theorem projHomeColours_iff (h : F.ThreeHomes z M E) (i : Fin 3) (c : C) :
    c ∈ F.projHomeColours z (M i) (E i) ↔
      F.mate c z ∈ M i ∧ ∀ j, c ≠ E j := by
  simp only [projHomeColours, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨hm,he⟩
    refine ⟨hm,fun j eq => ?_⟩
    have ji := (h.home_iff j i).mp (eq ▸ hm)
    exact he (ji ▸ eq)
  · exact fun ⟨hm,he⟩ => ⟨hm,he i⟩

theorem projNonhome_eq (h : F.ThreeHomes z M E) :
    F.projNonhome z M E = F.projHomeColours z (M 1) (E 1) ∪
      F.projHomeColours z (M 2) (E 2) := by
  ext c
  rw [mem_union, projHomeColours_iff h, projHomeColours_iff h]
  simp only [projNonhome, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨e0,e1,e2,ha⟩
    have he (j : Fin 3) : c ≠ E j := by fin_cases j <;> assumption
    rcases h.teams.cases (F.mate c z) with hz | hm | hm | hm
    · exact False.elim (F.ne c z hz)
    · exact False.elim (ha hm)
    · exact .inl ⟨hm,he⟩
    · exact .inr ⟨hm,he⟩
  · rintro (⟨hm,he⟩ | ⟨hm,he⟩)
    · exact ⟨he 0,he 1,he 2,disjoint_left.mp h.teams.ab.symm hm⟩
    · exact ⟨he 0,he 1,he 2,disjoint_left.mp h.teams.ad.symm hm⟩

theorem projNonhome_card (h : F.ThreeHomes z M E) :
    (F.projNonhome z M E).card = 12 := by
  have disj : Disjoint (F.projHomeColours z (M 1) (E 1))
      (F.projHomeColours z (M 2) (E 2)) := by
    apply disjoint_left.mpr
    intro c hc hd
    exact disjoint_left.mp h.teams.bd ((projHomeColours_iff h 1 c).mp hc).1
      ((projHomeColours_iff h 2 c).mp hd).1
  rw [projNonhome_eq h, card_union_of_disjoint disj,
    projHomeColours_card h.teams.rootB h.teams.sizeB (h.home 1),
    projHomeColours_card h.teams.rootD h.teams.sizeD (h.home 2)]

omit [Fintype C] [DecidableEq C] in
theorem ProjSeed.root_regular (seed : F.ProjSeed z M E a s) (h : F.ThreeHomes z M E)
    (i j : Fin 3) : F.colour z (a i) ≠ E j := by
  have nz : z ≠ a i := fun eq => h.root i (eq.symm ▸ seed.mem i)
  exact fun eq => seed.ordinary i j ((F.edge _ _ _ nz).mp eq)

omit [Fintype C] [DecidableEq C] in
theorem ProjSeed.edge_regular (seed : F.ProjSeed z M E a s) (h : F.ThreeHomes z M E)
    {i k : Fin 3} (ik : i ≠ k) (j : Fin 3) : F.colour (a i) (a k) ≠ E j := by
  have ne : a i ≠ a k := fun eq => ik (h.unique (eq ▸ seed.mem i) (seed.mem k))
  exact fun eq => seed.edges i k j ((F.edge _ _ _ ne).mp eq)

omit [Fintype C] [DecidableEq C] in
/-- A regular edge between two teams has its home in the third team. -/
theorem regular_cross_home {A B D : Finset V} {a b d : V} {c : C}
    (t : ThreeTeams z A B D) (_ha : a ∈ A) (hb : b ∈ B) (hd : d ∈ D)
    (reg : F.RegularThree z A B D c) (edge : F.colour b d = c) : F.mate c z ∈ A := by
  have bd : b ≠ d := fun eq => disjoint_left.mp t.bd hb (eq.symm ▸ hd)
  have mate : F.mate c b = d := (F.edge _ _ _ bd).mp edge
  rcases t.cases (F.mate c z) with hz | hm | hm | hm
  · exact False.elim (F.ne c z hz)
  · exact hm
  · have target := (reg.2.1 hm).1 b (mem_insert_of_mem hb)
    rw [mate] at target
    rcases mem_insert.mp target with dz | db
    · exact False.elim (t.rootD (dz ▸ hd))
    · exact False.elim (disjoint_left.mp t.bd db hd)
  · have target := (reg.2.2 hm).2.2 b hb
    rw [mate] at target
    exact False.elim (disjoint_left.mp t.ad target hd)

omit [Fintype C] in
/-- In one home only its own root edge and the opposite seed edge can hit. -/
theorem regularHome_weights {A B D : Finset V} {a b d : V} {c : C}
    (t : ThreeTeams z A B D) (ha : a ∈ A) (hb : b ∈ B) (hd : d ∈ D)
    (home : F.RegularHome z A B D c) (ma : F.mate c z ∈ A) :
    F.rootWeight z a b d c = F.threeHit z a c ∧
    F.edgeWeight a b d c = F.threeHit b d c := by
  have nz {x : V} {X : Finset V} (hx : x ∈ X) (hz : z ∉ X) : z ≠ x :=
    fun e => hz (e.symm ▸ hx)
  have zb : F.colour z b ≠ c := fun eq =>
    disjoint_left.mp t.ab ma (((F.edge c _ _ (nz hb t.rootB)).mp eq).symm ▸ hb)
  have zd : F.colour z d ≠ c := fun eq =>
    disjoint_left.mp t.ad ma (((F.edge c _ _ (nz hd t.rootD)).mp eq).symm ▸ hd)
  have ab : F.colour a b ≠ c := by
    rw [ne_eq, F.symm, F.edge c b a (fun e => disjoint_left.mp t.ab ha (e ▸ hb))]
    exact fun eq => disjoint_left.mp t.ad ha (eq ▸ home.2.1 b hb)
  have ad : F.colour a d ≠ c := by
    rw [ne_eq, F.symm, F.edge c d a (fun e => disjoint_left.mp t.ad ha (e ▸ hd))]
    exact fun eq => disjoint_left.mp t.ab ha (eq ▸ home.2.2 d hd)
  simp [rootWeight, edgeWeight, threeHit, zb, zd, ab, ad]


omit [Fintype C] [DecidableEq C] in
theorem ProjSeed.edge_homes (seed : F.ProjSeed z M E a s) (h : F.ThreeHomes z M E) :
    F.mate (F.colour (a 1) (a 2)) z ∈ M 0 ∧
    F.mate (F.colour (a 0) (a 2)) z ∈ M 1 ∧
    F.mate (F.colour (a 0) (a 1)) z ∈ M 2 := by
  have reg (i k : Fin 3) (ne : i ≠ k) := h.reg _
    (seed.edge_regular h ne 0) (seed.edge_regular h ne 1) (seed.edge_regular h ne 2)
  refine ⟨regular_cross_home h.teams (seed.mem 0) (seed.mem 1) (seed.mem 2)
    (reg 1 2 (by decide)) rfl, ?_, ?_⟩
  · exact regular_cross_home h.teams.rotate (seed.mem 1) (seed.mem 2) (seed.mem 0)
      (reg 0 2 (by decide)).rotate (F.symm _ _)
  · exact regular_cross_home h.teams.rotate.rotate (seed.mem 2) (seed.mem 0) (seed.mem 1)
      (reg 0 1 (by decide)).rotate.rotate rfl

theorem ProjSeed.root_mem_nonhome (seed : F.ProjSeed z M E a s)
    (h : F.ThreeHomes z M E) (i : Fin 3) :
    F.colour z (a i) ∈ F.projNonhome z M E ↔ i ≠ 0 := by
  have nz : z ≠ a i := fun eq => h.root i (eq.symm ▸ seed.mem i)
  have mate : F.mate (F.colour z (a i)) z = a i := (F.edge _ _ _ nz).mp rfl
  simp only [projNonhome, mem_filter, mem_univ, true_and, mate]
  exact ⟨fun hm eq => hm.2.2.2 (eq ▸ seed.mem i), fun ne =>
    ⟨seed.root_regular h i 0, seed.root_regular h i 1, seed.root_regular h i 2,
      fun hm => ne (h.unique (seed.mem i) hm)⟩⟩

omit [Fintype C] in
theorem ProjSeed.rootWeight_le_one (seed : F.ProjSeed z M E a s)
    (h : F.ThreeHomes z M E) (c : C) : F.rootWeight z (a 0) (a 1) (a 2) c ≤ 1 := by
  have nz (i : Fin 3) : z ≠ a i := fun eq => h.root i (eq.symm ▸ seed.mem i)
  have different (i j : Fin 3) (ne : i ≠ j) : F.colour z (a i) ≠ F.colour z (a j) := by
    intro eq
    have ae := F.colour_inj (nz i) (nz j) eq
    exact ne (h.unique (ae ▸ seed.mem i) (seed.mem j))
  have n01 := different 0 1 (by decide)
  have n02 := different 0 2 (by decide)
  have n12 := different 1 2 (by decide)
  simp only [rootWeight, threeHit]
  split_ifs <;> simp_all

theorem projNonhome_weight_sum (h : F.ThreeHomes z M E) (seed : F.ProjSeed z M E a s) :
    (∑ c ∈ F.projNonhome z M E,
      (1 - F.rootWeight z (a 0) (a 1) (a 2) c + F.edgeWeight (a 0) (a 1) (a 2) c)) = 12 := by
  let N := F.projNonhome z M E
  have hits (x y : V) : (∑ c ∈ N, F.threeHit x y c) =
      if F.colour x y ∈ N then 1 else 0 := by simp [threeHit]
  have root : (∑ c ∈ N, F.rootWeight z (a 0) (a 1) (a 2) c) = 2 := by
    simp only [rootWeight, sum_add_distrib, hits]
    simp [N, seed.root_mem_nonhome h]
  have homes := seed.edge_homes h
  have edge_mem (i j k : Fin 3) (ne : i ≠ j)
      (home : F.mate (F.colour (a i) (a j)) z ∈ M k) :
      F.colour (a i) (a j) ∈ N ↔ k ≠ 0 := by
    simp only [N, projNonhome, mem_filter, mem_univ, true_and]
    exact ⟨fun hn eq => hn.2.2.2 (eq ▸ home), fun hk =>
      ⟨seed.edge_regular h ne 0, seed.edge_regular h ne 1, seed.edge_regular h ne 2,
        fun hm => hk (h.unique home hm)⟩⟩
  have edge : (∑ c ∈ N, F.edgeWeight (a 0) (a 1) (a 2) c) = 2 := by
    simp only [edgeWeight, sum_add_distrib, hits]
    simp [edge_mem 0 1 2 (by decide) homes.2.2, edge_mem 0 2 1 (by decide) homes.2.1,
      edge_mem 1 2 0 (by decide) homes.1]
  have point (c : C) :
      (1 - F.rootWeight z (a 0) (a 1) (a 2) c + F.edgeWeight (a 0) (a 1) (a 2) c) +
      F.rootWeight z (a 0) (a 1) (a 2) c = 1 + F.edgeWeight (a 0) (a 1) (a 2) c := by
    have := seed.rootWeight_le_one h c
    omega
  have total := sum_congr (rfl : N = N) (fun c _ => point c)
  simp only [sum_add_distrib, root, edge, sum_const, nsmul_eq_mul, Nat.cast_id, mul_one] at total
  have size : N.card = 12 := projNonhome_card h
  change (∑ c ∈ N, (1 - F.rootWeight z (a 0) (a 1) (a 2) c +
    F.edgeWeight (a 0) (a 1) (a 2) c)) = 12
  rw [sum_add_distrib, edge]
  omega

omit [Fintype C] [DecidableEq C] in
/-- The opposite seed edge is the distinguished active colour of the first home. -/
theorem projDistinguished_active (h : F.ThreeHomes z M E) (seed : F.ProjSeed z M E a s) :
    F.mate (F.colour (a 1) (a 2)) z ∈ (M 0).erase (a 0) ∧
      F.colour (a 1) (a 2) ≠ E 0 := by
  refine ⟨mem_erase.mpr ⟨?_,(seed.edge_homes h).1⟩,
    seed.edge_regular h (by decide : (1 : Fin 3) ≠ 2) 0⟩
  intro eq
  have nz : z ≠ a 0 := fun eq => h.root 0 (eq.symm ▸ seed.mem 0)
  exact seed.clean.1 ((F.edge _ _ _ nz).mpr eq)

omit [Fintype C] in
theorem projActive_weights (h : F.ThreeHomes z M E) (seed : F.ProjSeed z M E a s)
    {c : C} (hm : F.mate c z ∈ (M 0).erase (a 0)) (he : c ≠ E 0) :
    F.rootWeight z (a 0) (a 1) (a 2) c = 0 ∧
    F.edgeWeight (a 0) (a 1) (a 2) c =
      if c = F.colour (a 1) (a 2) then 1 else 0 := by
  have regular (j : Fin 3) : c ≠ E j := by
    intro eq
    have ji := (h.home_iff j 0).mp (eq ▸ mem_of_mem_erase hm)
    exact he (ji ▸ eq)
  have reg := h.reg c (regular 0) (regular 1) (regular 2)
  have weights := regularHome_weights h.teams (seed.mem 0) (seed.mem 1) (seed.mem 2)
    (reg.1 (mem_of_mem_erase hm)) (mem_of_mem_erase hm)
  rw [weights.1, weights.2]
  have nz : z ≠ a 0 := fun eq => h.root 0 (eq.symm ▸ seed.mem 0)
  have off : F.colour z (a 0) ≠ c := fun eq =>
    (mem_erase.mp hm).1 ((F.edge _ _ _ nz).mp eq)
  simp [threeHit, off, eq_comm]

end WildFour.Factorization
