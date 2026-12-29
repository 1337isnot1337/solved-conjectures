import WildEighteen
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Fin

/-! # Three exceptional colours in three different homes -/

namespace WildFour.Factorization
open Finset

abbrev ProjProfiles := Fin 3 → ThreeProfile
abbrev ProjSig := Fin 3 → Fin 3
abbrev ProjSigs := Fin 3 → ProjSig
abbrev ProjAtom := ℕ × ℕ × ℕ

/-- Number of matching edges between the two indicated teams. -/
def ThreeProfile.edges (p : ThreeProfile) (i j : Fin 3) : ℕ :=
  if i = 0 then (if j = 0 then p.aa else if j = 1 then p.ab else p.ad)
  else if i = 1 then (if j = 0 then p.ab else if j = 1 then p.bb else p.bd)
  else (if j = 0 then p.ad else if j = 1 then p.bd else p.dd)

/-- Numbers of endpoints in team i paired to team t in colour j. -/
def projStubs (L : ProjProfiles) (i j t : Fin 3) : ℕ :=
  if i = t then 2 * (L j).edges i t else (L j).edges i t

def projLower (L : ProjProfiles) (i : Fin 3) (u : Fin 3 × Fin 3) : ℕ :=
  projStubs L i u.1 u.2 - (if i ≠ u.1 ∧ i ≠ u.2 then 1 else 0)

def projPossible (L : ProjProfiles) (i : Fin 3) (p : ProjSig) : Prop :=
  Function.Injective p ∧ ∀ j, 0 < projStubs L i j (p j)

def projAnchors (L : ProjProfiles) (u v : Fin 3 × Fin 3) : Prop :=
  0 < projLower L 0 u ∧ 0 < projLower L 1 v ∧
  (2 ≤ projLower L 0 u ∨ 2 ≤ projLower L 1 v ∨
    ∀ x y, projPossible L 0 x → projPossible L 1 y → x u.1 = u.2 → y v.1 = v.2 →
      ∀ j, x j = 1 → y j ≠ 0)

def projRemoved (s : ProjSigs) (c i j : Fin 3) : ℕ :=
  if i = j then (if s i c = j then 1 else 0)
  else (if s i c = j then 1 else 0) + (if s j c = i then 1 else 0)

def projDrop (L : ProjProfiles) (s : ProjSigs) (c : Fin 3) : ThreeProfile :=
  let p := L c
  let r := projRemoved s c
  ⟨p.aa-r 0 0,p.bb-r 1 1,p.dd-r 2 2,p.ab-r 0 1,p.ad-r 0 2,p.bd-r 1 2,p.a,p.b,p.d⟩

def projEnough (L : ProjProfiles) (s : ProjSigs) : Prop :=
  ∀ c i j, projRemoved s c i j ≤ (L c).edges i j

/-- The constraints used by the profile enumeration. -/
structure ProjValid (L : ProjProfiles) : Prop where
  internal (i : Fin 3) : (L 0).edges i i + (L 1).edges i i + (L 2).edges i i = 3
  degrees (i j : Fin 3) :
    projStubs L i j 0 + projStubs L i j 1 + projStubs L i j 2 + (if i = j then 1 else 0) = 7
  miss (j : Fin 3) : (L j).a = (if j = 0 then 1 else 0) ∧
    (L j).b = (if j = 1 then 1 else 0) ∧ (L j).d = (if j = 2 then 1 else 0)

variable {V C : Type*} [DecidableEq V] (F : Factorization V C)

structure ThreeHomes (z : V) (M : Fin 3 → Finset V) (E : Fin 3 → C) : Prop where
  teams : ThreeTeams z (M 0) (M 1) (M 2)
  home (j : Fin 3) : F.mate (E j) z ∈ M j
  reg (c : C) : c ≠ E 0 → c ≠ E 1 → c ≠ E 2 → F.RegularThree z (M 0) (M 1) (M 2) c

def ProjMatches (z : V) (M : Fin 3 → Finset V) (E : Fin 3 → C) (L : ProjProfiles) : Prop :=
  ∀ j, F.ProfileMatches z (M 0) (M 1) (M 2) (E j) (L j)

def projErase (M : Fin 3 → Finset V) (a : Fin 3 → V) (i : Fin 3) : Finset V :=
  (M i).erase (a i)

/-- A clean transversal of ordinary points with no exceptional edges. -/
structure ProjSeed (z : V) (M : Fin 3 → Finset V) (E : Fin 3 → C)
    (a : Fin 3 → V) (s : ProjSigs) : Prop where
  mem (i : Fin 3) : a i ∈ M i
  clean : F.CleanThree z (a 0) (a 1) (a 2)
  perms (i : Fin 3) : Function.Injective (s i)
  partner (i j : Fin 3) : F.mate (E j) (a i) ∈ (M (s i j)).erase (a (s i j))
  ordinary (i j : Fin 3) : F.mate (E j) z ≠ a i
  edges (i k j : Fin 3) : F.mate (E j) (a i) ≠ a k

end WildFour.Factorization

/-! # Exceptional roles of the six points remaining in the first team -/

namespace WildFour.Factorization
open Finset

structure ProjPlacement where
  left : Fin 3
  right : Fin 3
  contact : Fin 3
  toB : Fin 6 → Fin 3
  toD : Fin 6 → Fin 3
  x : Fin 6
  y : Fin 6

namespace ProjPlacement

def home (q : ProjPlacement) (k : Fin 6) : Fin 3 :=
  if k < 2 then q.left else if k < 4 then q.right else if k = 4 then 0 else q.contact

def bSet (q : ProjPlacement) (j : Fin 3) : Finset (Fin 6) :=
  univ.filter (fun k => q.toB k = j ∧ k ≠ q.x)

def dSet (q : ProjPlacement) (j : Fin 3) : Finset (Fin 6) :=
  univ.filter (fun k => q.toD k = j ∧ k ≠ q.y)

structure Fits (q : ProjPlacement) (T : ProjProfiles) (s : ProjSigs) : Prop where
  aa (j : Fin 3) : (T j).aa = (if q.left = j then 1 else 0) + (if q.right = j then 1 else 0)
  ab (j : Fin 3) : (T j).ab = (q.bSet j).card
  ad (j : Fin 3) : (T j).ad = (q.dSet j).card
  contactA : s 0 q.contact = 0
  contactB : s 1 (q.toB q.x) = 0
  contactD : s 2 (q.toD q.y) = 0
  separate (k : Fin 6) : q.home k ≠ q.toB k ∧ q.home k ≠ q.toD k ∧ q.toB k ≠ q.toD k

def words (q : ProjPlacement) (T : ProjProfiles) (j : Fin 3) : List ProjAtom :=
  let p := T j
  (if q.left = j then [(3,0,0)] else []) ++
  (if q.right = j then [(12,0,0)] else []) ++
  (if j = 0 then [(16,0,0)] else []) ++
  (((List.finRange 6).filter (fun k => decide (k ∈ q.bSet j))).map (fun k => (2^k.val,1,0))) ++
  (((List.finRange 6).filter (fun k => decide (k ∈ q.dSet j))).map (fun k => (2^k.val,0,1))) ++
  List.replicate p.bb (0,2,0) ++ List.replicate p.dd (0,0,2) ++
  List.replicate p.bd (0,1,1) ++ List.replicate p.b (0,1,0) ++ List.replicate p.d (0,0,1)

end ProjPlacement

def projectionFlip (w : ProjAtom) : ProjAtom := (w.1,w.2.2,w.2.1)

variable {V C : Type*} [DecidableEq V] (F : Factorization V C)

def projLabel {A : Finset V} (ix : ↥A ≃ Fin 6) (k : Fin 6) : V :=
  (ix.symm k : V)

structure ProjRoles (z : V) (M : Fin 3 → Finset V) (E : Fin 3 → C)
    (a : Fin 3 → V) (ix : ↥(projErase M a 0) ≃ Fin 6) (q : ProjPlacement) : Prop where
  pair01 : F.mate (E q.left) (projLabel ix 0) = projLabel ix 1
  pair23 : F.mate (E q.right) (projLabel ix 2) = projLabel ix 3
  special : F.mate (E 0) z = projLabel ix 4
  exposed : F.mate (E q.contact) (a 0) = projLabel ix 5
  crossB (k : Fin 6) : F.mate (E (q.toB k)) (projLabel ix k) ∈ M 1
  crossD (k : Fin 6) : F.mate (E (q.toD k)) (projLabel ix k) ∈ M 2
  exposedB : F.mate (E (q.toB q.x)) (a 1) = projLabel ix q.x
  exposedD : F.mate (E (q.toD q.y)) (a 2) = projLabel ix q.y

end WildFour.Factorization

/-! # Incidence counts for an indexed profile -/

namespace WildFour.Factorization
open Finset

variable {V C : Type*} [DecidableEq V] {F : Factorization V C}
variable {z : V} {M : Fin 3 → Finset V} {E : Fin 3 → C} {L : ProjProfiles}

/-- Count endpoints in a fixed team. An internal edge contributes twice. -/
theorem ProjMatches.stubs (pm : F.ProjMatches z M E L) (i j t : Fin 3) :
    (F.between (M i) (M t) (E j)).card = projStubs L i j t := by
  have tri (u : Fin 3) : u = 0 ∨ u = 1 ∨ u = 2 := by omega
  have m := pm j
  rcases tri i with rfl | rfl | rfl <;> rcases tri t with rfl | rfl | rfl
  · exact m.aa
  · exact m.ab
  · exact m.ad
  · exact (F.between_symm _ _ _).trans m.ab
  · exact m.bb
  · exact m.bd
  · exact (F.between_symm _ _ _).trans m.ad
  · exact (F.between_symm _ _ _).trans m.bd
  · exact m.dd

end WildFour.Factorization

namespace WildFour.Factorization.ProjPlacement

/-- Endpoint order used to remove harmless labelling multiplicities. -/
def key (q : ProjPlacement) (i : Fin 6) : ℕ :=
  4 * (q.toB i).val + (if i = q.x then 2 else 0) + (if i = q.y then 1 else 0)

def sorted (q : ProjPlacement) : Bool :=
  decide (q.left ≤ q.right ∧ q.key 0 ≤ q.key 1 ∧ q.key 2 ≤ q.key 3)

end WildFour.Factorization.ProjPlacement

namespace WildFour.Factorization
open Finset
open scoped Classical
variable {V C : Type*} [DecidableEq V] {F : Factorization V C}

/-- Six regular home colours leave at most one available target partner. -/
theorem projection_target_unique {z x : V} {S Y : Finset V} {e j k : C}
    (hz : z ∉ S) (hs : S.card = 7) (hy : (Y.erase x).card ≤ 7)
    (he : F.mate e z ∈ S)
    (r : ∀ c, F.mate c z ∈ S → c ≠ e → F.mate c x ∈ Y)
    (hj : F.mate j z ∈ S → j = e) (hk : F.mate k z ∈ S → k = e)
    (hjk : j ≠ k) (jy : F.mate j x ∈ Y) : F.mate k x ∉ Y := by
  let T := insert (F.mate j z) (S.erase (F.mate e z))
  have nj : F.mate j z ∉ S.erase (F.mate e z) := by
    intro hm
    obtain ⟨hn, hm⟩ := mem_erase.mp hm
    exact hn (by rw [hj hm])
  have tz : z ∉ T := by simp [T, (F.ne j z).symm, hz]
  have ts : T.card = 7 := by
    dsimp [T]
    rw [card_insert_of_notMem nj, card_erase_add_one he, hs]
  apply full_team_target tz ts hy
  · intro c hc
    rcases mem_insert.mp hc with eq | hc
    · have cj : c = j := by rw [← F.mate_colour c z, ← F.mate_colour j z, eq]
      exact cj.symm ▸ jy
    obtain ⟨hn, hc⟩ := mem_erase.mp hc
    exact r c hc (fun ce => hn (by rw [ce]))
  · intro hk'
    rcases mem_insert.mp hk' with eq | hk'
    · apply hjk
      rw [← F.mate_colour j z, ← F.mate_colour k z, eq]
    obtain ⟨hn, hm⟩ := mem_erase.mp hk'
    exact hn (by rw [hk hm])

end WildFour.Factorization

namespace WildFour.Factorization
open Finset
variable {V C : Type*} [DecidableEq V] (F : Factorization V C)

/-- Every finite restriction has an exact profile of its surviving pairs. -/
theorem exists_profile (z : V) (A B D : Finset V) (c : C) :
    ∃ L : ThreeProfile, F.ProfileMatches z A B D c L := by
  refine ⟨⟨(F.ends A c).card / 2, (F.ends B c).card / 2,
    (F.ends D c).card / 2, (F.between A B c).card,
    (F.between A D c).card, (F.between B D c).card,
    if F.mate c z ∈ A then 1 else 0, if F.mate c z ∈ B then 1 else 0,
    if F.mate c z ∈ D then 1 else 0⟩,
    F.ends_double A c, F.ends_double B c, F.ends_double D c,
    rfl, rfl, rfl, rfl, rfl, rfl⟩

end WildFour.Factorization

namespace WildFour.Factorization
open Finset
open scoped Classical

/-- Count a finite set by the unique one of three predicates holding there. -/
theorem projection_count_unique {V : Type*} (S : Finset V) (p : Fin 3 → V → Prop)
    (h : ∀ x ∈ S, ∃! j, p j x) :
    ∑ j : Fin 3, (S.filter (p j)).card = S.card := by
  have point (x : V) (hx : x ∈ S) : ∑ j : Fin 3, (if p j x then 1 else 0) = 1 := by
    obtain ⟨j, hj, unique⟩ := h x hx
    rw [sum_eq_single j]
    · simp [hj]
    · intro k _ ne
      simp only [ite_eq_right_iff, one_ne_zero, imp_false]
      exact fun hk => ne (unique k hk)
    · simp
  have hs : ∑ x ∈ S, ∑ j : Fin 3, (if p j x then 1 else 0) = S.card := by
    simpa using sum_const_nat point
  rw [sum_comm] at hs
  simpa using hs

end WildFour.Factorization

namespace WildFour.Factorization
open Finset
open scoped Classical
variable {V C : Type*} [DecidableEq V] {F : Factorization V C}
variable {z x : V} {M : Fin 3 → Finset V} {E : Fin 3 → C}
namespace ThreeHomes
variable (h : F.ThreeHomes z M E)
include h

theorem size (i : Fin 3) : (M i).card = 7 := by
  fin_cases i
  · exact h.teams.sizeA
  · exact h.teams.sizeB
  · exact h.teams.sizeD

theorem root (i : Fin 3) : z ∉ M i := by
  fin_cases i
  · exact h.teams.rootA
  · exact h.teams.rootB
  · exact h.teams.rootD

theorem unique {i j : Fin 3} (hx : x ∈ M i) (hy : x ∈ M j) : i = j := by
  fin_cases i <;> fin_cases j
  all_goals first
    | rfl
    | exact False.elim (disjoint_left.mp h.teams.ab hx hy)
    | exact False.elim (disjoint_left.mp h.teams.ad hx hy)
    | exact False.elim (disjoint_left.mp h.teams.bd hx hy)
    | exact False.elim (disjoint_left.mp h.teams.ab hy hx)
    | exact False.elim (disjoint_left.mp h.teams.ad hy hx)
    | exact False.elim (disjoint_left.mp h.teams.bd hy hx)

theorem locate (hx : x ≠ z) : ∃ i, x ∈ M i := by
  rcases (h.teams.cases x).resolve_left hx with ha | hb | hd
  · exact ⟨0, ha⟩
  · exact ⟨1, hb⟩
  · exact ⟨2, hd⟩

theorem colors_injective : Function.Injective E := by
  intro i j eq
  exact h.unique (h.home i) (eq.symm ▸ h.home j)

theorem home_iff (i j : Fin 3) : F.mate (E i) z ∈ M j ↔ i = j :=
  ⟨fun hj => h.unique (h.home i) hj, fun eq => eq ▸ h.home i⟩

omit h in
private theorem regular_target (i t : Fin 3) (hx : x ∈ M i) {c : C}
    (hc : F.mate c z ∈ M (-(i+t)))
    (r : F.RegularThree z (M 0) (M 1) (M 2) c) :
    F.mate c x ∈ if i = t then insert z (M t) else M t := by
  have n0 : -(0 : Fin 3) = 0 := by decide
  have n1 : -(1 : Fin 3) = 2 := by decide
  have n2 : -(2 : Fin 3) = 1 := by decide
  fin_cases i <;> fin_cases t <;> norm_num [n0, n1, n2] at hc ⊢
  all_goals first
    | exact mem_insert.mp ((r.1 hc).1 x (mem_insert_of_mem hx))
    | exact mem_insert.mp ((r.2.1 hc).1 x (mem_insert_of_mem hx))
    | exact mem_insert.mp ((r.2.2 hc).1 x (mem_insert_of_mem hx))
    | exact (r.1 hc).2.1 x hx
    | exact (r.1 hc).2.2 x hx
    | exact (r.2.1 hc).2.1 x hx
    | exact (r.2.1 hc).2.2 x hx
    | exact (r.2.2 hc).2.1 x hx
    | exact (r.2.2 hc).2.2 x hx

private theorem odd_target (i t : Fin 3) (hx : x ∈ M i) (c : C) :
    F.oddMate z c x ∈ M t ↔
    F.mate c x ∈ if i = t then insert z (M t) else M t := by
  by_cases it : i = t
  · subst t
    simp only [ite_true, mem_insert]
    by_cases mz : F.mate c x = z
    · simp [oddMate, mz, hx]
    · simp [oddMate, mz]
  · have xt : x ∉ M t := fun ht => it (h.unique hx ht)
    by_cases mz : F.mate c x = z
    · simp [oddMate, mz, xt, it, h.root t]
    · simp [oddMate, mz, it]

end ThreeHomes
end WildFour.Factorization

namespace WildFour.Factorization
open Finset
open scoped Classical
variable {V C : Type*} [DecidableEq V] {F : Factorization V C}
variable {z x : V} {M : Fin 3 → Finset V} {E : Fin 3 → C}
namespace ThreeHomes
variable (h : F.ThreeHomes z M E)
include h

private theorem target_unique (i : Fin 3) (x : V) (hx : x ∈ M i) (t j k : Fin 3)
    (hj : F.oddMate z (E j) x ∈ M t) (hk : F.oddMate z (E k) x ∈ M t) : j = k := by
  by_contra ne
  let a : Fin 3 := -(i+t)
  let Y := if i = t then insert z (M t) else M t
  have room : (Y.erase x).card ≤ 7 := by
    dsimp [Y]
    by_cases it : i = t
    · subst t
      rw [ite_eq_left rfl, card_erase_of_mem (mem_insert_of_mem hx),
        card_insert_of_notMem (h.root i), h.size i]
    · rw [ite_eq_right it]
      exact card_erase_le.trans (h.size t).le
  have regular (c : C) (hc : F.mate c z ∈ M a) (ne : c ≠ E a) : F.mate c x ∈ Y := by
    have exc (q : Fin 3) : c ≠ E q := by
      intro ce
      have aq : a = q := h.unique (ce ▸ hc) (h.home q)
      exact ne (ce.trans (congrArg E aq.symm))
    exact regular_target i t hx hc (h.reg c (exc 0) (exc 1) (exc 2))
  exact projection_target_unique (h.root a) (h.size a) room (h.home a) regular
    (fun hj => congrArg E (h.unique (h.home j) hj))
    (fun hk => congrArg E (h.unique (h.home k) hk))
    (fun eq => ne (h.colors_injective eq)) ((h.odd_target i t hx (E j)).mp hj)
    ((h.odd_target i t hx (E k)).mp hk)

/-- Every vertex has exactly one exceptional partner in each team; its
root partner is counted as the vertex itself. -/
theorem target (i : Fin 3) (x : V) (hx : x ∈ M i) (t : Fin 3) :
    ∃! j : Fin 3, F.oddMate z (E j) x ∈ M t := by
  have nz (j : Fin 3) : F.oddMate z (E j) x ≠ z := by
    unfold oddMate
    split
    · exact fun eq => h.root i (eq ▸ hx)
    · assumption
  let f : Fin 3 → Fin 3 := fun j => Classical.choose (h.locate (nz j))
  have fm (j : Fin 3) : F.oddMate z (E j) x ∈ M (f j) :=
    Classical.choose_spec (h.locate (nz j))
  have inj : Function.Injective f := by
    intro j k eq
    exact h.target_unique i x hx (f j) j k (fm j) (eq.symm ▸ fm k)
  obtain ⟨j, jt⟩ := Finite.surjective_of_injective inj t
  exact ⟨j, jt ▸ fm j, fun k hk => h.target_unique i x hx t k j hk (jt ▸ fm j)⟩

end ThreeHomes
end WildFour.Factorization

namespace WildFour.Factorization
open Finset
variable {V C : Type*} [DecidableEq V] {F : Factorization V C}
variable {z : V} {M : Fin 3 → Finset V} {E : Fin 3 → C}
namespace ThreeHomes
variable (h : F.ThreeHomes z M E)
include h

/-- Simultaneous team and home-colour relabelling preserves the context. -/
theorem permute (p : Equiv.Perm (Fin 3)) : F.ThreeHomes z (M ∘ p) (E ∘ p) := by
  have dis (i j : Fin 3) (ne : i ≠ j) : Disjoint (M (p i)) (M (p j)) := by
    exact disjoint_left.mpr fun _ hx hy => ne (p.injective (h.unique hx hy))
  have cov (x : V) : x ≠ z ↔ x ∈ M (p 0) ∪ M (p 1) ∪ M (p 2) := by
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := h.locate hx
      obtain ⟨j, rfl⟩ := p.surjective i
      fin_cases j
      · exact mem_union_left _ (mem_union_left _ hi)
      · exact mem_union_left _ (mem_union_right _ hi)
      · exact mem_union_right _ hi
    · intro hx eq
      subst x
      simp only [mem_union] at hx
      rcases hx with (ha | hb) | hd
      · exact h.root (p 0) ha
      · exact h.root (p 1) hb
      · exact h.root (p 2) hd
  refine ⟨⟨h.size (p 0), h.size (p 1), h.size (p 2),
    dis 0 1 (by decide), dis 0 2 (by decide), dis 1 2 (by decide), cov⟩,
    fun j => h.home (p j), ?_⟩
  intro c c0 c1 c2
  have exc (q : Fin 3) : c ≠ E q := by
    obtain ⟨j, rfl⟩ := p.surjective q
    fin_cases j
    · exact c0
    · exact c1
    · exact c2
  have r := h.reg c (exc 0) (exc 1) (exc 2)
  have n01 : p 0 ≠ p 1 := p.injective.ne (by decide)
  have n02 : p 0 ≠ p 2 := p.injective.ne (by decide)
  have n12 : p 1 ≠ p 2 := p.injective.ne (by decide)
  change F.RegularThree z (M (p 0)) (M (p 1)) (M (p 2)) c
  generalize p 0 = a at n01 n02 ⊢
  generalize p 1 = b at n01 n12 ⊢
  generalize p 2 = d at n02 n12 ⊢
  fin_cases a <;> fin_cases b <;> fin_cases d <;> simp_all only [ne_eq, not_true_eq_false]
  all_goals first
    | exact r
    | exact r.rotate
    | exact r.rotate.rotate
    | exact r.swapped
    | exact r.swapped.rotate
    | exact r.swapped.rotate.rotate

end ThreeHomes
end WildFour.Factorization

namespace WildFour.Factorization
open Finset
open scoped Classical
variable {V C : Type*} [DecidableEq V] {F : Factorization V C}
variable {z : V} {M : Fin 3 → Finset V} {E : Fin 3 → C}
namespace ThreeHomes
variable (h : F.ThreeHomes z M E)
include h

private theorem row_degree (i : Fin 3) (c : C) :
    (F.between (M i) (M 0) c).card + (F.between (M i) (M 1) c).card +
    (F.between (M i) (M 2) c).card + (if F.mate c z ∈ M i then 1 else 0) = 7 := by
  have point (x : V) (hx : x ∈ M i) :
      (if F.mate c x ∈ M 0 then 1 else 0) + (if F.mate c x ∈ M 1 then 1 else 0) +
      (if F.mate c x ∈ M 2 then 1 else 0) + (if x = F.mate c z then 1 else 0) = 1 := by
    have eq : x = F.mate c z ↔ F.mate c x = z :=
      ⟨fun he => by rw [he, F.invol], fun he => (F.invol c x).symm.trans (congrArg (F.mate c) he)⟩
    simp only [eq]
    rcases h.teams.cases (F.mate c x) with hz | ha | hb | hd
    · simp [hz, h.root]
    · have nz : F.mate c x ≠ z := fun eq => h.root 0 (eq ▸ ha)
      simp [ha, disjoint_left.mp h.teams.ab ha, disjoint_left.mp h.teams.ad ha, nz]
    · have nz : F.mate c x ≠ z := fun eq => h.root 1 (eq ▸ hb)
      simp [hb, disjoint_left.mp h.teams.ab.symm hb, disjoint_left.mp h.teams.bd hb, nz]
    · have nz : F.mate c x ≠ z := fun eq => h.root 2 (eq ▸ hd)
      simp [hd, disjoint_left.mp h.teams.ad.symm hd, disjoint_left.mp h.teams.bd.symm hd, nz]
  have total := sum_const_nat point
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_ite_eq',
    sum_boole, sum_boole, sum_boole, h.size, mul_one] at total
  exact total

private theorem odd_internal (i j : Fin 3) :
    ((M i).filter fun x => F.oddMate z (E j) x ∈ M i).card =
    (F.between (M i) (M i) (E j)).card + if j = i then 1 else 0 := by
  have point (x : V) (hx : x ∈ M i) :
      (if F.oddMate z (E j) x ∈ M i then 1 else 0) =
      (if F.mate (E j) x ∈ M i then 1 else 0) + (if x = F.mate (E j) z then 1 else 0) := by
    have eq : x = F.mate (E j) z ↔ F.mate (E j) x = z :=
      ⟨fun he => by rw [he, F.invol], fun he => (F.invol (E j) x).symm.trans (congrArg (F.mate (E j)) he)⟩
    by_cases mz : F.mate (E j) x = z <;> simp [oddMate, mz, eq, hx, h.root]
  have total := sum_congr rfl point
  rw [sum_add_distrib, sum_boole, sum_boole, sum_ite_eq'] at total
  simpa [h.home_iff, between] using total

theorem valid {L : ProjProfiles} (pmatch : F.ProjMatches z M E L) : ProjValid L := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    have point (x : V) (hx : x ∈ M i) :
        (if F.oddMate z (E 0) x ∈ M i then 1 else 0) +
        (if F.oddMate z (E 1) x ∈ M i then 1 else 0) +
        (if F.oddMate z (E 2) x ∈ M i then 1 else 0) = 1 := by
      obtain ⟨j, hj, unique⟩ := h.target i x hx i
      have eq (k : Fin 3) : F.oddMate z (E k) x ∈ M i ↔ k = j :=
        ⟨unique k, fun eq => eq.symm ▸ hj⟩
      simp only [eq]
      fin_cases j <;> decide
    have count := sum_const_nat point
    rw [sum_add_distrib, sum_add_distrib, sum_boole, sum_boole, sum_boole,
      h.size, mul_one] at count
    have c0 := h.odd_internal i 0
    have c1 := h.odd_internal i 1
    have c2 := h.odd_internal i 2
    have s0 := pmatch.stubs i 0 i
    have s1 := pmatch.stubs i 1 i
    have s2 := pmatch.stubs i 2 i
    simp only [projStubs, ite_true] at s0 s1 s2
    rw [c0, c1, c2, s0, s1, s2] at count
    fin_cases i <;> norm_num at count ⊢ <;> omega
  · intro i j
    have d := h.row_degree i (E j)
    rw [pmatch.stubs, pmatch.stubs, pmatch.stubs] at d
    simpa only [h.home_iff, eq_comm] using d
  · intro j
    have p := pmatch j
    exact ⟨p.a.symm.trans (by simp only [h.home_iff]), p.b.symm.trans (by simp only [h.home_iff]),
      p.d.symm.trans (by simp only [h.home_iff])⟩

/-- Exact profiles of the three exceptional matchings satisfy the finite
initial-profile constraints. -/
theorem profiles : ∃ L : ProjProfiles, ProjValid L ∧ F.ProjMatches z M E L := by
  choose L pm using fun j => F.exists_profile z (M 0) (M 1) (M 2) (E j)
  exact ⟨L, h.valid pm, pm⟩

end ThreeHomes
end WildFour.Factorization

namespace WildFour.Factorization
open Finset

/-- The six permutations of three labels in lexicographic order. -/
def projOrder (n : ℕ) : Equiv.Perm (Fin 3) :=
  match n with
  | 0 => Equiv.refl _
  | 1 => Equiv.swap 1 2
  | 2 => Equiv.swap 0 1
  | 3 => (Equiv.swap 1 2).trans (Equiv.swap 0 1)
  | 4 => (Equiv.swap 0 1).trans (Equiv.swap 1 2)
  | _ => Equiv.swap 0 2

theorem projOrder_values :
    (List.range 6).map (fun n => [projOrder n 0, projOrder n 1, projOrder n 2]) =
    [[0,1,2], [0,2,1], [1,0,2], [1,2,0], [2,0,1], [2,1,0]] := by decide

def ThreeProfile.miss (l : ThreeProfile) (i : Fin 3) : ℕ :=
  if i = 0 then l.a else if i = 1 then l.b else l.d

def projPerm (L : ProjProfiles) (p : Equiv.Perm (Fin 3)) : ProjProfiles := fun j =>
  let l := L (p j)
  ⟨l.edges (p 0) (p 0), l.edges (p 1) (p 1), l.edges (p 2) (p 2),
    l.edges (p 0) (p 1), l.edges (p 0) (p 2), l.edges (p 1) (p 2),
    l.miss (p 0), l.miss (p 1), l.miss (p 2)⟩

theorem ThreeProfile.edges_symm (l : ThreeProfile) (i j : Fin 3) : l.edges i j = l.edges j i := by
  fin_cases i <;> fin_cases j <;> rfl

theorem projPerm_edges (L : ProjProfiles) (p : Equiv.Perm (Fin 3)) (c i j : Fin 3) :
    (projPerm L p c).edges i j = (L (p c)).edges (p i) (p j) := by
  fin_cases i <;> fin_cases j
  all_goals first
    | rfl
    | exact (L (p c)).edges_symm (p 0) (p 1)
    | exact (L (p c)).edges_symm (p 0) (p 2)
    | exact (L (p c)).edges_symm (p 1) (p 2)

theorem projPerm_miss (L : ProjProfiles) (p : Equiv.Perm (Fin 3)) (c i : Fin 3) :
    (projPerm L p c).miss i = (L (p c)).miss (p i) := by
  fin_cases i <;> rfl

variable {V C : Type*} [DecidableEq V] {F : Factorization V C}
variable {z : V} {M : Fin 3 → Finset V} {E : Fin 3 → C} {L : ProjProfiles}

theorem ProjMatches.missing (m : F.ProjMatches z M E L) (c i : Fin 3) :
    (if F.mate (E c) z ∈ M i then 1 else 0) = (L c).miss i := by
  fin_cases i
  · exact (m c).a
  · exact (m c).b
  · exact (m c).d

/-- Exact profiles transform with the team labels, for full or residual teams. -/
theorem ProjMatches.permute (m : F.ProjMatches z M E L) (p : Equiv.Perm (Fin 3)) :
    F.ProjMatches z (M ∘ p) (E ∘ p) (projPerm L p) := by
  intro c
  have same (i : Fin 3) : (F.ends (M (p i)) (E (p c))).card =
      2 * (L (p c)).edges (p i) (p i) := by
    simpa only [projStubs, ite_true, between, ends] using m.stubs (p i) (p c) (p i)
  have cross (i j : Fin 3) (ne : i ≠ j) :
      (F.between (M (p i)) (M (p j)) (E (p c))).card =
      (L (p c)).edges (p i) (p j) := by
    simpa only [projStubs, ite_eq_right (p.injective.ne ne)] using m.stubs (p i) (p c) (p j)
  exact ⟨same 0, same 1, same 2, cross 0 1 (by decide), cross 0 2 (by decide),
    cross 1 2 (by decide), m.missing (p c) (p 0), m.missing (p c) (p 1), m.missing (p c) (p 2)⟩

end WildFour.Factorization
