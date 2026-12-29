import WildProjectionPrice
import WildProjectionDefs
import WildProjectionRoles
import WildProjectionSeed

/-!
# Verifying a chosen family of layouts

A move uses the residue modulo 45 as the index of its layout.
Values 45 and above interchange the other two teams. A certificate
specifies the point and split incidence bounds before the moves.
-/

namespace WildFour.Factorization
open Finset

def projMove (n : ℕ) : ProjMove := (⟨n % 45, Nat.mod_lt _ (by decide)⟩, decide (45 ≤ n))

abbrev ProjGraph := ℕ × ℕ × List ℕ

def projMarks {P : Type*} [DecidableEq P] (W : List ProjMove)
    (f : ProjMove → Finset P) (p : P) :=
  (W.map fun i => if p ∈ f i then 1 else 0).sum

def projKeys : List ℕ := [7,11,13,14,19,21,22,25,26,28]

noncomputable def projGraphOK (T : ProjProfiles) (q : ProjPlacement) (g : ProjGraph) : Bool :=
  let W := g.2.2.map projMove
  let H := g.1
  let K := g.2.1
  decide (W.map Prod.fst).Nodup &&
  (List.finRange 6).all (fun p => decide (projMarks W projSingles p ≤ H)) &&
  projKeys.all (fun p => decide (projMarks W projSplits p ≤ K)) &&
  decide (224 + 240 * H + 2160 * K + (W.map (fun i => projBase i + projExtras T q i)).sum
    ≤ W.length * 3600)

def ProjBound (T : ProjProfiles) (q : ProjPlacement) : Prop :=
  ∃ (W : Finset ProjMove) (H K : ℕ), Set.InjOn (fun m : ProjMove => m.1) W ∧
  (∀ p, budgetInc W projSingles p ≤ H) ∧ (∀ p, budgetInc W projSplits p ≤ K) ∧
  224 + 240 * H + 2160 * K + (∑ i ∈ W, (projBase i + projExtras T q i)) ≤ W.card * 3600

theorem projSplits_keys (i : ProjMove) (p : ℕ) (h : p ∈ projSplits i) : p ∈ projKeys := by
  have all : ∀ l : Fin 45, ∀ s ∈ chargeSplits (chargeLayout l), s ∈ projKeys := by
    decide +kernel
  exact all i.1 p h

theorem projGraph_sound {T : ProjProfiles} {q : ProjPlacement} {g : ProjGraph}
    (ok : projGraphOK T q g = true) : ProjBound T q := by
  let W := g.2.2.map projMove
  simp only [projGraphOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ok
  obtain ⟨⟨⟨hd,hp⟩,hs⟩,ht⟩ := ok
  have nd : W.Nodup := List.Nodup.of_map Prod.fst hd
  refine ⟨W.toFinset,g.1,g.2.1,?_,?_,?_,?_⟩
  · intro i hi j hj
    exact (List.nodup_map_iff_inj_on nd).mp hd i (List.mem_toFinset.mp hi)
      j (List.mem_toFinset.mp hj)
  · intro p
    rw [budgetInc, List.sum_toFinset _ nd]
    exact hp p (List.mem_finRange p)
  · intro p
    by_cases hk : p ∈ projKeys
    · rw [budgetInc, List.sum_toFinset _ nd]
      exact hs p hk
    · have hp' (i : ProjMove) : p ∉ projSplits i := fun mem => hk (projSplits_keys i p mem)
      simp [budgetInc, hp']
  · rw [List.sum_toFinset _ nd, List.toFinset_card_of_nodup nd]
    exact ht

/-- One proof fragment for each placement, in the enumeration order. -/
def projZip {α β : Type*} (f : α → β → Bool) : List α → List β → Bool
  | [], [] => true
  | x :: xs, y :: ys => f x y && projZip f xs ys
  | _, _ => false

theorem projZip_sound {α β : Type*} {f : α → β → Bool}
    {xs : List α} {ys : List β} (ok : projZip f xs ys = true) {x : α} (mem : x ∈ xs) :
    ∃ y, y ∈ ys ∧ f x y = true := by
  induction xs generalizing ys with
  | nil => simp at mem
  | cons a as ih =>
    cases ys with
    | nil => simp [projZip] at ok
    | cons b bs =>
      simp only [projZip, Bool.and_eq_true] at ok
      rcases List.mem_cons.mp mem with he | ht
      · exact ⟨b, List.mem_cons_self, he.symm ▸ ok.1⟩
      · obtain ⟨y,hy,h⟩ := ih ok.2 ht
        exact ⟨y,List.mem_cons_of_mem _ hy,h⟩

end WildFour.Factorization

/-! # Verifying the layouts for one possible signature triple -/
namespace WildFour.Factorization

def projReady (T : ProjProfiles) (s : ProjSigs) : Prop :=
  ∀ q : ProjPlacement, q.Fits T s → q.sorted = true → ProjBound T q

structure ProjLayoutProof where
  profiles : ProjProfiles
  signatures : ProjSigs
  bounds : projReady profiles signatures

def projSolve (T : ProjProfiles) (s : ProjSigs) (G : List ProjGraph)
    (ok : projZip (projGraphOK T) ((projPlacements T s).filter ProjPlacement.sorted) G = true) :
    ProjLayoutProof where
  profiles := T
  signatures := s
  bounds := by
    intro q fit sorted
    obtain ⟨g,_,hg⟩ := projZip_sound ok (List.mem_filter.mpr ⟨fit.mem,sorted⟩)
    exact projGraph_sound hg

end WildFour.Factorization

/-!
# Enumeration of the initial matching profiles

A row distributes one team's three internal pairs among the exceptional
colours. Read rows in team order, each in lexicographic order. Once the
rows are fixed, the cross degrees in one colour determine its three
crossing counts. The triangle inequalities exclude negative counts.
-/

namespace WildFour.Factorization

private abbrev ProfileRow := ℕ × ℕ × ℕ

private def rows : List ProfileRow :=
  [(0,0,3), (0,1,2), (0,2,1), (0,3,0), (1,0,2),
   (1,1,1), (1,2,0), (2,0,1), (2,1,0), (3,0,0)]

private theorem in_rows {a b d : ℕ} (h : a + b + d = 3) : (a,b,d) ∈ rows := by
  have small : ∀ i j k : Fin 4, i.val + j.val + k.val = 3 →
      (i.val, j.val, k.val) ∈ rows := by decide +kernel
  exact small ⟨a, by omega⟩ ⟨b, by omega⟩ ⟨d, by omega⟩ h

private def readRow (r : ProfileRow) (j : Fin 3) : ℕ :=
  if j = 0 then r.1 else if j = 1 then r.2.1 else r.2.2

private def degree (i j : Fin 3) (r : ProfileRow) : ℕ :=
  7 - (if i = j then 1 else 0) - 2 * readRow r j

private def feasible (x y z : ℕ) : Bool :=
  decide (z ≤ x+y) && decide (y ≤ x+z) && decide (x ≤ y+z)

private def checkColumn (a b d : ProfileRow) (j : Fin 3) : Bool :=
  feasible (degree 0 j a) (degree 1 j b) (degree 2 j d)

private def buildProfiles (a b d : ProfileRow) : ProjProfiles := fun j =>
  let x := degree 0 j a
  let y := degree 1 j b
  let z := degree 2 j d
  ⟨readRow a j, readRow b j, readRow d j, (x+y-z)/2, (x+z-y)/2, (y+z-x)/2,
    if j = 0 then 1 else 0, if j = 1 then 1 else 0, if j = 2 then 1 else 0⟩

/-- The list used by the finite verification, before quotienting by team permutations. -/
def projTable : List ProjProfiles :=
  rows.flatMap fun a => rows.flatMap fun b =>
    (rows.filter fun d => checkColumn a b d 0 && checkColumn a b d 1 &&
      checkColumn a b d 2).map (buildProfiles a b)

private def rowOf (L : ProjProfiles) (i : Fin 3) : ProfileRow :=
  ((L 0).edges i i, (L 1).edges i i, (L 2).edges i i)

private theorem read_of (L : ProjProfiles) (i j : Fin 3) :
    readRow (rowOf L i) j = (L j).edges i i := by
  have tri : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases tri with rfl|rfl|rfl <;> rfl

private theorem recover {L : ProjProfiles} (h : ProjValid L) (j : Fin 3) :
    checkColumn (rowOf L 0) (rowOf L 1) (rowOf L 2) j = true ∧
    buildProfiles (rowOf L 0) (rowOf L 1) (rowOf L 2) j = L j := by
  have ha := h.degrees 0 j
  have hb := h.degrees 1 j
  have hd := h.degrees 2 j
  change 2*(L j).aa + (L j).ab + (L j).ad + (if 0 = j then 1 else 0) = 7 at ha
  change (L j).ab + 2*(L j).bb + (L j).bd + (if 1 = j then 1 else 0) = 7 at hb
  change (L j).ad + (L j).bd + 2*(L j).dd + (if 2 = j then 1 else 0) = 7 at hd
  have x : degree 0 j (rowOf L 0) = (L j).ab + (L j).ad := by
    rw [degree, read_of]
    change 7 - _ - 2*(L j).aa = _
    omega
  have y : degree 1 j (rowOf L 1) = (L j).ab + (L j).bd := by
    rw [degree, read_of]
    change 7 - _ - 2*(L j).bb = _
    omega
  have z : degree 2 j (rowOf L 2) = (L j).ad + (L j).bd := by
    rw [degree, read_of]
    change 7 - _ - 2*(L j).dd = _
    omega
  constructor
  · rw [checkColumn, x, y, z]
    simp only [feasible, Bool.and_eq_true, decide_eq_true_eq]
    omega
  · obtain ⟨ma,mb,md⟩ := h.miss j
    have ab : (degree 0 j (rowOf L 0) + degree 1 j (rowOf L 1) - degree 2 j (rowOf L 2))/2 =
        (L j).ab := by omega
    have ad : (degree 0 j (rowOf L 0) + degree 2 j (rowOf L 2) - degree 1 j (rowOf L 1))/2 =
        (L j).ad := by omega
    have bd : (degree 1 j (rowOf L 1) + degree 2 j (rowOf L 2) - degree 0 j (rowOf L 0))/2 =
        (L j).bd := by omega
    simp only [buildProfiles, read_of, ab, ad, bd, ← ma, ← mb, ← md]
    rfl

theorem ProjValid.mem {L : ProjProfiles} (h : ProjValid L) : L ∈ projTable := by
  have hit (i : Fin 3) : rowOf L i ∈ rows := in_rows (h.internal i)
  refine List.mem_flatMap.mpr ⟨_, hit 0, List.mem_flatMap.mpr ⟨_, hit 1, ?_⟩⟩
  refine List.mem_map.mpr ⟨rowOf L 2, List.mem_filter.mpr ⟨hit 2, ?_⟩, ?_⟩
  · simp only [(recover h 0).1, (recover h 1).1, (recover h 2).1, Bool.and_self]
  · exact funext fun j => (recover h j).2

end WildFour.Factorization

/-!
# Verifying the reduction to representative profiles

Each table position supplies a representative index and a team permutation.
The check compares every field after relabelling. It rejects missing or extra
positions and any lookup outside the list of proved profiles.
-/

namespace WildFour.Factorization

private def sameProfile (p q : ThreeProfile) : Bool :=
  p.aa == q.aa && p.bb == q.bb && p.dd == q.dd &&
  p.ab == q.ab && p.ad == q.ad && p.bd == q.bd &&
  p.a == q.a && p.b == q.b && p.d == q.d

private theorem sameProfile_eq {p q : ThreeProfile} (h : sameProfile p q = true) : p = q := by
  cases p
  cases q
  simp only [sameProfile, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩
  rfl

def sameProfiles (L R : ProjProfiles) :=
  sameProfile (L 0) (R 0) && sameProfile (L 1) (R 1) && sameProfile (L 2) (R 2)

theorem sameProfiles_eq {L R : ProjProfiles} (h : sameProfiles L R = true) : L = R := by
  simp only [sameProfiles, Bool.and_eq_true] at h
  funext j
  have tri : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases tri with rfl|rfl|rfl
  · exact sameProfile_eq h.1.1
  · exact sameProfile_eq h.1.2
  · exact sameProfile_eq h.2

variable {P : ProjProfiles → Prop}

private def verifyCover (known : List {L : ProjProfiles // P L}) :
    List ProjProfiles → List (ℕ × ℕ) → Bool
  | [], [] => true
  | L :: ls, (j,n) :: is =>
    match known[j]? with
    | none => false
    | some w => sameProfiles (projPerm L (projOrder n)) w.val && verifyCover known ls is
  | _, _ => false

def projCover (known : List {L : ProjProfiles // P L}) (indices : List (ℕ × ℕ)) : Bool :=
  verifyCover known projTable indices

private theorem verifyCover_sound {known : List {L : ProjProfiles // P L}}
    {indices : List (ℕ × ℕ)} {L : ProjProfiles} {ls : List ProjProfiles}
    (mem : L ∈ ls) (ok : verifyCover known ls indices = true) :
    ∃ p : Equiv.Perm (Fin 3), P (projPerm L p) := by
  induction ls generalizing indices with
  | nil => simp at mem
  | cons t ts ih =>
    cases indices with
    | nil => simp [verifyCover] at ok
    | cons entry rest =>
      obtain ⟨j,n⟩ := entry
      rw [verifyCover] at ok
      cases h : known[j]? with
      | none => simp [h] at ok
      | some w =>
        simp only [h, Bool.and_eq_true] at ok
        rcases List.mem_cons.mp mem with rfl | tail
        · exact ⟨projOrder n, (sameProfiles_eq ok.1).symm ▸ w.property⟩
        · exact ih tail ok.2

theorem ProjValid.cover {L : ProjProfiles} {known : List {L : ProjProfiles // P L}}
    {indices : List (ℕ × ℕ)} (h : ProjValid L) (ok : projCover known indices = true) :
    ∃ p : Equiv.Perm (Fin 3), P (projPerm L p) :=
  verifyCover_sound h.mem ok

end WildFour.Factorization

/-!
# Soundness of a plan for three distinct exceptional homes

The two prescribed incidences ensure that there is a suitable seed.
Its signature selects one branch. Each branch reorders the teams and
uses either the ordinary price bound or one graph of layouts for every
possible placement in the first team.
-/

namespace WildFour.Factorization

abbrev ProjAnchor := Fin 3 × Fin 3
abbrev ProjBranch := ℕ × Option ProjLayoutProof

def projCheap (T : ProjProfiles) : Prop :=
  (T 0).price + (T 1).price + (T 2).price + 18*15759360 + 512*1008 ≤ 373248000

def ProjPlan (L : ProjProfiles) : Prop :=
  ∃ u v, projAnchors L u v ∧ ∀ s ∈ projSelections L u v, ∃ p : Equiv.Perm (Fin 3),
    let T := projPerm (projDrop L s) p
    projCheap T ∨ projReady T (projRotate s p)

def projCheapOK (T : ProjProfiles) : Bool :=
  directOK (T 0) && directOK (T 1) && directOK (T 2) &&
  decide (fastDirect (T 0) + fastDirect (T 1) + fastDirect (T 2) +
    18*15759360 + 512*1008 ≤ 373248000)

theorem projCheap_sound {T : ProjProfiles} (ok : projCheapOK T = true) : projCheap T := by
  simp only [projCheapOK, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨h₀,h₁⟩,h₂⟩,cost⟩ := ok
  rwa [fastDirect_ok _ h₀, fastDirect_ok _ h₁, fastDirect_ok _ h₂] at cost

private def sameSigs (s r : ProjSigs) : Bool :=
  (List.finRange 3).all fun i => (List.finRange 3).all fun j => s i j == r i j

private theorem sameSigs_eq {s r : ProjSigs} (ok : sameSigs s r = true) : s = r := by
  simp only [sameSigs, List.all_eq_true, beq_iff_eq] at ok
  funext i j
  exact ok i (List.mem_finRange i) j (List.mem_finRange j)

def projBranchOK (L : ProjProfiles) (s : ProjSigs) (b : ProjBranch) : Bool :=
  let p := projOrder b.1
  let T := projPerm (projDrop L s) p
  match b.2 with
  | none => projCheapOK T
  | some d => sameProfiles T d.profiles && sameSigs (projRotate s p) d.signatures

def projPlanOK (L : ProjProfiles) (u v : ProjAnchor) (B : List ProjBranch) : Bool :=
  projAnchorOK L u v && projZip (projBranchOK L) (projSelections L u v) B

theorem projPlan_sound {L : ProjProfiles} (u v : ProjAnchor) (B : List ProjBranch)
    (ok : projPlanOK L u v B = true) : ProjPlan L := by
  simp only [projPlanOK, Bool.and_eq_true] at ok
  obtain ⟨ha,hb⟩ := ok
  refine ⟨u,v,projAnchors_of_ok ha,?_⟩
  intro s hs
  obtain ⟨⟨n,_|d⟩,_,good⟩ := projZip_sound hb hs
  · exact ⟨projOrder n,Or.inl (projCheap_sound good)⟩
  · simp only [projBranchOK,Bool.and_eq_true] at good
    refine ⟨projOrder n,Or.inr ?_⟩
    rw [sameProfiles_eq good.1,sameSigs_eq good.2]
    exact d.bounds

end WildFour.Factorization
