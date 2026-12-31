import WildTwoExchanges
import Mathlib.Tactic.FinCases

/-!
# A connected matching has at most six edges internal to triples

Keep track of both ends of a crossing edge. Each time a new block
is reached at least two of the remaining ends can be set aside.
-/

namespace WildExchange.Double
open Finset WildFour

variable {V C : Type*} (F : Factorization V C) (P : Layout V)

def row (p : Option Port) := p.map Prod.fst
def step (c : C) (p : Option Port) := P.symm (F.mate c (P p))

theorem twice (c : C) (p : Option Port) : step F P c (step F P c p) = p := by
  simp [step,F.invol]

def external (c : C) (S : Finset (Option Block)) :=
  univ.filter fun p => row p ≠ row (step F P c p) ∧
    (row p ∈ S ∨ row (step F P c p) ∈ S)

variable [Fintype C]

private theorem enough {c : C} (won : bad F P = ∅) (S : Finset (Option Block))
    (proper : S ≠ univ) : 2*S.card ≤ (external F P c S).card := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hs
    · simp
    obtain ⟨p,hp,hq⟩ : ∃ p : Option Port, row p ∈ S ∧ row (step F P c p) ∉ S := by
      by_contra! no
      have : c ∈ bad F P := (mem_bad F P _).mpr ⟨S,hs,proper,no⟩
      simp [won] at this
    let q := step F P c p
    let T := S.erase (row p)
    have sub : T ⊂ S := erase_ssubset hp
    have recu := ih T sub (fun e => proper (Subset.antisymm (subset_univ S) (by rw [← e]; exact sub.1)))
    have eq : step F P c q = p := twice F P _ _
    have diff : row p ≠ row q := fun h => hq (h ▸ hp)
    have px : p ∈ external F P c S :=
      mem_filter.mpr ⟨mem_univ _,diff,Or.inl hp⟩
    have qx : q ∈ external F P c S := by
      exact mem_filter.mpr ⟨mem_univ _,by rw [eq]; exact ⟨diff.symm,Or.inr hp⟩⟩
    have away : row q ∉ T := fun h => hq (sub.1 h)
    have pn : row p ∉ T := notMem_erase _ _
    have ps : p ∉ external F P c T := fun h =>
      (mem_filter.mp h).2.2.elim pn away
    have qs : q ∉ external F P c T := by
      intro h
      have u := (mem_filter.mp h).2.2
      rw [eq] at u
      exact u.elim away pn
    have sep : p ≠ q := fun h => diff (congrArg row h)
    have incl : external F P c T ⊆ external F P c S := by
      intro t ht
      obtain ⟨m,u,v⟩ := mem_filter.mp ht
      exact mem_filter.mpr ⟨m,u,v.imp (@sub.1 _) (@sub.1 _)⟩
    have bigger := card_le_card (insert_subset px (insert_subset qx incl))
    rw [card_insert_of_notMem (by simp [sep,ps]),card_insert_of_notMem qs] at bigger
    have size : T.card = S.card-1 := card_erase_of_mem hp
    omega
def inside (c : C) := univ.filter fun p => row p = row (step F P c p)

theorem internal_ends (won : bad F P = ∅) (c : C) :
    (inside F P c).card ≤ 12 := by
  let S : Finset (Option Block) := univ.erase none
  have hs : S.card = 11 := by decide +kernel
  have he := enough F P (c := c) won S (by decide +kernel)
  have le := card_le_card (show external F P c S ⊆
      univ.filter fun p => ¬ row p = row (step F P c p) from
    fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.1⟩)
  have both := card_filter_add_card_filter_not (s := univ)
    (fun p => row p = row (step F P c p))
  have n : (univ : Finset (Option Port)).card = 34 := by decide +kernel
  unfold inside
  omega

end WildExchange.Double

/-! # A forcing exchange for every ordinary position -/

namespace WildExchange.Double
open Finset WildFour

variable {V C : Type*} (F : Factorization V C) (P : Layout V)

def left (p : Port) : Port := (p.1,p.2+1)
def right (p : Port) : Port := (p.1,p.2+2)
def label (p : Port) := F.colour (P (some (left p))) (P (some (right p)))

private theorem different : ∀ p, left p ≠ right p := by decide +kernel

theorem edge (p : Port) :
    step F P (label F P p) (some (left p)) = some (right p) := by
  have other := P.injective.ne (Option.some_injective _ |>.ne (different p))
  unfold step
  rw [(F.edge _ _ _ other).mp (show _ = label F P p from rfl), P.symm_apply_apply]

theorem edge' (p : Port) :
    step F P (label F P p) (some (right p)) = some (left p) := by
  rw [← edge F P p,twice]

def target (p : Port) : Port :=
  (step F P (label F P p) none).getD p

theorem target_eq (p : Port) :
    step F P (label F P p) none = some (target F P p) := by
  have away : step F P (label F P p) none ≠ none :=
    fun h => F.ne _ _ (P.symm_apply_eq.mp h)
  unfold target
  cases h : step F P (label F P p) none with
  | none => exact (away h).elim
  | some q => rfl

theorem misses (p : Port) : target F P p ≠ left p ∧ target F P p ≠ right p := by
  have h := twice F P (label F P p) none
  rw [target_eq] at h
  constructor <;> intro z <;> rw [z] at h
  · rw [edge] at h
    cases h
  · rw [edge'] at h
    cases h

private theorem candidates : ∀ p q : Port, q.1 = p.1 →
    q = p ∨ q = left p ∨ q = right p := by decide +kernel

variable [Fintype C]

theorem isolates (p : Port) (c : C) (h : step F P c none = some p)
    (e : step F P c (some (left p)) = some (right p)) :
    c ∈ bad F P := by
  have e' := twice F P c (some (left p))
  have h' := twice F P c none
  rw [e] at e'
  rw [h] at h'
  refine (mem_bad _ _ _).mpr ⟨{none,some p.1},⟨none,by simp⟩,?_,?_⟩
  · intro eq
    have le : ({none,some p.1} : Finset (Option Block)).card ≤ 2 :=
      (card_insert_le _ _).trans (by simp)
    rw [eq] at le
    exact (by decide +kernel : ¬ (univ : Finset (Option Block)).card ≤ 2) le
  rintro (_|q) hq
  · change row (step F P c none) ∈ _
    simp [h,row]
  have same : q.1 = p.1 := by simpa using hq
  change row (step F P c (some q)) ∈ _
  rcases candidates _ _ same with rfl|rfl|rfl
  · simp [h',row]
  · simp [e,row,right]
  · simp [e',row,left]

theorem away (won : bad F P = ∅) (p : Port) : (target F P p).1 ≠ p.1 := by
  intro eq
  obtain ⟨a,b⟩ := misses F P p
  have h := (candidates _ _ eq).resolve_right (not_or.mpr ⟨a,b⟩)
  have member := isolates F P p _ ((target_eq F P p).trans (congrArg some h)) (edge F P p)
  simp [won] at member
def incoming (q : Port) := univ.filter fun p => target F P p = q

private theorem first_unique : Function.Injective left := by
  intro p q h
  exact (by decide +kernel : ∀ a b : Port, left a = left b → a = b) p q h

private theorem last_unique : Function.Injective right := by
  intro p q h
  exact (by decide +kernel : ∀ a b : Port, right a = right b → a = b) p q h

private theorem ordered : ∀ a b : Port, left a = right b → right a ≠ left b := by
  decide +kernel

/-- Each colour can supply at most six edges inside triples of a win.
Each destination point determines the colour by its edge to the root. -/
theorem at_most_six (won : bad F P = ∅) (q : Port) :
    (incoming F P q).card ≤ 6 := by
  let c := F.colour (P none) (P (some q))
  have lab (p) (hp : p ∈ incoming F P q) : label F P p = c := by
    have eq := target_eq F P p
    rw [(mem_filter.mp hp).2] at eq
    exact ((F.edge _ _ _ (P.injective.ne (by simp))).mpr
      (P.symm_apply_eq.mp eq)).symm
  let X := (incoming F P q).image fun p => some (left p)
  let Y := (incoming F P q).image fun p => some (right p)
  have sep : Disjoint X Y := by
    apply disjoint_left.mpr
    rintro x hx hy
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨r,hr,eq⟩ := mem_image.mp hy
    have le := edge F P p
    have ri := edge' F P r
    rw [lab _ hp] at le
    rw [lab _ hr,eq,le] at ri
    exact ordered _ _ (Option.some.inj eq.symm) (Option.some.inj ri)
  have incl : X ∪ Y ⊆ inside F P c := by
    intro v hv
    rcases mem_union.mp hv with h|h
    · obtain ⟨p,hp,rfl⟩ := mem_image.mp h
      exact mem_filter.mpr ⟨mem_univ _,by rw [← lab _ hp,edge]; rfl⟩
    · obtain ⟨p,hp,rfl⟩ := mem_image.mp h
      exact mem_filter.mpr ⟨mem_univ _,by rw [← lab _ hp,edge']; rfl⟩
  have n := (card_le_card incl).trans (internal_ends F P won c)
  rw [card_union_of_disjoint sep] at n
  have a : X.card = (incoming F P q).card :=
    card_image_of_injective _ ((Option.some_injective _).comp first_unique)
  have b : Y.card = (incoming F P q).card :=
    card_image_of_injective _ ((Option.some_injective _).comp last_unique)
  omega

end WildExchange.Double
