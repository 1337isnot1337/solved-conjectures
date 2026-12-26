import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Hom.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Profiles and interpolation for independent twins

The main lower-band statement is twin_band. We work with finite directed
walks. A triple lies on a shortest path in a specified order precisely when
its two subwalks concatenate to a walk with no shorter competitor. -/

/-! Directed general position and the profiles of an independent twin class. -/

namespace GPInterval
open Finset
noncomputable section

variable {V X Y : Type*}

abbrev Profile (X Y : Type*) := X → Finset Y

def Passage (P : Profile X Y) (a b : Y) : Prop := ∃ i, a ∉ P i ∧ b ∈ P i

def SameExcept {α β : Type*} (f g : α → β) (i : α) : Prop :=
  ∀ j, j ≠ i → f j = g j

def heads [Fintype Y] (P : Profile X Y) (i : X) : Finset Y := by
  classical
  exact univ.filter fun b => b ∈ P i ∧
    ∃ a, a ∉ P i ∧ ∀ j, a ∉ P j → b ∈ P j → j = i

def Reduced [Fintype Y] (P : Profile X Y) : Prop :=
  ∀ i y, y ∈ P i → ∃ b ∈ heads P i, ∀ j, b ∈ P j → y ∈ P j

def mass [Fintype X] (P : Profile X Y) : ℕ := ∑ i, (P i).card

/-- Any three chosen vertices with nonempty profiles have incomparable
endpoint profiles in each order. Empty profiles correspond to sinks. -/
def Selectable (P : Profile X Y) (S : Finset X) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, i ≠ j → j ≠ k → i ≠ k →
    (P i).Nonempty → (P j).Nonempty → (P k).Nonempty → ¬ P i ⊆ P k

abbrev Arcs (V : Type*) := V → V → Prop

def Walk (D : Arcs V) : ℕ → V → V → Prop
  | 0, x, y => x = y
  | n + 1, x, y => ∃ z, D x z ∧ Walk D n z y

def Between (D : Arcs V) (x y z : V) : Prop :=
  ∃ m n, Walk D m x y ∧ Walk D n y z ∧ ∀ k < m+n, ¬ Walk D k x z

def General (D : Arcs V) (S : Finset V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x ≠ y → y ≠ z → x ≠ z → ¬ Between D x y z

def score [Fintype V] (D : Arcs V) : ℕ := by
  classical
  exact (univ.powerset.filter (General D)).sup Finset.card

def Outside (D E : Arcs V) (v : V) : Prop :=
  ∀ a b, a ≠ v → b ≠ v → (D a b ↔ E a b)

def SameWalk (D E : Arcs V) (v : V) : Prop :=
  ∀ a b, a ≠ v → b ≠ v → ∀ n, Walk D n a b ↔ Walk E n a b

def Incidence (D : Arcs V) (x : X ↪ V) (y : Y ↪ V) (P : Profile X Y) : Prop :=
  ∀ i v, (D (x i) v ↔ ∃ b ∈ P i, v = y b) ∧ (D v (x i) ↔ ∃ a, a ∉ P i ∧ v = y a)

def Orients (U D : Arcs V) : Prop :=
  ∀ v w, (D v w → U v w) ∧ (D v w → ¬ D w v) ∧ (U v w → D v w ∨ D w v)

def Frame (F : Profile X Y → Arcs V) (x : X ↪ V) (y : Y ↪ V) : Prop :=
  (∀ P, Incidence (F P) x y P) ∧ ∀ P Q i, SameExcept P Q i → Outside (F P) (F Q) (x i)

end
end GPInterval

/-!
# Shrinking a twin profile

Keep the upward closure of the heads of private passages, using the preorder
defined by containment of the columns of the original profile family.
-/

namespace GPInterval

open Finset

variable {X Y : Type*}

private theorem head_iff [Fintype Y] {P : Profile X Y} {i : X} {b : Y} :
    b ∈ heads P i ↔ b ∈ P i ∧ ∃ a, a ∉ P i ∧ ∀ j, a ∉ P j → b ∈ P j → j = i := by
  simp [heads]

/-- Unless all profiles are reduced, one can shrink a single profile while
preserving every ordered two-step passage through the twin class. -/
theorem shrink [Fintype X] [Fintype Y] (P : Profile X Y) (h : ¬ Reduced P) :
    ∃ (Q : Profile X Y) (i : X), SameExcept P Q i ∧
      (∀ a b, Passage P a b ↔ Passage Q a b) ∧ mass Q < mass P := by
  classical
  obtain ⟨i, hi⟩ := not_forall.mp h
  obtain ⟨y, hy⟩ := not_forall.mp hi
  obtain ⟨hyP, hyout⟩ := not_imp.mp hy
  let T : Finset Y := univ.filter fun z => ∃ b ∈ heads P i, ∀ j, b ∈ P j → z ∈ P j
  have mem (z : Y) : z ∈ T ↔ ∃ b ∈ heads P i, ∀ j, b ∈ P j → z ∈ P j := by
    simp [T]
  have sub : T ⊆ P i := by
    intro z hz
    obtain ⟨b, hb, himp⟩ := (mem z).mp hz
    exact himp i (head_iff.mp hb).1
  let Q : Profile X Y := Function.update P i T
  have self : Q i = T := Function.update_self i T P
  have same : SameExcept P Q i := fun _ hj => (Function.update_of_ne hj T P).symm
  refine ⟨Q, i, same, ?_, ?_⟩
  · intro a b
    constructor
    · intro hab
      -- An unchanged witness suffices unless the passage is private to i.
      by_cases hother : ∃ j, j ≠ i ∧ a ∉ P j ∧ b ∈ P j
      · obtain ⟨j, hj, ha, hb⟩ := hother
        exact ⟨j, by rwa [← same j hj], by rwa [← same j hj]⟩
      have unique (j : X) (ha : a ∉ P j) (hb : b ∈ P j) : j = i := by
        by_contra hj
        exact hother ⟨j, hj, ha, hb⟩
      obtain ⟨j, ha, hb⟩ := hab
      have := unique j ha hb
      subst j
      have head : b ∈ heads P i := head_iff.mpr ⟨hb, a, ha, unique⟩
      refine ⟨i, ?_, ?_⟩
      · rw [self]
        exact fun h => ha (sub h)
      · rw [self]
        exact (mem b).mpr ⟨b, head, fun _ h => h⟩
    · rintro ⟨j, ha, hb⟩
      by_cases hj : j = i
      · subst j
        rw [self] at ha hb
        obtain ⟨c, hc, hcb⟩ := (mem b).mp hb
        -- If b always implied a, then so would its generating head c.
        by_contra hnew
        apply ha
        refine (mem a).mpr ⟨c, hc, ?_⟩
        intro k hck
        by_contra hak
        exact hnew ⟨k, hak, hcb k hck⟩
      · exact ⟨j, by rwa [same j hj], by rwa [same j hj]⟩
  · unfold mass
    apply sum_lt_sum
    · intro j _
      by_cases hj : j = i
      · subst j
        rw [self]
        exact card_le_card sub
      · rw [same j hj]
    · refine ⟨i, mem_univ i, ?_⟩
      rw [self]
      exact card_lt_card ((ssubset_iff_of_subset sub).mpr ⟨y, hyP, mt (mem y).mp hyout⟩)

end GPInterval

/-!
# Counting private heads in a reduced family of profiles

Each nonempty profile gives weight one to each private head, doubled
when it has just one. That head is then exclusive. All empty profiles
can be added to any selectable family of nonempty profiles.
-/

namespace GPInterval
open Finset

variable {X Y : Type*}

private theorem small_selectable (P : Profile X Y) {S : Finset X} (h : S.card ≤ 2) :
    Selectable P S := by
  intro i hi j hj k hk hij hjk hik
  exact (h.not_gt (two_lt_card.mpr ⟨i, hi, j, hj, k, hk, hij, hik, hjk⟩)).elim

/-- A private passage for the larger profile would also be witnessed
by the smaller one. -/
private theorem incomparable [Fintype Y] (P : Profile X Y) {i j : X} {b : Y}
    (hi : b ∈ heads P i) (hj : b ∈ heads P j) (hne : i ≠ j) : ¬ P i ⊆ P j := by
  classical
  unfold heads at hi hj
  obtain ⟨_, a, ha, hpriv⟩ := (mem_filter.mp hj).2
  exact fun h => hne (hpriv i (fun h' => ha (h h')) (mem_filter.mp hi).2.1)

/-- The only private head of a reduced profile generates the entire
profile, so it cannot be private to another profile. -/
private theorem exclusive [Fintype Y] (P : Profile X Y) (red : Reduced P)
    {i j : X} {b : Y} (hi : b ∈ heads P i) (hone : (heads P i).card = 1)
    (hj : b ∈ heads P j) : i = j := by
  classical
  by_contra h
  apply incomparable P hi hj h
  intro y hy
  obtain ⟨a, ha, hup⟩ := red i y hy
  rw [card_le_one.mp hone.le a ha b hi] at hup
  unfold heads at hj
  exact hup j (mem_filter.mp hj).2.1

/-- At termination a selectable family attains at least twice the
number of profiles divided by the number of labels, rounded up. -/
theorem terminal_count [Fintype X] [Fintype Y] (P : Profile X Y)
    (red : Reduced P) (hy : 2 ≤ Fintype.card Y) {k : ℕ}
    (bound : ∀ S : Finset X, Selectable P S → S.card ≤ k) :
    2 * Fintype.card X ≤ Fintype.card Y * k := by
  classical
  let L := univ.filter fun i => (P i).Nonempty
  have extend (S : Finset X) (hS : S ⊆ L) (hs : Selectable P S) :
      S.card + Lᶜ.card ≤ k := by
    have hd : Disjoint S Lᶜ := disjoint_left.mpr fun _ h h' => mem_compl.mp h' (hS h)
    have restrict (i : X) (hi : i ∈ S ∪ Lᶜ) (h : (P i).Nonempty) : i ∈ S :=
      (mem_union.mp hi).resolve_right
        (fun h' => mem_compl.mp h' (mem_filter.mpr ⟨mem_univ _, h⟩))
    rw [← card_union_of_disjoint hd]
    apply bound
    intro i hi j hj l hl hij hjl hil pi pj pl
    exact hs i (restrict i hi pi) j (restrict j hj pj) l (restrict l hl pl) hij hjl hil pi pj pl
  have hcard : L.card + Lᶜ.card = Fintype.card X := by
    rw [card_compl, Nat.add_sub_of_le (card_le_univ L)]
  by_cases hsmall : L.card ≤ 2
  · have hall := extend L (Subset.refl L) (small_selectable P hsmall)
    rw [hcard] at hall
    exact Nat.mul_le_mul hy hall
  obtain ⟨T, hT, ht⟩ := exists_subset_card_eq (show 2 ≤ L.card by omega)
  have two := extend T hT (small_selectable P ht.le)
  rw [ht] at two
  let weight (i : X) := if (heads P i).card = 1 then 2 else 1
  have row (i : X) (hi : i ∈ L) :
      2 ≤ ∑ b : Y, if b ∈ heads P i then weight i else 0 := by
    obtain ⟨y, hy⟩ := (mem_filter.mp hi).2
    obtain ⟨b, hb, _⟩ := red i y hy
    have hp := card_pos.mpr ⟨b, hb⟩
    rw [← sum_filter, filter_mem_eq_inter, univ_inter,
      sum_const_nat (m := weight i) (fun _ _ => rfl)]
    unfold weight
    split <;> omega
  have column (b : Y) :
      (∑ i ∈ L with b ∈ heads P i, weight i) + Lᶜ.card ≤ k := by
    let S := L.filter fun i => b ∈ heads P i
    by_cases h : ∃ i ∈ S, (heads P i).card = 1
    · obtain ⟨i, hi, hone⟩ := h
      rw [sum_eq_single_of_mem i hi]
      · simpa only [weight, hone, ite_true] using two
      intro j hj hji
      exact (hji (exclusive P red (mem_filter.mp hi).2 hone (mem_filter.mp hj).2).symm).elim
    have hw : ∀ i ∈ S, weight i = 1 := fun i hi =>
      ite_eq_right (fun he => h ⟨i, hi, he⟩)
    rw [sum_const_nat hw, Nat.mul_one]
    apply extend S (filter_subset _ L)
    intro i hi j hj l hl _ _ hil _ _ _
    exact incomparable P (mem_filter.mp hi).2 (mem_filter.mp hl).2 hil
  have lo := sum_le_sum row
  have hi := sum_le_sum (s := univ) (fun b _ => column b)
  simp only [sum_filter, sum_add_distrib, sum_const, nsmul_eq_mul, Nat.cast_id, card_univ] at hi
  rw [sum_comm] at hi
  rw [sum_const_nat (m := 2) (fun _ _ => rfl)] at lo
  have empty := Nat.mul_le_mul_right Lᶜ.card hy
  omega

end GPInterval

/-! Reroute directed walks across a change at one vertex. -/

namespace GPInterval
open Finset
variable {V : Type*} {D E : Arcs V} {v : V}

private theorem walk_transfer (hout : Outside D E v) (hloop : ¬ D v v)
    (htwo : ∀ a b, D a v → D v b → ∃ u, E a u ∧ E u b)
    (a b : V) (ha : a ≠ v) (hb : b ≠ v) (n : ℕ) (h : Walk D n a b) : Walk E n a b := by
  induction n using Nat.strong_induction_on generalizing a with
  | h n ih =>
    cases n with
    | zero => exact h
    | succ n =>
      rw [Walk] at h ⊢
      obtain ⟨w, haw, hwb⟩ := h
      -- A visit to v uses two consecutive arcs. The next vertex is
      -- outside v, so the same argument applies to the remaining walk.
      by_cases hw : w = v
      · subst w
        cases n with
        | zero => exact (hb (show v = b from hwb).symm).elim
        | succ n =>
          rw [Walk] at hwb
          obtain ⟨c, hvc, hcb⟩ := hwb
          have hc : c ≠ v := by
            rintro rfl
            exact hloop hvc
          obtain ⟨u, hau, huc⟩ := htwo a c haw hvc
          refine ⟨u, hau, ?_⟩
          rw [Walk]
          exact ⟨c, huc, ih n (by omega) c hc hcb⟩
      · exact ⟨w, (hout a w ha hw).mp haw, ih n (by omega) w hw hwb⟩

/-- If arcs outside v are unchanged and all two-step passages through v
can be reproduced in each direction, every walk length between two other
vertices is preserved. A replacement passage may use v again. -/
theorem reroute (D E : Arcs V) (v : V) (outside : Outside D E v)
    (loopD : ¬ D v v) (loopE : ¬ E v v)
    (pass : ∀ a b, D a v → D v b → ∃ w, E a w ∧ E w b)
    (back : ∀ a b, E a v → E v b → ∃ w, D a w ∧ D w b) :
    SameWalk D E v := by
  intro a b ha hb n
  exact ⟨walk_transfer outside loopD pass a b ha hb n,
    walk_transfer (fun u w hu hw => (outside u w hu hw).symm) loopE back a b ha hb n⟩

end GPInterval

/-! General position in a finite directed graph.
Preserving walk lengths between vertices outside one exceptional vertex
preserves betweenness on those vertices, even for walks passing through it. -/

namespace GPInterval
open Finset

variable {V : Type*}

/-- The finite maximum is attained, including when the vertex set is empty. -/
theorem score_max [Fintype V] (D : Arcs V) :
    ∃ S : Finset V, General D S ∧ S.card = score D := by
  classical
  have ne : (univ.powerset.filter (General D)).Nonempty :=
    ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by simp [General]⟩⟩
  obtain ⟨S, hS, heq⟩ := exists_mem_eq_sup _ ne card
  exact ⟨S, (mem_filter.mp hS).2, heq.symm⟩

/-- Each general position set gives a lower bound on the score. -/
theorem score_bound [Fintype V] (D : Arcs V) (S : Finset V) (h : General D S) :
    S.card ≤ score D := by
  classical
  unfold score
  exact Finset.le_sup (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ S), h⟩)

/-- Erasing the exceptional vertex from a maximum set in E leaves a
general position set in D. Both subwalks and the absence of shorter walks
transfer between the two graphs. Switching D and E gives the reverse bound. -/
theorem score_step [Fintype V] (D E : Arcs V) (v : V) (h : SameWalk D E v) :
    score E ≤ score D + 1 := by
  classical
  obtain ⟨S, hS, heq⟩ := score_max E
  rw [← heq]
  apply Nat.le_add_of_sub_le
  apply (pred_card_le_card_erase (a := v)).trans
  apply score_bound
  intro x hx y hy z hz hxy hyz hxz
  obtain ⟨hxv, hxs⟩ := mem_erase.mp hx
  obtain ⟨hyv, hys⟩ := mem_erase.mp hy
  obtain ⟨hzv, hzs⟩ := mem_erase.mp hz
  simp only [Between, h x y hxv hyv, h y z hyv hzv, h x z hxv hzv]
  exact hS x hxs y hys z hzs hxy hyz hxz

end GPInterval

/-! General position inside the independent twin class.
The walks may use any vertices of the full orientation. -/

namespace GPInterval
open Finset

variable {V X Y : Type*}

/-- A walk to a different twin must start in the common neighborhood, so
the starting profile is nonempty and at least two arcs are needed. -/
private theorem twin_walk {D : Arcs V} {x : X ↪ V} {y : Y ↪ V} {P : Profile X Y}
    (disj : ∀ i b, x i ≠ y b) (inc : Incidence D x y P)
    {i j : X} {n : ℕ} (ne : x i ≠ x j) (walk : Walk D n (x i) (x j)) :
    (P i).Nonempty ∧ 2 ≤ n := by
  cases n with
  | zero => exact False.elim (ne walk)
  | succ n =>
    obtain ⟨v, hv, rest⟩ := walk
    obtain ⟨b, hb, rfl⟩ := (inc i v).1.mp hv
    refine ⟨⟨b, hb⟩, ?_⟩
    cases n with
    | zero => exact False.elim (disj j b (Eq.symm rest))
    | succ n => omega

/-- In a putative collinear triple the first two profiles are nonempty.
The first profile has a label missing from the last one, even if the
last vertex is a sink. This gives a shortcut of length two. -/
theorem select_general [DecidableEq V] (D : Arcs V) (x : X ↪ V) (y : Y ↪ V)
    (disj : ∀ i b, x i ≠ y b) (P : Profile X Y) (inc : Incidence D x y P)
    (S : Finset X) (sel : Selectable P S) : General D (S.image x) := by
  intro a ha b hb c hc
  obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hb
  obtain ⟨k, hk, rfl⟩ := mem_image.mp hc
  rintro hij hjk hik ⟨m, n, left, right, shortest⟩
  obtain ⟨pi, hm⟩ := twin_walk disj inc hij left
  obtain ⟨pj, hn⟩ := twin_walk disj inc hjk right
  have hdiff : ¬ P i ⊆ P k := by
    intro sub
    exact sel i hi j hj k hk (fun h => hij (congrArg x h))
      (fun h => hjk (congrArg x h)) (fun h => hik (congrArg x h))
      pi pj (pi.mono sub) sub
  obtain ⟨u, hui, huk⟩ := Finset.not_subset.mp hdiff
  exact shortest 2 (by omega) ⟨y u, (inc i _).1.mpr ⟨u, hui, rfl⟩,
    x k, (inc k _).2.mpr ⟨u, huk, rfl⟩, rfl⟩

end GPInterval

/-! Realizing profiles by changing the edges incident with an independent twin class. -/
namespace GPInterval
open Finset

variable {V X Y : Type*}

/-- Orient every edge between the twins and their common neighbours according to
the chosen profile. All other arcs retain the original orientation. -/
theorem build_frame [Fintype Y] (U D : Arcs V) (sym : ∀ v w, U v w ↔ U w v)
    (orient : Orients U D) (x : X ↪ V) (y : Y ↪ V) (disj : ∀ i b, x i ≠ y b)
    (neigh : ∀ i v, U (x i) v ↔ ∃ b, v = y b) :
    ∃ (F : Profile X Y → Arcs V) (P : Profile X Y), Frame F x y ∧
      (∀ Q, Orients U (F Q)) ∧ F P = D := by
  classical
  let F : Profile X Y → Arcs V := fun Q v w =>
    (∃ i, v = x i ∧ ∃ b ∈ Q i, w = y b) ∨
    (∃ i, w = x i ∧ ∃ a, a ∉ Q i ∧ v = y a) ∨
    ((∀ i, v ≠ x i) ∧ (∀ i, w ≠ x i) ∧ D v w)
  have inc (Q : Profile X Y) : Incidence (F Q) x y Q := by
    intro i v
    simp [F, disj, x.injective.eq_iff]
  have off (Q : Profile X Y) (v w : V) (hv : ¬ ∃ i, v = x i) (hw : ¬ ∃ i, w = x i) :
      F Q v w ↔ D v w := by
    have hv' (i : X) : v ≠ x i := fun h => hv ⟨i, h⟩
    have hw' (i : X) : w ≠ x i := fun h => hw ⟨i, h⟩
    simp [F, hv', hw']
  let P : Profile X Y := fun i => univ.filter fun b => D (x i) (y b)
  refine ⟨F, P, ⟨inc, ?_⟩, ?_, ?_⟩
  · intro Q R i eq v w hv hw
    by_cases av : ∃ j, v = x j
    · obtain ⟨j, rfl⟩ := av
      rw [(inc Q j w).1, (inc R j w).1, eq j (fun h => hv (congrArg x h))]
    by_cases aw : ∃ j, w = x j
    · obtain ⟨j, rfl⟩ := aw
      rw [(inc Q j v).2, (inc R j v).2, eq j (fun h => hw (congrArg x h))]
    rw [off Q v w av aw, off R v w av aw]
  · intro Q
    have incident (i : X) (v : V) :
        (F Q (x i) v ∨ F Q v (x i) ↔ U (x i) v) ∧ ¬ (F Q (x i) v ∧ F Q v (x i)) := by
      rw [(inc Q i v).1, (inc Q i v).2, neigh]
      constructor
      · constructor
        · rintro (⟨b, _, rfl⟩ | ⟨b, _, rfl⟩) <;> exact ⟨b, rfl⟩
        · rintro ⟨b, rfl⟩
          by_cases hb : b ∈ Q i
          · exact Or.inl ⟨b, hb, rfl⟩
          · exact Or.inr ⟨b, hb, rfl⟩
      · rintro ⟨⟨b, hb, rfl⟩, ⟨a, ha, e⟩⟩
        exact ha (y.injective e ▸ hb)
    intro v w
    by_cases av : ∃ i, v = x i
    · obtain ⟨i, rfl⟩ := av
      obtain ⟨e, h⟩ := incident i w
      exact ⟨fun a => e.mp (.inl a), fun a b => h ⟨a, b⟩, e.mpr⟩
    by_cases aw : ∃ i, w = x i
    · obtain ⟨i, rfl⟩ := aw
      obtain ⟨e, h⟩ := incident i v
      rw [or_comm, sym (x i) v] at e
      exact ⟨fun a => e.mp (.inl a), fun a b => h ⟨b, a⟩, e.mpr⟩
    rw [off Q v w av aw, off Q w v aw av]
    exact orient v w
  · have init : Incidence D x y P := by
      intro i v
      simp only [P, mem_filter, mem_univ, true_and]
      constructor
      · constructor
        · intro h
          obtain ⟨b, rfl⟩ := (neigh i v).mp ((orient (x i) v).1 h)
          exact ⟨b, h, rfl⟩
        · rintro ⟨b, h, rfl⟩
          exact h
      · constructor
        · intro h
          obtain ⟨b, rfl⟩ := (neigh i v).mp ((sym v (x i)).mp ((orient v (x i)).1 h))
          exact ⟨b, (orient (y b) (x i)).2.1 h, rfl⟩
        · rintro ⟨b, h, rfl⟩
          exact ((orient (x i) (y b)).2.2 ((neigh i _).mpr ⟨b, rfl⟩)).resolve_left h
    funext v w
    apply propext
    by_cases av : ∃ i, v = x i
    · obtain ⟨i, rfl⟩ := av
      exact (inc P i w).1.trans (init i w).1.symm
    by_cases aw : ∃ i, w = x i
    · obtain ⟨i, rfl⟩ := aw
      exact (inc P i v).2.trans (init i v).2.symm
    exact off P v w av aw

end GPInterval

/-! ## Interpolation for an independent twin class

A step changes one profile while preserving two-step passages. This
preserves walks between all other endpoints and costs at most one in
the general position number. Shrinking profiles reaches a reduced family,
where the count of private heads gives the lower bound. -/

namespace GPInterval
open Finset Relation

variable {V X Y : Type*}

/-- A single change of profile preserving all ordered two-step passages. -/
def Change (P Q : Profile X Y) : Prop :=
  ∃ i, SameExcept P Q i ∧ ∀ a b, Passage P a b ↔ Passage Q a b

/-- Repeated shrinking terminates by a strict decrease of total profile size. -/
theorem compress [Fintype X] [Fintype Y] (P : Profile X Y) :
    ∃ Q, ReflTransGen Change P Q ∧ Reduced Q := by
  by_cases h : Reduced P
  · exact ⟨P, .refl, h⟩
  obtain ⟨Q, i, hsame, hpass, hlt⟩ := shrink P h
  obtain ⟨R, hQR, hR⟩ := compress Q
  exact ⟨R, .head ⟨i, hsame, hpass⟩ hQR, hR⟩
termination_by mass P

/-- Along a finite sequence with increases at most one, every integer
between the initial and final values occurs. -/
theorem intermediate {α : Type*} {step : α → α → Prop} (f : α → ℕ)
    (unit : ∀ P Q, step P Q → f Q ≤ f P + 1) {P Q : α}
    (path : ReflTransGen step P Q) {k : ℕ} (lo : f P ≤ k) (hi : k ≤ f Q) :
    ∃ R, ReflTransGen step P R ∧ f R = k := by
  induction path with
  | refl => exact ⟨P, .refl, Nat.le_antisymm lo hi⟩
  | @tail R Q prev last ih =>
    by_cases hr : k ≤ f R
    · exact ih hr
    have := unit R Q last
    exact ⟨Q, .tail prev last, by omega⟩

private theorem transfer {D E : Arcs V} {x : X ↪ V} {y : Y ↪ V}
    {P Q : Profile X Y} (incD : Incidence D x y P) (incE : Incidence E x y Q)
    (pass : ∀ a b, Passage P a b → Passage Q a b) (i : X)
    (u v : V) (inward : D u (x i)) (outward : D (x i) v) :
    ∃ w, E u w ∧ E w v := by
  obtain ⟨a, ha, hu⟩ := (incD i u).2.mp inward
  obtain ⟨b, hb, hv⟩ := (incD i v).1.mp outward
  obtain ⟨j, haj, hbj⟩ := pass a b ⟨i, ha, hb⟩
  exact ⟨x j, (incE j u).2.mpr ⟨a, haj, hu⟩, (incE j v).1.mpr ⟨b, hbj, hv⟩⟩

/-- The changed vertex only affects the score by at most one.
The reverse inequality follows from the symmetry of Change. -/
theorem change_step [Fintype V] {x : X ↪ V} {y : Y ↪ V}
    (disj : ∀ i b, x i ≠ y b) {F : Profile X Y → Arcs V} (frame : Frame F x y)
    (P Q : Profile X Y) (h : Change P Q) : score (F Q) ≤ score (F P) + 1 := by
  obtain ⟨i, hsame, hpass⟩ := h
  have noloop : ∀ R, ¬ F R (x i) (x i) := by
    intro R hv
    obtain ⟨b, _, heq⟩ := (frame.1 R i _).1.mp hv
    exact disj i b heq
  exact score_step _ _ (x i) (reroute _ _ _ (frame.2 P Q i hsame) (noloop P) (noloop Q)
    (transfer (frame.1 P) (frame.1 Q) (fun a b => (hpass a b).mp) i)
    (transfer (frame.1 Q) (frame.1 P) (fun a b => (hpass a b).mpr) i))

/-- The abstract lower band for any score satisfying the two profile rules. -/
theorem profile_band [Fintype X] [Fintype Y] (hy : 2 ≤ Fintype.card Y)
    (value : Profile X Y → ℕ)
    (step : ∀ P Q, Change P Q → value Q ≤ value P + 1)
    (bound : ∀ P S, Selectable P S → S.card ≤ value P) (P : Profile X Y) :
    ∃ Q, ReflTransGen Change P Q ∧ Reduced Q ∧
      2 * Fintype.card X ≤ Fintype.card Y * value Q ∧
      ∀ k, value P ≤ k → k ≤ value Q → ∃ R, ReflTransGen Change P R ∧ value R = k := by
  obtain ⟨Q, path, red⟩ := compress P
  exact ⟨Q, path, red, terminal_count Q red hy (bound Q),
    fun _ lo hi => intermediate value step path lo hi⟩

/-- Let X index independent vertices with the same open neighbourhood,
indexed by Y. From any orientation D, every integer from its score up
to an attained score of at least 2 |X| / |Y| is attained. The graph may
have arbitrary edges and further vertices outside the independent class. -/
theorem twin_band [Fintype V] [Fintype X] [Fintype Y]
    (U D : Arcs V) (sym : ∀ v w, U v w ↔ U w v) (orient : Orients U D)
    (x : X ↪ V) (y : Y ↪ V) (disj : ∀ i b, x i ≠ y b)
    (neigh : ∀ i v, U (x i) v ↔ ∃ b, v = y b) (hy : 2 ≤ Fintype.card Y) :
    ∃ E, Orients U E ∧ score D ≤ score E ∧ 2 * Fintype.card X ≤ Fintype.card Y * score E ∧
      ∀ k, score D ≤ k → k ≤ score E → ∃ H, Orients U H ∧ score H = k := by
  classical
  by_cases enough : 2 * Fintype.card X ≤ Fintype.card Y * score D
  · exact ⟨D, orient, le_rfl, enough, fun _ lo hi => ⟨D, orient, Nat.le_antisymm lo hi⟩⟩
  obtain ⟨F, P, frame, valid, rfl⟩ := build_frame U D sym orient x y disj neigh
  have bound : ∀ Q S, Selectable Q S → S.card ≤ score (F Q) := by
    intro Q S h
    have := score_bound (F Q) (S.image x) (select_general _ x y disj Q (frame.1 Q) S h)
    rwa [card_image_of_injective S x.injective] at this
  obtain ⟨Q, _, _, high, band⟩ :=
    profile_band hy (fun R => score (F R)) (change_step disj frame) bound P
  have rising : score (F P) ≤ score (F Q) := by
    by_contra! h
    exact enough (high.trans (Nat.mul_le_mul_left _ h.le))
  refine ⟨F Q, valid Q, rising, high, fun k lo hi => ?_⟩
  obtain ⟨R, _, heq⟩ := band k lo hi
  exact ⟨F R, valid R, heq⟩

end GPInterval
