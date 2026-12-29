import Conjectures.RamaniCrownBlocks.Basic
import Mathlib.Combinatorics.Configuration

/-!
# Blocks cut out of a projective plane

The lines of a finite projective plane, as sets of points, and the two families of blocks in the
theorem: a plane with part of a pencil removed (`pencilBlock`, `pencilSet`), and a plane with nine
of ten lines in general position removed (`arcBlock`, `arcSet`).
-/

open Finset Configuration

namespace RamaniCrownBlocks

variable {P L : Type*} [Fintype P] [Fintype L] [Membership P L]

open Classical in
/-- The set of points on a line. -/
noncomputable def lineSet (P : Type*) {L : Type*} [Fintype P] [Membership P L] (l : L) :
    Finset P := {p | p ∈ l}

omit [Fintype L] in
@[simp] lemma mem_lineSet {p : P} {l : L} : p ∈ lineSet P l ↔ p ∈ l := by simp [lineSet]

open Classical in
/-- The lines avoiding `o` together with the lines in `S`, as sets of points. -/
noncomputable def pencilBlock (o : P) (S : Finset L) : Finset (Finset P) :=
  ({l : L | o ∉ l ∨ l ∈ S} : Finset L).image (lineSet P)

open Classical in
/-- The points other than `o` on the lines in `S`. -/
noncomputable def pencilSet (o : P) (S : Finset L) : Finset P :=
  {p | p ≠ o ∧ ∃ l ∈ S, p ∈ l}

open Classical in
/-- The lines left after deleting every member of `D` except `F`, as sets of points. -/
noncomputable def arcBlock (P : Type*) {L : Type*} [Fintype P] [Fintype L] [Membership P L]
    (D : Finset L) (F : L) : Finset (Finset P) :=
  ({l : L | l ∉ D ∨ l = F} : Finset L).image (lineSet P)

open Classical in
/-- The points that are not the intersection of two deleted lines, where the deleted lines are the
members of `D` other than `F`. -/
noncomputable def arcSet (P : Type*) {L : Type*} [Fintype P] [Membership P L]
    (D : Finset L) (F : L) : Finset P :=
  {p | ¬ ∃ l ∈ D, ∃ l' ∈ D, l ≠ F ∧ l' ≠ F ∧ l ≠ l' ∧ p ∈ l ∧ p ∈ l'}

lemma mem_pencilBlock {o : P} {S : Finset L} {E : Finset P} :
    E ∈ pencilBlock o S ↔ ∃ l : L, (o ∉ l ∨ l ∈ S) ∧ lineSet P l = E := by
  simp [pencilBlock]

omit [Fintype L] in
lemma mem_pencilSet {o : P} {S : Finset L} {p : P} :
    p ∈ pencilSet o S ↔ p ≠ o ∧ ∃ l ∈ S, p ∈ l := by simp [pencilSet]

lemma mem_arcBlock {D : Finset L} {F : L} {E : Finset P} :
    E ∈ arcBlock P D F ↔ ∃ l : L, (l ∉ D ∨ l = F) ∧ lineSet P l = E := by
  simp [arcBlock]

omit [Fintype L] in
lemma mem_arcSet {D : Finset L} {F : L} {p : P} : p ∈ arcSet P D F ↔
    ¬ ∃ l ∈ D, ∃ l' ∈ D, l ≠ F ∧ l' ≠ F ∧ l ≠ l' ∧ p ∈ l ∧ p ∈ l' := by simp [arcSet]

/-! ### Counting in a plane -/

section Plane

variable [ProjectivePlane P L] [DecidableEq P]

omit [Fintype L] [DecidableEq P] in
lemma card_lineSet [Finite L] (l : L) : #(lineSet P l) = ProjectivePlane.order P L + 1 := by
  rw [← ProjectivePlane.pointCount_eq P l, pointCount, ← Nat.card_eq_finsetCard]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun p => mem_lineSet)

omit [DecidableEq P] in
open Classical in
lemma card_lines_through (p : P) :
    #({l : L | p ∈ l} : Finset L) = ProjectivePlane.order P L + 1 := by
  rw [← ProjectivePlane.lineCount_eq L p, lineCount, ← Nat.card_eq_finsetCard]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun p => by simp)

omit [Fintype L] in
lemma card_lineSet_inter {l l' : L} (h : l ≠ l') : #(lineSet P l ∩ lineSet P l') = 1 := by
  obtain ⟨p, hp, hu⟩ := HasPoints.existsUnique_point P L l l' h
  rw [card_eq_one]
  refine ⟨p, ?_⟩
  ext x
  simp only [mem_inter, mem_lineSet, mem_singleton]
  exact ⟨fun hx => hu x hx, by rintro rfl; exact hp⟩

omit [Fintype L] [DecidableEq P] in
lemma lineSet_injective [Finite L] : Function.Injective (lineSet P (L := L)) := by
  classical
  intro l l' h
  by_contra hne
  have h1 := card_lineSet_inter (P := P) hne
  rw [h, inter_self, card_lineSet] at h1
  have := ProjectivePlane.one_lt_order P L
  omega

open Classical in
/-- Any nonempty set of lines is a block. -/
lemma isBlock_lines {A : Finset L} (hA : A.Nonempty) :
    IsBlock (ProjectivePlane.order P L + 1) (A.image (lineSet P)) := by
  refine ⟨hA.image _, fun E hE => ?_, fun E hE F hF hne => ?_⟩
  · obtain ⟨l, -, rfl⟩ := mem_image.1 hE
    exact card_lineSet l
  · obtain ⟨l, -, rfl⟩ := mem_image.1 hE
    obtain ⟨l', -, rfl⟩ := mem_image.1 hF
    exact card_lineSet_inter fun h => hne (by rw [h])

omit [Fintype P] [DecidableEq P] in
open Classical in
/-- Two distinct points lie on just one common line. -/
lemma card_lines_two {p p' : P} (h : p ≠ p') : #({l : L | p ∈ l ∧ p' ∈ l} : Finset L) = 1 := by
  obtain ⟨l, hl, hu⟩ := HasLines.existsUnique_line P L p p' h
  rw [card_eq_one]
  refine ⟨l, ?_⟩
  ext x
  simp only [mem_filter, mem_univ, true_and, mem_singleton]
  exact ⟨fun hx => hu x hx, by rintro rfl; exact hl⟩

omit [DecidableEq P] in
open Classical in
lemma card_lines_avoiding (o : P) :
    #({l : L | o ∉ l} : Finset L) = ProjectivePlane.order P L ^ 2 := by
  have h1 := card_filter_add_card_filter_not (s := (univ : Finset L)) (fun l => o ∈ l)
  rw [card_lines_through, card_univ, ProjectivePlane.card_lines P L] at h1
  omega

omit [DecidableEq P] in
open Classical in
/-- A point other than `o` lies on `q` lines that avoid `o`. -/
lemma card_lines_through_avoiding {o p : P} (h : p ≠ o) :
    #({l : L | o ∉ l ∧ p ∈ l} : Finset L) = ProjectivePlane.order P L := by
  have h1 := card_filter_add_card_filter_not (s := ({l : L | p ∈ l} : Finset L)) (fun l => o ∈ l)
  rw [card_lines_through, filter_filter, filter_filter, card_lines_two h] at h1
  simp only [and_comm (a := p ∈ _)] at h1
  omega

/-! ### The restored pencil -/

section Pencil

variable {o : P} {S : Finset L} (hS : ∀ l ∈ S, o ∈ l)

omit [Fintype P] [Fintype L] [DecidableEq P] in
lemma pencilBlock_nonempty :
    ({l : L | o ∉ l ∨ l ∈ S} : Set L).Nonempty := by
  obtain ⟨l, hl⟩ := Nondegenerate.exists_line (P := P) (L := L) o
  exact ⟨l, .inl hl⟩

lemma isBlock_pencil : IsBlock (ProjectivePlane.order P L + 1) (pencilBlock o S) := by
  classical
  obtain ⟨l, hl⟩ := pencilBlock_nonempty (P := P) (L := L) (o := o) (S := S)
  have := isBlock_lines (P := P) (A := ({l : L | o ∉ l ∨ l ∈ S} : Finset L)) ⟨l, by simpa using hl⟩
  convert this
  ext E
  simp [mem_pencilBlock]

omit [DecidableEq P] in
include hS in
lemma card_pencilBlock : #(pencilBlock o S) = ProjectivePlane.order P L ^ 2 + #S := by
  classical
  rw [pencilBlock, card_image_of_injective _ lineSet_injective, ← card_lines_avoiding (L := L) o,
    ← card_union_of_disjoint]
  · congr 1; ext l; simp
  · rw [disjoint_left]
    intro l hl hl'
    exact (mem_filter.1 hl).2 (hS l hl')

omit [DecidableEq P] in
include hS in
lemma card_pencilSet : #(pencilSet o S) = #S * ProjectivePlane.order P L := by
  classical
  have h1 : pencilSet o S = S.biUnion fun l => (lineSet P l).erase o := by
    ext p; simp [mem_pencilSet]; tauto
  rw [h1, card_biUnion]
  · rw [sum_congr rfl fun l hl => by
      rw [card_erase_of_mem (mem_lineSet.2 (hS l hl)), card_lineSet, Nat.add_sub_cancel]]
    simp
  · intro l hl l' hl' hne
    rw [Function.onFun, disjoint_left]
    intro p hp hp'
    simp only [mem_erase, mem_lineSet] at hp hp'
    exact (Nondegenerate.eq_or_eq hp.2 (hS l hl) hp'.2 (hS l' hl')).elim hp.1 hne

lemma mem_points_pencil {p : P} (hp : p ≠ o) : p ∈ points (pencilBlock o S) := by
  classical
  have h1 := card_lines_through_avoiding (L := L) hp
  have h2 := ProjectivePlane.one_lt_order P L
  obtain ⟨l, hl⟩ := card_pos.1 (by rw [h1]; omega)
  simp only [mem_filter, mem_univ, true_and] at hl
  exact mem_points.2 ⟨_, mem_pencilBlock.2 ⟨l, .inl hl.1, rfl⟩, mem_lineSet.2 hl.2⟩

/-- An `h`-fold transversal of a family that contains all lines avoiding `o` has at least `h q`
points. -/
lemma le_card_transversal {h : ℕ} {C : Finset P}
    (hC : ∀ l : L, o ∉ l → h ≤ #(lineSet P l ∩ C)) : h * ProjectivePlane.order P L ≤ #C := by
  classical
  have h1 := sum_card_inter (({l : L | o ∉ l} : Finset L).image (lineSet P)) (C.erase o)
  have h2 : ∀ E ∈ ({l : L | o ∉ l} : Finset L).image (lineSet P), h ≤ #(E ∩ C.erase o) := by
    intro E hE
    obtain ⟨l, hl, rfl⟩ := mem_image.1 hE
    have hl := (mem_filter.1 hl).2
    rw [inter_erase, erase_eq_of_notMem (by simp [hl])]
    exact hC l hl
  have h3 : ∀ p ∈ C.erase o,
      #{F ∈ ({l : L | o ∉ l} : Finset L).image (lineSet P) | p ∈ F} =
        ProjectivePlane.order P L := by
    intro p hp
    rw [← card_lines_through_avoiding (L := L) (ne_of_mem_erase hp), filter_image,
      card_image_of_injective _ lineSet_injective, filter_filter]
    simp
  have h4 := sum_le_sum h2
  rw [h1, sum_congr rfl h3, sum_const, sum_const, card_image_of_injective _ lineSet_injective,
    card_lines_avoiding, smul_eq_mul, smul_eq_mul] at h4
  have h5 := card_erase_le (s := C) (a := o)
  have h6 := ProjectivePlane.one_lt_order P L
  refine le_trans (Nat.le_of_mul_le_mul_right (c := ProjectivePlane.order P L) ?_ (by omega)) h5
  linarith

include hS in
/-- The pencil set is a minimum `h`-fold transversal of any family of lines between the truncated
plane and the plane with the `h` lines of `S` restored. -/
lemma isMinTransversal_pencil {S' : Finset L} (hS' : S' ⊆ S)
    (hq : #S ≤ ProjectivePlane.order P L) :
    IsMinTransversal #S (pencilBlock o S') (pencilSet o S) := by
  classical
  refine ⟨⟨fun p hp => mem_points_pencil (mem_pencilSet.1 hp).1, fun E hE => ?_⟩, fun C hC => ?_⟩
  · obtain ⟨l, hl, rfl⟩ := mem_pencilBlock.1 hE
    by_cases hol : o ∈ l
    · have hlS := hS' (hl.resolve_left (not_not_intro hol))
      have h1 : (lineSet P l).erase o ⊆ lineSet P l ∩ pencilSet o S := by
        intro p hp
        rw [mem_erase, mem_lineSet] at hp
        exact mem_inter.2 ⟨mem_lineSet.2 hp.2, mem_pencilSet.2 ⟨hp.1, l, hlS, hp.2⟩⟩
      have h2 := card_le_card h1
      rw [card_erase_of_mem (mem_lineSet.2 hol), card_lineSet] at h2
      omega
    · have hne : ∀ s ∈ S, l ≠ s := fun s hs h => hol (h ▸ hS s hs)
      have hex : ∀ s ∈ S, ∃ p : P, p ∈ l ∧ p ∈ s := fun s hs =>
        (HasPoints.existsUnique_point P L l s (hne s hs)).exists
      have : Nonempty P := ⟨o⟩
      choose! g hg using hex
      refine card_le_card_of_injOn g (fun s hs => ?_) (fun s hs s' hs' he => ?_)
      · have h1 := hg s hs
        refine mem_coe.2 (mem_inter.2 ⟨mem_lineSet.2 h1.1, mem_pencilSet.2 ⟨?_, s, hs, h1.2⟩⟩)
        intro h; exact hol (h ▸ h1.1)
      · have h1 := hg s hs
        have h2 := hg s' hs'
        rw [← he] at h2
        exact (Nondegenerate.eq_or_eq h1.2 (hS s hs) h2.2 (hS s' hs')).resolve_left
          fun h => hol (h ▸ h1.1)
  · rw [card_pencilSet hS]
    exact le_card_transversal fun l hl => hC.2 _ (mem_pencilBlock.2 ⟨l, .inl hl, rfl⟩)

end Pencil

end Plane

/-! ### Pairs that arise from a plane -/

universe u

/-- `(G, B)` arises, up to relabelling, from a projective plane of order `q` by keeping the lines
that avoid a point `o` and `h` lines through `o`; the points of `B` are those of the `h` lines,
without `o`. -/
def IsPencilPair {V : Type u} (q h : ℕ) (G : Finset (Finset V)) (B : Finset V) : Prop :=
  ∃ (P L : Type u) (_ : Fintype P) (_ : Fintype L) (_ : Membership P L)
    (_ : ProjectivePlane P L) (o : P) (S : Finset L) (f : P ↪ V),
    ProjectivePlane.order P L = q ∧ #S = h ∧ (∀ l ∈ S, o ∈ l) ∧
      G = relabel f (pencilBlock o S) ∧ B = (pencilSet o S).map f

open Classical in
/-- `(G, B)` arises, up to relabelling, from ten lines `D` of a projective plane of order eight, no
three of them concurrent, and one member `F` of `D`: `G` consists of the lines outside `D` and `F`,
and `B` is the complement of the pairwise intersections of the nine deleted lines. -/
def IsArcPair {V : Type u} (G : Finset (Finset V)) (B : Finset V) : Prop :=
  ∃ (P L : Type u) (_ : Fintype P) (_ : Fintype L) (_ : Membership P L)
    (_ : ProjectivePlane P L) (D : Finset L) (F : L) (f : P ↪ V),
    ProjectivePlane.order P L = 8 ∧ #D = 10 ∧ (∀ p : P, #{l ∈ D | p ∈ l} ≤ 2) ∧ F ∈ D ∧
      G = relabel f (arcBlock P D F) ∧ B = (arcSet P D F).map f

end RamaniCrownBlocks
