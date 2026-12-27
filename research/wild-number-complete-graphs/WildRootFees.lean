import WildFourBase
import WildStructureCount

/-!
# A seven-set receives at most fourteen units

A doubled colour covers four of the seven points. It misses three
ordinary points if it covers the root, and two otherwise. A deletion
costs three units only when its omitted triple and pair are unique
and nested. Five such deletions are impossible by the incidence bound
on triples and pairs. If all six ordinary deletions are productive,
the deletion sum forces every double to avoid the root.
-/

namespace WildFour.Factorization.Rooted
open Finset

variable {V C : Type*} [DecidableEq V] (F : Factorization V C) (z : V)

/-- Ordinary points left uncovered by a colour. -/
def omittedBy (T : Finset V) (c : C) : Finset V := T.erase z \ F.ends T c

variable [Fintype C]

def rootedD (T : Finset V) : Finset C :=
  (F.doubles T).filter fun c => z ∈ F.ends T c

def ordinaryD (T : Finset V) : Finset C :=
  (F.doubles T).filter fun c => z ∉ F.ends T c

/-- One surviving double of each kind, with the omitted pair inside
the omitted triple. -/
def Nested (T : Finset V) (x : V) : Prop :=
  ((rootedD F z T).filter fun c => x ∈ omittedBy F z T c).card = 1 ∧
  ((ordinaryD F z T).filter fun c => x ∈ omittedBy F z T c).card = 1 ∧
  ∀ c ∈ rootedD F z T, x ∈ omittedBy F z T c →
    ∀ d ∈ ordinaryD F z T, x ∈ omittedBy F z T d → omittedBy F z T d ⊆ omittedBy F z T c

instance (T : Finset V) (x : V) : Decidable (Nested F z T x) := by
  unfold Nested
  infer_instance

/-- The number of units paid to T by the deletion of x. -/
def fee (T : Finset V) (x : V) : ℕ :=
  if (F.doubles (T.erase x)).card ≤ 2 then
    if Nested F z T x then 3 else 2
  else 0

variable {T : Finset V}

private theorem omitted_size (h7 : T.card = 7) (root : z ∈ T)
    {c : C} (hc : c ∈ F.doubles T) :
    (omittedBy F z T c).card = if z ∈ F.ends T c then 3 else 2 := by
  have three : (T \ F.ends T c).card = 3 := by
    have sub : F.ends T c ⊆ T := filter_subset ..
    rw [card_sdiff_of_subset sub, h7, (mem_filter.mp hc).2]
  have eq : omittedBy F z T c = (T \ F.ends T c).erase z := by
    ext v
    simp only [omittedBy, mem_sdiff, mem_erase, and_assoc]
  rw [eq]
  split
  · next atRoot =>
    rw [erase_eq_of_notMem (fun h => (mem_sdiff.mp h).2 atRoot), three]
  · next away =>
    rw [card_erase_of_mem (mem_sdiff.mpr ⟨root, away⟩), three]

private theorem nested_count (h7 : T.card = 7) (root : z ∈ T)
    {E : Finset V} (sub : E ⊆ T.erase z)
    (nested : ∀ x ∈ E, Nested F z T x) : E.card ≤ 4 := by
  refine WildStructureCount.atMostFour (T.erase z) E (rootedD F z T) (ordinaryD F z T)
    (omittedBy F z T) (omittedBy F z T) (by rw [card_erase_of_mem root, h7]) sub
    ?_ ?_ (fun _ h => (nested _ h).1) (fun _ h => (nested _ h).2.1)
    (fun _ h => (nested _ h).2.2)
  · intro c hc
    obtain ⟨hd, atRoot⟩ := mem_filter.mp hc
    exact ⟨sdiff_subset, (omitted_size F z h7 root hd).trans (ite_eq_left atRoot)⟩
  intro c hc
  obtain ⟨hd, away⟩ := mem_filter.mp hc
  exact (omitted_size F z h7 root hd).trans (ite_eq_right away)

private theorem all_ordinary (nc : Fintype.card C = 15) (h7 : T.card = 7)
    (root : z ∈ T) (nt : F.NoTriple T)
    (good : ∀ x ∈ T.erase z, (F.doubles (T.erase x)).card ≤ 2) :
    (rootedD F z T).card = 0 := by
  have survive : F.doubles (T.erase z) ⊆ ordinaryD F z T := by
    intro c hc
    have four := (mem_filter.mp hc).2
    have eq := F.insert_count (notMem_erase z T) c
    simp only [insert_erase root, four, mem_erase, and_iff_right (F.ne c z)] at eq
    have away : F.mate c z ∉ T := by
      intro inside
      rw [ite_eq_left inside] at eq
      have := nt c
      omega
    rw [ite_eq_right away] at eq
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, eq⟩, fun h => away (mem_filter.mp h).2⟩
  have le := card_le_card survive
  have split : (rootedD F z T).card + (ordinaryD F z T).card = (F.doubles T).card :=
    card_filter_add_card_filter_not (fun c => z ∈ F.ends T c)
  have small := sum_le_sum good
  rw [sum_const, card_erase_of_mem root, h7, nsmul_eq_mul, Nat.cast_id] at small
  have total := F.deletion_sum h7 nt
  rw [← add_sum_erase _ _ root] at total
  have mass := F.relation nt
  rw [nc, h7] at mass
  omega

/-- The six ordinary deletions of one seven-set together receive at
most fourteen units. -/
theorem fee_cap (nc : Fintype.card C = 15) (h7 : T.card = 7)
    (root : z ∈ T) (nt : F.NoTriple T) :
    (∑ x ∈ T.erase z, fee F z T x) ≤ 14 := by
  let D := (T.erase z).filter fun x => (F.doubles (T.erase x)).card ≤ 2
  have sub : D ⊆ T.erase z := filter_subset _ _
  have six : (T.erase z).card = 6 := by rw [card_erase_of_mem root, h7]
  have same : ∑ x ∈ D, fee F z T x = ∑ x ∈ T.erase z, fee F z T x := by
    refine sum_subset sub ?_
    intro x hx out
    have bad : ¬ (F.doubles (T.erase x)).card ≤ 2 :=
      fun h => out (mem_filter.mpr ⟨hx, h⟩)
    rw [fee, ite_eq_right bad]
  rw [← same]
  refine WildStructureCount.cap D (fee F z T) ((card_le_card sub).trans_eq six) ?_ ?_ ?_
  · intro x hx
    rw [fee, ite_eq_left (mem_filter.mp hx).2]
    split <;> decide
  · refine nested_count F z h7 root ((filter_subset _ _).trans sub) ?_
    intro x hx
    obtain ⟨inside, three⟩ := mem_filter.mp hx
    rw [fee, ite_eq_left (mem_filter.mp inside).2] at three
    split at three
    · assumption
    contradiction
  intro full x hx
  have eq := eq_of_subset_of_card_le sub (six.trans full.symm).le
  have good := all_ordinary F z nc h7 root nt
    (fun y h => (mem_filter.mp (show y ∈ D from eq.symm ▸ h)).2)
  have no : ¬ Nested F z T x := by
    intro hit
    have le := card_le_card
      (filter_subset (fun c => x ∈ omittedBy F z T c) (rootedD F z T))
    rw [hit.1, good] at le
    omega
  rw [fee, ite_eq_left (mem_filter.mp hx).2, ite_eq_right no]

end WildFour.Factorization.Rooted
