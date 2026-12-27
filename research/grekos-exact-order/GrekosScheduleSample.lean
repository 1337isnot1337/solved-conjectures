import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma

/-!
# One guard for incomplete rows of different lengths

We generalize the pair sampling argument in GrekosSixSample. The row
key identifies a family sharing one selection. A versioned row uses its
identifier, and an unversioned row always uses the zero word. A separate
prescription may force any chosen row to use a constant slot at all
sampled values, even those absent from the given occurrences.
-/

namespace GrekosSchedule
open Finset

abbrev Bits (b : ℕ) := Fin b → Bool
abbrev budget (m : ℕ) := (2*m).choose 2
abbrev Probe (m b : ℕ) := Fin (budget m) → Option (Fin b)

variable {m b : ℕ}

def sampled (p : Probe m b) (w : Bits b) : Bits (budget m) :=
  fun i => (p i).elim false w

/-- One bit per unordered pair distinguishes all the listed words.
Unused probes read as false and require no position in the word. -/
theorem separating_sample (words : Finset (Bits b)) (few : words.card ≤ 2*m) :
    ∃ p : Probe m b, ∀ x ∈ words, ∀ y ∈ words, sampled p x = sampled p y → x = y := by
  let pairs := words.powersetCard 2
  have size : Fintype.card pairs ≤ Fintype.card (Fin (budget m)) := by
    rw [Fintype.card_coe, Fintype.card_fin, show pairs = words.powersetCard 2 from rfl,
      card_powersetCard]
    exact Nat.choose_le_choose 2 few
  obtain ⟨index⟩ := Function.Embedding.nonempty_of_card_le size
  have bit (P : pairs) : ∃ i, ∀ x ∈ P.val, ∀ y ∈ P.val, x ≠ y → x i ≠ y i := by
    obtain ⟨x, y, ne, eq⟩ := card_eq_two.mp (mem_powersetCard.mp P.property).2
    have diff : ∃ i, x i ≠ y i := by
      by_contra! same
      exact ne (funext same)
    obtain ⟨i, h⟩ := diff
    refine ⟨i, ?_⟩
    simp only [eq, mem_insert, mem_singleton]
    grind
  choose position good using bit
  let p := Function.extend index (fun P => some (position P)) (fun _ => none)
  refine ⟨p, ?_⟩
  intro x hx y hy eq
  by_contra ne
  let P : pairs := ⟨{x, y}, mem_powersetCard.mpr
    ⟨insert_subset hx (singleton_subset_iff.mpr hy), card_pair ne⟩⟩
  have read : p (index P) = some (position P) := index.injective.extend_apply _ _ P
  have same := congrFun eq (index P)
  rw [sampled, sampled, read] at same
  exact good P _ (mem_insert_self ..) _ (mem_insert_of_mem (mem_singleton_self _)) ne same

variable {R : Type*}

/-- Each occurrence names its row, identifier and occupied slot. A
singleton need not be listed since it is never selected. -/
abbrev Occurrence (R : Type*) (b : ℕ) := R × Bits b × ℕ

abbrev Guard (m b : ℕ) (width : R → ℕ) :=
  Probe m b × ((r : R) → Bits (budget m) → Fin (width r))

def identifier (versioned : R → Bool) (a : Occurrence R b) : Bits b :=
  if versioned a.1 then a.2.1 else fun _ => false

variable {versioned : R → Bool} {width : R → ℕ} {occ : Finset (Occurrence R b)}
  {fixed : (r : R) → Option (Fin (width r))}

def choice (versioned : R → Bool) (g : Guard m b width) (a : Occurrence R b) : ℕ :=
  (g.2 a.1 (sampled g.1 (identifier versioned a))).val

theorem unversioned (g : Guard m b width) {r : R} (off : versioned r = false)
    (x y : Bits b) (i j : ℕ) :
    choice versioned g (r, x, i) = choice versioned g (r, y, j) := by
  simp [choice, identifier, off]

/-- Every version of a row misses a slot. All occurrences on an
unversioned row are tested together. -/
def Incomplete (versioned : R → Bool) (width : R → ℕ) (occ : Finset (Occurrence R b)) : Prop :=
  ∀ r, ∀ w : Bits b, ∃ i : Fin (width r),
    ∀ a ∈ occ, a.1 = r → identifier versioned a = w → i.val ≠ a.2.2

def Compatible (fixed : (r : R) → Option (Fin (width r)))
    (occ : Finset (Occurrence R b)) : Prop :=
  ∀ r i, fixed r = some i → ∀ a ∈ occ, a.1 = r → i.val ≠ a.2.2

def Works (versioned : R → Bool) (fixed : (r : R) → Option (Fin (width r)))
    (occ : Finset (Occurrence R b)) (g : Guard m b width) : Prop :=
  (∀ r i, fixed r = some i → ∀ s, g.2 r s = i) ∧
  ∀ a ∈ occ, choice versioned g a ≠ a.2.2

/-- Separate identifiers, choose a missing slot at each sampled value,
and enforce any compatible constant prescriptions on the entire table. -/
theorem guard_avoids (few : occ.card ≤ 2*m) (miss : Incomplete versioned width occ)
    (compat : Compatible fixed occ) :
    ∃ g : Guard m b width, Works versioned fixed occ g := by
  let words := occ.image (identifier versioned)
  have mem (a) (ha : a ∈ occ) : identifier versioned a ∈ words :=
    mem_image_of_mem _ ha
  obtain ⟨p, sep⟩ := separating_sample words (card_image_le.trans few)
  let key (a : Occurrence R b) := sampled p (identifier versioned a)
  have possible (r : R) (s : Bits (budget m)) : ∃ i : Fin (width r),
      (∀ j, fixed r = some j → i = j) ∧
      ∀ a ∈ occ, a.1 = r → key a = s → i.val ≠ a.2.2 := by
    cases eq : fixed r with
    | some i =>
      exact ⟨i, fun _ h => Option.some.inj h, fun a ha hr _ => compat r i eq a ha hr⟩
    | none =>
      by_cases used : ∃ a ∈ occ, key a = s
      · obtain ⟨a, ha, rfl⟩ := used
        obtain ⟨i, avoid⟩ := miss r (identifier versioned a)
        exact ⟨i, by simp, fun u hu hr matchKey =>
          avoid u hu hr (sep _ (mem u hu) _ (mem a ha) matchKey)⟩
      obtain ⟨i, _⟩ := miss r (fun _ => false)
      exact ⟨i, by simp, fun a ha _ hk => (used ⟨a, ha, hk⟩).elim⟩
  choose table respects avoids using possible
  exact ⟨(p, table), fun r i h s => respects r s i h, fun a ha => avoids _ _ a ha rfl rfl⟩

/-- Under the occurrence bound, the two finite conditions are exact. -/
theorem guard_iff (few : occ.card ≤ 2*m) :
    (∃ g : Guard m b width, Works versioned fixed occ g) ↔
      Incomplete versioned width occ ∧ Compatible fixed occ := by
  constructor
  · rintro ⟨g, prescribe, avoid⟩
    constructor
    · intro r w
      refine ⟨g.2 r (sampled g.1 w), ?_⟩
      rintro a ha rfl eq
      simpa only [choice, eq] using avoid a ha
    rintro r i eq a ha rfl
    simpa only [choice, prescribe _ _ eq] using avoid a ha
  rintro ⟨miss, compat⟩
  exact guard_avoids few miss compat

theorem guard_card [Fintype R] [DecidableEq R] (m b : ℕ) (width : R → ℕ) :
    Fintype.card (Guard m b width) =
      (b+1)^(budget m) * ∏ r, (width r)^(2^(budget m)) := by
  unfold Guard Probe Bits
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_pi]
  simp only [Fintype.card_option, Fintype.card_fin, Fintype.card_fun, Fintype.card_bool]

end GrekosSchedule
