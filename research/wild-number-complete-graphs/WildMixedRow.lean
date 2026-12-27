import WildTeamsSix

/-!
# Local rows in the five-inside, six-across case

The selection test only sees four names for mixed colours, the labels
of the blue points and the red points under consideration, and their
exceptional crossing partners. The names need no fixed order. Sorting
the two pairs of frequencies and the four role codes in the checker
chooses representatives of the same data.
-/

namespace WildFour.Factorization
open Finset

/-- A query consists of a crossing multiplicity and four role codes,
retaining repetitions. -/
abbrev PriceTest := ℕ → Multiset ℕ → Prop

/-- A row before the test for simultaneous failure. Only the crossing
partners of red points and the two red neighbours of the root are read. -/
structure MixedRow (V C : Type*) where
  blue : Finset V
  mixed : Finset C
  root : V
  edges : C → ℕ
  label : V → Finset C
  mate : C → V → V

namespace MixedRow

variable {V C : Type*} [DecidableEq V] [DecidableEq C] (d : MixedRow V C)

/-- Names of the two internal exceptions at the root. -/
def redChoices : Finset C := d.mixed \ d.label d.root

/-- Constraints used in the local enumeration. A colour with a single
internal blue edge forces its two missing bits to be paired. The same
argument at the root excludes a second colour forcing the red edge. -/
structure Valid : Prop where
  size : d.blue.card = 8
  number : d.mixed.card = 4
  red : d.root ∉ d.blue
  range : ∀ i ∈ d.mixed, 1 ≤ d.edges i ∧ d.edges i ≤ 3
  total : ∑ i ∈ d.mixed, d.edges i = 8
  bits : ∀ x, d.label x ⊆ d.mixed ∧ (d.label x).card = 2
  frequency : ∀ i ∈ d.mixed, (d.blue.filter (fun b => i ∈ d.label b)).card = 8 - 2 * d.edges i
  unique : ∀ b ∈ d.blue, ∀ c ∈ d.blue, b ≠ c →
    ∀ i ∈ d.mixed, d.edges i = 1 → i ∉ d.label b → i ∉ d.label c →
    ∀ j ∈ d.mixed, d.edges j = 1 → j ∉ d.label b → j ∉ d.label c → i = j
  neighbour : ∀ f ∈ d.redChoices, d.mate f d.root ∉ d.blue ∧ d.mate f d.root ≠ d.root ∧
    f ∉ d.label (d.mate f d.root)
  force : ∀ f ∈ d.redChoices, ∀ i ∈ d.redChoices, i ≠ f → d.edges i = 1 →
    i ∈ d.label (d.mate f d.root)
  marked : ∀ x ∉ d.blue, ∀ i ∈ d.label x, d.mate i x ∈ d.blue ∧ i ∈ d.label (d.mate i x)
  distinct : ∀ x, Function.Injective (fun i => d.mate i x)
  compatible : ∀ i, Function.Injective (d.mate i)

/-- The unmarked blue points at a red point. -/
def plain (x b : V) : Prop := ∀ i ∈ d.label x, d.mate i x ≠ b

/-- The four crossing mask bits have weights 1,2,4,8 in order.
The quartet mask uses just the edges at the root. This code is tested
even before checking the other three edges of the quartet. -/
def role (f : C) (b c : V) (i : C) : ℕ :=
  let a := d.mate f d.root
  let q := if i = f then 3 else if i ∈ d.label d.root ∧ d.mate i d.root = b then 5
    else if i ∈ d.label d.root ∧ d.mate i d.root = c then 9 else 0
  let s := (if i ∈ d.label d.root then 1 else 0) + (if i ∈ d.label a then 2 else 0) +
    (if i ∈ d.label b then 4 else 0) + (if i ∈ d.label c then 8 else 0)
  256 * d.edges i + 16 * q + s

open scoped Classical in
noncomputable def copies (b c : V) : ℕ :=
  4 - (if d.plain d.root b then 1 else 0) - (if d.plain d.root c then 1 else 0)

def passes (test : PriceTest) (f : C) (b c : V) : Prop :=
  test (d.copies b c) (d.mixed.val.map (d.role f b c))

/-- A regular coincidence uses one edge from the root and one from
the other red point. This is a partial bijection. For each exceptional
colour the blue coincidences form a partial matching. -/
def Blocked (test : PriceTest) (f : C) : Prop :=
  ∃ (reg : V → V → Prop) (exc : C → V → V → Prop),
    (∀ b c c', reg b c → reg b c' → c = c') ∧
    (∀ b b' c, reg b c → reg b' c → b = b') ∧
    (∀ i b c, exc i b c → exc i c b) ∧
    (∀ i b c c', exc i b c → exc i b c' → c = c') ∧
    ∀ b ∈ d.blue, ∀ c ∈ d.blue, b ≠ c →
      d.plain (d.mate f d.root) b → d.plain (d.mate f d.root) c →
      d.passes test f b c →
      (d.plain d.root b ∧ reg b c) ∨ (d.plain d.root c ∧ reg c b) ∨
      ∃ i ∈ d.mixed, i ∉ d.label b ∧ i ∉ d.label c ∧ exc i b c

/-- Two candidate red neighbours, each with six available blue points. -/
def Sizes : Prop :=
  d.redChoices.card = 2 ∧ ∀ f ∈ d.redChoices,
    let a := d.mate f d.root
    (d.blue \ ((d.label a).image (fun i => d.mate i a))).card = 6

end MixedRow

theorem MixedRow.Valid.sizes {V C : Type*} [DecidableEq V] [DecidableEq C] {d : MixedRow V C}
    (h : d.Valid) : d.Sizes := by
  constructor
  · rw [MixedRow.redChoices, card_sdiff_of_subset (h.bits d.root).1, h.number, (h.bits d.root).2]
  intro f hf
  let a := d.mate f d.root
  have sub : (d.label a).image (fun i => d.mate i a) ⊆ d.blue := by
    intro b hb
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hb
    exact (h.marked a (h.neighbour f hf).1 i hi).1
  change (d.blue \ ((d.label a).image (fun i => d.mate i a))).card = 6
  rw [card_sdiff_of_subset sub, card_image_of_injOn (h.distinct a).injOn, h.size, (h.bits a).2]

/-- External local check: there is no compatible row with both red
neighbours blocked. Testing ordered pairs here allows either orientation
to pass, with the same undirected choices of blocking resources. -/
def MixedRow.Selection (V C : Type*) [DecidableEq V] [DecidableEq C] (test : PriceTest) : Prop :=
  ∀ d : MixedRow V C, d.Valid → d.Sizes → (∀ f ∈ d.redChoices, d.Blocked test f) → False

end WildFour.Factorization
