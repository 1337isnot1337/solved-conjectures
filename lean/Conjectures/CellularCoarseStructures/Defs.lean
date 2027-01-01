import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.SetTheory.Cardinal.Order
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Nat.Nth

/-!
# Coarse structures on the natural numbers

Definitions from T. Banakh and I. Protasov, *Set-theoretical problems in asymptology*,
and the passage from a directed family of equivalence relations to a coarse structure.
-/

namespace CellularCoarseStructures

open Set Cardinal Filter

/-- An entourage contains the diagonal. -/
def IsEntourage (E : Set (ℕ × ℕ)) : Prop := ∀ x, (x, x) ∈ E

/-- `E(x)`. -/
def sect (E : Set (ℕ × ℕ)) (x : ℕ) : Set ℕ := {y | (x, y) ∈ E}

/-- `E⁻¹(x)`. -/
def cosect (E : Set (ℕ × ℕ)) (x : ℕ) : Set ℕ := {y | (y, x) ∈ E}

/-- `E[A]`. -/
def img (E : Set (ℕ × ℕ)) (A : Set ℕ) : Set ℕ := {y | ∃ a ∈ A, (a, y) ∈ E}

/-- `E F⁻¹`. -/
def compInv (E F : Set (ℕ × ℕ)) : Set (ℕ × ℕ) := {p | ∃ z, (p.1, z) ∈ E ∧ (p.2, z) ∈ F}

/-- A coarse structure on `ℕ`. -/
structure CoarseStructure where
  entourages : Set (Set (ℕ × ℕ))
  diag : ∀ E ∈ entourages, IsEntourage E
  cover : ∀ x y : ℕ, ∃ E ∈ entourages, (x, y) ∈ E
  lower : ∀ E ∈ entourages, ∀ F, IsEntourage F → F ⊆ E → F ∈ entourages
  comp : ∀ E ∈ entourages, ∀ F ∈ entourages, ∃ G ∈ entourages, compInv E F ⊆ G

variable (𝓔 : CoarseStructure)

/-- A base of a coarse structure. -/
def IsBase (B : Set (Set (ℕ × ℕ))) : Prop :=
  B ⊆ 𝓔.entourages ∧ ∀ E ∈ 𝓔.entourages, ∃ F ∈ B, E ⊆ F

/-- The least cardinality of a base. -/
noncomputable def weight : Cardinal.{0} :=
  sInf {κ | ∃ B : Set (Set (ℕ × ℕ)), IsBase 𝓔 B ∧ #B = κ}

/-- All sections of all entourages are finite. -/
def LocallyFinite : Prop :=
  ∀ E ∈ 𝓔.entourages, ∀ x, (sect E x).Finite ∧ (cosect E x).Finite

/-- The sections of each entourage are bounded by one integer. -/
def Finitary : Prop :=
  ∀ E ∈ 𝓔.entourages, ∃ n : ℕ, ∀ x, (sect E x).encard ≤ n ∧ (cosect E x).encard ≤ n

/-- There is a base of equivalence relations. -/
def Cellular : Prop :=
  ∀ E ∈ 𝓔.entourages, ∃ F ∈ 𝓔.entourages, E ⊆ F ∧ Equivalence fun x y => (x, y) ∈ F

def Indiscrete : Prop :=
  ∀ A : Set ℕ, A.Infinite → ∃ E ∈ 𝓔.entourages,
    {a | a ∈ A ∧ ∃ b ∈ A, b ≠ a ∧ (a, b) ∈ E}.Infinite

def Inseparated : Prop :=
  ∀ A B : Set ℕ, A.Infinite → B.Infinite → ∃ E ∈ 𝓔.entourages, (img E A ∩ img E B).Infinite

def Large : Prop :=
  ∀ A : Set ℕ, A.Infinite → ∃ E ∈ 𝓔.entourages, img E A = Set.univ

theorem weight_le_of_isBase {B : Set (Set (ℕ × ℕ))} (h : IsBase 𝓔 B) : weight 𝓔 ≤ #B :=
  csInf_le' ⟨B, h, rfl⟩

theorem exists_isBase_weight : ∃ B : Set (Set (ℕ × ℕ)), IsBase 𝓔 B ∧ #B = weight 𝓔 := by
  have h : {κ : Cardinal.{0} | ∃ B : Set (Set (ℕ × ℕ)), IsBase 𝓔 B ∧ #B = κ}.Nonempty :=
    ⟨_, 𝓔.entourages, ⟨Subset.rfl, fun E hE => ⟨E, hE, Subset.rfl⟩⟩, rfl⟩
  exact csInf_mem h

/-- Inseparated, cellular and locally finite structures are indiscrete. -/
theorem Inseparated.indiscrete {𝓔 : CoarseStructure} (hc : Cellular 𝓔) (hl : LocallyFinite 𝓔)
    (h : Inseparated 𝓔) : Indiscrete 𝓔 := by
  intro A hA
  -- Split `A` into two disjoint infinite sets.
  let f := Nat.nth (· ∈ A)
  have hf : StrictMono f := Nat.nth_strictMono hA
  have hfA : ∀ n, f n ∈ A := fun n => Nat.nth_mem_of_infinite hA n
  have h2 : StrictMono fun n : ℕ => 2 * n := fun a b hab => by
    show 2 * a < 2 * b; omega
  have h3 : StrictMono fun n : ℕ => 2 * n + 1 := fun a b hab => by
    show 2 * a + 1 < 2 * b + 1; omega
  obtain ⟨E, hE, hI⟩ := h (range fun n => f (2 * n)) (range fun n => f (2 * n + 1))
    (infinite_range_of_injective (hf.comp h2).injective)
    (infinite_range_of_injective (hf.comp h3).injective)
  obtain ⟨F, hF, hEF, heq⟩ := hc E hE
  refine ⟨F, hF, fun hfin => hI ?_⟩
  refine (hfin.biUnion fun a _ => (hl F hF a).1).subset ?_
  rintro z ⟨⟨_, ⟨m, rfl⟩, h1⟩, ⟨_, ⟨n, rfl⟩, h4⟩⟩
  have hb : (f (2 * m), z) ∈ F := hEF h1
  have hc' : (f (2 * n + 1), z) ∈ F := hEF h4
  have hne : f (2 * n + 1) ≠ f (2 * m) := fun e => by
    have := hf.injective e; omega
  refine mem_biUnion (x := f (2 * m)) ⟨hfA _, f (2 * n + 1), hfA _, hne, ?_⟩ hb
  exact heq.trans hb (heq.symm hc')

/-! ### Structures given by a base of equivalence relations -/

/-- The set of pairs of an equivalence relation. -/
def graph (s : Setoid ℕ) : Set (ℕ × ℕ) := {p | s.r p.1 p.2}

theorem isEntourage_graph (s : Setoid ℕ) : IsEntourage (graph s) := fun x => s.refl' x

variable {ι : Type*} [Nonempty ι] (B : ι → Setoid ℕ)

/-- The coarse structure with base `B`. -/
def ofBase (hd : ∀ i j, ∃ k, B i ≤ B k ∧ B j ≤ B k) (hcov : ∀ x y, ∃ i, (B i).r x y) :
    CoarseStructure where
  entourages := {E | IsEntourage E ∧ ∃ i, E ⊆ graph (B i)}
  diag E hE := hE.1
  cover x y := by
    obtain ⟨i, hi⟩ := hcov x y
    exact ⟨graph (B i), ⟨isEntourage_graph _, i, Subset.rfl⟩, hi⟩
  lower E hE F hF hFE := ⟨hF, hE.2.imp fun _ h => hFE.trans h⟩
  comp E hE F hF := by
    obtain ⟨i, hi⟩ := hE.2
    obtain ⟨j, hj⟩ := hF.2
    obtain ⟨k, hik, hjk⟩ := hd i j
    refine ⟨graph (B k), ⟨isEntourage_graph _, k, Subset.rfl⟩, ?_⟩
    rintro ⟨x, y⟩ ⟨z, h1, h2⟩
    have h1' : (B i).r x z := hi h1
    have h2' : (B j).r y z := hj h2
    exact (B k).trans' (hik h1') ((B k).symm' (hjk h2'))

variable (hd : ∀ i j, ∃ k, B i ≤ B k ∧ B j ≤ B k) (hcov : ∀ x y, ∃ i, (B i).r x y)

omit [Nonempty ι] in
theorem graph_mem_ofBase (i : ι) : graph (B i) ∈ (ofBase B hd hcov).entourages :=
  ⟨isEntourage_graph _, i, Subset.rfl⟩

omit [Nonempty ι] in
theorem isBase_ofBase : IsBase (ofBase B hd hcov) (range fun i => graph (B i)) := by
  refine ⟨?_, fun E hE => ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact graph_mem_ofBase B hd hcov i
  · obtain ⟨i, hi⟩ := hE.2
    exact ⟨_, ⟨i, rfl⟩, hi⟩

omit [Nonempty ι] in
theorem cellular_ofBase : Cellular (ofBase B hd hcov) := by
  intro E hE
  obtain ⟨i, hi⟩ := hE.2
  exact ⟨_, graph_mem_ofBase B hd hcov i, hi,
    ⟨(B i).refl', (B i).symm', (B i).trans'⟩⟩

omit [Nonempty ι] in
theorem locallyFinite_ofBase (h : ∀ i x, {y | (B i).r x y}.Finite) :
    LocallyFinite (ofBase B hd hcov) := by
  intro E hE x
  obtain ⟨i, hi⟩ := hE.2
  exact ⟨(h i x).subset fun y hy => hi hy,
    (h i x).subset fun y hy => (B i).symm' (hi hy)⟩

omit [Nonempty ι] in
theorem finitary_ofBase (h : ∀ i, ∃ n : ℕ, ∀ x, {y | (B i).r x y}.encard ≤ n) :
    Finitary (ofBase B hd hcov) := by
  intro E hE
  obtain ⟨i, hi⟩ := hE.2
  obtain ⟨n, hn⟩ := h i
  refine ⟨n, fun x => ⟨?_, ?_⟩⟩
  · have h1 : sect E x ⊆ {y | (B i).r x y} := fun y hy => hi hy
    exact (encard_le_encard h1).trans (hn x)
  · have h1 : cosect E x ⊆ {y | (B i).r x y} := fun y hy => (B i).symm' (hi hy)
    exact (encard_le_encard h1).trans (hn x)

theorem weight_ofBase_le {ι : Type} [Nonempty ι] (B : ι → Setoid ℕ)
    (hd : ∀ i j, ∃ k, B i ≤ B k ∧ B j ≤ B k) (hcov : ∀ x y, ∃ i, (B i).r x y) :
    weight (ofBase B hd hcov) ≤ #ι :=
  (weight_le_of_isBase _ (isBase_ofBase B hd hcov)).trans mk_range_le

end CellularCoarseStructures
