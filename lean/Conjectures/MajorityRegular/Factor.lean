module

public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Data.Fintype.Card

/-!
# From an odd regular degree to the following even degree

Formalization of the cycle-factor reduction in Anastos, Lamaison, Steiner and
Szabó, *Majority Colorings of Sparse Digraphs*, EJC 28(2), P2.31, p. 5.
Vertices may be empty. Opposite arcs are allowed.
-/

@[expose] public section

namespace RegularMajority
open Finset
open scoped Classical

noncomputable section
variable {V : Type*} [Fintype V] {k : ℕ}

def row (G : V → V → Prop) (x : V) := univ.filter (G x)
def col (G : V → V → Prop) (y : V) := univ.filter fun x => G x y

structure Regular (G : V → V → Prop) (k : ℕ) : Prop where
  loopless : ∀ x, ¬G x x
  outdeg : ∀ x, (row G x).card = k
  indeg : ∀ y, (col G y).card = k

def Valid (G : V → V → Prop) (c : V → Fin 3) : Prop :=
  ∀ x, 2 * ((row G x).filter fun y => c y = c x).card ≤ (row G x).card

def AtDegree (V : Type*) [Fintype V] (k : ℕ) : Prop :=
  ∀ G : V → V → Prop, Regular G k → ∃ c, Valid G c

variable {G : V → V → Prop}

/-- Double-count the arcs from each set into its image to obtain Hall's inequality. -/
theorem cycle_factor (h : Regular G k) (hk : 0 < k) :
    ∃ f : V ≃ V, ∀ x, G x (f x) := by
  have hall : ∀ s : Finset V, s.card ≤ (s.biUnion (row G)).card := by
    intro s
    apply Nat.le_of_mul_le_mul_right _ hk
    apply card_mul_le_card_mul G
    · intro x hx
      rw [← h.outdeg x]
      apply card_le_card
      intro y hy
      exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨x, hx, hy⟩, (mem_filter.mp hy).2⟩
    · intro y _
      rw [← h.indeg y]
      apply card_le_card
      intro x hx
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩
  obtain ⟨f, hf, he⟩ := (all_card_le_biUnion_card_iff_existsInjective' (row G)).mp hall
  exact ⟨Equiv.ofBijective f ⟨hf, Finite.surjective_of_injective hf⟩,
    fun x => (mem_filter.mp (he x)).2⟩

def removeFactor (G : V → V → Prop) (f : V ≃ V) (x y : V) : Prop :=
  G x y ∧ y ≠ f x

theorem remove_row (G : V → V → Prop) (f : V ≃ V) (x : V) :
    row (removeFactor G f) x = (row G x).erase (f x) := by
  ext y
  simp only [row, removeFactor, mem_filter, mem_univ, true_and, mem_erase, and_comm]

theorem remove_col (G : V → V → Prop) (f : V ≃ V) (y : V) :
    col (removeFactor G f) y = (col G y).erase (f.symm y) := by
  ext x
  simp only [col, mem_filter, mem_univ, true_and, mem_erase]
  unfold removeFactor
  constructor
  · rintro ⟨h, e⟩
    exact ⟨fun r => e (by rw [r, f.apply_symm_apply]), h⟩
  · rintro ⟨e, h⟩
    exact ⟨h, fun r => e (by rw [r, f.symm_apply_apply])⟩

theorem residual_regular (h : Regular G (k + 1)) {f : V ≃ V} (hf : ∀ x, G x (f x)) :
    Regular (removeFactor G f) k := by
  refine ⟨fun x e => h.loopless x e.1, ?_, ?_⟩
  · intro x
    have hx : f x ∈ row G x := mem_filter.mpr ⟨mem_univ _, hf x⟩
    rw [remove_row, card_erase_of_mem hx, h.outdeg]
    omega
  · intro y
    have hy : f.symm y ∈ col G y := mem_filter.mpr
      ⟨mem_univ _, by simpa only [f.apply_symm_apply] using hf (f.symm y)⟩
    rw [remove_col, card_erase_of_mem hy, h.indeg]
    omega

/-- Validity lifts for every coloring of the smaller regular graph. -/
theorem odd_to_even {r : ℕ} (h : AtDegree V (2 * r + 1)) :
    AtDegree V (2 * r + 2) := by
  intro G hG
  obtain ⟨f, hf⟩ := cycle_factor hG (by omega)
  have h' := residual_regular (k := 2 * r + 1) hG hf
  obtain ⟨c, hc⟩ := h _ h'
  refine ⟨c, fun x => ?_⟩
  have less := hc x
  rw [h'.outdeg, remove_row, filter_erase] at less
  rw [hG.outdeg]
  let s := (row G x).filter fun y => c y = c x
  have hcard : s.card ≤ (s.erase (f x)).card + 1 := by
    by_cases e : f x ∈ s
    · rw [card_erase_of_mem e]
      omega
    · rw [erase_eq_of_notMem e]
      omega
  change 2 * (s.erase (f x)).card ≤ 2 * r + 1 at less
  change 2 * s.card ≤ 2 * r + 2
  omega

theorem five_to_six : AtDegree V 5 → AtDegree V 6 := odd_to_even (r := 2)

end
end RegularMajority
