import Conjectures.Erdos596EdgeRamsey.Countable
import Conjectures.Erdos596EdgeRamsey.Girth
import Conjectures.Erdos596EdgeRamsey.Split
import Conjectures.Erdos596EdgeRamsey.Targets
import Mathlib.Combinatorics.SimpleGraph.Circulant
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic.LinearCombination

/-!
# Exceptional pairs with a triangle target

The corollary and the examples of `results/erdos-596-edge-ramsey/ordered-lifts.md`.

* `exceptional_triangle_iff`: for a finite graph all of whose nonempty links are connected, the pair
  with the triangle is exceptional exactly when the treewidth is at least three and the graph is
  three-colorable. The girth Ramsey theorem is a hypothesis. It is used only for the implication
  from treewidth at least three to the finite premise.
* `not_exceptional_of_not_colorable`, `treewidth_of_exceptional`: the parts without that hypothesis.
* `exists_host_without_cycleSquare`, `exists_host_without_odd_wheel`: the examples.
-/

namespace Erdos596EdgeRamsey

open SimpleGraph Cardinal NearestNeighbourProducts

universe u v

/-! ## The classification for connected links -/

/-- If the split graph of the finite graph `F` is not three-colorable, then for every infinite
palette there is an `F`-free triangle Ramsey graph. -/
theorem exists_host_of_split {W : Type v} [Finite W] {F : SimpleGraph W}
    (hF : ¬ (splitGraph F).Colorable 3) {L : Type u} (hL : ℵ₀ ≤ #L) :
    ∃ (V : Type u) (G : SimpleGraph V), F.Free G ∧ Arrows G (⊤ : SimpleGraph (Fin 3)) L := by
  obtain ⟨V, G, h1, h2⟩ := exists_split_host.{u, v} hL F.edgeSet.ncard
  exact ⟨V, G, fun h => hF (h2 F h (F.edgeSet.toFinite.cast_ncard_eq.symm.le)), h1⟩

/-- For a finite graph with connected nonempty links, the countable conclusion holds for the
triangle exactly when the graph is not three-colorable. -/
theorem countable_criterion {W : Type v} [Finite W] {F : SimpleGraph W}
    (hlink : ∀ x, (link F x).Preconnected) :
    CountableConclusion.{u} F (⊤ : SimpleGraph (Fin 3)) ↔ ¬ F.Colorable 3 := by
  constructor
  · rintro ⟨V, G, hG, harr⟩ hF
    exact hG (contains_of_arrows_triangle harr hF)
  · intro hF
    obtain ⟨V, G, hG, harr⟩ := exists_host_avoiding hlink hF (L := ULift.{u} ℕ) (by simp)
    exact ⟨V, G, hG, harr.of_embedding Equiv.ulift.symm.toEmbedding⟩

/-- A finite three-colorable graph does not satisfy the countable conclusion for the triangle. -/
theorem not_countable_of_colorable {W : Type v} [Finite W] {F : SimpleGraph W}
    (hF : F.Colorable 3) : ¬ CountableConclusion.{u} F (⊤ : SimpleGraph (Fin 3)) :=
  fun ⟨_, _, hG, harr⟩ => hG (contains_of_arrows_triangle harr hF)

/-- A finite graph with connected nonempty links that is not three-colorable is in no exceptional
pair with the triangle. -/
theorem not_exceptional_of_not_colorable {W : Type v} [Finite W] {F : SimpleGraph W}
    (hlink : ∀ x, (link F x).Preconnected) (hF : ¬ F.Colorable 3) :
    ¬ Exceptional.{u} F (⊤ : SimpleGraph (Fin 3)) :=
  fun h => h.2 ((countable_criterion hlink).2 hF)

/-- If a finite graph is in an exceptional pair with the triangle, then its treewidth is at least
three. -/
theorem treewidth_of_exceptional {W : Type v} [Finite W] {F : SimpleGraph W}
    (h : Exceptional.{u} F (⊤ : SimpleGraph (Fin 3))) : 3 ≤ treewidth F :=
  treewidth_two_not_premise h.1

/-- **The corollary.** Assume the girth Ramsey theorem. Let `F` be a finite graph all of whose
nonempty links are connected. Then `F` and the triangle form an exceptional pair exactly when `F` has
treewidth at least three and chromatic number at most three. -/
theorem exceptional_triangle_iff (girth : GirthRamseyTheorem) {W : Type v} [Finite W]
    {F : SimpleGraph W} (hlink : ∀ x, (link F x).Preconnected) :
    Exceptional.{u} F (⊤ : SimpleGraph (Fin 3)) ↔ 3 ≤ treewidth F ∧ F.Colorable 3 := by
  unfold Exceptional
  rw [finite_criterion girth, countable_criterion hlink, not_not]

/-! ## Squares of cycles -/

/-- The square of the cycle of length `n`: two residues are adjacent if they are distinct and differ
by at most two in the cyclic order. -/
def cycleSquare (n : ℕ) : SimpleGraph (ZMod n) := circulantGraph {1, 2}

lemma cycleSquare_adj {n : ℕ} {x y : ZMod n} : (cycleSquare n).Adj x y ↔
    x ≠ y ∧ (x = y + 1 ∨ x = y + 2 ∨ y = x + 1 ∨ y = x + 2) := by
  simp only [cycleSquare, circulantGraph, fromRel_adj, Set.mem_insert_iff, Set.mem_singleton_iff,
    sub_eq_iff_eq_add']
  tauto

lemma natCast_ne_zero {n k : ℕ} (hk : 0 < k) (hkn : k < n) : (k : ZMod n) ≠ 0 := fun h =>
  absurd (Nat.le_of_dvd hk ((ZMod.natCast_eq_zero_iff k n).1 h)) (not_le.2 hkn)

/-- The links of the square of a cycle of length at least seven are connected. -/
lemma cycleSquare_link {n : ℕ} (hn : 7 ≤ n) (x : ZMod n) : (link (cycleSquare n) x).Preconnected := by
  have h1 : (1 : ZMod n) ≠ 0 := by exact_mod_cast natCast_ne_zero one_pos (by omega : 1 < n)
  have h2 : (2 : ZMod n) ≠ 0 := by exact_mod_cast natCast_ne_zero two_pos (by omega : 2 < n)
  have a1 : (cycleSquare n).Adj x (x + 1) := cycleSquare_adj.2
    ⟨fun h => h1 (left_eq_add.1 h), by tauto⟩
  have a2 : (cycleSquare n).Adj x (x + 2) := cycleSquare_adj.2
    ⟨fun h => h2 (left_eq_add.1 h), by tauto⟩
  have b1 : (cycleSquare n).Adj x (x - 1) := cycleSquare_adj.2
    ⟨fun h => h1 (sub_eq_self.1 h.symm), Or.inl (by ring)⟩
  have b2 : (cycleSquare n).Adj x (x - 2) := cycleSquare_adj.2
    ⟨fun h => h2 (sub_eq_self.1 h.symm), Or.inr (Or.inl (by ring))⟩
  have c1 : (cycleSquare n).Adj (x + 2) (x + 1) := cycleSquare_adj.2
    ⟨fun h => h1 (by linear_combination h), Or.inl (by ring)⟩
  have c2 : (cycleSquare n).Adj (x - 1) (x + 1) := cycleSquare_adj.2
    ⟨fun h => h2 (by linear_combination -h), Or.inr (Or.inr (Or.inr (by ring)))⟩
  have c3 : (cycleSquare n).Adj (x - 2) (x - 1) := cycleSquare_adj.2
    ⟨fun h => h1 (by linear_combination -h), Or.inr (Or.inr (Or.inl (by ring)))⟩
  have key : ∀ y : (cycleSquare n).neighborSet x, (link (cycleSquare n) x).Reachable y ⟨x + 1, a1⟩ := by
    rintro ⟨y, hy⟩
    have r1 : (link (cycleSquare n) x).Adj ⟨x + 2, a2⟩ ⟨x + 1, a1⟩ := c1
    have r2 : (link (cycleSquare n) x).Adj ⟨x - 1, b1⟩ ⟨x + 1, a1⟩ := c2
    have r3 : (link (cycleSquare n) x).Adj ⟨x - 2, b2⟩ ⟨x - 1, b1⟩ := c3
    rcases (cycleSquare_adj.1 hy).2 with h | h | h | h
    · obtain rfl : y = x - 1 := by rw [h]; ring
      exact r2.reachable
    · obtain rfl : y = x - 2 := by rw [h]; ring
      exact r3.reachable.trans r2.reachable
    · subst h
      exact Reachable.refl _
    · subst h
      exact r1.reachable
  exact fun y z => (key y).trans (key z).symm

/-- The square of a cycle whose length is at least three and not divisible by three is not
three-colorable. -/
lemma cycleSquare_not_colorable {n : ℕ} (hn : 3 ≤ n) (h3 : ¬ 3 ∣ n) :
    ¬ (cycleSquare n).Colorable 3 := by
  rintro ⟨C⟩
  have h1 : (1 : ZMod n) ≠ 0 := by exact_mod_cast natCast_ne_zero one_pos (by omega : 1 < n)
  have h2 : (2 : ZMod n) ≠ 0 := by exact_mod_cast natCast_ne_zero two_pos (by omega : 2 < n)
  have a1 : ∀ x, C x ≠ C (x + 1) := fun x => C.valid (cycleSquare_adj.2
    ⟨fun h => h1 (left_eq_add.1 h), by tauto⟩)
  have a2 : ∀ x, C x ≠ C (x + 2) := fun x => C.valid (cycleSquare_adj.2
    ⟨fun h => h2 (left_eq_add.1 h), by tauto⟩)
  have hper : ∀ x, C (x + 3) = C x := by
    intro x
    have b1 := a1 x
    have b2 := a2 x
    have b3 := a1 (x + 1)
    have b4 := a2 (x + 1)
    have b5 := a1 (x + 2)
    rw [show x + 1 + 1 = x + 2 by ring] at b3
    rw [show x + 1 + 2 = x + 3 by ring] at b4
    rw [show x + 2 + 1 = x + 3 by ring] at b5
    omega
  have hmul : ∀ (k : ℕ) x, C (x + k * 3) = C x := by
    intro k x
    induction k with
    | zero => simp
    | succ k ih => rw [← ih, ← hper (x + k * 3)]; congr 1; push_cast; ring
  have hcop : Nat.Coprime 3 n := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 h3
  have h4 : (3 : ZMod n) * (3 : ZMod n)⁻¹ = 1 := by
    exact_mod_cast ZMod.coe_mul_inv_eq_one 3 hcop
  have : NeZero n := ⟨by omega⟩
  have h5 := hmul ((3 : ZMod n)⁻¹).val 0
  rw [ZMod.natCast_zmod_val, zero_add, mul_comm, h4] at h5
  have h6 := a1 0
  rw [zero_add] at h6
  exact h6 h5.symm

/-- **Squares of cycles.** For `n ≥ 7` not divisible by three and every infinite palette there is a
triangle Ramsey graph that does not contain the square of the cycle of length `n`. -/
theorem exists_host_without_cycleSquare {n : ℕ} (hn : 7 ≤ n) (h3 : ¬ 3 ∣ n) {L : Type u}
    (hL : ℵ₀ ≤ #L) : ∃ (V : Type u) (G : SimpleGraph V), (cycleSquare n).Free G ∧
      Arrows G (⊤ : SimpleGraph (Fin 3)) L := by
  have : NeZero n := ⟨by omega⟩
  exact exists_host_avoiding (cycleSquare_link hn) (cycleSquare_not_colorable (by omega) h3) hL

/-! ## Odd wheels -/

/-- The links of a wheel are connected. -/
lemma wheel_link (n : ℕ) (x : Fin n ⊕ Fin 1) : (link (wheel n) x).Preconnected := by
  rcases x with x | x
  · -- all other neighbors of a rim vertex are adjacent to the center
    have h0 : (wheel n).Adj (.inl x) (.inr 0) := trivial
    have key : ∀ y : (wheel n).neighborSet (.inl x),
        (link (wheel n) (.inl x)).Reachable y ⟨.inr 0, h0⟩ := by
      rintro ⟨y | y, hy⟩
      · have h1 : (link (wheel n) (.inl x)).Adj ⟨.inl y, hy⟩ ⟨.inr 0, h0⟩ := trivial
        exact h1.reachable
      · obtain rfl : y = 0 := Subsingleton.elim _ _
        exact Reachable.refl _
    exact fun y z => (key y).trans (key z).symm
  · -- the link of the center is the rim
    have hrim : ∀ y, (wheel n).Adj (.inr x) (.inl y) := fun y => trivial
    let f : cycleGraph n →g link (wheel n) (.inr x) := ⟨fun y => ⟨.inl y, hrim y⟩, fun {_ _} h => h⟩
    have hf : Function.Surjective f := by
      rintro ⟨y | y, hy⟩
      · exact ⟨y, rfl⟩
      · exact absurd (Subsingleton.elim x y) hy
    exact preconnected_cycleGraph.map f hf

/-- Odd wheels are not three-colorable. -/
lemma wheel_not_colorable {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) : ¬ (wheel n).Colorable 3 := by
  rintro ⟨C⟩
  -- the rim has just two colors
  have h1 : ∀ y : Fin n, C (.inl y) ≠ C (.inr 0) := fun y =>
    C.valid (show (wheel n).Adj (.inl y) (.inr 0) from trivial)
  have h2 : (cycleGraph n).Colorable 2 := by
    obtain ⟨g, hg⟩ : ∃ g : Fin 3 → Fin 2, ∀ a b, a ≠ C (.inr 0) → b ≠ C (.inr 0) → g a = g b →
        a = b := by
      generalize C (.inr 0) = c
      revert c
      decide
    exact ⟨Coloring.mk (fun y => g (C (.inl y))) fun {y z} h h' =>
      C.valid (show (wheel n).Adj (.inl y) (.inl z) from h) (hg _ _ (h1 y) (h1 z) h')⟩
  have h3 := chromaticNumber_cycleGraph_of_odd n (by omega) hodd
  have h4 := h2.chromaticNumber_le
  rw [h3] at h4
  exact absurd h4 (by decide)

/-- **Odd wheels.** With the triangle as the target every odd wheel can be avoided for every
infinite palette. -/
theorem exists_host_without_odd_wheel {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) {L : Type u}
    (hL : ℵ₀ ≤ #L) : ∃ (V : Type u) (G : SimpleGraph V), (wheel n).Free G ∧
      Arrows G (⊤ : SimpleGraph (Fin 3)) L :=
  exists_host_avoiding (wheel_link n) (wheel_not_colorable hn hodd) hL

end Erdos596EdgeRamsey
