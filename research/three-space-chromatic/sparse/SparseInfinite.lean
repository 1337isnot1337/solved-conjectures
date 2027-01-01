import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Data.Nat.Pairing

/-!
# Rooted induced trees in an infinite graph

The geometric input is a supply of neighbours at each vertex.
Each other vertex rules out only countably many of these neighbours.
No regularity assumption on the uncountable cardinal is used.
-/

namespace SparseColour
open Cardinal Set

variable {V : Type} (G : SimpleGraph V) {κ : Cardinal.{0}}

/-- In the application S comes from a curve on the sphere about x. -/
def Supplies (κ : Cardinal.{0}) : Prop :=
  ∀ x : V, ∃ S : Set V, κ ≤ #S ∧ (∀ y ∈ S, G.Adj x y) ∧
    ∀ w : V, w ≠ x → {y ∈ S | G.Adj w y}.Countable

theorem extend_at (unc : ℵ₀ < κ) (rich : Supplies G κ)
    (x : V) (F : Set V) (small : #F < κ) :
    ∃ y ∉ F, G.Adj x y ∧ ∀ w ∈ F, G.Adj w y → w = x := by
  obtain ⟨S,size,edges,thin⟩ := rich x
  let B (w : V) := {y ∈ S | w ≠ x ∧ G.Adj w y}
  have count (w : V) : #(B w) ≤ ℵ₀ := by
    apply mk_le_aleph0_iff.mpr
    change (B w).Countable
    by_cases h : w = x
    · simp [B,h]
    apply (thin w h).mono
    intro y e
    exact ⟨e.1,e.2.2⟩
  have cover : #(⋃ w ∈ F, B w) < κ := by
    apply (mk_biUnion_le B F).trans_lt
    exact mul_lt_of_lt unc.le small ((ciSup_le' fun w : F => count w).trans_lt unc)
  have a : #(F ∪ ⋃ w ∈ F, B w : Set V) < κ :=
    (mk_union_le _ _).trans_lt (add_lt_of_lt unc.le small cover)
  have b : ¬ S ⊆ F ∪ ⋃ w ∈ F, B w :=
    fun h => (not_le.mpr a) (size.trans (mk_le_mk_of_subset h))
  obtain ⟨y,ys,out⟩ := Set.not_subset.mp b
  refine ⟨y,fun hy => out (.inl hy),edges y ys,?_⟩
  intro w hw wy
  by_contra ne
  exact out (.inr (mem_iUnion₂.mpr ⟨w,hw,ys,ne,wy⟩))

/-- Every initial segment before a vertex has cardinal less than κ.
Each nonroot vertex has exactly one earlier neighbour. -/
theorem rooted_induced (unc : ℵ₀ < κ) (rich : Supplies G κ)
    {I : Type} [LinearOrder I] [OrderBot I] [WellFoundedLT I]
    (small : ∀ i : I, #(Iio i) < κ) (T : SimpleGraph I)
    (tree : ∀ i : I, i ≠ ⊥ → ∃ p < i, ∀ j < i, T.Adj j i ↔ j = p)
    (root : V) :
    ∃ f : I → V, f ⊥ = root ∧ Function.Injective f ∧
      ∀ i j, G.Adj (f i) (f j) ↔ T.Adj i j := by
  classical
  let p (i : I) (h : i ≠ ⊥) : Iio i :=
    ⟨(tree i h).choose,(tree i h).choose_spec.1⟩
  have get (i : I) (h : i ≠ ⊥) (u : Iio i → V) :=
    extend_at G unc rich (u (p i h)) (Set.range u) (mk_range_le.trans_lt (small i))
  let step (i : I) (u : Iio i → V) :=
    if h : i = ⊥ then root else (get i h u).choose
  let f := wellFounded_lt.fix (C := fun _ : I => V)
    (fun i g => step i (fun j => g j j.2))
  have eq (i : I) : f i = step i (fun j => f j) := by
    conv => lhs; unfold f; rw [WellFounded.fix_eq]
  have at_root : f ⊥ = root := by rw [eq]; simp [step]
  have spec (i : I) (h : i ≠ ⊥) :
      f i ∉ Set.range (fun j : Iio i => f j) ∧ G.Adj (f (p i h)) (f i) ∧
      ∀ w ∈ Set.range (fun j : Iio i => f j), G.Adj w (f i) → w = f (p i h) := by
    rw [eq i]
    simp only [step,dite_eq_right h]
    exact (get i h (fun j => f j)).choose_spec
  have sep {i j : I} (lt : i < j) : f i ≠ f j := by
    have h : j ≠ ⊥ := (bot_lt_iff_ne_bot.mp (lt_of_le_of_lt bot_le lt))
    exact fun e => (spec j h).1 ⟨⟨i,lt⟩,e⟩
  have inj : Function.Injective f := by
    intro i j e
    rcases lt_trichotomy i j with l|rfl|l
    · exact False.elim (sep l e)
    · rfl
    · exact False.elim (sep l e.symm)
  have older (i j : I) (lt : i < j) : G.Adj (f i) (f j) ↔ T.Adj i j := by
    have h : j ≠ ⊥ := bot_lt_iff_ne_bot.mp (lt_of_le_of_lt bot_le lt)
    rw [(tree j h).choose_spec.2 i lt]
    constructor
    · intro a
      exact inj ((spec j h).2.2 (f i) ⟨⟨i,lt⟩,rfl⟩ a)
    · intro e
      rw [e]
      exact (spec j h).2.1
  refine ⟨f,at_root,inj,?_⟩
  intro i j
  rcases lt_trichotomy i j with l|rfl|l
  · exact older i j l
  · simp
  · rw [G.adj_comm,T.adj_comm]
    exact older j i l

/-- A concrete countably branching tree with prescribed root. Vertex i
has children 1 + pair i j, for all j. Each nonzero vertex has one
parent, and iterating the parent map strictly decreases to zero. -/
theorem countable_tree (unc : ℵ₀ < κ) (rich : Supplies G κ) (root : V) :
    ∃ f : ℕ → V, f 0 = root ∧ Function.Injective f ∧ ∀ i j,
      G.Adj (f i) (f j) ↔ (∃ a, j = Nat.pair i a + 1) ∨ (∃ a, i = Nat.pair j a + 1) := by
  let child (i j : ℕ) := ∃ a, j = Nat.pair i a + 1
  have gt (i j) (h : child i j) : i < j := by
    obtain ⟨a,rfl⟩ := h
    exact Nat.lt_succ_of_le (Nat.left_le_pair i a)
  let T := SimpleGraph.fromRel child
  have adj (i j) : T.Adj i j ↔ child i j ∨ child j i := by
    rw [SimpleGraph.fromRel_adj]
    exact and_iff_right_of_imp fun e => e.elim (fun h => (gt i j h).ne)
      (fun h => (gt j i h).ne')
  have tree (i : ℕ) (hi : i ≠ ⊥) : ∃ p < i, ∀ j < i, T.Adj j i ↔ j = p := by
    cases i with
    | zero => exact False.elim (hi rfl)
    | succ n =>
      refine ⟨(Nat.unpair n).1,Nat.lt_succ_of_le (Nat.unpair_left_le n),?_⟩
      intro j l
      rw [adj,or_iff_left (fun h => (gt _ _ h).not_gt l)]
      constructor
      · rintro ⟨a,e⟩
        rw [Nat.succ.inj e,Nat.unpair_pair]
      · rintro rfl
        exact ⟨(Nat.unpair n).2,by rw [Nat.pair_unpair]⟩
  have small (i : ℕ) : #(Iio i) < κ := mk_le_aleph0.trans_lt unc
  obtain ⟨f,r,inj,e⟩ := rooted_induced G unc rich small T tree root
  exact ⟨f,r,inj,fun i j => (e i j).trans (adj i j)⟩

end SparseColour
