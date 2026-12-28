import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pathwidth and tree-partition-width

Definitions, and the description of path-decompositions by intervals of natural numbers.
-/

namespace TreePartitionsPathwidth

open Finset
open scoped Classical

/-- The sets `B 0, ..., B q` are the bags of a path-decomposition of `G`. -/
structure IsPathDecomposition {V : Type*} (G : SimpleGraph V) (q : ℕ)
    (B : Fin (q + 1) → Finset V) : Prop where
  cover : ∀ v, ∃ i, v ∈ B i
  edge : ∀ u v, G.Adj u v → ∃ i, u ∈ B i ∧ v ∈ B i
  interval : ∀ v i j l, i ≤ j → j ≤ l → v ∈ B i → v ∈ B l → v ∈ B j

/-- `G` has a path-decomposition in which every bag has at most `k + 1` vertices. -/
def PathwidthLE {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ (q : ℕ) (B : Fin (q + 1) → Finset V), IsPathDecomposition G q B ∧ ∀ i, (B i).card ≤ k + 1

/-- The pathwidth of a finite graph: the least `k` such that some path-decomposition has only
bags of at most `k + 1` vertices. (The value is `0` for the graph without vertices.) -/
noncomputable def pathwidth {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {k | PathwidthLE G k}

/-- The fibres of `f : V → X` are the bags of a `T`-partition of `G`, where `T` is a tree. Bags may
be empty. -/
structure IsTreePartition {V X : Type*} (G : SimpleGraph V) (T : SimpleGraph X) (f : V → X) :
    Prop where
  isTree : T.IsTree
  edge : ∀ u v, G.Adj u v → f u = f v ∨ T.Adj (f u) (f v)

/-- Every bag of the partition of `V` into the fibres of `f` has at most `W` vertices. -/
def WidthLE {V X : Type*} [Fintype V] (f : V → X) (W : ℕ) : Prop :=
  ∀ x, (univ.filter fun v => f v = x).card ≤ W

/-- The tree-partition-width of a finite graph: the least width of a `T`-partition, over all
finite trees `T`. -/
noncomputable def treePartitionWidth {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf {W | ∃ (q : ℕ) (T : SimpleGraph (Fin q)) (f : V → Fin q),
    IsTreePartition G T f ∧ WidthLE f W}

section Pathwidth

variable {V : Type*} {G : SimpleGraph V} {k : ℕ}

lemma PathwidthLE.mono {l : ℕ} (h : PathwidthLE G k) (hkl : k ≤ l) : PathwidthLE G l := by
  obtain ⟨q, B, h1, h2⟩ := h
  exact ⟨q, B, h1, fun i => (h2 i).trans (by omega)⟩

lemma pathwidthLE_card [Fintype V] (G : SimpleGraph V) : PathwidthLE G (Fintype.card V) :=
  ⟨0, fun _ => univ, ⟨by simp, by simp, by simp⟩, fun _ => by simp⟩

lemma pathwidth_le_iff [Fintype V] : pathwidth G ≤ k ↔ PathwidthLE G k := by
  constructor
  · intro h
    exact PathwidthLE.mono (Nat.sInf_mem (s := {k | PathwidthLE G k}) ⟨_, pathwidthLE_card G⟩) h
  · intro h
    exact Nat.sInf_le h

/-- Intervals that overlap for adjacent vertices give a path-decomposition. -/
lemma pathwidthLE_of_intervals [Fintype V] (lo hi : V → ℕ) (h : ∀ v, lo v ≤ hi v)
    (hadj : ∀ u v, G.Adj u v → lo u ≤ hi v)
    (hcard : ∀ p, (univ.filter fun v => lo v ≤ p ∧ p ≤ hi v).card ≤ k + 1) : PathwidthLE G k := by
  have hs : ∀ v, hi v ≤ univ.sup hi := fun v => le_sup (mem_univ v)
  refine ⟨univ.sup hi, fun i => univ.filter fun v => lo v ≤ i ∧ (i : ℕ) ≤ hi v, ⟨?_, ?_, ?_⟩,
    fun i => hcard i⟩
  · intro v
    exact ⟨⟨lo v, by have := h v; have := hs v; omega⟩, by simp [h v]⟩
  · intro u v huv
    have h1 := hadj u v huv
    have h2 := hadj v u huv.symm
    have h3 := h u
    have h4 := h v
    have h5 := hs v
    have h6 := hs u
    refine ⟨⟨max (lo u) (lo v), by omega⟩, ?_, ?_⟩ <;> simp <;> omega
  · intro v i j l hij hjl hi hl
    simp only [mem_filter, mem_univ, true_and, Fin.le_def] at *
    omega

/-- Every path-decomposition gives such intervals. -/
lemma PathwidthLE.exists_intervals [Fintype V] (h : PathwidthLE G k) :
    ∃ lo hi : V → ℕ, (∀ v, 1 ≤ lo v) ∧ (∀ v, lo v ≤ hi v) ∧ (∀ u v, G.Adj u v → lo u ≤ hi v) ∧
      ∀ p, (univ.filter fun v => lo v ≤ p ∧ p ≤ hi v).card ≤ k + 1 := by
  obtain ⟨q, B, hB, hc⟩ := h
  have hne : ∀ v, (univ.filter fun i => v ∈ B i).Nonempty := fun v => by
    obtain ⟨i, hi⟩ := hB.cover v
    exact ⟨i, by simpa using hi⟩
  refine ⟨fun v => (univ.filter fun i => v ∈ B i).min' (hne v) + 1,
    fun v => (univ.filter fun i => v ∈ B i).max' (hne v) + 1, by simp, ?_, ?_, ?_⟩
  · intro v
    have := Fin.le_def.1 (min'_le_max' _ (hne v))
    exact Nat.succ_le_succ this
  · intro u v huv
    obtain ⟨i, h1, h2⟩ := hB.edge u v huv
    have h3 := min'_le (univ.filter fun i => u ∈ B i) i (by simpa using h1)
    have h4 := le_max' (univ.filter fun i => v ∈ B i) i (by simpa using h2)
    exact Nat.succ_le_succ (Fin.le_def.1 (h3.trans h4))
  · intro p
    by_cases hp : 1 ≤ p ∧ p ≤ q + 1
    · refine (card_le_card ?_).trans (hc ⟨p - 1, by omega⟩)
      intro v hv
      simp only [mem_filter, mem_univ, true_and] at hv
      have h1 := min'_mem _ (hne v)
      have h2 := max'_mem _ (hne v)
      simp only [mem_filter, mem_univ, true_and] at h1 h2
      refine hB.interval v _ _ _ ?_ ?_ h1 h2 <;> simp only [Fin.le_def] <;> omega
    · rw [filter_eq_empty_iff.2]
      · simp
      · intro v _ hv
        have := ((univ.filter fun i => v ∈ B i).max' (hne v)).2
        simp only at hv
        omega

/-- Pathwidth does not increase when a graph is mapped injectively into another one. -/
lemma PathwidthLE.of_injective {W : Type*} [Fintype V] [Fintype W] {H : SimpleGraph W}
    (h : PathwidthLE G k) (φ : W → V) (hφ : Function.Injective φ)
    (hadj : ∀ u v, H.Adj u v → G.Adj (φ u) (φ v)) : PathwidthLE H k := by
  obtain ⟨lo, hi, -, h1, h2, h3⟩ := h.exists_intervals
  refine pathwidthLE_of_intervals (fun w => lo (φ w)) (fun w => hi (φ w)) (fun w => h1 _)
    (fun u v huv => h2 _ _ (hadj u v huv)) fun p => le_trans ?_ (h3 p)
  exact card_le_card_of_injOn φ (fun w hw => by simpa using hw) hφ.injOn

end Pathwidth

section TreePartition

variable {V X : Type*} {G : SimpleGraph V} {W : ℕ}

lemma isTree_comap_equiv {X Y : Type*} (e : X ≃ Y) {T : SimpleGraph X} (hT : T.IsTree) :
    (T.comap e.symm).IsTree :=
  (SimpleGraph.Iso.comap e.symm T).isTree_iff.2 hT

lemma IsTreePartition.comap_equiv {Y : Type*} {T : SimpleGraph X} {f : V → X}
    (h : IsTreePartition G T f) (e : X ≃ Y) :
    IsTreePartition G (T.comap e.symm) (fun v => e (f v)) :=
  ⟨isTree_comap_equiv e h.isTree, fun u v huv => by simpa using h.edge u v huv⟩

variable [Fintype V]

lemma WidthLE.comp_equiv {Y : Type*} {f : V → X} (h : WidthLE f W) (e : X ≃ Y) :
    WidthLE (fun v => e (f v)) W := fun y => by
  refine le_trans (card_le_card ?_) (h (e.symm y))
  intro v hv
  simp only [mem_filter, mem_univ, true_and] at *
  simp [← hv]

lemma treePartitionWidth_le [Fintype X] {T : SimpleGraph X} {f : V → X}
    (h : IsTreePartition G T f) (hW : WidthLE f W) : treePartitionWidth G ≤ W :=
  Nat.sInf_le ⟨_, _, _, h.comap_equiv (Fintype.equivFin X), hW.comp_equiv _⟩

/-- The tree-partition-width is attained. -/
lemma exists_treePartition (G : SimpleGraph V) :
    ∃ (q : ℕ) (T : SimpleGraph (Fin q)) (f : V → Fin q),
      IsTreePartition G T f ∧ WidthLE f (treePartitionWidth G) := by
  refine Nat.sInf_mem (s := {W | ∃ (q : ℕ) (T : SimpleGraph (Fin q)) (f : V → Fin q),
    IsTreePartition G T f ∧ WidthLE f W}) ⟨Fintype.card V, 1, ⊥, fun _ => 0, ⟨?_, ?_⟩, ?_⟩
  · exact SimpleGraph.IsTree.of_subsingleton
  · simp
  · intro x
    exact card_le_univ _

end TreePartition

end TreePartitionsPathwidth
