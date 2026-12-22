import Conjectures.TutteGrowth.Components
import Conjectures.TutteGrowth.Seq.Facts
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# The rank function of a graph

The rank of an edge set is the number of vertices minus the number of components.  Its Tutte sum is the
Tutte polynomial of the graph.
-/

namespace TutteGrowth

open Finset RandomClusterRegular

open scoped Classical

variable {V : Type*} [Fintype V] {A B : Finset (Sym2 V)} {u v : V}

/-- The rank of an edge set. -/
noncomputable def grk (V : Type*) [Fintype V] (A : Finset (Sym2 V)) : ℕ :=
  Fintype.card V - numComponents V A

theorem numComponents_congr (h : join ⊥ A = join ⊥ B) : numComponents V A = numComponents V B := by
  rw [← classes_count, ← classes_count, h]

/-- An edge between two components reduces their number. -/
theorem numComponents_insert_lt (h : ¬ join ⊥ A u v) :
    numComponents V (insert s(u, v) A) < numComponents V A := by
  rw [← classes_count, ← classes_count]
  have hle : join ⊥ A ≤ join ⊥ (insert s(u, v) A) := join_mono_right (Finset.subset_insert _ _)
  let f : Finset V → Finset V := fun X =>
    if h : X.Nonempty then cls (join ⊥ (insert s(u, v) A)) h.choose else ∅
  have hf : ∀ x, f (cls (join ⊥ A) x) = cls (join ⊥ (insert s(u, v) A)) x := fun x => by
    have hx : (cls (join ⊥ A) x).Nonempty := ⟨x, self_mem_cls⟩
    simp only [f, hx, ↓reduceDIte]
    exact cls_eq_iff.2 ((join ⊥ _).symm' (hle (mem_cls.1 hx.choose_spec)))
  have hs : classes (join ⊥ (insert s(u, v) A)) ⊆
      ((classes (join ⊥ A)).erase (cls (join ⊥ A) u)).image f := fun X hX => by
    obtain ⟨x, rfl⟩ := mem_classes.1 hX
    by_cases hx : cls (join ⊥ A) x = cls (join ⊥ A) u
    · refine Finset.mem_image.2 ⟨cls (join ⊥ A) v, Finset.mem_erase.2 ⟨fun h' =>
        h ((join ⊥ A).symm' (cls_eq_iff.1 h')), mem_classes.2 ⟨v, rfl⟩⟩, ?_⟩
      rw [hf]
      refine cls_eq_iff.2 ((join ⊥ _).trans' ((join ⊥ _).symm'
        (join_edge (Finset.mem_insert_self _ _))) (hle ((join ⊥ A).symm' (cls_eq_iff.1 hx))))
    · exact Finset.mem_image.2 ⟨_, Finset.mem_erase.2 ⟨hx, mem_classes.2 ⟨x, rfl⟩⟩, hf x⟩
  have hu : cls (join ⊥ A) u ∈ classes (join ⊥ A) := mem_classes.2 ⟨u, rfl⟩
  calc _ ≤ _ := Finset.card_le_card hs
    _ ≤ _ := Finset.card_image_le
    _ < _ := Finset.card_erase_lt_of_mem hu

theorem isRk_grk (V : Type*) [Fintype V] : IsRk (grk V) where
  empty := by rw [grk, numComponents_empty, Nat.sub_self]
  mono A B h := Nat.sub_le_sub_left (numComponents_le_of_subset h) _
  le_succ e A := by
    have := numComponents_le_insert_succ A e
    simp only [grk]
    omega
  submod e A B hAB := by
    have hA := numComponents_le_card V A
    have hB := numComponents_le_card V B
    have h₁ := numComponents_le_insert_succ B e
    have h₂ : numComponents V (insert e B) ≤ numComponents V B :=
      numComponents_le_of_subset (Finset.subset_insert _ _)
    have h₃ : numComponents V (insert e A) ≤ numComponents V A :=
      numComponents_le_of_subset (Finset.subset_insert _ _)
    induction e with
    | h u v =>
      by_cases h : join ⊥ A u v
      · have h₄ : numComponents V (insert s(u, v) B) = numComponents V B := numComponents_congr (by
          rw [join_insert', glue_eq (join_mono_right hAB h)])
        simp only [grk]
        omega
      · have h₄ := numComponents_insert_lt h
        simp only [grk]
        omega

theorem tuttePoly_eq (G : SimpleGraph V) (x y : ℝ) :
    tuttePoly G x y = tutteSum (grk V) G.edgeFinset x y := by
  rw [tuttePoly, tutteSum]
  refine Finset.sum_congr rfl fun A hA => ?_
  have h₁ := numComponents_le_card V A
  have h₂ : numComponents V G.edgeFinset ≤ numComponents V A :=
    numComponents_le_of_subset (Finset.mem_powerset.1 hA)
  simp only [grk]
  congr 2 <;> omega

/-- The Tutte polynomial of a simple graph belongs to the class `TP`. -/
theorem tp_tuttePoly (G : SimpleGraph V) :
    TP G.edgeFinset.card (grk V G.edgeFinset) (tuttePoly G) := by
  have h := (isRk_grk V).tp (E := G.edgeFinset) fun e he => by
    induction e with
    | h u v =>
      have hne : u ≠ v := (SimpleGraph.mem_edgeFinset.1 he).ne
      have h₁ := numComponents_insert_lt (A := ∅) (u := u) (v := v) (by rw [join_empty]; exact hne)
      have h₂ := numComponents_le_insert_succ (∅ : Finset (Sym2 V)) s(u, v)
      have h₃ := numComponents_empty V
      have h₄ : grk V {s(u, v)} = Fintype.card V - numComponents V (insert s(u, v) ∅) := by
        rw [insert_empty_eq]; rfl
      omega
  convert h using 1
  funext x y
  exact tuttePoly_eq G x y

/-- The dual statement for graphs without bridges. -/
theorem tp_tuttePoly_dual (G : SimpleGraph V) (hG : ∀ e ∈ G.edgeSet, ¬ G.IsBridge e) :
    TP G.edgeFinset.card (G.edgeFinset.card - grk V G.edgeFinset) fun x y => tuttePoly G y x := by
  have h := (isRk_grk V).tp_dual (E := G.edgeFinset) fun e he => by
    induction e with
    | h u v =>
      have h₁ := hG _ (SimpleGraph.mem_edgeFinset.1 he)
      rw [SimpleGraph.isBridge_iff, not_not] at h₁
      have h₂ : join ⊥ (G.edgeFinset.erase s(u, v)) u v := by
        rw [joined_reachable]
        refine h₁.mono fun a b hab => ?_
        rw [SimpleGraph.deleteEdges_adj] at hab
        refine (SimpleGraph.fromEdgeSet_adj _).2 ⟨?_, hab.1.ne⟩
        exact Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hab.2, SimpleGraph.mem_edgeFinset.2 hab.1⟩)
      rw [grk, grk, numComponents_congr (join_erase h₂)]
  convert h using 1
  funext x y
  exact tuttePoly_eq G y x

end TutteGrowth
