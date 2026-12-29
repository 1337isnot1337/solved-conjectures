import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.VertexCover
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Sym.Sym2.Finsupp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# Triple expansions, covers and extremal numbers

The expansion of a graph `F` puts one private vertex on every edge.  Its vertex set is the
disjoint sum of the vertices and the edges of `F`, so the private vertices are distinct and new.
-/

namespace EdgeCriticalTreeTriples

open Finset

open scoped Classical in
/-- The triple of the expansion belonging to an edge: its two ends and its private vertex. -/
noncomputable def expansionEdge {α : Type*} (F : SimpleGraph α) (e : F.edgeSet) :
    Finset (α ⊕ F.edgeSet) :=
  insert (Sum.inr e) (e.1.toFinset.map ⟨Sum.inl, Sum.inl_injective⟩)

/-- `H` contains a (not necessarily induced) copy of the triple expansion of `F`. -/
def ContainsExpansion {α V : Type*} (F : SimpleGraph α) (H : Finset (Finset V)) : Prop :=
  ∃ φ : (α ⊕ F.edgeSet) ↪ V, ∀ e, (expansionEdge F e).map φ ∈ H

/-- All members have three elements. -/
def IsTripleSystem {V : Type*} (H : Finset (Finset V)) : Prop := ∀ e ∈ H, #e = 3

/-- A triple system with no copy of the expansion of `F`. -/
def ExpansionFree {α V : Type*} (F : SimpleGraph α) (H : Finset (Finset V)) : Prop :=
  IsTripleSystem H ∧ ¬ ContainsExpansion F H

open scoped Classical in
/-- `ex(n, F³)`: the largest number of triples on `n` vertices without a copy of `F³`. -/
noncomputable def exTriples {α : Type*} (n : ℕ) (F : SimpleGraph α) : ℕ :=
  (univ.filter fun H : Finset (Finset (Fin n)) => ExpansionFree F H).sup card

/-- The crosscut number `σ(F)`: the minimum of `|I| + e(F - I)` over independent sets `I`. -/
noncomputable def crosscutNum {α : Type*} (F : SimpleGraph α) : ℕ∞ :=
  ⨅ (I : Set α) (_ : F.IsIndepSet I), I.encard + (F.induce Iᶜ).edgeSet.encard

/-- The independent cover number: the minimum size of an independent vertex cover (`⊤` if there
is none). -/
noncomputable def indepCoverNum {α : Type*} (F : SimpleGraph α) : ℕ∞ :=
  ⨅ (I : Set α) (_ : F.IsIndepSet I ∧ F.IsVertexCover I), I.encard

section
variable {α : Type*} {F : SimpleGraph α}

lemma crosscutNum_le {I : Set α} (h : F.IsIndepSet I) :
    crosscutNum F ≤ I.encard + (F.induce Iᶜ).edgeSet.encard :=
  iInf₂_le (f := fun (I : Set α) (_ : F.IsIndepSet I) => I.encard + (F.induce Iᶜ).edgeSet.encard) I h

lemma le_crosscutNum {m : ℕ∞}
    (h : ∀ I : Set α, F.IsIndepSet I → m ≤ I.encard + (F.induce Iᶜ).edgeSet.encard) :
    m ≤ crosscutNum F := le_iInf₂ h

/-- Adding one end of every remaining edge to `I` gives a cover, so `τ(F) ≤ σ(F)`. -/
theorem vertexCoverNum_le_crosscutNum (F : SimpleGraph α) :
    F.vertexCoverNum ≤ crosscutNum F := by
  refine le_crosscutNum fun I _ => ?_
  let c : Set α := I ∪ (fun e : Sym2 (Iᶜ : Set α) => (e.out.1 : α)) '' (F.induce Iᶜ).edgeSet
  have hc : F.IsVertexCover c := by
    intro a b hab
    by_contra! hcon
    have ha : a ∉ I := fun h => hcon.1 (.inl h)
    have hb : b ∉ I := fun h => hcon.2 (.inl h)
    let e : Sym2 (Iᶜ : Set α) := s(⟨a, ha⟩, ⟨b, hb⟩)
    have he : e ∈ (F.induce Iᶜ).edgeSet := hab
    have hm : (e.out.1 : α) ∈ c := .inr ⟨e, he, rfl⟩
    have := Sym2.mem_iff.1 (Sym2.out_fst_mem e)
    rcases this with h | h <;> rw [h] at hm
    · exact hcon.1 hm
    · exact hcon.2 hm
  refine hc.vertexCoverNum_le.trans ((Set.encard_union_le _ _).trans ?_)
  gcongr
  exact Set.encard_image_le _ _

end

/-- An edge whose deletion lowers the crosscut number. -/
def IsCriticalEdge {α : Type*} (F : SimpleGraph α) (e : Sym2 α) : Prop :=
  e ∈ F.edgeSet ∧ crosscutNum (F.deleteEdges {e}) < crosscutNum F

section
variable {α V : Type*} [DecidableEq V] {F : SimpleGraph α} {H : Finset (Finset V)}

lemma map_expansionEdge (φ : (α ⊕ F.edgeSet) ↪ V) (a b : α) (h : F.Adj a b) :
    (expansionEdge F ⟨s(a, b), h⟩).map φ =
      {φ (.inl a), φ (.inl b), φ (.inr ⟨s(a, b), h⟩)} := by
  classical
  ext x
  simp only [expansionEdge, map_insert, mem_insert, mem_map, Sym2.mem_toFinset,
    Function.Embedding.coeFn_mk, mem_singleton]
  constructor
  · rintro (h | ⟨y, ⟨z, hz, rfl⟩, rfl⟩)
    · exact .inr (.inr h)
    · rcases Sym2.mem_iff.1 hz with rfl | rfl <;> simp
  · rintro (rfl | rfl | rfl)
    · exact .inr ⟨_, ⟨a, by simp, rfl⟩, rfl⟩
    · exact .inr ⟨_, ⟨b, by simp, rfl⟩, rfl⟩
    · exact .inl rfl

/-- A copy given by vertex images and private vertices on edges. -/
lemma containsExpansion_of (f : α → V) (g : Sym2 α → V) (hf : Function.Injective f)
    (hg : Set.InjOn g F.edgeSet) (hfg : ∀ e ∈ F.edgeSet, ∀ a, g e ≠ f a)
    (h : ∀ a b, F.Adj a b → ({f a, f b, g s(a, b)} : Finset V) ∈ H) :
    ContainsExpansion F H := by
  refine ⟨⟨Sum.elim f fun e => g e.1, ?_⟩, ?_⟩
  · rintro (a | e) (b | e') hab
    · exact congrArg _ (hf hab)
    · exact absurd hab.symm (hfg _ e'.2 _)
    · exact absurd hab (hfg _ e.2 _)
    · exact congrArg _ (Subtype.ext (hg e.2 e'.2 hab))
  · rintro ⟨e, he⟩
    induction e with
    | _ a b => rw [map_expansionEdge _ a b he]; exact h a b he

/-- Reading off a copy. -/
lemma ContainsExpansion.exists_maps (h : ContainsExpansion F H) :
    ∃ (f : α → V) (g : F.edgeSet → V), Function.Injective f ∧ Function.Injective g ∧
      (∀ e a, g e ≠ f a) ∧
      ∀ a b (h : F.Adj a b), ({f a, f b, g ⟨s(a, b), h⟩} : Finset V) ∈ H := by
  obtain ⟨φ, hφ⟩ := h
  refine ⟨fun a => φ (.inl a), fun e => φ (.inr e), fun a b h => by simpa using h,
    fun a b h => by simpa using h, fun e a h => by simp at h, fun a b hab => ?_⟩
  rw [← map_expansionEdge]
  exact hφ _

omit [DecidableEq V] in
lemma ContainsExpansion.mono {H' : Finset (Finset V)} (h : ContainsExpansion F H) (hH : H ⊆ H') :
    ContainsExpansion F H' := h.imp fun _ h e => hH (h e)

end

lemma ContainsExpansion.map {α V V' : Type*} {F : SimpleGraph α} {H : Finset (Finset V)}
    (h : ContainsExpansion F H) (ψ : V ↪ V') :
    ContainsExpansion F (H.map ⟨Finset.map ψ, Finset.map_injective ψ⟩) := by
  obtain ⟨φ, h⟩ := h
  exact ⟨φ.trans ψ, fun e => mem_map.2 ⟨_, h e, by simp [Finset.map_map]⟩⟩

lemma card_le_exTriples {α V : Type*} [Fintype V] {F : SimpleGraph α} {H : Finset (Finset V)}
    (h : ExpansionFree F H) : #H ≤ exTriples (Fintype.card V) F := by
  classical
  let ψ := (Fintype.equivFin V).toEmbedding
  have hfree : ExpansionFree F (H.map ⟨Finset.map ψ, Finset.map_injective ψ⟩) := by
    refine ⟨?_, fun hc => h.2 ?_⟩
    · intro e he
      obtain ⟨e', he', rfl⟩ := mem_map.1 he
      simpa using h.1 e' he'
    · have := hc.map (Fintype.equivFin V).symm.toEmbedding
      refine this.mono ?_
      intro e he
      simp only [map_map, mem_map, Function.Embedding.trans_apply,
        Function.Embedding.coeFn_mk] at he
      obtain ⟨a, ha, rfl⟩ := he
      simpa [Finset.map_map, ψ] using ha
  have := Finset.le_sup (f := card) (mem_filter.2 ⟨mem_univ _, hfree⟩)
  simpa [exTriples] using this

lemma exTriples_le {α : Type*} {F : SimpleGraph α} {n m : ℕ}
    (h : ∀ H : Finset (Finset (Fin n)), ExpansionFree F H → #H ≤ m) : exTriples n F ≤ m := by
  classical
  exact Finset.sup_le fun H hH => h H (mem_filter.1 hH).2

lemma exists_card_eq_exTriples {α : Type*} {F : SimpleGraph α} {n : ℕ}
    (hF : F ≠ ⊥) :
    ∃ H : Finset (Finset (Fin n)), ExpansionFree F H ∧ #H = exTriples n F := by
  classical
  have : (univ.filter fun H : Finset (Finset (Fin n)) => ExpansionFree F H).Nonempty := by
    refine ⟨∅, mem_filter.2 ⟨mem_univ _, by simp [IsTripleSystem], ?_⟩⟩
    rintro ⟨φ, h⟩
    obtain ⟨a, b, hab⟩ : ∃ a b, F.Adj a b := by
      by_contra! h
      exact hF (by ext a b; simp [h a b])
    simpa using h ⟨s(a, b), hab⟩
  obtain ⟨H, hH, h⟩ := Finset.exists_mem_eq_sup _ this card
  exact ⟨H, (mem_filter.1 hH).2, h.symm⟩

end EdgeCriticalTreeTriples
