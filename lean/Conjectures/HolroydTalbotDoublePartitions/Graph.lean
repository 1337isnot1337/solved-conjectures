import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SetFamily.Intersecting
import Mathlib.Tactic

/-!
# Intersecting families of independent sets
-/

namespace HolroydTalbotDoublePartitions

open Finset

section Definitions

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The minimum size of a maximal independent set. -/
noncomputable def minMaximalIndep (G : SimpleGraph V) : ℕ :=
  sInf {n | ∃ A : Finset V, Maximal (fun B : Finset V => G.IsIndepSet (B : Set V)) A ∧ A.card = n}

/-- Intersecting families of independent sets with ranks in `J`. -/
def IsIntersectingIndepFamily (G : SimpleGraph V) (J : Finset ℕ) (F : Finset (Finset V)) : Prop :=
  (∀ A ∈ F, G.IsIndepSet (A : Set V) ∧ A.card ∈ J) ∧ (F : Set (Finset V)).Intersecting

open Classical in
/-- The full star at `x`: all independent sets with ranks in `J` containing `x`. -/
noncomputable def fullStar (G : SimpleGraph V) (J : Finset ℕ) (x : V) : Finset (Finset V) :=
  univ.filter fun A => G.IsIndepSet (A : Set V) ∧ A.card ∈ J ∧ x ∈ A

theorem mem_fullStar {G : SimpleGraph V} {J : Finset ℕ} {x : V} {A : Finset V} :
    A ∈ fullStar G J x ↔ G.IsIndepSet (A : Set V) ∧ A.card ∈ J ∧ x ∈ A := by simp [fullStar]

/-- Total weight of a family when a set of rank `k` has weight `lam k`. -/
noncomputable def rankWeight (lam : ℕ → ℝ) (F : Finset (Finset V)) : ℝ := ∑ A ∈ F, lam A.card

theorem fullStar_isIntersecting (G : SimpleGraph V) (J : Finset ℕ) (x : V) :
    IsIntersectingIndepFamily G J (fullStar G J x) := by
  refine ⟨fun A hA => ⟨(mem_fullStar.1 hA).1, (mem_fullStar.1 hA).2.1⟩, fun A hA B hB h => ?_⟩
  exact disjoint_left.1 h (mem_fullStar.1 (mem_coe.1 hA)).2.2 (mem_fullStar.1 (mem_coe.1 hB)).2.2

/-- Disjoint union of a family of graphs. -/
def disjointUnion {ι : Type*} {W : ι → Type*} (H : ∀ i, SimpleGraph (W i)) :
    SimpleGraph (Σ i, W i) where
  Adj a b := ∃ h : a.1 = b.1, (H b.1).Adj (h ▸ a.2) b.2
  symm := ⟨by
    rintro ⟨i, a⟩ ⟨j, b⟩ ⟨h, h'⟩
    dsimp only at h
    subst h
    exact ⟨rfl, h'.symm⟩⟩
  loopless := ⟨by
    rintro ⟨i, a⟩ ⟨h, h'⟩
    exact (H i).loopless.irrefl a h'⟩

end Definitions

end HolroydTalbotDoublePartitions
