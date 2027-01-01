import Conjectures.KrillTreeErdosPosa.RTree
import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Definitions

The `κ`-Erdős–Pósa property and the Erdős–Pósa property of a graph, proper subgraphs of
themselves and subgraph-antichains. The vertex sets of the graphs and the cardinals belong to one
universe.
-/

universe u v w

namespace KrillTreeErdosPosa

open Set Cardinal SimpleGraph

/-- `Γ` contains disjoint copies of `G`, one for each element of `ι`. -/
def HasDisjointCopies {V : Type v} {W : Type w} (ι : Type u) (G : SimpleGraph V)
    (Γ : SimpleGraph W) : Prop :=
  ∃ f : ι → Copy G Γ, ∀ i j, i ≠ j → Disjoint (range (f i)) (range (f j))

/-- The `κ`-Erdős–Pósa property: every graph `Γ` contains `κ` disjoint copies of `G` or has a set
`X` of fewer than `κ` vertices such that `Γ - X` contains no copy of `G`. -/
def KappaEPP (κ : Cardinal.{u}) {V : Type u} (G : SimpleGraph V) : Prop :=
  ∀ (W : Type u) (Γ : SimpleGraph W),
    HasDisjointCopies κ.out G Γ ∨ ∃ X : Set W, #X < κ ∧ ¬ G ⊑ Γ.induce Xᶜ

/-- The Erdős–Pósa property: for some function `f` every graph `Γ` contains `k` disjoint copies of
`G` or has at most `f k` vertices that meet all copies, for all finite `k`. -/
def EPP {V : Type u} (G : SimpleGraph V) : Prop :=
  ∃ f : ℕ → ℕ, ∀ (k : ℕ) (W : Type u) (Γ : SimpleGraph W),
    HasDisjointCopies (Fin k) G Γ ∨
      ∃ X : Finset W, X.card ≤ f k ∧ ¬ G ⊑ Γ.induce ((X : Set W)ᶜ)

/-- `G` is a proper subgraph of itself: it has a subgraph embedding into itself that is not
surjective on vertices. -/
def ProperSelf {V : Type u} (G : SimpleGraph V) : Prop := ∃ f : Copy G G, ¬ Function.Surjective f

/-- None of the graphs embeds in another. -/
def Antichain {ι : Type v} {V : ι → Type u} (G : ∀ i, SimpleGraph (V i)) : Prop :=
  ∀ i j, i ≠ j → ¬ G i ⊑ G j

theorem HasDisjointCopies.congr {V : Type v} {W : Type w} {ι : Type u} {κ : Type*}
    {G : SimpleGraph V} {Γ : SimpleGraph W} (h : HasDisjointCopies ι G Γ) (e : κ ↪ ι) :
    HasDisjointCopies κ G Γ := by
  obtain ⟨f, hf⟩ := h
  exact ⟨fun k => f (e k), fun i j hij => hf _ _ fun h => hij (e.injective h)⟩

theorem contained_induce_iff {V : Type v} {W : Type w} {G : SimpleGraph V} {Γ : SimpleGraph W}
    {X : Set W} : G ⊑ Γ.induce Xᶜ ↔ ∃ f : Copy G Γ, ∀ v, f v ∉ X := by
  constructor
  · rintro ⟨f⟩
    exact ⟨(Copy.induce Γ Xᶜ).comp f, fun v => (f v).2⟩
  · rintro ⟨f, hf⟩
    exact ⟨⟨⟨fun v => ⟨f v, hf v⟩, fun h => f.toHom.map_adj h⟩, fun v w h =>
      f.injective (congrArg Subtype.val h)⟩⟩

theorem kappaEPP_iff {ι : Type u} {V : Type u} {G : SimpleGraph V} :
    KappaEPP #ι G ↔ ∀ (W : Type u) (Γ : SimpleGraph W),
      (∀ X : Set W, #X < #ι → ∃ f : Copy G Γ, ∀ v, f v ∉ X) → HasDisjointCopies ι G Γ := by
  obtain ⟨e⟩ := Cardinal.eq.1 (mk_out #ι)
  refine forall₂_congr fun W Γ => ?_
  simp_rw [← contained_induce_iff]
  constructor
  · rintro (h | ⟨X, hX, hX'⟩) h'
    · exact h.congr e.symm.toEmbedding
    · exact absurd (h' X hX) hX'
  · intro h
    by_cases h' : ∀ X : Set W, #X < #ι → G ⊑ Γ.induce Xᶜ
    · exact Or.inl ((h h').congr e.toEmbedding)
    · simp only [not_forall, exists_prop] at h'
      exact Or.inr h'

/-- A host graph without two disjoint copies in which no small set meets all copies. -/
theorem not_epp_of_host {V W : Type u} {G : SimpleGraph V} {Γ : SimpleGraph W} {κ : Cardinal.{u}}
    (hκ : ℵ₀ ≤ κ) (h2 : ∀ f g : Copy G Γ, ∃ v w, f v = g w)
    (hX : ∀ X : Set W, #X < κ → ∃ f : Copy G Γ, ∀ v, f v ∉ X) : ¬ KappaEPP κ G ∧ ¬ EPP G := by
  have hno : ∀ {ι : Type u} (i j : ι), i ≠ j → ¬ HasDisjointCopies ι G Γ := by
    rintro ι i j hij ⟨f, hf⟩
    obtain ⟨v, w, h⟩ := h2 (f i) (f j)
    exact Set.disjoint_left.1 (hf i j hij) ⟨v, rfl⟩ ⟨w, h.symm⟩
  constructor
  · intro h
    rcases h W Γ with h | ⟨X, hX', hX''⟩
    · have : Infinite κ.out := infinite_iff.2 (by rwa [mk_out])
      obtain ⟨i, j, hij⟩ := exists_pair_ne κ.out
      exact hno i j hij h
    · exact hX'' (contained_induce_iff.2 (hX X hX'))
  · rintro ⟨f, hf⟩
    rcases hf 2 W Γ with h | ⟨X, -, hX''⟩
    · refine hno (ι := ULift (Fin 2)) ⟨0⟩ ⟨1⟩ (by simp) (h.congr Equiv.ulift.toEmbedding)
    · refine hX'' (contained_induce_iff.2 (hX _ ?_))
      exact (lt_aleph0_of_finite (X : Set W)).trans_le hκ

theorem Copy.infinite_neighbors {V : Type v} {W : Type w} {G : SimpleGraph V} {Γ : SimpleGraph W}
    (f : Copy G Γ) {v : V} (h : (G.neighborSet v).Infinite) : (Γ.neighborSet (f v)).Infinite := by
  refine (h.image f.injective.injOn).mono ?_
  rintro _ ⟨w, hw, rfl⟩
  exact f.toHom.map_adj hw

end KrillTreeErdosPosa
