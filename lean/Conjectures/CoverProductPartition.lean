import Conjectures.CoverProductInduced

namespace CoverProduct
open Finset
noncomputable section

variable {α : Type*} [DecidableEq α]
  {V U W A B C D F G H I J K L P R S T X Y Z e f g : Finset α}
  {E M N : Finset (Finset α)} {x y z a b c : α}
  {r n k q d h i j l m t s : ℕ}
structure Partition (V : Finset α) (E : Finset (Finset α))
    (A R P : Finset α) (M : Finset (Finset α)) : Prop where
  sub : A ⊆ V
  core : R ⊆ V \ A
  induced : M = remove E A
  region : R = unionOf M
  isolated : P = (V \ A) \ R

namespace Partition

variable (s₀ : Partition V E A R P M)
include s₀

theorem mem : e ∈ M ↔ e ∈ E ∧ Disjoint e A := by rw [s₀.induced,remove_mem]

theorem family : M ⊆ E := fun _ he => (s₀.mem.mp he).1

theorem part : P ⊆ V \ A := by rw [s₀.isolated];exact sdiff_subset

theorem empty : Disjoint R P := by
  rw [s₀.isolated]
  exact disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hy).2 hx

theorem all : V = A ∪ R ∪ P := by
  have ha := s₀.sub
  have hr := s₀.core
  rw [s₀.isolated]
  ext
  grind

theorem card : V.card = A.card + R.card + P.card := by
  have h1 := card_sdiff_add_card_eq_card s₀.sub
  have h2 := card_sdiff_add_card_eq_card s₀.core
  rw [s₀.isolated]
  omega

theorem system (g : System V E r) : System R M r := by
  rw [s₀.region,s₀.induced]
  exact g.removed _

theorem live (he : e ∈ E) (hd : Disjoint e A) : e ⊆ R := by
  rw [s₀.region]
  exact under (s₀.mem.mpr ⟨he,hd⟩)

theorem supported (hd : Disjoint T A)
    (ht : ∀ x ∈ T, ∃ e ∈ E, x ∈ e ∧ e ⊆ T) : T ⊆ R := by
  intro x hx
  obtain ⟨e,he,hy,hs⟩ := ht x hx
  exact s₀.live he (hd.mono_left hs) hy

theorem lift (g : System V E r) (hc : Covers S M m) (ht : Covers A E j) :
    Covers (A ∪ S ∪ P) E (j+m+P.card) := by
  have hp : Covers P E P.card := hits_cost fun _ hx => g.through (mem_sdiff.mp (s₀.part hx)).1
  exact (ht.add (hc.enlarge s₀.family)).add hp

theorem shrink (g : System V E r) (hd : Dense V E (r+h)) (hs : X ⊆ R)
    (ht : r+h ≤ X.card+P.card) : Contains M X := by
  have hu : X ∪ P ⊆ V \ A := union_subset (hs.trans s₀.core) s₀.part
  have hc := card_union_of_disjoint (s₀.empty.mono_left hs)
  obtain ⟨e,he,hx⟩ := inherited hd hu (by omega)
  rw [← s₀.induced] at he
  have hy := (s₀.system g).inside he
  refine ⟨e,he,fun y hz => (mem_union.mp (hx hz)).resolve_right ?_⟩
  exact disjoint_left.mp s₀.empty (hy hz)

end Partition

end
end CoverProduct
