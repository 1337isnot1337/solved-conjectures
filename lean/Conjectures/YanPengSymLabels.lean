import Conjectures.YanPengSymProjection
import Conjectures.YanPengBalanceDefs
import Conjectures.YanPengSecondRelabel

/-! Enumerating the labels used on a nonempty set, including a color
map on the ambient vertex type. -/

namespace YanPengSparsePerfection.Turan
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] {r t q : ℕ}
  {G : Graph V} {F : Graph (Fin t)} {p p' : V → V} {W U e : Finset V} {x y : V}


theorem BL_labels (p : V → V) (ne : W.Nonempty) :
    ∃ q, ∃ a : Fin q ↪ V, ∃ c : V → Fin q,
      (∀ x ∈ W, a (c x) = p x) ∧ (∀ i, (part c W i).Nonempty) := by
  let q := (W.image p).card
  have pos : 0 < q := card_pos.mpr (ne.image p)
  obtain ⟨a,ha⟩ := label_set (W.image p) (show (W.image p).card = q from rfl)
  have ex : ∀ x : V, ∃ i, x ∈ W → a i = p x := by
    intro x
    by_cases hx : x ∈ W
    · have hit : p x ∈ univ.map a := ha.symm ▸ mem_image_of_mem p hx
      obtain ⟨i,_,e⟩ := mem_map.mp hit
      exact ⟨i,fun _ => e⟩
    exact ⟨⟨0,pos⟩,fun h => (hx h).elim⟩
  choose c hc using ex
  refine ⟨q,a,c,hc,fun i => ?_⟩
  have hit : a i ∈ W.image p := by rw [← ha]; exact mem_map_of_mem _ (mem_univ _)
  obtain ⟨x,hx,e⟩ := mem_image.mp hit
  exact ⟨x,mem_filter.mpr ⟨hx,a.injective ((hc x hx).trans e)⟩⟩

def labeled (r : ℕ) (a : Fin q ↪ V) (G : Graph V) : Graph (Fin q) :=
  (complete r q).filter fun D => D.map a ∈ G

theorem labeled_uniform (r : ℕ) (a : Fin q ↪ V) (G : Graph V) :
    IsUniform r (labeled r a G) :=
  fun _ h => complete_uniform r q _ (mem_filter.mp h).1

theorem labeled_embeds {a : Fin q ↪ V} (h : Embeds F (labeled r a G)) :
    ∃ φ : Fin t → Fin q, Core F G (a ∘ φ) := by
  obtain ⟨φ,hφ,edges⟩ := h
  refine ⟨φ,a.injective.comp hφ,fun e he => ?_⟩
  rw [← image_image,← map_eq_image]
  exact (mem_filter.mp (edges e he)).2

end
end YanPengSparsePerfection.Turan
