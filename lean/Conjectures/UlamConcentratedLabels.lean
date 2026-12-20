import Conjectures.UlamConcentratedDefs

/-! One successful placement implies injectivity on the support, and all
successful edges have disjoint image labels. -/

namespace Ulam.Embed
open Finset Filter
open scoped Classical
noncomputable section

open Function Real PCF
variable {V : Type} [DecidableEq V] {Q R : System V}
  {H U e f : Finset V} {l : Finset V → Finset V} {N : ℝ}

variable {g : V → V}

theorem safe_injective (a : safe U e f R l g) (he : e.card = 2) (hf : f.card = 2) :
    Set.InjOn g (U : Set V) := by
  have eq : (e.image g).card = e.card := by rw [a.1,hf,he]
  intro z hz w hw same
  by_contra ne
  have ez : z ∈ e := by
    by_contra bad
    exact a.2 z hz bad w hw ne (same.symm ▸ mem_insert_self _ _)
  have ew : w ∈ e := by
    by_contra bad
    exact a.2 w hw bad z hz (Ne.symm ne) (same ▸ mem_insert_self _ _)
  exact ne (card_image_iff.mp eq ez ew same)

theorem safe_labels {e' f' : Finset V} (a : safe U e f R l g)
    (sub : e' ⊆ U) (ne : e ≠ e') (he : e.card = 2) (he' : e'.card = 2)
    (hf' : f' ∈ R) (b : e'.image g = f') : Disjoint (l f) (l f') := by
  have miss : ¬e' ⊆ e :=
    fun h => ne (eq_of_subset_of_card_le h (by omega)).symm
  obtain ⟨z,hz,absent⟩ := not_subset.mp miss
  obtain ⟨w,hw⟩ := card_pos.mp (by rw [card_erase_of_mem hz,he']; decide)
  apply disjoint_left.mpr
  intro i ha hb
  obtain ⟨diff,hw⟩ := mem_erase.mp hw
  apply a.2 z (sub hz) absent w (sub hw) diff.symm
  exact blocked_label hf' (b ▸ mem_image_of_mem g hw) (b ▸ mem_image_of_mem g hz) ha hb

def kept (Q R : System V) (l : Finset V → Finset V) (g : V → V) :=
  Q.filter fun e => ∃ f ∈ R, safe (Q.biUnion id) e f R l g

theorem kept_found (q : Pairs Q) (r : Pairs R)
    (pos : 0 < N) (bound : N ≤ (kept Q R l g).card) : Found Q R l N := by
  let U := Q.biUnion id
  let F := kept Q R l g
  have sub : F ⊆ Q := filter_subset _ _
  have cover : ∀ e ∈ F, e ⊆ U := fun e he _ hx => mem_biUnion.mpr ⟨e,sub he,hx⟩
  have into {e : Finset V} (he : e ∈ F) : e.image g ∈ R ∧ safe U e (e.image g) R l g := by
    obtain ⟨f,hf,a⟩ := (mem_filter.mp he).2
    rw [a.1]
    exact ⟨hf,a⟩
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < F.card by exact_mod_cast pos.trans_le bound)
  have inject := safe_injective (into he).2 (q _ (sub he)) (r _ (into he).1)
  obtain ⟨p,eq⟩ := Equiv.Perm.exists_extending_pair Subtype.val (fun u : U => g u.val)
    Subtype.val_injective (fun x y h => Subtype.ext (inject x.property y.property h))
  have agree : ∀ a ∈ F, a.map p.toEmbedding = a.image g := by
    intro a ha
    rw [map_eq_image]
    exact image_congr (fun x hx => eq ⟨x,cover a ha hx⟩)
  refine ⟨F,sub,p,fun a ha => by rw [agree a ha]; exact (into ha).1,?_,bound⟩
  intro a ha b hb ne
  change Disjoint (l (a.map p.toEmbedding)) (l (b.map p.toEmbedding))
  rw [agree a ha,agree b hb]
  exact safe_labels (into ha).2 (cover b hb) ne (q _ (sub ha)) (q _ (sub hb)) (into hb).1 rfl

end
end Ulam.Embed
