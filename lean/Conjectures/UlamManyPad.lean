import Conjectures.UlamManyMeet
import Conjectures.UlamDenseLinks

/-! Compress each pair system to an index set containing its support. Averaging on the common index set gives overlap at the support scale. -/

namespace Ulam.Many
open Finset Filter
open scoped Classical
noncomputable section

open Function Real Examples
variable {k n m : ℕ} {H : Fin k → System (Fin n)}
  {A B' F : System (Fin n)} {x t z : ℝ}


open Duo
variable {h : ℕ} {Q R : System (Fin n)} {f g : Fin h ↪ Fin n}

def pull (Q : System (Fin n)) (f : Fin h ↪ Fin n) :=
  univ.filter (fun e : Finset (Fin h) => e.map f ∈ Q)

theorem pull_size (hf : ∀ v ∈ supp Q, ∃ i, f i = v) : Q.card ≤ (pull Q f).card := by
  let L : Finset (Fin h) ↪ Finset (Fin n) := ⟨Finset.map f,Finset.map_injective f⟩
  have sub : Q ⊆ (pull Q f).map L := by
    intro e he
    let T := univ.filter (fun i => f i ∈ e)
    have eq : T.map f = e := by
      ext x
      constructor
      · intro hx
        obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
        exact (mem_filter.mp hi).2
      intro hx
      obtain ⟨i,rfl⟩ := hf x (cover he hx)
      exact mem_map.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hx⟩,rfl⟩
    exact mem_map.mpr ⟨T,mem_filter.mpr ⟨mem_univ _,by rwa [eq]⟩,eq⟩
  exact (card_le_card sub).trans_eq (card_map _)

theorem pull_pair (q : Duo.Pairs Q) (f : Fin h ↪ Fin n) : Duo.Pairs (pull Q f) := by
  intro e he
  simpa only [card_map] using q _ (mem_filter.mp he).2

theorem close_overlap (q : Duo.Pairs Q) (r : Duo.Pairs R)
    (small : (supp Q).card ≤ h) (few : (supp R).card ≤ h) :
    ∃ F ⊆ Q, (∃ p, Carries p F R) ∧ Q.card*R.card ≤ F.card*h^2 := by
  let d := min h (Fintype.card (Fin n))
  obtain ⟨f,hf⟩ := pad (supp Q) (le_min small (card_le_univ _)) (min_le_right _ _)
  obtain ⟨g,hg⟩ := pad (supp R) (le_min few (card_le_univ _)) (min_le_right _ _)
  obtain ⟨σ,G,sub,into,cnt⟩ := pair_overlap (pull_pair q f) (pull_pair r g)
  obtain ⟨p,eq⟩ := Equiv.Perm.exists_extending_pair f (σ.toEmbedding.trans g)
    f.injective (σ.toEmbedding.trans g).injective
  let L : Finset (Fin d) ↪ Finset (Fin n) := ⟨Finset.map f,Finset.map_injective f⟩
  refine ⟨G.map L,?_,⟨p,?_⟩,?_⟩
  · intro e he
    obtain ⟨u,hu,rfl⟩ := mem_map.mp he
    exact (mem_filter.mp (sub hu)).2
  · intro e he
    obtain ⟨u,hu,rfl⟩ := mem_map.mp he
    change (u.map f).map p.toEmbedding ∈ R
    rw [Finset.map_map,show f.trans p.toEmbedding = σ.toEmbedding.trans g from
      Embedding.ext eq,← Finset.map_map]
    exact (mem_filter.mp (into _ hu)).2
  rw [card_map]
  rw [Fintype.card_fin d] at cnt
  exact (Nat.mul_le_mul (pull_size hf) (pull_size hg)).trans
    (cnt.trans (Nat.mul_le_mul_left _ ((Nat.choose_le_pow d 2).trans
      (Nat.pow_le_pow_left (min_le_left _ _) 2))))

end
end Ulam.Many
