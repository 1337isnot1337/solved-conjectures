import Conjectures.FastJLRisk
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Bounds

/-! The image of a fixed set under a uniform permutation is uniform
among subsets of the same cardinality. -/
namespace FastJL
open Finset Equiv
open scoped Classical
noncomputable section

variable {I : Type} [Fintype I] {s t : Finset I}

theorem perm_between (he : s.card = t.card) :
    ∃ e : Perm I, s.map e.toEmbedding = t := by
  let f : {x // x ∈ s} ≃ {x // x ∈ t} :=
    Fintype.equivOfCardEq (by simpa using he)
  refine ⟨f.extendSubtype,eq_of_subset_of_card_le ?_ (by simp [he])⟩
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
  exact f.extendSubtype_mem j hj

def shuffled (s t : Finset I) : ℝ :=
  avg (fun e : Perm I => hit (s.map e.toEmbedding = t))

theorem shuffled_self (s : Finset I) (he : s.card = t.card) :
    shuffled s t = shuffled s s := by
  obtain ⟨e,rfl⟩ := perm_between he
  unfold shuffled
  rw [← avg_equiv (Equiv.mulLeft e)]
  refine avg_congr fun a => ?_
  change hit (s.map (a.toEmbedding.trans e.toEmbedding) = _) = _
  rw [← map_map,map_inj]

theorem images (s t : Finset I) :
    avg (fun e : Perm I => hit (s.map e.toEmbedding ⊆ t)) =
      t.card.choose s.card * shuffled s s := by
  let S := powersetCard s.card t
  have h₁ (e : Perm I) :
      hit (s.map e.toEmbedding ⊆ t) = ∑ u ∈ S, hit (s.map e.toEmbedding = u) := by
    have h : s.map e.toEmbedding ∈ S ↔ s.map e.toEmbedding ⊆ t := by simp [S]
    rw [← h]
    by_cases hs : s.map e.toEmbedding ∈ S
    · rw [hit_true hs,sum_eq_single_of_mem _ hs,hit_true rfl]
      exact fun u _ hu => hit_false (Ne.symm hu)
    rw [hit_false hs]
    exact (sum_eq_zero fun u hu => hit_false (fun he : s.map e.toEmbedding = u => hs (he.symm ▸ hu))).symm
  refine (avg_congr h₁).trans ?_
  rw [avg_sum S (fun u (e : Perm I) => hit (s.map e.toEmbedding = u))]
  calc
    _ = ∑ _u ∈ S, shuffled s s := sum_congr rfl fun u hu =>
      shuffled_self s (mem_powersetCard.mp hu).2.symm
    _ = _ := by simp [S]

theorem images_ratio (s t : Finset I) :
    avg (fun e : Perm I => hit (s.map e.toEmbedding ⊆ t)) =
      (t.card.choose s.card:ℝ) / (Fintype.card I).choose s.card := by
  have hh := images s (univ : Finset I)
  simp only [subset_univ,hit_true,avg_const,card_univ] at hh
  have h : 0 < ((Fintype.card I).choose s.card:ℝ) :=
    by exact_mod_cast Nat.choose_pos (card_le_univ s)
  have he : shuffled s s = ((Fintype.card I).choose s.card:ℝ)⁻¹ :=
    eq_inv_of_mul_eq_one_right hh.symm
  rw [images,he,div_eq_mul_inv]

end
end FastJL
