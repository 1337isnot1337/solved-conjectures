import Conjectures.UlamOddRare
import Conjectures.UlamOddHighDegrees

namespace Ulam.Odd
open Finset Function Real Filter
open scoped Classical
noncomputable section

variable {n m d r q h : ℕ} {V : Type} {H : Fin 2 → System V} {A B F : System V}
open Duo

namespace Low
variable [DecidableEq V] {C T U : Finset V} {G M : System V} {p i j : ℕ} {u : Equiv.Perm V}

variable {B : System (Fin n)} {T : Finset (Fin n)}

omit [DecidableEq V] in
theorem power_bound (T : Finset V) (q : ℕ) : (powersetCard q T).card ≤ T.card^q := by
  rw [card_powersetCard]
  exact Nat.choose_le_pow _ _

theorem tall (b : Uniform (arity d) B) (T : Finset (Fin n)) :
    (B.filter fun e => d+1 < (e ∩ T).card).card ≤ T.card^(d+2)*n^(d-1) := by
  let D := B.filter fun e => d+1 < (e ∩ T).card
  have cover (e) (he : e ∈ D) : ∃ U ∈ powersetCard (d+2) T, U ⊆ e := by
    obtain ⟨U,hU,l⟩ := exists_subset_card_eq (show d+2 ≤ (e ∩ T).card from (mem_filter.mp he).2)
    exact ⟨U,mem_powersetCard.mpr ⟨hU.trans inter_subset_right,l⟩,hU.trans inter_subset_left⟩
  have u : Uniform (arity d) D := fun e he => b _ (mem_filter.mp he).1
  apply (High.covered_sum D _ cover).trans
  have bound (S) (hS : S ∈ powersetCard (d+2) T) : codegree D S ≤ n^(d-1) := by
    have v := (u.around S).capacity
    rw [around_card,Fintype.card_fin,(mem_powersetCard.mp hS).2,
      show arity d-(d+2) = d-1 by unfold arity; omega] at v
    exact v
  apply (sum_le_sum bound).trans
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (power_bound _ _)

def cores (B : System (Fin n)) (T : Finset (Fin n)) (d : ℕ) (z : ℝ) :=
  (powersetCard (d+1) T).filter fun U => z ≤ (outside B T U).card

theorem cores_mem {z : ℝ} {U : Finset (Fin n)} :
    U ∈ cores B T d z ↔ (U ⊆ T ∧ U.card = d+1) ∧ z ≤ (outside B T U).card := by
  rw [cores,mem_filter,mem_powersetCard]

theorem layer (B : System (Fin n)) (T : Finset (Fin n)) (d : ℕ) :
    (B.filter fun e => (e ∩ T).card = d+1).card ≤
      ∑ U ∈ powersetCard (d+1) T, (outside B T U).card := by
  let D := B.filter fun e => (e ∩ T).card = d+1
  have get (e) (he : e ∈ D) : e ∩ T ∈ powersetCard (d+1) T :=
    mem_powersetCard.mpr ⟨inter_subset_right,(mem_filter.mp he).2⟩
  rw [card_eq_sum_card_fiberwise (s := D) (f := fun e => e ∩ T) (t := powersetCard (d+1) T)
    (fun e he => get e he)]
  apply sum_le_sum
  intro U _
  apply card_le_card_of_injOn (fun e => e \ T)
  · intro e he
    obtain ⟨i,eq⟩ := mem_filter.mp he
    change e ∩ T = U at eq
    subst U
    exact out_mem.mpr ⟨⟨sdiff_disjoint.mono_right inter_subset_right,
      by rw [sdiff_union_inter]; exact (mem_filter.mp i).1⟩,sdiff_disjoint⟩
  intro e he f hf eq
  change e \ T = f \ T at eq
  have s : e ∩ T = f ∩ T := (mem_filter.mp he).2.trans (mem_filter.mp hf).2.symm
  exact (sdiff_union_inter e T).symm.trans (by rw [eq,s,sdiff_union_inter])

end Low

end
end Ulam.Odd
