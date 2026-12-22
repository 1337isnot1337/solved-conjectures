import Conjectures.PCFRound
import Conjectures.PCFFirstLaw
import Conjectures.PCFProbTail

/-! Scheduling the holes with independent uniform indices. -/

namespace PCF
open Finset Real CliqueFreePacking.Sharp
noncomputable section

variable {V C : Type} {R : ℕ}

def Scheduled (f : V → Option C) (σ : V → Fin R) (S : Finset V) (n : ℕ) (δ : ℝ) :=
  ∀ i : ℕ, i < R → |((slot f σ i S).card:ℝ) - (holes f S).card / (R:ℝ)| ≤ δ*n/R

variable [DecidableEq V]

omit [DecidableEq V] in
theorem slot_filter (f : V → Option C) (σ : V → Fin R) (i : ℕ) (S : Finset V) :
    slot f σ i S = (holes f S).filter fun x => (σ x).val = i := by
  ext x
  simp [slot,holes,and_assoc]

private theorem slot_one (f : V → Option C) (u v : V → Fin R) (i : ℕ) (S : Finset V)
    (x : V) (e : ∀ j, j ≠ x → u j = v j) :
    ((slot f u i S).card:ℝ) - (slot f v i S).card ≤ if x ∈ S then 2 else 0 := by
  by_cases hx : x ∈ S
  · have sub : slot f u i S ⊆ insert x (slot f v i S) := by
      intro j hj
      by_cases h : j = x
      · exact mem_insert.mpr (Or.inl h)
      · exact mem_insert_of_mem (by simpa only [slot,mem_filter,e j h] using hj)
    have hc := (card_le_card sub).trans (card_insert_le _ _)
    rw [ite_eq_left hx,sub_le_iff_le_add']
    exact_mod_cast hc.trans (Nat.add_le_add_left (show 1 ≤ 2 by decide) _)
  · have sub : slot f u i S ⊆ slot f v i S := by
      intro j hj
      have h := ne_of_mem_of_not_mem (mem_filter.mp hj).1 hx
      simpa only [slot,mem_filter,e j h] using hj
    rw [ite_eq_right hx]
    exact sub_nonpos.mpr (by exact_mod_cast card_le_card sub)

theorem slot_changes (f : V → Option C) (i : ℕ) (S : Finset V) :
    Changes (fun x => if x ∈ S then 2 else 0)
      (fun σ : V → Fin R => ((slot f σ i S).card:ℝ)) := by
  intro x u v e
  rw [abs_sub_le_iff]
  exact ⟨slot_one f u v i S x e,slot_one f v u i S x (fun j h => (e j h).symm)⟩

variable [Fintype V] [NeZero R]

theorem slot_avg (f : V → Option C) (i : ℕ) (hi : i < R) (S : Finset V) :
    avg (fun σ : V → Fin R => ((slot f σ i S).card:ℝ)) = (holes f S).card / (R:ℝ) := by
  have he (x : V) : prob (fun σ : V → Fin R => (σ x).val = i) = (R:ℝ)⁻¹ := by
    rw [prob_coord x (fun j : Fin R => j.val = i)]
    have he' (j : Fin R) : j.val = i ↔ j = ⟨i,hi⟩ := ⟨fun h => Fin.ext h,fun h => congrArg Fin.val h⟩
    simp [prob,avg_eq,he']
  simp only [slot_filter]
  rw [avg_filter (holes f S) (fun (σ : V → Fin R) x => (σ x).val = i)]
  simp only [he,sum_const,nsmul_eq_mul,div_eq_mul_inv]

end
end PCF
