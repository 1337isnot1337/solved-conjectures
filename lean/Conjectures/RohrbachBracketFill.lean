import Conjectures.RohrbachBracketMesh
import Conjectures.RohrbachBracketLower

namespace Rohrbach
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N : ℕ} {C L c a : ℝ}
  {w u v : ℕ → ℝ} {A B : Finset ℤ}


def fill (n : ℕ) (w : ℕ → ℝ) := atom (1-total n w) w

theorem Fits.fill_up (h : Fits n w c) (hn : 0 < n) :
    Fits n (fill n w) c ∧ total n (fill n w) = 1 := by
  have ha := sub_nonneg.mpr h.mass
  have hm : total n (fill n w) = 1 := by
    rw [fill,total_atom _ _ hn]
    ring
  refine ⟨⟨atom_pos h.pos ha,hm.le,fun i hi => (h.bound i hi).trans ?_⟩,hm⟩
  refine mul_le_mul_of_nonneg_left (square_mono h.pos ?_ i) (Nat.cast_nonneg _)
  intro i
  unfold fill atom
  split <;> linarith

variable {D : ℕ}

theorem fill_mesh (h : Fits n w c) (hd : 0 < D) (hw : ∀ j < n, w j ∈ onMesh D)
    (hi : i < n) : fill n w i ∈ onMesh D := by
  have hp : 0 < (D:ℝ) := by positivity
  let t j := ⌊w j * D⌋₊
  have he : ∀ j < n, w j = (t j:ℝ)/D := by
    intro j hj
    obtain ⟨k,_,hk⟩ := mem_image.mp (hw j hj)
    unfold t
    rw [← hk,div_mul_cancel₀ _ hp.ne',Nat.floor_natCast]
  let M := ∑ j ∈ range n, t j
  have ht : total n w = (M:ℝ)/D := by
    rw [total,sum_congr rfl (fun j hj => he j (mem_range.mp hj)),← divide_sum,
      show (M:ℝ) = ∑ j ∈ range n, (t j:ℝ) by unfold M;rw [Nat.cast_sum]]
  have hm : M ≤ D := by
    have hl := h.mass
    rw [ht,div_le_iff₀ hp,one_mul] at hl
    exact_mod_cast hl
  by_cases h₀ : i = 0
  · have hl : t i ≤ M := single_le_sum (f:=t) (fun _ _ => Nat.zero_le _) (mem_range.mpr hi)
    refine mem_image.mpr ⟨t i + (D-M),mem_range.mpr (by omega),?_⟩
    rw [fill,atom,ite_eq_left h₀,ht,he i hi,Nat.cast_add,Nat.cast_sub hm]
    field_simp
  rw [fill,atom,ite_eq_right h₀,add_zero]
  exact hw i hi

end
end Rohrbach
