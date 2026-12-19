import Conjectures.RohrbachBracketMesh

namespace Rohrbach
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N : ℕ} {C L c a : ℝ}
  {w u v : ℕ → ℝ} {A B : Finset ℤ}


variable {D : ℕ}

theorem Fits.rounded (h : Fits n w c) (hd : 0 < D) :
    c - 2*n/D ∈ lattice n D := by
  let v := fun i => (⌊w i * D⌋₊:ℝ)/D
  have hv : ∀ i, 0 ≤ v i := fun i => by unfold v;positivity
  have hl : ∀ i, v i ≤ w i := fun i => (floor_both hd (h.pos i)).1
  have hh : ∀ i, w i ≤ v i + 1/D := fun i => (floor_both hd (h.pos i)).2
  refine ⟨v,⟨hv,(sum_le_sum fun i _ => hl i).trans h.mass,fun s hs => ?_⟩,fun i hi => ?_⟩
  · have hu := mul_le_mul_of_nonneg_left (mesh_error h hv hl hh hs)
      (Nat.cast_nonneg (α:=ℝ) n)
    rw [mul_add,← mul_div_assoc,mul_comm (n:ℝ) 2] at hu
    linarith [h.bound s hs]
  refine mem_image.mpr ⟨⌊w i * D⌋₊,mem_range.mpr (Nat.lt_succ_iff.mpr ?_),rfl⟩
  have ht := (div_le_iff₀ (by positivity : 0 < (D:ℝ))).mp ((hl i).trans (h.at_most hi))
  rw [one_mul] at ht
  exact_mod_cast ht

theorem discrete_bracket (hn : 0 < n) (hd : 0 < D) :
    discrete n D ≤ peak n ∧ peak n ≤ discrete n D + 2*n/D := by
  have hb := (levels_bdd hn).mono (lattice_subset n D)
  refine ⟨csSup_le ⟨_,lattice_zero n D⟩ (fun _ hc =>
    le_csSup (levels_bdd hn) (lattice_subset n D hc)),csSup_le (levels_nonempty n) ?_⟩
  rintro c ⟨w,h⟩
  exact sub_le_iff_le_add.mp (le_csSup hb (h.rounded hd))

end
end Rohrbach
