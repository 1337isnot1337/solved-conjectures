import Conjectures.RohrbachBracket

namespace Rohrbach
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N : ℕ} {C L c a : ℝ}
  {w u v : ℕ → ℝ} {A B : Finset ℤ}


def onMesh (D : ℕ) := (range (D+1)).image (fun j : ℕ => (j:ℝ)/D)

def lattice (n D : ℕ) :=
  {c : ℝ | ∃ w, Fits n w c ∧ ∀ i < n, w i ∈ onMesh D}

def discrete (n D : ℕ) := sSup (lattice n D)

variable {D : ℕ}

theorem lattice_subset (n D : ℕ) : lattice n D ⊆ levels n := by
  rintro c ⟨w,h,_⟩
  exact ⟨w,h⟩

theorem lattice_zero (n D : ℕ) : 0 ∈ lattice n D :=
  ⟨_,zero_fits n,fun _ _ => mem_image.mpr ⟨0,by simp,by simp⟩⟩

theorem floor_both (hd : 0 < D) (ha : 0 ≤ a) :
    (⌊a*D⌋₊:ℝ)/D ≤ a ∧ a ≤ (⌊a*D⌋₊:ℝ)/D + 1/D := by
  have hp : 0 < (D:ℝ) := by positivity
  rw [div_le_iff₀ hp,← add_div,le_div_iff₀ hp]
  exact ⟨Nat.floor_le (by positivity),(Nat.lt_floor_add_one _).le⟩

theorem Fits.at_most (h : Fits n w c) (hi : i < n) : w i ≤ 1 :=
  (single_le_sum (f:=w) (fun j _ => h.pos j) (mem_range.mpr hi)).trans h.mass

theorem mesh_error (h : Fits n w c)
    (hu : ∀ i, 0 ≤ u i) (hw : ∀ i, u i ≤ w i) (ha : ∀ i, w i ≤ u i + 1/D)
    (hs : s < n) : square w s ≤ square u s + 2/D := by
  have ht : (∑ i ∈ range (s+1), w (s-i)) = total (s+1) w := by
    simpa [total] using sum_range_reflect w (s+1)
  have hb := (total_mono h.pos (show s+1 ≤ n from hs)).trans h.mass
  have hl : ∀ i, w i * w (s-i) ≤ u i * u (s-i) + (w i + w (s-i))/D := by
    intro i
    have h₁ := mul_le_mul_of_nonneg_right (ha i) (h.pos (s-i))
    have h₂ := mul_le_mul_of_nonneg_left (ha (s-i)) (hu i)
    have h₃ := mul_le_mul_of_nonneg_right (hw i) (by positivity : 0 ≤ 1/(D:ℝ))
    rw [div_eq_mul_one_div]
    linarith
  apply (sum_le_sum (s:=range (s+1)) (fun i _ => hl i)).trans
  rw [sum_add_distrib,← divide_sum,sum_add_distrib,ht]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right (show total (s+1) w +
    total (s+1) w ≤ 2 by linarith) (Nat.cast_nonneg _))

end
end Rohrbach
