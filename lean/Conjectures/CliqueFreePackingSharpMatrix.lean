import Conjectures.CliqueFreePackingSharpPlan
import Conjectures.CliqueFreePackingSharpFlow
import Conjectures.CliqueFreePackingHistory

/-! Pass between cell sums and rectangular matrices on the remaining
rows and columns. A dominated flow is zero on every deleted cell. -/

namespace CliqueFreePacking.Sharp
open Finset Sampling Drift
open scoped Classical
noncomputable section

variable {B V : Type} [Fintype B] [Fintype V] {k : ℕ} {D : B → Board k V}
    {b : B} {p η e : ℝ} {f : Weights B k V}

theorem matrix_row (w : Cell B k V → ℝ) {i : Fin k} (hi : i ∈ (D b).rows) :
    ∑ v ∈ (D b).cols, raw D 1 w b i v = ∑ j ∈ line D b (.inl i), w j := by
  simpa only [Drift.mass,line,Sum.elim_inl,one_mul] using raw_row 1 w hi

theorem matrix_col (w : Cell B k V → ℝ) {v : V} (hv : v ∈ (D b).cols) :
    ∑ i ∈ (D b).rows, raw D 1 w b i v = ∑ j ∈ line D b (.inr v), w j := by
  simpa only [Drift.mass,line,Sum.elim_inr,one_mul] using raw_col 1 w hv

theorem matrix_box (w : Cell B k V → ℝ)
    {X : Finset (Fin k)} {Y : Finset V} (hx : X ⊆ (D b).rows) (hy : Y ⊆ (D b).cols) :
    (∑ i ∈ box (support D b) row col X Y, w i) =
      CliqueFreePacking.mass (raw D 1 w b) X Y := by
  simpa only [one_pow,one_mul] using raw_box D 1 w b hx hy

def Supplied (D : B → Board k V) (f : Weights B k V) (p η e : ℝ) : Prop :=
  ∀ b, Feasible (D b).rows (D b).cols (raw D 1 f.w b) k p η e

theorem Supplied.plan (h : Supplied D f p η e) :
    ∃ y, Plan D f p η y := by
  choose y bound rows cols using fun b => (h b).matrix
  let z : Cell B k V → ℝ := fun i => if i ∈ support D i.1 then y i.1 i.2.1 i.2.2 else 0
  have eq (b : B) (i : Fin k) (hi : i ∈ (D b).rows) (v : V) (hv : v ∈ (D b).cols) :
      raw D 1 z b i v = y b i v := by
    by_cases h₁ : (D b).retained i v
    · have a : (b,i,v) ∈ support D b := supported_iff.mpr ⟨rfl,hi,hv,h₁⟩
      simp [raw,h₁,z,a]
    obtain ⟨nn,hu⟩ := bound b i hi v hv
    rw [raw,ite_eq_right h₁] at hu
    rw [raw,ite_eq_right h₁]
    exact le_antisymm nn (nonpos_of_mul_nonpos_right hu
      (mul_pos (h b).size.time (by linarith only [(h b).size.small])))
  refine ⟨z,?_,fun i hi => ite_eq_right hi,?_,?_⟩
  · intro i
    unfold z
    split
    next hi =>
      obtain ⟨_,hr,hc,_⟩ := supported_iff.mp hi
      exact (bound _ _ hr _ hc).1
    exact le_rfl
  · rintro ⟨b,i,v⟩ hi
    obtain ⟨_,hr,hc,h₁⟩ := supported_iff.mp hi
    change (b,i,v) ∈ support D b at hi
    simpa [raw,h₁,z,hi] using (bound b i hr v hc).2
  intro b l hl
  cases l with
  | inl i =>
    have hi := inl_mem_disjSum.mp hl
    rw [← matrix_row z hi]
    exact (sum_congr rfl (eq b i hi)).trans (rows b i hi)
  | inr v =>
    have hv := inr_mem_disjSum.mp hl
    rw [← matrix_col z hv]
    exact (sum_congr rfl (fun i hi => eq b i hi v hv)).trans (cols b v hv)

end
end CliqueFreePacking.Sharp
