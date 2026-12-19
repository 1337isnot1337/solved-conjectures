import Conjectures.JointWordArrayLaw

/-! Products of sample observations after a specified number of moves
in each circuit. The same common bound applies at finite degree and
under the limiting transition. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open Circuits
open scoped Classical
noncomputable section

attribute [local instance] Circuits.compactRanks_space arrayBorel unitSecond
variable {J : Type} [Fintype J] {m : ℕ} [NeZero m]

variable {k : ℕ} {M : ℝ} {H : J → Reading (Fin k) m → ℝ}

def arrayDraw (r : J → ℕ) (H : J → Reading (Fin k) m → ℝ) (z : Arrays J m) :=
  ∏ j, ((slotKernel insertFront)^[r j] (draw (H j))) (arrayAt j z)

omit [Fintype J] in
theorem draw_regular_steps (r : J → ℕ) (hM : 0 ≤ M) (hH : ∀ j a, |H j a| ≤ M) (j : J) :
    RegularSlot ((slotKernel insertFront)^[r j] (draw (H j))) M :=
  (draw_regular hM (hH j)).iterate insertFront (r j)

theorem arrayDraw_measurable (r : J → ℕ) (hM : 0 ≤ M) (hH : ∀ j a, |H j a| ≤ M) :
    Measurable (arrayDraw r H) :=
  Finset.measurable_fun_prod _ fun j _ =>
    (draw_regular_steps r hM hH j).1.comp (array_measurable j)

theorem arrayDraw_bound (r : J → ℕ) (hM : 0 ≤ M) (hH : ∀ j a, |H j a| ≤ M)
    {z : Arrays J m} (hz : CompleteArray z) : |arrayDraw r H z| ≤ M ^ Fintype.card J := by
  rw [arrayDraw,Finset.abs_prod,← card_univ,← prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
    fun j _ => (draw_regular_steps r hM hH j).2.2 _ (hz j)

def wordDraw {N : ℕ} (r : J → ℕ) (H : J → Reading (Fin k) m → ℝ)
    (W : J → Perm (Fin (N+1))) :=
  ∏ j, (oneCut^[r j] (markedSample (H j))) (W j)

omit [NeZero m] in
theorem wordDraw_bound {N : ℕ} (r : J → ℕ) (hH : ∀ j a, |H j a| ≤ M)
    (W : J → Perm (Fin (N+1))) : |wordDraw r H W| ≤ M ^ Fintype.card J := by
  rw [wordDraw,Finset.abs_prod,← card_univ,← prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
    fun j _ => marked_iterations (hH j) _ _

theorem wordDraw_limit (r : J → ℕ) (hM : 0 ≤ M) (hH : ∀ j a, |H j a| ≤ M)
    {d : ℕ → ℕ} (hd : Tendsto d atTop atTop) (W : ∀ n, J → Perm (Fin (d n+1)))
    {z : Arrays J m}
    (hz : ∀ j, Matches (fun n => tagged m (d n) (W n j)) (arrayAt j z)) :
    Tendsto (fun n => wordDraw r H (W n)) atTop (𝓝 (arrayDraw r H z)) :=
  tendsto_finsetProd _ fun j _ => sampled_steps hM (hH j) hd (fun n => W n j) (hz j) (r j)


end
end FerayNonpower.Joint
