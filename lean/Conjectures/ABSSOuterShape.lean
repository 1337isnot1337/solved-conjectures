import Conjectures.ABSSOuterDefs
import Conjectures.ABSSPartFinal
import Conjectures.ABSSPartScale

/-! Convert the output on a relabeled board to a packing in the original coordinates. -/

namespace ABSS.Outer
open Finset
open scoped Classical
noncomputable section

open Real Filter Equiv

variable {V : Type} [Fintype V] [DecidableEq V]

def Packs (R L : V → V → Prop) :=
  ∃ f : Perm V, ∀ ⦃x y⦄, R x y → ¬ L (f x) (f y)

theorem pack_relabel (G : Board V) (σ : Perm V)
    (solved : (G.relabel σ).initialState.solved) : Packs G.R G.L := by
  obtain ⟨f,bij,_,good⟩ := solved
  have inj : Function.Injective f := fun x y eq =>
    bij.injOn (mem_univ x) (mem_univ y) eq
  have sur : Function.Surjective f := by
    intro i
    obtain ⟨x,_,h⟩ := bij.surjOn (mem_univ i)
    exact ⟨x,h⟩
  exact ⟨(Equiv.ofBijective f ⟨inj,sur⟩).trans σ,
    fun x y h => good x (mem_univ x) y (mem_univ y) h⟩

theorem shaped (done : Nibble) : ∀ᶠ d : ℝ in atTop,
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Board V) {B : ℝ},
    d^(1.45:ℝ) ≤ B → B ≤ d^6 → 5 ≤ Fintype.card V →
    (∀ x, ((univ.filter (G.R x)).card:ℝ) ≤ d) →
    (∀ A, ((G.group A).card:ℝ) ≤ 2*B) →
    (∀ x, B ≤ ((G.group (G.g x)).card:ℝ)) →
    (∀ x, ((univ.filter (G.L x)).card:ℝ) ≤ ((10:ℝ)^13)⁻¹*log d/d*Fintype.card V) →
    Packs G.R G.L := by
  unfold Nibble at done
  filter_upwards [done,initial_scale,eventually_ge_atTop (2:ℝ)] with d solve room hd
  intro V _ _ G B lo hi order deg size large low
  have dp : 0 < d := by linarith
  have b0 : 0 ≤ B := le_trans (by positivity) lo
  have lp := log_nonneg (by linarith : 1 ≤ d)
  have small : ((10:ℝ)^12)⁻¹*log d/d ≤ 1 := by
    rw [div_le_iff₀ dp]
    linarith [log_le_sub_one_of_pos dp]
  obtain ⟨σ,h⟩ := initial_shape G order b0 dp.le (by positivity) small deg size large
    (fun x => (low x).trans_eq (by ring)) (room lo hi)
  exact pack_relabel G σ (solve _ _ lo hi h)

end
end ABSS.Outer
