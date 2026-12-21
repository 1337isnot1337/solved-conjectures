import Conjectures.MooreEvenSum
import Conjectures.MooreScalarResult

/-! Upper bound for the detector trace by the determinant inequality. -/

namespace MooreGap.Even
open Finset Filter Matrix Spectrum EvenWalk Real Roots
noncomputable section

theorem growth : Tendsto (fun d : ℕ => (d:ℝ)-1) atTop atTop :=
  tendsto_atTop.mpr fun b => (tendsto_natCast_atTop_atTop.eventually_ge_atTop (b+1)).mono
    fun _ he => le_sub_iff_add_le.mpr he

theorem upper {m : ℕ} (hm : m = 3 ∨ m = 5) :
    ∀ᶠ d : ℕ in atTop, ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {c : G.Coloring (Fin 2)} {σ : ℝ},
    |σ| = 1 → EvenWalk.Data G d m c σ → ∀ (U : Joint.Data G d m c σ) (L : ℕ),
    1 ≤ Joint.gap V d m → Joint.gap V d m ≤ (log ((d:ℝ)-1))^(1/8:ℝ) →
    3/4*(∑ l, Scalar.R ((d:ℝ)-1) m (U.herm.eigenvalues l) *
      Kernel.weight (Joint.gap V d m) L (U.e l))*log ((d:ℝ)-1) ≤
    ((E G d m c σ).rank:ℝ)*(52/100*log ((d:ℝ)-1)) + 2*(50*((d:ℝ)-1)^2*log ((d:ℝ)-1)) := by
  filter_upwards [eventually_ge_atTop 2,growth.eventually (Scalar.bound hm),
    growth.eventually (Scalar.principal hm)] with d hd other principal
  intro V ft de ne G adj c σ hs h U L ha cap
  let z := (d:ℝ)-1
  let w := fun l => Kernel.weight (Joint.gap V d m) L (U.e l)
  let f := U.herm.eigenvalues
  have hz : 1 ≤ z := by unfold z; linarith [show (2:ℝ) ≤ d by exact_mod_cast hd]
  have lp := log_nonneg hz
  have hw (l : V) : 0 ≤ w l ∧ w l ≤ 1 := Kernel.weight_bounds ha L (U.bound l)
  have hp : 0 < Joint.gap V d m := zero_lt_one.trans_le ha
  have hd' : 1 ≤ d := by omega
  rw [Joint.rank U.herm U.eig]
  refine sum_bound (i:=U.i) (j:=U.j) (f:=fun l => log |f l|) (g:=fun l => Scalar.R z m (f l)*w l)
    (mul_nonneg (by positivity) lp) (mul_nonneg (by norm_num) lp)
    (principal _ _ (hw U.i).1 (hw U.i).2 ?_)
    (principal _ _ (hw U.j).1 (hw U.j).2 ?_) ?_ (determinant hm hd' hs h U hp) ?_
  · simp [f,U.pos]
  · simp [f,U.neg]
  · intro l hl li lj
    have nz := (mem_filter.mp hl).2
    have b := U.bound l
    rw [U.outside l li lj,abs_mul,hs,one_mul,abs_neg] at b
    exact other _ _ (hw l).1 (hw l).2 (b.trans cap) ((supported hd' hs h U hp l).mp nz)
  · intro l hl
    have e : U.e l = 0 := by simpa using hl
    simp [w,e,Kernel.weight_zero]

end
end MooreGap.Even
