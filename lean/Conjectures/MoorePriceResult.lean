import Conjectures.MoorePriceMatrix
import Conjectures.MoorePriceSum
import Conjectures.MooreRootsEstimate

/-! An explicit lower bound on the sum of the absolute walk polynomial
values for any regular graph of sufficiently large degree. -/

namespace MooreGap.Price
open Filter Finset Real Roots

theorem lower : ∃ c : ℝ, 0 < c ∧ ∀ᶠ d : ℕ in atTop,
    ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] {G : SimpleGraph V}
      [DecidableRel G.Adj] (_reg : G.IsRegularOfDegree d) (h : (G.adjMatrix ℝ).IsHermitian),
      c*Fintype.card V*√(d:ℝ) ≤ ∑ i, |F ((d:ℝ)-1) 3 (h.eigenvalues i)| := by
  have cp := zero_lt_one.trans_le C_one
  refine ⟨1/(4*C),by positivity,?_⟩
  have grow : Tendsto (fun d : ℕ => √((d:ℝ)-1)) atTop atTop :=
    sqrt_growth (d:=id) tendsto_id
  filter_upwards [eventually_ge_atTop 2,grow.eventually_ge_atTop 20,
    grow.eventually_ge_atTop (2*(1+C))] with d hd hr big
  intro V ft dec nv G adj reg h
  let r := √((d:ℝ)-1)
  change 20 ≤ r at hr
  have dp : (2:ℝ) ≤ d := by exact_mod_cast hd
  have sq : r^2 = (d:ℝ)-1 := sq_sqrt (by linarith)
  have root : √(d:ℝ) ≤ 2*r := sqrt_le_iff.mpr ⟨by linarith, by linarith only [sq,dp]⟩
  obtain ⟨ne,det⟩ := shifted h
  have moment := squares reg h
  rw [show (d:ℝ) = r^2 + 1 by linarith only [sq]] at moment
  have full := aggregate hr big ne det moment
  rw [sq] at full
  field_simp
  linarith only [full,mul_le_mul_of_nonneg_left root (Nat.cast_nonneg (α:=ℝ) (Fintype.card V))]

end MooreGap.Price
