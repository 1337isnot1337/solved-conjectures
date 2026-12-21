import Conjectures.MooreUniformScale
import Conjectures.MooreUniformStart

/-! A uniform statement of both odd-girth and diameter estimates.
The initial trace bound and the higher-order trace obstruction fill
the two radii where irrationality of the limiting weights fails. -/

namespace MooreGap
open Filter Finset Walk
noncomputable section

theorem uniform_exclusion {k : ℕ} (hk : 3 ≤ k) : Walk.Excludes k := by
  by_cases e : k = 3
  · exact Uniform.initial e
  by_cases f : k = 5
  · subst k
    intro d V ft dec nv G adj data grow gap size
    let r (n : ℕ) := |(Fintype.card (V n):ℝ) - M (d n) 5|
    choose p mon split facts using
      fun n => Spectrum.graph (data n).regular (data n).error
    let R (n : ℕ) := ((p n).map (Int.castRingHom ℝ)).roots
    have card (n) : (R n).card + 1 = Fintype.card (V n) := (facts n).1
    apply Uniform.correction (R:=R) (r:=r) grow (fun _ => abs_nonneg _) gap
      (fun n => (facts n).2.1) _ _ (fun n => Factor.split (mon n) (split n))
    · filter_upwards [size] with n hn
      rw [← card n] at hn
      exact Nat.le_of_succ_le_succ hn
    · refine Eventually.of_forall fun n j hj => ?_
      have h := (facts n).2.2 j
      simp only [Matrix.trace,Matrix.diag_apply] at h
      simp only [(data n).diag j hj,sum_const,card_univ,nsmul_eq_mul] at h
      simpa only [← card n,Nat.cast_add,Nat.cast_one] using h
  exact excludes (by omega) f

theorem all_power_gaps {k : ℕ} (hk : 3 ≤ k) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ d : ℕ in atTop,
      ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      ((∀ v, d ≤ G.degree v) → ↑(2*k+1:ℕ) ≤ G.egirth →
        (M d k:ℝ) + (d:ℝ)^η ≤ Fintype.card V) ∧
      ((∀ v, G.degree v ≤ d) → G.ediam ≤ ↑k →
        (Fintype.card V:ℝ) + (d:ℝ)^η ≤ M d k) :=
  Walk.gap (by omega) (uniform_exclusion hk)

end
end MooreGap
