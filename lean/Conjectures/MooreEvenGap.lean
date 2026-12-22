import Conjectures.MooreEvenMain
import Conjectures.MooreBiResult
import Conjectures.MooreGapScale

/-! For a sequence of bipartite graphs with subpower errors, the two
part-indicator directions can be removed before factorisation. -/

namespace MooreGap.Even
open Filter Finset EvenWalk
noncomputable section

theorem excludes {k : ℕ} (hk : 6 ≤ k) : Excludes k := by
  intro d V ft dec nv G adj c σ hd hs data grow gap size
  let r (n : ℕ) := |(Fintype.card (V n):ℝ) - 2*T (d n) k|
  choose p mon splits facts using fun n => Bi.graph (hd n) (hs n) (data n)
  let R (n : ℕ) := ((p n).map (Int.castRingHom ℝ)).roots
  have card (n) : (R n).card + 2 = Fintype.card (V n) := (facts n).1
  apply impossible hk (R:=R) (r:=r) grow (fun _ => abs_nonneg _) gap
    _ _ _ (fun n => split (mon n) (splits n))
  · intro n x hx
    exact ((facts n).2.1 x hx).trans (half_le_self (abs_nonneg _))
  · filter_upwards [size,grow.eventually_ge_atTop 3] with n hn big
    rw [← card n] at hn
    have lt := pow_lt_pow_right₀ (a:=d n-1) (by omega) (show k - 1 < k by omega)
    omega
  · refine Eventually.of_forall fun n j hj => ?_
    have h := (facts n).2.2 j
    simp only [Matrix.trace,Matrix.diag_apply] at h
    simp only [(data n).diag j hj.le,sum_const,card_univ,nsmul_eq_mul] at h
    simpa only [← card n,Nat.cast_add,Nat.cast_ofNat] using h

end
end MooreGap.Even
