import Conjectures.MooreUniformBasic

namespace MooreGap.Uniform
open Filter Real Finset Matrix
noncomputable section

theorem initial {k : ℕ} (hk : k = 3) : Walk.Excludes k := by
  subst k
  intro d V ft dec ne G adj data grow gap _size
  obtain ⟨c,hc,lower⟩ := Price.lower
  have large : Tendsto (fun n => (d n:ℝ)^(1/4:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp (tendsto_natCast_atTop_atTop.comp grow)
  obtain ⟨n,hn,sm,hi,big⟩ := ((grow.eventually lower).and
    ((gap (1/4) (by norm_num)).and ((large.eventually_ge_atTop 1).and
      (large.eventually_gt_atTop (2/c))))).exists
  have herm : ((G n).adjMatrix ℝ).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr (G n).isSymm_adjMatrix
  obtain ⟨B,hB,tr⟩ := Rect.signs herm ((d n:ℝ)-1)
  have low := hn (data n).regular herm
  rw [← tr] at low
  have est := low.trans (trace_bound hB (data n).error)
  let y := (d n:ℝ)^(1/4:ℝ)
  have p : 0 < y := zero_lt_one.trans_le hi
  have eq : √(d n:ℝ) = y^2 := by
    unfold y
    rw [sqrt_eq_rpow,← rpow_mul_natCast (Nat.cast_nonneg _)]
    norm_num
  rw [eq,mul_comm c,mul_assoc] at est
  have hn' := le_of_mul_le_mul_left est
    (Nat.cast_pos.mpr (Fintype.card_pos (α := V n)) : 0 < (Fintype.card (V n):ℝ))
  have greater := mul_lt_mul_of_pos_right ((div_lt_iff₀ hc).mp big) p
  unfold y at *
  nlinarith only [hn',greater,sm,hi]

end
end MooreGap.Uniform
