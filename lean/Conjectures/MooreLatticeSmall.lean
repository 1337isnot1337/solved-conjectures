import Conjectures.MooreFactorScale
import Mathlib.Tactic.FieldSimp

namespace MooreGap.Lattice
open Filter Topology
noncomputable section

variable {u : Filter ℕ} [u.NeBot]

theorem stationary {a : ℕ → ℤ} {x : ℝ}
    (ha : Tendsto (fun n => (a n:ℝ)) u (𝓝 x)) : ∀ᶠ n in u, (a n:ℝ) = x := by
  obtain ⟨b,hb⟩ := Real.isClosed_range_intCast.mem_of_tendsto ha
    (Eventually.of_forall fun n => ⟨a n,rfl⟩)
  have hd := (ha.sub_const x).abs
  rw [sub_self,abs_zero] at hd
  filter_upwards [hd.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with n hn
  change |(a n:ℝ) - x| < 1 at hn
  rw [← hb,← Int.cast_sub,← Int.cast_abs,← Int.cast_one,Int.cast_lt] at hn
  have same := sub_eq_zero.mp (show a n - b = 0 from by
    by_contra ne
    exact (not_lt_of_ge (Int.one_le_abs ne)) hn)
  rw [same,hb]

theorem correction {t : ℕ → ℝ} {D b e : ℝ} {a : ℕ → ℤ}
    (ht : Tendsto t u atTop) (hp : 0 < D)
    (ha : Tendsto (fun n => t n^2 * ((a n:ℝ) - D * (b + e/t n^2))) u (𝓝 0)) :
    e = 0 := by
  have grow : Tendsto (fun n => t n ^ 2) u atTop :=
    (tendsto_pow_atTop (n:=2) (by norm_num)).comp ht
  have lim : Tendsto (fun n => (a n:ℝ)) u (𝓝 (D*b)) := by
    have h := (ha.div_atTop grow).add
      (((tendsto_const_nhds (x:=e)).div_atTop grow).const_add b |>.const_mul D)
    rw [zero_add,add_zero] at h
    apply h.congr'
    filter_upwards [grow.eventually_gt_atTop 0] with n hn
    rw [mul_div_cancel_left₀ _ hn.ne',sub_add_cancel]
  have final : Tendsto (fun _ => -(D*e)) u (𝓝 0) := by
    apply ha.congr'
    filter_upwards [ht.eventually_gt_atTop 0,stationary lim] with n hn same
    rw [same]
    field_simp
    ring
  have zero : -(D*e) = 0 := tendsto_nhds_unique tendsto_const_nhds final
  exact (mul_eq_zero.mp (neg_eq_zero.mp zero)).resolve_left hp.ne'

end
end MooreGap.Lattice
