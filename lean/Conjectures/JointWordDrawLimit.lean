import Conjectures.JointWordDraw

/-! Continuity of the finite marked sample under matching of slots.
At zero limiting sampling probability, even arbitrary marks cause no
problem for bounded observations. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open scoped Classical
noncomputable section

variable {P J G : Type} {k m N : ℕ}

variable {H : Reading (Fin k) m → ℝ} {M : ℝ}
    {Z : ℕ → SlotState P (ZMod m)} {z : SlotState P (ZMod m)}

theorem Matches.draw_term (h : Matches Z z) (hH : ∀ a, |H a| ≤ M) (r : Fin k → P) :
    Tendsto (fun n => contribution H (Z n) r) atTop (𝓝 (contribution H z r)) := by
  by_cases hc : chance z.1 r = 0
  · have ht := (chance_limit h r).mul_const M
    rw [hc,zero_mul] at ht
    rw [contribution,hc,zero_mul]
    refine squeeze_zero_norm (fun n => ?_) ht
    rw [Real.norm_eq_abs]
    exact contribution_bound hH _ (h.good n) r
  have hp (i) : 0 < z.1 (r i) :=
    lt_of_le_of_ne (h.limit.1 _) (fun he => hc (prod_eq_zero (mem_univ i) he.symm))
  have hm := eventually_all.mpr fun i => h.marks (r i) (hp i)
  refine ((chance_limit h r).mul_const (H (recordDraw z r))).congr' ?_
  filter_upwards [hm] with n hn
  have hrec : recordDraw (Z n) r = recordDraw z r := Prod.ext rfl (funext hn)
  rw [contribution,hrec]

theorem draw_stable (hH : ∀ a, |H a| ≤ M) : StableTest (P := P) (draw H) := by
  intro Z z h
  refine weighted_sums (M := M) (fun n => draw_sum hH _ (h.good n))
    (draw_sum hH _ h.limit) (fun n => chance_total (h.good n) k)
    (chance_total h.limit k) ?_ (h.draw_term hH) (chance_limit h)
  intro n r
  rw [mul_comm]
  exact contribution_bound hH _ (h.good n) r

theorem draw_steps [NeZero m] (hM : 0 ≤ M) (hH : ∀ a, |H a| ≤ M)
    {d : ℕ → ℕ} (hd : Tendsto d atTop atTop) (W : ∀ n, Perm (Fin (d n+1)))
    {a : SlotState ℕ (ZMod m)} (ha : Matches (fun n => tagged m (d n) (W n)) a) (r : ℕ) :
    Tendsto (fun n => (oneCut^[r] (onTagged (draw H) (d n))) (W n))
      atTop (𝓝 ((slotKernel insertFront)^[r] (draw H) a)) :=
  marked_steps (draw_regular hM hH) (draw_stable hH) (draw_symmetric H) hd W ha r


end
end FerayNonpower.Joint
