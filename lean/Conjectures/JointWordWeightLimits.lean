import Conjectures.JointWordUniformGrid

/-! A limit for signed weighted sums with varying probabilities.
Finite subsums suffice after adding or subtracting a constant times
the probability mass. No uniform summable majorant is required. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology MeasureTheory
open scoped Classical
noncomputable section

variable {P : Type*}

theorem lower_sum {f : ℕ → P → ℝ} {g : P → ℝ} {s : ℕ → ℝ} {r a : ℝ}
    (hs : ∀ n, HasSum (f n) (s n)) (hg : HasSum g r)
    (hf : ∀ n p, 0 ≤ f n p) (hc : ∀ p, Tendsto (fun n => f n p) atTop (𝓝 (g p)))
    (ha : a < r) : ∀ᶠ n in atTop, a < s n := by
  obtain ⟨S,hS⟩ := (hg.eventually (lt_mem_nhds ha)).exists
  have ht := tendsto_finsetSum S (fun p _ => hc p)
  filter_upwards [ht.eventually (lt_mem_nhds hS)] with n hn
  exact hn.trans_le (((hs n).summable.sum_le_tsum S (fun p _ => hf n p)).trans_eq (hs n).tsum_eq)

theorem weighted_sums {f w : ℕ → P → ℝ} {g q : P → ℝ} {s : ℕ → ℝ} {r M : ℝ}
    (hs : ∀ n, HasSum (f n) (s n)) (hg : HasSum g r)
    (hw : ∀ n, HasSum (w n) 1) (hq : HasSum q 1)
    (hb : ∀ n p, |f n p| ≤ M * w n p)
    (hc : ∀ p, Tendsto (fun n => f n p) atTop (𝓝 (g p)))
    (hm : ∀ p, Tendsto (fun n => w n p) atTop (𝓝 (q p))) :
    Tendsto s atTop (𝓝 r) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have he := lower_sum (fun n => (hs n).add ((hw n).mul_left M)) (hg.add (hq.mul_left M))
      (fun n p => by linarith only [(abs_le.mp (hb n p)).1])
      (fun p => (hc p).add ((hm p).const_mul M)) (add_lt_add_left ha (M*1))
    simpa only [add_lt_add_iff_right] using he
  · intro a ha
    have he := lower_sum (fun n => ((hw n).mul_left M).sub (hs n)) ((hq.mul_left M).sub hg)
      (fun n p => sub_nonneg.mpr (abs_le.mp (hb n p)).2)
      (fun p => ((hm p).const_mul M).sub (hc p)) (sub_lt_sub_left ha (M*1))
    simpa only [sub_lt_sub_iff_left] using he

end
end FerayNonpower.Joint
