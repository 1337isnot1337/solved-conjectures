import Conjectures.PostageBoost

namespace Postage
open Finset
noncomputable section

open Filter
open scoped Topology
variable {h n m k r : ℕ} {pos : Bool} {A B : Finset ℤ} {x y : ℤ}

variable {D d Q u v : ℕ} {C L : ℝ}

/-- Fill the gaps in the polynomial sequence with the next larger basis. -/
theorem Boost.eventual (hh : 0 < h) (hn : 0 < n) (hq : 0 < Q)
    (hf : Q ≤ F pos h n) (hk : k ≤ F pos h n+1)
    (hb : Boost pos h n k Q) (hL : (inflation h Q)^h * ratio pos h n < L) :
    ∀ᶠ m in atTop, ratio pos h m < L := by
  obtain ⟨D,d,hD,hd,hu⟩ := hb
  have ht := (scale_ratio hD d h).const_mul ((inflation h Q)^h * ratio pos h n)
  rw [mul_one] at ht
  obtain ⟨u,hu⟩ := eventually_atTop.mp
    ((hu.and (ht.eventually (gt_mem_nhds hL))).and (eventually_gt_atTop 0))
  filter_upwards [eventually_ge_atTop (n*(scale D d u)^h)] with m hm
  obtain ⟨v,hv,hl,hr⟩ := next_point hD hd hn hh hm
  obtain ⟨⟨_,hb⟩,hv'⟩ := hu v hv
  have ha := convert_bound hq hf hk (hu (v+1) (by omega)).1.1
  exact (via_larger hh hn (scale_pos hD hv' d) hl hr.le ha).trans_lt hb

theorem eventually_large (pos : Bool) (hh : 0 < h) (Q : ℕ) :
    ∀ᶠ n in atTop, Q ≤ F pos h n := by
  filter_upwards [eventually_ge_atTop (Q^h)] with n hn
  by_contra! h'
  have := (F_lower pos hh n).trans (Nat.pow_le_pow_left h' h)
  omega

def Replicates (pos : Bool) (h : ℕ) :=
  ∀ Q : ℕ, 0 < Q → ∀ᶠ n in atTop, Boost pos h n (F pos h n+1) Q

theorem convergence (hh : 0 < h) (hr : Replicates pos h) :
    ∃ L : ℝ, Tendsto (ratio pos h) atTop (𝓝 L) := by
  refine tendsto_of_no_upcrossings dense_univ ?_
    (isBoundedUnder_of_eventually_le (Eventually.of_forall (ratio_le pos hh)))
    (isBoundedUnder_of_eventually_ge (Eventually.of_forall (ratio_nonneg pos h)))
  rintro x _ y _ hxy ⟨hx,hy⟩
  have ht := (inflation_limit h).mul_const x
  rw [one_mul] at ht
  obtain ⟨Q,hQ,hq⟩ := ((ht.eventually (gt_mem_nhds hxy)).and (eventually_gt_atTop 0)).exists
  obtain ⟨n,hl,ha,hf,hn⟩ := (hx.and_eventually
    ((hr Q hq).and ((eventually_large pos hh Q).and (eventually_gt_atTop 0)))).exists
  have hlt := (mul_le_mul_of_nonneg_left hl.le (pow_nonneg (inflation_pos h Q).le h)).trans_lt hQ
  exact hy ((ha.eventual hh hn hq hf le_rfl hlt).mono fun _ h => h.not_gt)

end
end Postage
