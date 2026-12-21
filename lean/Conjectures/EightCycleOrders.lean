import Conjectures.EightCycleDenseSharp
import Conjectures.EightCycleThreshold
import Conjectures.EightCycleSparseBeta

/-! The threshold for unbounded guarantees follows directly from the path
lower bound and the fourth-root examples. -/

namespace EightCycle
open Finset Filter
open scoped Classical
noncomputable section

open Real

theorem unbounded_iff {β : ℝ} (_hb : 0 < β) (ht : β < 1) :
    (∀ L : ℝ, ∀ᶠ n : ℕ in atTop, Forces n ⌈(n:ℝ)^(2-β)⌉₊ L) ↔ β < 3/4 := by
  have ha := sub_pos.mpr ht
  constructor
  · intro guarantee
    by_contra! high
    obtain ⟨K,_,upper⟩ :=
      Quad.fourth_root (C:=2) (by norm_num) ha (by linarith)
    obtain ⟨n,hn,over,under⟩ :=
      ((eventually_ge_atTop 1).and (upper.and (guarantee (K+1)))).exists
    have one : 1 ≤ (n:ℝ) := by exact_mod_cast hn
    obtain ⟨h,⟨X,fi,G,card,_,count,all⟩,cap⟩ := over _ (edge_range ht one).2
    obtain ⟨H,sub,ord,big⟩ := under X G card count
    have gap := big.trans ((Nat.cast_le.mpr (all H sub ord)).trans cap)
    linarith
  intro small L
  obtain ⟨c,hc,low⟩ := sparse_lower
  filter_upwards [eventually_ge_atTop 1,Power.eventually_power ha (L/c),
    Power.eventually_power (by linarith : 0 < 3-4*β) (L/c)] with n hn d₁ d₄
  have one : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have pn : 0 < (n:ℝ) := by positivity
  let m := ⌈(n:ℝ)^(2-β)⌉₊
  have lo : (n:ℝ)*n^(1-β) ≤ m := (edge_range ht one).1
  have den : (n:ℝ)^(1-β) ≤ (m:ℝ)/n := (le_div_iff₀' pn).mpr lo
  have fourth : L/c ≤ ((m:ℝ)/n)^4/n := by
    refine d₄.trans ?_
    rw [show 3-4*β = (1-β)*(4:ℕ)-1 by push_cast; ring,rpow_sub pn,rpow_one,
      rpow_mul_natCast pn.le]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) den 4) pn.le
  have scale : L ≤ c*sparseRate n m := by
    exact (div_le_iff₀' hc).mp ((le_min (d₁.trans den) fourth).trans
      (le_add_of_nonneg_left zero_le_one))
  intro X _ G card count
  obtain ⟨H,sub,ord,size⟩ := low n m (by unfold m; positivity) X G card count
  exact ⟨H,sub,ord,scale.trans size⟩

end
end EightCycle
