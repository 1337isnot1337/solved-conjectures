import Conjectures.TutteGrowth.Iteration

/-!
# Increasing the field to one

At the endpoint the fixed point need not be unique. Each finite lower iterate is
continuous in the field, so its supremum approaches the least endpoint fixed point.
In the negative range c < −1 a second scalar barrier keeps the pressure numerator
away from zero even at the endpoint.
-/

namespace TutteGrowth

open Filter Topology

variable {w c z u : ℝ} {k : ℕ}

theorem leastRoot_mono (hw : 0 < w) (hc : -1 - w < c) (hz : 0 < z)
    (hzu : z ≤ u) (hu : u ≤ 1) (k : ℕ) :
    leastRoot w c z k ≤ leastRoot w c u k := by
  have hs := leastRoot_spec hw hc (hz.trans_le hzu) hu k
  apply leastRoot_le hw hc hz (hzu.trans hu) hs.1
  exact le_trans (mul_le_mul_of_nonneg_right hzu (pow_nonneg (rootMap_pos hw hc hs.1).le k)) hs.2.le

theorem iterateTree_le_root (hw : 0 < w) (hc : -1 - w < c) (hz : 0 < z)
    (hz₁ : z ≤ 1) (k n : ℕ) : iterateTree w c z k 0 n ≤ leastRoot w c z k := by
  have hs := leastRoot_spec hw hc hz hz₁ k
  induction n with
  | zero => exact hs.1.1
  | succ n ih =>
    have hn := iterateTree_mem hw hc hz hz₁ k (x := 0) ⟨le_rfl, zero_le_one⟩ n
    exact (response_mono hw hc hz k hn hs.1 ih).trans hs.2.le

theorem iterateTree_continuousAt_one (hw : 0 < w) (hc : -1 - w < c) (k n : ℕ) :
    ContinuousAt (fun v => iterateTree w c v k 0 n) 1 := by
  induction n with
  | zero => exact continuousAt_const
  | succ n ih =>
    have hx := iterateTree_mem hw hc zero_lt_one le_rfl k (x := 0) ⟨le_rfl, zero_le_one⟩ n
    have hf := (rootMap_deriv (rootDen_pos hw hc hx).ne').continuousAt
    exact continuousAt_id.mul ((hf.comp (f := fun v => iterateTree w c v k 0 n) ih).pow k)

/-- The field may approach one along any filter inside the admissible interval. -/
theorem leastRoot_endpoint {α : Type*} {l : Filter α} {v : α → ℝ}
    (hw : 0 < w) (hc : -1 - w < c) (k : ℕ)
    (hv : Tendsto v l (𝓝 1)) (hi : ∀ᶠ i in l, v i ∈ Set.Ioc (0 : ℝ) 1) :
    Tendsto (fun i => leastRoot w c (v i) k) l (𝓝 (leastRoot w c 1 k)) := by
  apply tendsto_order.mpr
  constructor
  · intro x hx
    have h : ∃ n, x < iterateTree w c 1 k 0 n := by
      by_contra! hn
      exact hx.not_ge (le_of_tendsto (lower_converges hw hc zero_lt_one le_rfl k)
        (Eventually.of_forall hn))
    obtain ⟨n, hn⟩ := h
    have ht := (iterateTree_continuousAt_one hw hc k n).tendsto.comp hv
    filter_upwards [hi, (tendsto_order.mp ht).1 x hn] with i hvi hxi
    exact lt_of_lt_of_le hxi (iterateTree_le_root hw hc hvi.1 hvi.2 k n)
  · intro x hx
    filter_upwards [hi] with i hvi
    exact lt_of_le_of_lt (leastRoot_mono hw hc hvi.1 hvi.2 le_rfl k) hx

theorem barrier_mem (hc₁ : c < -1) : -1 / c ∈ Set.Ioo (0 : ℝ) 1 := by
  have h : c < 0 := by linarith
  exact ⟨div_pos_of_neg_of_neg (by norm_num) h, (div_lt_iff_of_neg h).mpr (by linarith)⟩

theorem rootMap_barrier (hw : 0 < w) (hc : -1 - w < c) (hc₁ : c < -1) :
    rootMap w c (-1 / c) = -1 / c := by
  have hb := barrier_mem hc₁
  have hd := rootDen_pos hw hc (x := -1 / c) ⟨hb.1.le, hb.2.le⟩
  have h : c ≠ 0 := by linarith
  unfold rootMap
  apply (div_eq_iff hd.ne').mpr
  unfold rootDen
  field_simp
  ring

theorem leastRoot_lt_barrier (hw : 0 < w) (hc : -1 - w < c) (hc₁ : c < -1)
    (hz : 0 < z) (hz₁ : z ≤ 1) (hk : 2 ≤ k) : leastRoot w c z k < -1 / c := by
  have hb := barrier_mem hc₁
  have hi : -1 / c ∈ Set.Icc (0 : ℝ) 1 := ⟨hb.1.le, hb.2.le⟩
  have h : response w c z k (-1 / c) < -1 / c := by
    unfold response
    rw [rootMap_barrier hw hc hc₁]
    refine lt_of_le_of_lt (mul_le_of_le_one_left (pow_nonneg hb.1.le k) hz₁) ?_
    exact lt_of_le_of_lt (pow_le_pow_of_le_one hb.1.le hb.2.le hk)
      (by rw [sq]; exact mul_lt_of_lt_one_left hb.1 hb.2)
  apply lt_of_le_of_ne (leastRoot_le hw hc hz hz₁ hi h.le)
  intro he
  have hs := (leastRoot_spec hw hc hz hz₁ k).2
  rw [he] at hs
  exact h.ne hs

theorem pressure_factor_pos (hw : 0 < w) (hc : -1 - w < c) (hc₁ : c < -1)
    (hz : 0 < z) (hz₁ : z ≤ 1) (hk : 2 ≤ k) :
    0 < 1 + c * (z * rootMap w c (leastRoot w c z k) ^ (k + 1)) := by
  have hs := leastRoot_spec hw hc hz hz₁ k
  have he := hs.2
  unfold response at he
  rw [pow_succ, ← mul_assoc z, he]
  have ht := lt_of_le_of_lt
    (mul_le_of_le_one_right hs.1.1 (rootMap_interval hw hc hs.1).2)
    (leastRoot_lt_barrier hw hc hc₁ hz hz₁ hk)
  have ha := (lt_div_iff_of_neg (show c < 0 by linarith)).mp ht
  linarith

end TutteGrowth
