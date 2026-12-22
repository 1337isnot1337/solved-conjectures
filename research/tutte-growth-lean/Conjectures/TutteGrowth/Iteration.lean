import Conjectures.TutteGrowth.FixedPoint

/-!
# Upper and lower tree approximations

The two extremal initial messages generate monotone sequences. Their limits are
fixed points by continuity, so the single-crossing estimate identifies them.
The same argument squeezes iterates with boundary values varying with the depth.
-/

namespace TutteGrowth

open Filter Topology

noncomputable def iterateTree (w c z : ℝ) (k : ℕ) (a : ℝ) : ℕ → ℝ
  | 0 => a
  | n + 1 => response w c z k (iterateTree w c z k a n)

variable {w c z x y t : ℝ} {k : ℕ}

theorem iterateTree_mem (hw : 0 < w) (hc : -1 - w < c) (hz : 0 < z) (hz₁ : z ≤ 1)
    (k : ℕ) (hx : x ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    iterateTree w c z k x n ∈ Set.Icc (0 : ℝ) 1 := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    have h := response_range hw hc hz k ih
    exact ⟨h.1.le, h.2.trans hz₁⟩

theorem iterateTree_mono (hw : 0 < w) (hc : -1 - w < c) (hz : 0 < z) (hz₁ : z ≤ 1)
    (k n : ℕ) (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1)
    (hxy : x ≤ y) : iterateTree w c z k x n ≤ iterateTree w c z k y n := by
  induction n with
  | zero => exact hxy
  | succ n ih =>
    exact response_mono hw hc hz k (iterateTree_mem hw hc hz hz₁ k hx n)
      (iterateTree_mem hw hc hz hz₁ k hy n) ih

theorem lower_mono (hw : 0 < w) (hc : -1 - w < c) (hz : 0 < z) (hz₁ : z ≤ 1)
    (k : ℕ) : Monotone (iterateTree w c z k 0) := by
  have hm := iterateTree_mem hw hc hz hz₁ k (x := 0) ⟨le_rfl, zero_le_one⟩
  apply monotone_nat_of_le_succ
  intro n
  induction n with
  | zero => exact (hm 1).1
  | succ n ih => exact response_mono hw hc hz k (hm n) (hm (n + 1)) ih

theorem upper_anti (hw : 0 < w) (hc : -1 - w < c) (hz : 0 < z) (hz₁ : z ≤ 1)
    (k : ℕ) : Antitone (iterateTree w c z k 1) := by
  have hm := iterateTree_mem hw hc hz hz₁ k (x := 1) ⟨zero_le_one, le_rfl⟩
  apply antitone_nat_of_succ_le
  intro n
  induction n with
  | zero => exact (hm 1).2
  | succ n ih => exact response_mono hw hc hz k (hm (n + 1)) (hm n) ih

theorem limit_fixed (hw : 0 < w) (hc : -1 - w < c) (hz : 0 < z) (hz₁ : z ≤ 1)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (h : Tendsto (iterateTree w c z k x) atTop (𝓝 t)) :
    t ∈ Set.Icc (0 : ℝ) 1 ∧ response w c z k t = t := by
  have hm : ∀ᶠ n in atTop, iterateTree w c z k x n ∈ Set.Icc (0 : ℝ) 1 :=
    Eventually.of_forall (iterateTree_mem hw hc hz hz₁ k hx)
  have ht := isClosed_Icc.mem_of_tendsto h hm
  have hn : Tendsto (fun n : ℕ => n + 1) atTop atTop :=
    tendsto_atTop.2 fun b => eventually_atTop.2 ⟨b, fun n hbn => hbn.trans (Nat.le_succ n)⟩
  have hc' := (response_continuous hw hc z k t ht).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨h, hm⟩)
  have hl : Tendsto (fun n => response w c z k (iterateTree w c z k x n)) atTop (𝓝 t) :=
    h.comp hn
  exact ⟨ht, tendsto_nhds_unique hc' hl⟩

/-- The least fixed point in the unit interval, including at the endpoint z = 1. -/
noncomputable def leastRoot (w c z : ℝ) (k : ℕ) : ℝ := ⨆ n, iterateTree w c z k 0 n

theorem lower_converges (hw : 0 < w) (hc : -1 - w < c) (hz : 0 < z) (hz₁ : z ≤ 1)
    (k : ℕ) : Tendsto (iterateTree w c z k 0) atTop (𝓝 (leastRoot w c z k)) := by
  apply tendsto_atTop_ciSup (lower_mono hw hc hz hz₁ k)
  exact ⟨1, by rintro _ ⟨n, rfl⟩; exact (iterateTree_mem hw hc hz hz₁ k ⟨le_rfl, zero_le_one⟩ n).2⟩

theorem leastRoot_spec (hw : 0 < w) (hc : -1 - w < c) (hz : 0 < z) (hz₁ : z ≤ 1)
    (k : ℕ) : leastRoot w c z k ∈ Set.Icc (0 : ℝ) 1 ∧
      response w c z k (leastRoot w c z k) = leastRoot w c z k :=
  limit_fixed hw hc hz hz₁ ⟨le_rfl, zero_le_one⟩ (lower_converges hw hc hz hz₁ k)

theorem leastRoot_le (hw : 0 < w) (hc : -1 - w < c) (hz : 0 < z) (hz₁ : z ≤ 1)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (h : response w c z k x ≤ x) :
    leastRoot w c z k ≤ x := by
  apply le_of_tendsto (lower_converges hw hc hz hz₁ k)
  apply Eventually.of_forall
  intro n
  induction n with
  | zero => exact hx.1
  | succ n ih =>
    have hn := iterateTree_mem hw hc hz hz₁ k (x := 0) ⟨le_rfl, zero_le_one⟩ n
    exact (response_mono hw hc hz k hn hx ih).trans h

theorem upper_converges (hw : 0 < w) (hc : -1 - w < c) (hc₁ : c ≤ 1)
    (hz : 0 < z) (hz₁ : z < 1) (k : ℕ) :
    Tendsto (iterateTree w c z k 1) atTop (𝓝 (leastRoot w c z k)) := by
  have hb : BddBelow (Set.range (iterateTree w c z k 1)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (iterateTree_mem hw hc hz hz₁.le k ⟨zero_le_one, le_rfl⟩ n).1
  have ht := tendsto_atTop_ciInf (upper_anti hw hc hz hz₁.le k) hb
  have hi := limit_fixed hw hc hz hz₁.le ⟨zero_le_one, le_rfl⟩ ht
  have hl := leastRoot_spec hw hc hz hz₁.le k
  rwa [← fixed_unique hw hc hc₁ hz hz₁ hi.1 hl.1 hi.2 hl.2]

theorem tree_squeeze (hw : 0 < w) (hc : -1 - w < c) (hc₁ : c ≤ 1)
    (hz : 0 < z) (hz₁ : z < 1) (k : ℕ) (a : ℕ → ℝ) (ha : ∀ n, a n ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun n => iterateTree w c z k (a n) n) atTop (𝓝 (leastRoot w c z k)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (lower_converges hw hc hz hz₁.le k)
    (upper_converges hw hc hc₁ hz hz₁ k) ?_ ?_
  · exact fun n => iterateTree_mono hw hc hz hz₁.le k n ⟨le_rfl, zero_le_one⟩ (ha n) (ha n).1
  · exact fun n => iterateTree_mono hw hc hz hz₁.le k n (ha n) ⟨zero_le_one, le_rfl⟩ (ha n).2

end TutteGrowth
