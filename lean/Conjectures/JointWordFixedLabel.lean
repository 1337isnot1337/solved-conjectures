import Conjectures.JointWordUnmarked

/-! Simultaneous conjugation of an arbitrary finite tuple commutes with
both signs of traversal. Hence a prescribed label sees the same cycle
law as a uniform label for each individual signed circuit. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology FerayConjugatePowerWord.Mixture
open scoped Classical
noncomputable section

namespace Circuits

variable {I A : Type*} [Fintype I] [Fintype A] {c : Circuits I A}
    {target : A → Bool} {len : I → ℕ} {s : c.Starts} {i : I}
    (ht : ∀ a, target (c.flip a) = !target a)
    {N n : ℕ}

omit [Fintype I] [Fintype A] in
theorem walk_map (g : {z // target z = true} → Perm (Fin N))
    (a : MulAut (Perm (Fin N))) (i : I) (k : ℕ) :
    walk ht (a ∘ g) i k = a (walk ht g i k) := by
  have hm (z : A) : follow ht (a ∘ g) z = a (follow ht g z) := by
    unfold follow
    split
    · rw [← Perm.inv_def,← Perm.inv_def,map_inv]
      rfl
    · rfl
  induction k with
  | zero => rw [walk,walk,map_one]
  | succ k ih => rw [walk,walk,hm,ih,map_mul]

def fixedMark (i : I) (n : ℕ) (f : ℝ → ℝ) (N : ℕ) (j : Fin (N+1)) :=
  uniformMean fun g : {z // target z = true} → Perm (Fin (N+1)) =>
    f (localMass (walk ht g i n) j)

omit [Fintype I] in
theorem fixed_equals_zero (i : I) (n : ℕ) (f : ℝ → ℝ) (N : ℕ) (j : Fin (N+1)) :
    fixedMark ht i n f N j = fixedMark ht i n f N 0 := by
  let a := MulAut.conj (swap 0 j)
  let e : Perm ({z // target z = true} → Perm (Fin (N+1))) :=
    Equiv.piCongrRight fun _ => a.toEquiv
  unfold fixedMark
  rw [← mean_equiv e]
  apply congrArg uniformMean
  funext g
  change f (localMass (walk ht (a ∘ g) i n) j) = _
  rw [walk_map]
  exact congrArg f (conjugated_mark _ _)

omit [Fintype I] in
theorem mark_average (i : I) (n : ℕ) (f : ℝ → ℝ) (N : ℕ) :
    uniformMean (fun g : {z // target z = true} → Perm (Fin (N+1)) =>
      uniformMean fun j => f (localMass (walk ht g i n) j)) =
        fixedMark ht i n f N 0 := by
  rw [mean_comm]
  change uniformMean (fixedMark ht i n f N) = _
  exact (congrArg uniformMean (funext (fixed_equals_zero ht i n f N))).trans (mean_const _)

variable [NeZero n]

theorem Roots.mark_comparison (h : c.Roots len) (hi : s.base i = i) (hn : len i = n)
    {f : ℝ → ℝ} (hc : Continuous f) {a : ℝ} (ha : 0 < a) (hf : ∀ x ≤ a, f x = f 0) :
    Tendsto (fun N => fixedMark ht i n f N 0 - uniformMark f N) atTop (𝓝 0) := by
  let g (x : ℝ) := f x - f 0
  obtain ⟨m,hm⟩ := cutoff_mark (f := g) ha fun x hx => sub_eq_zero.mpr (hf x hx)
  obtain ⟨G,hG⟩ := cube_extension (continuous_headMass m (f := g) (hc.sub continuous_const))
  have hh (N : ℕ) (W : Perm (Fin (N+1))) :
      G (rankedCycles N W) = uniformMean (fun j => g (localMass W j)) :=
    (hG _ (subPartition_cube (ranked_subPartition W))).trans (hm N W).symm
  have hl := (h.marginal_limit ht hi hn G).sub (stick_mean_limit G)
  unfold stickMean at hl
  rw [sub_self] at hl
  refine hl.congr fun N => ?_
  unfold atRank
  simp only [ranks,hh,mark_average,mean_mark_uniform]
  simp only [fixedMark,uniformMark,g,mean_sub,mean_const,sub_sub_sub_cancel_right]

theorem Roots.fixed_interior (h : c.Roots len) (hi : s.base i = i) (hn : len i = n)
    {t : ℝ} (ht' : t ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun N => fixedMark ht i n (atMost t) N 0) atTop (𝓝 t) := by
  have approx {a b : ℝ} (ha : 0 < a) (hab : a < b) :=
    h.mark_comparison ht hi hn (continuous_softCut a b) ha fun _ hx =>
      (softCut_one hab hx).trans (softCut_one hab ha.le).symm
  apply tendsto_order.mpr
  constructor
  · intro u hu
    obtain ⟨a,hlo,hat⟩ := exists_between (max_lt ht'.1 hu)
    have ha : 0 < a := (le_max_left _ _).trans_lt hlo
    have hua : u < a := (le_max_right _ _).trans_lt hlo
    have he := (approx ha hat).add (uniform_grid_limit ⟨ha.le,(hat.trans ht'.2).le⟩)
    rw [zero_add] at he
    filter_upwards [he.eventually (lt_mem_nhds hua)] with N hN
    have h₁ : fixedMark ht i n (softCut a t) N 0 ≤ fixedMark ht i n (atMost t) N 0 :=
      mean_mono fun _ => (softCut_bounds hat _).2
    have h₂ : uniformMark (atMost a) N ≤ uniformMark (softCut a t) N :=
      mean_mono fun _ => (softCut_bounds hat _).1
    linarith only [hN,h₁,h₂]
  · intro u hu
    obtain ⟨b,htb,hhi⟩ := exists_between (lt_min ht'.2 hu)
    have hb : b < 1 := hhi.trans_le (min_le_left _ _)
    have hbu : b < u := hhi.trans_le (min_le_right _ _)
    have he := (approx ht'.1 htb).add (uniform_grid_limit ⟨(ht'.1.trans htb).le,hb.le⟩)
    rw [zero_add] at he
    filter_upwards [he.eventually (gt_mem_nhds hbu)] with N hN
    have h₁ : fixedMark ht i n (atMost t) N 0 ≤ fixedMark ht i n (softCut t b) N 0 :=
      mean_mono fun _ => (softCut_bounds htb _).1
    have h₂ : uniformMark (softCut t b) N ≤ uniformMark (atMost b) N :=
      mean_mono fun _ => (softCut_bounds htb _).2
    linarith only [hN,h₁,h₂]

/-- The label can be prescribed separately at every degree. -/
theorem Roots.fixed_limit (h : c.Roots len) (hi : s.base i = i) (hn : len i = n)
    (j : (N : ℕ) → Fin (N+1)) (t : ℝ) :
    Tendsto (fun N => fixedMark ht i n (atMost t) N (j N)) atTop (𝓝 (min 1 (max 0 t))) := by
  suffices h0 : Tendsto (fun N => fixedMark ht i n (atMost t) N 0)
      atTop (𝓝 (min 1 (max 0 t))) from
    h0.congr fun N => (fixed_equals_zero ht i n _ N (j N)).symm
  rcases le_or_gt t 0 with ht0 | ht0
  · rw [max_eq_left ht0,min_eq_right zero_le_one]
    refine tendsto_const_nhds.congr fun N => ?_
    have he (W : Perm (Fin (N+1))) : ¬ localMass W 0 ≤ t :=
      not_le.mpr (ht0.trans_lt (localMass_bounds W _).1)
    simp only [fixedMark,atMost,he,ite_false,mean_const]
  rw [max_eq_right ht0.le]
  rcases le_or_gt 1 t with ht1 | ht1
  · rw [min_eq_left ht1]
    refine tendsto_const_nhds.congr fun N => ?_
    have he (W : Perm (Fin (N+1))) : localMass W 0 ≤ t :=
      (localMass_bounds W _).2.trans ht1
    simp only [fixedMark,atMost,he,ite_true,mean_const]
  rw [min_eq_right ht1.le]
  exact h.fixed_interior ht hi hn ⟨ht0,ht1⟩

end Circuits

end
end FerayNonpower.Joint
