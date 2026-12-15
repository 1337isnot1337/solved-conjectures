import Conjectures.JointWordCriterion

/-! Reduction of the unmarked signed problem to finite, independent
transpositions. Uniform approximation of the kernel on each coordinate
suffices. All inputs on the left of the limit use the same generators. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open scoped Classical
noncomputable section

variable {J : Type*}

/-- Uniform approximation of a finite product over varying sample spaces. -/
theorem uniform_product {Ω : ℕ → Type*} (S : Finset J)
    (f g : ∀ N, Ω N → J → ℝ) (M : J → ℝ) (hM : ∀ i, 0 ≤ M i)
    (hf : ∀ i ∈ S, ∀ N x, |f N x i| ≤ M i)
    (hg : ∀ i ∈ S, ∀ N x, |g N x i| ≤ M i)
    (he : ∀ i ∈ S, ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, ∀ x, |f N x i - g N x i| ≤ ε)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ x, |(∏ i ∈ S, f N x i) - ∏ i ∈ S, g N x i| ≤ ε := by
  induction S using Finset.induction_on generalizing ε with
  | empty => exact Eventually.of_forall fun _ _ => by simpa using hε.le
  | @insert j S hj ih =>
    have hsub := subset_insert j S
    let T := ∏ i ∈ S, M i
    have ht : 0 ≤ T := Finset.prod_nonneg fun _ _ => hM _
    let K := M j + T + 1
    have hk : 0 < K := by unfold K; linarith [hM j]
    have hd := div_pos hε hk
    have hh := ih (fun i hi => hf i (hsub hi)) (fun i hi => hg i (hsub hi))
      (fun i hi => he i (hsub hi)) hd
    filter_upwards [hh, he j (mem_insert_self j S) _ hd] with N hN hN'
    intro x
    have hb : |∏ i ∈ S, g N x i| ≤ T := by
      rw [Finset.abs_prod]
      exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i hi => hg i (hsub hi) _ _
    rw [prod_insert hj,prod_insert hj]
    have ha := mul_le_mul (hf j (mem_insert_self j S) N x) (hN x)
      (abs_nonneg _) (hM j)
    have hc := mul_le_mul (hN' x) hb (abs_nonneg _) hd.le
    rw [← abs_mul] at ha hc
    have hd' := (abs_add_le _ _).trans (add_le_add ha hc)
    convert hd'.trans (show M j * (ε / K) + ε / K * T ≤ ε from by
      have hx : K * (ε / K) = ε := mul_div_cancel₀ _ hk.ne'
      linarith only [show (M j + T + 1) * (ε / K) = ε from hx,hd]) using 2
    ring

theorem uniform_cuts_bound (F : RankTest) (N r : ℕ) (W : Perm (Fin (N+1))) :
    |(oneCut^[r] (atRank F N)) W| ≤ ‖F‖ := by
  induction r generalizing W with
  | zero => simpa [atRank] using F.norm_coe_le_norm (rankedCycles N W)
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    exact pairMean_bound fun _ _ => ih _

namespace Circuits

variable {I A : Type*} [Fintype I] [Fintype A] {c : Circuits I A}
    {target : A → Bool} {len : I → ℕ} {s : c.Starts}
    (ht : ∀ a, target (c.flip a) = !target a)

def family (len : I → ℕ) (N : ℕ) (a : {z // target z = true} → Perm (Fin (N+1)))
    (i : I) : CompactRanks := point ht i (len i) N a

def Roots.times (h : c.Roots len) (b : {z // target z = true}) (i : I) : ℕ :=
  letI : NeZero (len i) := ⟨(h.pos i).ne'⟩
  c.multiplicityAt b i (len i)

def afterCuts (len : I → ℕ) (S : Finset I) (r : I → ℕ) (F : I → RankTest) (N : ℕ) :=
  uniformMean fun a : {z // target z = true} → Perm (Fin (N+1)) =>
    ∏ i ∈ S, (oneCut^[r i] (atRank (F i) N)) (walk ht a i (len i))

omit [Fintype I] in
theorem absolute_transfer (len : I → ℕ) (S : Finset I) (r : I → ℕ) (F : I → RankTest) :
    Tendsto (fun N => uniformMean fun a : {z // target z = true} → Perm (Fin (N+1)) =>
      |(∏ i ∈ S, (oneCut^[r i] (atRank (F i) N)) (walk ht a i (len i))) -
        productTest S coord (advance r F) (family ht len N a)|) atTop (𝓝 0) := by
  let f := fun N (a : {z // target z = true} → Perm (Fin (N+1))) i =>
    (oneCut^[r i] (atRank (F i) N)) (walk ht a i (len i))
  let g := fun N (a : {z // target z = true} → Perm (Fin (N+1))) i =>
    (advance r F i) (coord i (family ht len N a))
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hu := uniform_product S f g (fun i => ‖F i‖) (fun _ => norm_nonneg _)
    (fun _ _ _ _ => uniform_cuts_bound _ _ _ _)
    (fun _ _ _ _ => step_bound _ _ (permutation_mass _))
    (fun i _ _ he => (uniform_stack (r i) (F i) he).mono fun _ hN _ => hN _)
    (half_pos hε)
  filter_upwards [hu] with N hN
  rw [Real.dist_eq,sub_zero,abs_of_nonneg ((mean_const 0).ge.trans
    (mean_mono fun _ => abs_nonneg _))]
  exact ((mean_mono hN).trans_eq (mean_const _)).trans_lt (half_lt_self hε)

omit [Fintype I] in
theorem kernel_transfer (len : I → ℕ) (S : Finset I) (r : I → ℕ) (F : I → RankTest) :
    Tendsto (fun N => afterCuts ht len S r F N -
      productMean (family ht len) S (advance r F) N) atTop (𝓝 0) := by
  have he := absolute_transfer ht len S r F
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [he.eventually (gt_mem_nhds hε)] with N hN
  rw [Real.dist_eq,sub_zero,afterCuts,productMean,← mean_sub]
  exact (mean_abs _).trans_lt hN

def Roots.FiniteCuts (h : c.Roots len) (S : Finset I) :=
  ∀ t ⊆ S, ∀ b : {z // target z = true}, ∀ F : I → RankTest,
    Tendsto (fun N => productMean (family ht len) t F N -
      afterCuts ht len t (h.times b) F N) atTop (𝓝 0)

theorem Roots.joint_of_cuts (h : c.Roots len) (S : Finset I)
    (hs : ∀ i ∈ S, s.base i = i) (hc : h.FiniteCuts ht S) (F : I → RankTest) :
    Tendsto (fun N => uniformMean fun a : {z // target z = true} → Perm (Fin (N+1)) =>
      ∏ i ∈ S, F i (rankedCycles N (walk ht a i (len i)))) atTop
        (𝓝 (∏ i ∈ S, stickMean (F i))) := by
  refine joint_product_limit (Y := family ht len) S ?_ ?_ F
  · intro i hi G
    have : NeZero (len i) := ⟨(h.pos i).ne'⟩
    exact h.marginal_limit ht (hs i hi) rfl G
  · intro t hsub i hi
    have : NeZero (len i) := ⟨(h.pos i).ne'⟩
    obtain ⟨b,hb⟩ := positive_steps ht i (len i)
    refine ⟨h.times b,hb,?_⟩
    intro G
    have hh := (hc t hsub b G).add (kernel_transfer ht len t (h.times b) G)
    simpa only [sub_add_sub_cancel,zero_add] using hh

end Circuits

end
end FerayNonpower.Joint
