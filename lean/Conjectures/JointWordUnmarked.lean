import Conjectures.JointWordControl

/-! Independence of the unmarked ranked cycle lists for a fixed family
of signed roots, expressed on arbitrary products of bounded continuous
tests. Neither marked lengths nor short counts enter this theorem. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology
open scoped Classical
noncomputable section

namespace Circuits

variable {I A : Type*} [Fintype I] [Fintype A]
    {c : Circuits I A} {target : A → Bool} {len : I → ℕ} {s : c.Starts}
    (ht : ∀ a, target (c.flip a) = !target a)

theorem Roots.finite_cuts (h : c.Roots len) (S : Finset I) (hs : ∀ i ∈ S, s.base i = i) :
    h.FiniteCuts ht S := by
  intro t hsub b G
  have : ∀ i, NeZero (len i) := fun i => ⟨(h.pos i).ne'⟩
  let M := 1 + ∑ i, ‖G i‖
  have hM : 1 ≤ M := le_add_of_nonneg_right (sum_nonneg fun _ _ => norm_nonneg _)
  have hG (i : I) : ‖G i‖ ≤ M :=
    (single_le_sum (f := fun i => ‖G i‖) (fun _ _ => norm_nonneg _) (mem_univ i)).trans
      (le_add_of_nonneg_left zero_le_one)
  have hm : 0 < M := zero_lt_one.trans_le hM
  let K := blockCost t (fun i => Fin (len i)) M + 2 * M ^ t.card
  have hK : 0 < K := add_pos_of_nonneg_of_pos
    (blockCost_nonneg _ _ hm.le) (by positivity)
  rw [Metric.tendsto_nhds]
  intro ε hε
  let ρ := ε / (2 * K)
  have hp : 0 < ρ := by unfold ρ; positivity
  obtain ⟨m,B,hq,hc⟩ := common_cover len (fun i => c.mask (n := len i) b i) G hp
  have : NeZero m := ⟨hq.ne'⟩
  have hl : Tendsto (fun N : ℕ => N+1) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_succ _) tendsto_id
  have hlim := (h.follows_limit ht (fun _ => (1 : Perm (Fin m))) (B+B) hp).comp hl
  filter_upwards [hc,hlim.eventually (gt_mem_nhds hp)] with N hN hsmall
  rw [Real.dist_eq,sub_zero]
  refine (h.mean_bound ht b t (fun i hi => hs i (hsub hi)) G hM hp.le hG hN).trans_lt ?_
  calc
    _ ≤ blockCost t (fun i => Fin (len i)) M * ρ + 2 * M ^ t.card * ρ :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hsmall.le (by positivity))
    _ = K * ρ := by unfold K; ring
    _ = ε / 2 := by unfold ρ; field_simp
    _ < ε := half_lt_self hε

theorem Roots.unmarked_limit (h : c.Roots len) (S : Finset I) (hs : ∀ i ∈ S, s.base i = i)
    (F : I → RankTest) :
    Tendsto (fun N => uniformMean fun a : {z // target z = true} → Perm (Fin (N+1)) =>
      ∏ i ∈ S, F i (FerayConjugatePowerWord.Mixture.rankedCycles N (walk ht a i (len i))))
        atTop (𝓝 (∏ i ∈ S, stickMean (F i))) :=
  h.joint_of_cuts ht S hs (h.finite_cuts ht S hs) F

end Circuits

end
end FerayNonpower.Joint
