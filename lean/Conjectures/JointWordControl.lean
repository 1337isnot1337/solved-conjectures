import Conjectures.JointWordSimultaneous

/-! The exceptional event is uniform in the entire tuple of circuit
colorings. Its cost is bounded by twice a product bound. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology
open scoped Classical
noncomputable section

namespace Circuits

variable {I A C : Type*} [Fintype I] [Fintype C]
    {c : Circuits I A} {target : A → Bool} {len : I → ℕ} {s : c.Starts}
    (ht : ∀ a, target (c.flip a) = !target a) (b : {a // target a = true})
    {N : ℕ} (g : {a // target a = true} → Perm (Fin (N+1)))
    {B : ℕ} {ρ M : ℝ}

theorem Roots.joint_bound (h : c.Roots len) [∀ i, NeZero (len i)]
    (S : Finset I) (hs : ∀ i ∈ S, s.base i = i)
    (G : I → RankTest) (hM : 1 ≤ M) (hp : 0 ≤ ρ) (hG : ∀ i, ‖G i‖ ≤ M)
    (hc : ∀ i, CutCover C (c.mask (n := len i) b i) true B ρ ρ (atRank (G i) N)
      (walk ht g i (len i))) :
    |jointCut ht b g len S G - jointFresh ht g len S (h.times b) G| ≤
      blockCost S (fun i => Fin (len i)) M * ρ +
        2 * M ^ S.card * (if exceptionalRow ht g C B ρ then 1 else 0) := by
  by_cases hx : exceptionalRow ht g C B ρ
  · rw [ite_eq_left hx,mul_one]
    have hh (f : I → ℝ) (hf : ∀ i, |f i| ≤ ‖G i‖) : |∏ i ∈ S, f i| ≤ M ^ S.card := by
      rw [Finset.abs_prod,← prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun j _ => (hf j).trans (hG j)
    have ha : |jointCut ht b g len S G| ≤ M ^ S.card := by
      unfold jointCut
      refine pairMean_bound fun u v => hh _ fun i => ?_
      rw [← Real.norm_eq_abs]
      exact (G i).norm_coe_le_norm _
    have hb : |jointFresh ht g len S (h.times b) G| ≤ M ^ S.card :=
      hh _ fun i => uniform_cuts_bound _ _ _ _
    have hk := mul_nonneg (blockCost_nonneg S (fun i => Fin (len i))
      (zero_le_one.trans hM)) hp
    exact (abs_sub _ _).trans (by linarith only [ha,hb,hk])
  rw [ite_eq_right hx,mul_zero,add_zero]
  exact h.joint_good ht b g S hs G hM hp hG hc hx

variable [Fintype A]

omit [Fintype I] in
theorem joint_stationary (len : I → ℕ) (S : Finset I) (G : I → RankTest) (N : ℕ) :
    uniformMean (fun f => jointCut ht b f len S G (N := N)) =
      productMean (family ht len) S G N := by
  let U := fun f : {a // target a = true} → Perm (Fin (N+1)) =>
    ∏ i ∈ S, atRank (G i) N (walk ht f i (len i))
  have hu (u v : Fin (N+1)) : uniformMean (fun f => U (change f b u v)) = uniformMean U :=
    mean_equiv (Function.Involutive.toPerm _ (change_twice b u v)) U
  have hv (u : Fin (N+1)) : uniformMean (fun f =>
      uniformMean (fun v => U (change f b u v))) = uniformMean U := by
    rw [mean_comm]
    simp_rw [hu,mean_const]
  change uniformMean (fun f => uniformMean (fun u =>
    uniformMean (fun v => U (change f b u v)))) = uniformMean U
  rw [mean_comm]
  simp_rw [hv,mean_const]

private theorem fraction_irrel {X : Type*} {l r : Fintype X} (p : X → Prop) :
    @fraction X l p = @fraction X r p := by rw [Subsingleton.elim l r]

private theorem failure_fraction {N : ℕ} (C : Type*) [Fintype C] (B : ℕ) (ρ : ℝ) :
    fraction (fun g : {a // target a = true} → Perm (Fin (N+1)) =>
      exceptionalRow ht g C B ρ) = fails (Fin (N+1)) ht (fun _ => (1 : Perm C)) (B+B) ρ := by
  unfold fails exceptionalRow
  exact fraction_irrel _

theorem Roots.mean_absolute (h : c.Roots len) [∀ i, NeZero (len i)]
    (S : Finset I) (hs : ∀ i ∈ S, s.base i = i)
    (G : I → RankTest) (hM : 1 ≤ M) (hp : 0 ≤ ρ) (hG : ∀ i, ‖G i‖ ≤ M)
    (hc : ∀ i, ∀ P : Perm (Fin (N+1)),
      CutCover C (c.mask (n := len i) b i) true B ρ ρ (atRank (G i) N) P) :
    uniformMean (fun f => |jointCut ht b f len S G (N := N) - jointFresh ht f len S (h.times b) G|) ≤
      blockCost S (fun i => Fin (len i)) M * ρ +
        2 * M ^ S.card * fails (Fin (N+1)) ht (fun _ => (1 : Perm C)) (B+B) ρ := by
  have hh := mean_mono fun a => h.joint_bound ht b a S hs G hM hp hG (fun i => hc i _)
  rw [mean_add,mean_const,mean_smul,mean_event,failure_fraction ht] at hh
  exact hh

theorem Roots.mean_bound (h : c.Roots len) [∀ i, NeZero (len i)]
    (S : Finset I) (hs : ∀ i ∈ S, s.base i = i)
    (G : I → RankTest) (hM : 1 ≤ M) (hp : 0 ≤ ρ) (hG : ∀ i, ‖G i‖ ≤ M)
    (hc : ∀ i, ∀ P : Perm (Fin (N+1)),
      CutCover C (c.mask (n := len i) b i) true B ρ ρ (atRank (G i) N) P) :
    |productMean (family ht len) S G N - afterCuts ht len S (h.times b) G N| ≤
      blockCost S (fun i => Fin (len i)) M * ρ +
        2 * M ^ S.card * fails (Fin (N+1)) ht (fun _ => (1 : Perm C)) (B+B) ρ := by
  have hh := h.mean_absolute ht b S hs G hM hp hG hc
  have hu := (mean_abs _).trans hh
  rw [mean_sub,joint_stationary] at hu
  exact hu

end Circuits

end
end FerayNonpower.Joint
