import Conjectures.JointWordMarkedMany

/-! Pay for the exceptional rows by a uniform product bound, then
average the absolute error over all input permutations. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology
open scoped Classical
noncomputable section

namespace Circuits

variable {I A J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    {c : Circuits I A} {target : A → Bool} {len : I → ℕ} {s : c.Starts}
    (ht : ∀ a, target (c.flip a) = !target a) (b : {a // target a = true})
    {N : ℕ} (g : {a // target a = true} → Perm (Fin (N+1)))
    {q m : ℕ} [NeZero m] {ρ M : ℝ}

omit [NeZero m] in
theorem marked_iterations {H : Reading J m → ℝ} (hH : ∀ r, |H r| ≤ M)
    (r : ℕ) (W : Perm (Fin (N+1))) : |(oneCut^[r] (markedSample H)) W| ≤ M := by
  induction r generalizing W with
  | zero => exact marked_bound hH W
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    exact pairMean_bound fun _ _ => ih _

theorem Roots.marked_cost (h : c.Roots len) [∀ i, NeZero (len i)]
    (S : Finset I) (hs : ∀ i ∈ S, s.base i = i)
    (H : I → Reading J m → ℝ) (hM : 1 ≤ M) (hp : 0 ≤ ρ) (hH : ∀ i r, |H i r| ≤ M)
    (hc : ∀ i, MarkedCover q (c.mask (n := len i) b i) ρ (H i) (walk ht g i (len i))) :
    |markedCut ht b g len S H - markedFresh ht g len S (h.times b) H| ≤
      blockCost S (fun i => Fin (len i)) M * ρ +
        2 * M ^ S.card * (if offTwist ht b g len s q m ρ then 1 else 0) := by
  by_cases hx : offTwist ht b g len s q m ρ
  · rw [ite_eq_left hx,mul_one]
    have hh (f : I → ℝ) (hf : ∀ i, |f i| ≤ M) : |∏ i ∈ S, f i| ≤ M ^ S.card := by
      rw [Finset.abs_prod,← prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun j _ => hf j
    have ha : |markedCut ht b g len S H| ≤ M ^ S.card :=
      pairMean_bound fun _ _ => hh _ fun i => marked_bound (hH i) _
    have hb : |markedFresh ht g len S (h.times b) H| ≤ M ^ S.card :=
      hh _ fun i => marked_iterations (hH i) _ _
    have hk := mul_nonneg (blockCost_nonneg S (fun i => Fin (len i))
      (zero_le_one.trans hM)) hp
    exact (abs_sub _ _).trans (by linarith only [ha,hb,hk])
  rw [ite_eq_right hx,mul_zero,add_zero]
  exact h.marked_good ht b g S hs H hM hp hH hc hx

variable [Fintype A]

theorem Roots.marked_mean (h : c.Roots len) [∀ i, NeZero (len i)]
    (S : Finset I) (hs : ∀ i ∈ S, s.base i = i)
    (H : I → Reading J m → ℝ) (hM : 1 ≤ M) (hp : 0 ≤ ρ) (hH : ∀ i r, |H i r| ≤ M)
    (hc : ∀ i, ∀ W : Perm (Fin (N+1)),
      MarkedCover q (c.mask (n := len i) b i) ρ (H i) W) :
    uniformMean (fun f => |markedCut ht b f len S H (N := N) - markedFresh ht f len S (h.times b) H|) ≤
      blockCost S (fun i => Fin (len i)) M * ρ +
        2 * M ^ S.card * fails (Fin (N+1)) ht (twistRows b len s q m) (q+q) ρ := by
  have hh := mean_mono fun a => h.marked_cost ht b a S hs H hM hp hH (fun i => hc i _)
  rw [mean_add,mean_const,mean_smul,mean_event] at hh
  refine hh.trans_eq ?_
  unfold fails offTwist
  congr!

end Circuits

end
end FerayNonpower.Joint
