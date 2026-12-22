import Conjectures.JointWordCoinIndex

/-! Assign probes sampled before the move to their output slots.
One independent coin per probe suffices for the split fraction.
At a merger the coin is ignored. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology MeasureTheory
open scoped Classical
noncomputable section

variable {P Q : Type} {k : ℕ} {x : P → ℝ} {y : Q → ℝ} {M : ℝ}

variable (e : Option P ≃ P) (p : P × P)

def route (v : P × Bool) :=
  if p.1 = p.2 then e (coinIndex p.1 v) else joinedSlot p.1 p.2 v.1

theorem route_map {G : Type} [AddCommGroup G] {z : SlotState P G}
    (hz : GoodMass z.1) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (a : G) :
    DrawMap (paired z.1 (toss u)) (play e p z u a).1 (route e p) := by
  intro F B hf
  by_cases he : p.1 = p.2
  · simp only [play,route,ite_eq_left he]
    rw [move_split hz p.1 hu (fun i => F (e i)) B (fun _ => hf _)]
    unfold weightMean
    rw [← e.tsum_eq (fun i => (branch p.1 (u * z.1 p.1) z.1 ∘ e.symm) i * F i)]
    simp only [Function.comp_apply,Equiv.symm_apply_apply]
  simp only [play,route,ite_eq_right he]
  rw [weight_pair hz (good_toss hu) (fun _ => hf _),← move_merge hz he F B hf]
  refine congrArg (weightMean z.1) (funext fun i => ?_)
  simp only [weightMean,tsum_mul_right,(good_toss hu).2.tsum_eq,one_mul]

theorem draw_route {m : ℕ} [NeZero m] {z : SlotState P (ZMod m)}
    (hz : GoodMass z.1) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (a : ZMod m)
    {H : Reading (Fin k) m → ℝ} (hH : ∀ r, |H r| ≤ M) :
    draw H (play e p z u a) =
      sampleMean z.1 (fun r => sampleMean (toss u) fun b =>
        H (recordDraw (play e p z u a) (fun i => route e p (r i,b i)))) := by
  let F := fun t => H (recordDraw (play e p z u a) t)
  have hr := (route_map e p hz hu a).many (good_paired hz (good_toss hu))
    (good_play e p z hz hu a) (H := F) (fun t => hH _)
  exact hr.symm.trans (sample_pair hz (good_toss hu) (F := fun w => F (route e p ∘ w))
    (fun _ => hH _))


end
end FerayNonpower.Joint
