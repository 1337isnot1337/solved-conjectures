import Conjectures.JointWordMarkedTransfer

/-! The error bound is uniform over arbitrary events determined by
short cycles of the prescribed positive powers. No division by a
possibly small event probability is needed. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology
open scoped Classical
noncomputable section

namespace Circuits

variable {I A J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    {c : Circuits I A} {target : A → Bool} {len : I → ℕ} {s : c.Starts}
    (ht : ∀ a, target (c.flip a) = !target a) (b : {a // target a = true})
    [Fintype A] {m : ℕ} [NeZero m] {M : ℝ}

theorem Roots.marked_uniform {K : Type*} [Fintype K]
    (h : c.Roots len) (e : K → I) (he : ∀ i, s.base (e i) = e i)
    (d : K → ℕ) (hd : ∀ i, 0 < d i) (D : ℕ)
    (t : Finset I) (hs : ∀ i ∈ t, s.base i = i)
    (H : I → Reading J m → ℝ) (hM : 1 ≤ M) (hH : ∀ i r, |H i r| ≤ M) :
    Tendsto (fun N => ⨆ E : (K → Fin (D+1) → ℕ) → Prop,
      |biased (fun g : Inputs target N => E (shortBins ht len e d D g))
        (fun g => markedFresh ht g len t (fun _ => 0) H) -
      biased (fun g : Inputs target N => E (shortBins ht len e d D g))
        (fun g => markedFresh ht g len t (h.times b) H)|) atTop (𝓝 0) := by
  apply varying_sup
  intro E
  exact h.marked_stationary ht b (h.robust_short ht e he d hd D E) t hs H hM hH

end Circuits

end
end FerayNonpower.Joint
