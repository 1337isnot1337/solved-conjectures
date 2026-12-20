import Conjectures.CliqueFreePackingSharpDeletion
import Conjectures.CliqueFreePackingSharpBoardTest
import Conjectures.CliqueFreePackingSharpAbsorb

/-! One-round inequalities on a surviving resource and a board. The
same grouped mass that enters the energy bound pays for missed offers. -/

namespace CliqueFreePacking.Sharp
open Finset Sampling Drift
open scoped Classical
noncomputable section

structure Change (a : Rates) (old new : Stats) (d g i k l : ℝ) : Prop where
  drop : 0 ≤ d
  skip : 0 ≤ g
  upper : new.W ≤ old.W + a.E
  lower : old.W ≤ new.W + (a.α/a.R)*d + k + l + a.E
  energy : new.Y + (d + a.U*(a.β*g))/2 ≤ old.Y + a.E
  counter : new.J + a.K*k ≤ old.J + a.β*g + a.E
  budget : new.B + a.β*i ≤ old.B + a.E
  variance : new.Q + a.Z*l ≤ old.Q + (10*a.α*a.R)*d + a.variance + a.exposure*(a.β*i) + a.E

variable {B V : Type} [Fintype B] [Fintype V] [DecidableEq V] {k : ℕ}

structure Outcome (s : Step B k V) : Prop where
  lines : ∀ b z, z ∈ sites s.after b → ∃ d g i,
    Change s.a (stats s.G s.D s.f s.a b z) (stats s.G s.after s.next s.a b z)
      d g i (s.counterLoss b z) (s.loadLoss b z) ∧
    s.a.θ - rateAt s.q s.D b z ≤ 4*s.a.θ*g
  order : ∀ b,
    |(∑ j ∈ (s.after b).rows, 1/(k*s.next.πr b j)) -
      ∑ j ∈ (s.D b).rows, 1/(k*s.f.πr b j)| ≤ s.a.E
  rectangle : ∀ b, ∀ X ⊆ (s.after b).rows, ∀ Y ⊆ (s.after b).cols,
    (∑ i ∈ box (support s.after b) row col X Y, s.next.w i) ≤
      (∑ i ∈ box (support s.D b) row col X Y, s.f.w i) +
        s.a.E*max (X.card:ℝ) (Y.card:ℝ)

theorem Step.Valid.change {s : Step B k V} (h : s.Valid) (ha : s.a.Valid)
    {b : B} {z : Fin k ⊕ V} (hz : z ∈ sites s.after b)
    {d g i : ℝ} (hd : 0 ≤ d) (hg : 0 ≤ g)
    {Ω : Type} [Fintype Ω] {P : Ω → ℝ} {v : Ω → Stats}
    (e : Expected s.a (stats s.G s.D s.f s.a b z) d g i P v)
    (test : ∀ m, |get m (s.actual b z) - mean P (fun u => get m (v u))| ≤ s.a.E/10) :
    Change s.a (stats s.G s.D s.f s.a b z) (stats s.G s.after s.next s.a b z)
      d g i (s.counterLoss b z) (s.loadLoss b z) := by
  have pr := h.prune ha.start hz
  obtain ⟨hk,hl⟩ := h.losses (Step.before_site hz)
  have w := abs_le.mp (test .W)
  have y := (abs_le.mp (test .Y)).2
  have j := (abs_le.mp (test .J)).2
  have r := (abs_le.mp (test .B)).2
  have q := (abs_le.mp (test .Q)).2
  simp only [get] at w y j r q
  refine ⟨hd,hg,?_,?_,?_,?_,?_,?_⟩
  · linarith only [pr.mass,hk,hl,e.upper,w.2,ha.err]
  · linarith only [pr.mass,e.lower,w.1,ha.err]
  · linarith only [pr.energy,e.energy,y,ha.err]
  · linarith only [pr.counter,e.counter,j,ha.err]
  · linarith only [pr.budget,e.budget,r,ha.err]
  · linarith only [pr.variance,e.variance,q,ha.err]

end
end CliqueFreePacking.Sharp
