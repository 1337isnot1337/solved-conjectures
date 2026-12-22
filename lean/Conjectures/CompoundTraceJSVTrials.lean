import Conjectures.CompoundTraceJSVConfidence
import Conjectures.CompoundTraceJSVSample

/-! Independent walks from the same start. The flat version splits a
single tape into consecutive blocks of the length needed by the sampler. -/

namespace CompoundTrace.RandomTape.JSV.Chain
open Finset
open scoped Classical

def splitBits (N b : ℕ) : Bits (N*b) ≃ (Fin N → Bits b) :=
  (finProdFinEquiv.symm.arrowCongr (Equiv.refl Bool)).trans (Equiv.curry _ _ _)

noncomputable section

variable {I J : Type} [Fintype I] [Fintype J]

theorem chance_equiv (e : I ≃ J) (A : J → Prop) :
    chance fair (fun i => A (e i)) = chance fair A := by
  rw [← mean_indicator,← mean_indicator]
  exact mean_reindex e _ _ (fun i => rfl)

variable {Ω F : Type} [Fintype Ω] [Fintype F] [Nonempty F]
    {c : Chain Ω F} {k D : ℕ}

theorem Poincare.trials (h : c.Poincare D) (hd : 1 ≤ D)
    (w : Ω → ℕ) (hw : ∀ x, 0 < w x)
    (law : ∀ x, c.μ x = (w x:ℝ)/(∑ y, (w y:ℝ))) (e : Fin (2^k) ≃ F) {x : Ω} {B : ℕ}
    (hx : 1/(2:ℝ)^B ≤ c.μ x) (p : ℕ) (g : J → Ω → ℝ) (hg : ∀ i y, 0 ≤ g i y ∧ g i y ≤ 1)
    (R L N : ℕ) (hr : 0 < R) (hl : 0 < L) (hn : 0 < N)
    (size : 4*R^2*L*Fintype.card J ≤ N) (bias : 2*R ≤ 2^p) :
    1 - 1/(L:ℝ) ≤ chance fair (fun v : Fin N → Bits (bits k D B p) =>
      ∀ i, |mean (fun j => g i (sample c.flip w e D B p x (v j))) - c.average (g i)| ≤
        1/(R:ℝ)) := by
  refine simultaneous (fun i bs => g i (sample c.flip w e D B p x bs))
    (fun i => c.average (g i)) (fun i _ => hg i _) R L N hr hl hn size fun i => ?_
  refine (h.sample_test hd w hw law e hx p (g i) (hg i)).trans ?_
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast bias)

theorem Poincare.flat_trials (h : c.Poincare D) (hd : 1 ≤ D)
    (w : Ω → ℕ) (hw : ∀ x, 0 < w x)
    (law : ∀ x, c.μ x = (w x:ℝ)/(∑ y, (w y:ℝ))) (e : Fin (2^k) ≃ F) {x : Ω} {B : ℕ}
    (hx : 1/(2:ℝ)^B ≤ c.μ x) (p : ℕ) (g : J → Ω → ℝ) (hg : ∀ i y, 0 ≤ g i y ∧ g i y ≤ 1)
    (R L N : ℕ) (hr : 0 < R) (hl : 0 < L) (hn : 0 < N)
    (size : 4*R^2*L*Fintype.card J ≤ N) (bias : 2*R ≤ 2^p) :
    1 - 1/(L:ℝ) ≤ chance fair (fun bs : Bits (N*bits k D B p) =>
      ∀ i, |mean (fun j => g i (sample c.flip w e D B p x (splitBits N _ bs j))) -
        c.average (g i)| ≤ 1/(R:ℝ)) := by
  exact (h.trials hd w hw law e hx p g hg R L N hr hl hn size bias).trans_eq
    (chance_equiv (splitBits N (bits k D B p)) _).symm

end
end CompoundTrace.RandomTape.JSV.Chain
