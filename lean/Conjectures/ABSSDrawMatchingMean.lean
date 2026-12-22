import Conjectures.ABSSDrawMatchingMgf
import Conjectures.ABSSDrawTails

namespace ABSS.Draw
open Finset Real
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]
variable {X I T A : Finset V} {p : (V → V) → ℝ}

theorem Matching.mean_upper (h : Matching X I p) (sub : T ⊆ X) (a : V → ℝ)
    {K μ ε : ℝ} (ep : 0 < ε) (ek : ε ≤ K)
    (hf : ∀ i ∈ I, 0 ≤ a i ∧ a i ≤ K) (mean : ∑ i ∈ I, a i ≤ μ*I.card) :
    chance p (fun f => (μ+ε)*T.card < ∑ x ∈ T, a (f x)) ≤ exp (-ε^2*T.card/(8*K^2)) := by
  refine (h.exchange a).mean_upper sub ep ek (fun f h' _ hx =>
    hf _ ((h.bij f h').mapsTo hx)) ?_
  intro f h'
  rw [h.total a f h',h.size]
  exact mean

theorem Matching.mean_lower (h : Matching X I p) (sub : T ⊆ X) (a : V → ℝ)
    {K μ ε : ℝ} (ep : 0 < ε) (ek : ε ≤ K)
    (hf : ∀ i ∈ I, 0 ≤ a i ∧ a i ≤ K) (mean : μ*I.card ≤ ∑ i ∈ I, a i) :
    chance p (fun f => (∑ x ∈ T, a (f x)) < (μ-ε)*T.card) ≤ exp (-ε^2*T.card/(8*K^2)) := by
  refine (h.exchange a).mean_lower sub ep ek (fun f h' _ hx =>
    hf _ ((h.bij f h').mapsTo hx)) ?_
  intro f h'
  rw [h.total a f h',h.size]
  exact mean

end
end ABSS.Draw
