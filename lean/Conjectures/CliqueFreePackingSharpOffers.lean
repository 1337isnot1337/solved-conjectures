import Conjectures.CliqueFreePackingSharpEligible
import Conjectures.CliqueFreePackingSharpExpected
import Conjectures.CliqueFreePackingSharpScales

/-! The proposal estimates used by concentration, the surviving-line
iteration and the local variance calculation. -/

namespace CliqueFreePacking.Sharp
open Finset Sampling Drift
noncomputable section

variable {B V : Type} [Fintype B] [Fintype V] {k : ℕ}
    {N : Cell B k V → Finset (Cell B k V)} {D : B → Board k V}
    {f : Weights B k V} {y q : Cell B k V → ℝ} {G : Finset (Cell B k V)}
    {η p θ R μ : ℝ} {b : B} {z : Fin k ⊕ V} {i : Cell B k V}

variable [DecidableEq B] [DecidableEq V]

structure Offers (N : Cell B k V → Finset (Cell B k V)) (D : B → Board k V)
    (f : Weights B k V) (q : Cell B k V → ℝ) (G : Finset (Cell B k V))
    (θ η R p : ℝ) : Prop where
  rare : Rare N q D θ
  dom : ∀ i, q i ≤ 5*θ*f.x i
  skip : ∀ i ∈ G, q i = 0
  lost : ∀ b z, z ∈ sites D b → θ - rateAt q D b z ≤
      4*θ*tally D f b z (fun i => if i ∈ G then 1 else 0)
  idle : ∀ i, 1 ≤ idleMass q (N i) * Real.exp (cost η R*(θ*p))

theorem Plan.offers (h : Plan D f p η y) (a : Live D f p η)
    (hp : 0 < p) (hp1 : p ≤ 1) (hη : 0 < η) (hs : η ≤ 1/30)
    (ht : 0 ≤ θ) (ht1 : θ ≤ 1/10) (hR : 0 ≤ R)
    (hx : ∀ i, f.x i ≤ μ) (hμ : 5*μ ≤ θ) (hsmall : 5*θ*R ≤ η/10)
    (hr : ∀ i, mass f.x (N i) ≤ R) (G : Finset (Cell B k V)) :
    Offers N D f (propose y θ G) G θ η R p := by
  have rare := h.rare a hp hp1 hη hs ht ht1 hx hμ hsmall hr G
  exact ⟨rare,h.dom a hp hp1 hη hs ht G,fun _ hi => propose_skip y θ hi,
    fun _ _ hz => h.lost a hp hη hs ht G hz,h.idle a hp hη hs hR hsmall hr hp1 rare⟩

theorem Offers.variance {F : Finset (Finset (Cell B k V))} {r : ℝ} {a : Rates}
    (h : Offers N D f q (covered F) a.θ η a.R p)
    (hg : Groups N f.x (r^5)⁻¹ (r^(1/4:ℝ)) F) (sc : GroupScale r a.R)
    (hn : Neighbors N D) (hx : ∀ i, 0 ≤ f.x i) (hr : ∀ i, mass f.x (N i) ≤ a.R)
    (h0 : 0 ≤ a.R₀) (hμ : 0 ≤ μ) (ht : ∀ i, f.x i ≤ μ) :
    VarianceData N f q (covered F) a r μ where
  threshold := h0
  pos := hμ
  weight := ht
  dom := h.dom
  skip := h.skip
  residual i := hg.variance_bound hn.symm hx hr sc i sdiff_disjoint

end
end CliqueFreePacking.Sharp
