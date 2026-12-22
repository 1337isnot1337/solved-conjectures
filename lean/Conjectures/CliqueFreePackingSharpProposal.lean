import Conjectures.CliqueFreePackingSharpPropose

/-! The proposals meet the small probability and neighborhood load
conditions of the flag estimates. -/

namespace CliqueFreePacking.Sharp
open Finset Sampling Drift
noncomputable section

variable {B V : Type} [Fintype B] [Fintype V] {k : ℕ}
    {N : Cell B k V → Finset (Cell B k V)} {D : B → Board k V}
    {f : Weights B k V} {y q : Cell B k V → ℝ} {G : Finset (Cell B k V)}
    {η p θ R μ : ℝ} {b : B} {z : Fin k ⊕ V} {i : Cell B k V}

variable [DecidableEq B] [DecidableEq V]

theorem Plan.dom (h : Plan D f p η y) (a : Live D f p η)
    (hp : 0 < p) (hp1 : p ≤ 1) (hη : 0 < η) (hs : η ≤ 1/30)
    (ht : 0 ≤ θ) (G : Finset (Cell B k V)) (i : Cell B k V) :
    propose y θ G i ≤ 5*θ*f.x i := by
  refine (h.propose_bounds ht G i).2.trans ?_
  have hl := (h.entry a hp hη hs i).trans
    (mul_le_mul_of_nonneg_right (show 4*p ≤ 5 by linarith) (a.nn i))
  exact (mul_le_mul_of_nonneg_left hl ht).trans_eq (by ring)

theorem Plan.propose_total (h : Plan D f p η y) (a : Live D f p η)
    (hp : 0 < p) (hp1 : p ≤ 1) (hη : 0 < η) (hs : η ≤ 1/30)
    (ht : 0 ≤ θ) (hsmall : 5*θ*R ≤ η/10) (hr : ∀ i, mass f.x (N i) ≤ R)
    (G : Finset (Cell B k V)) (i : Cell B k V) :
    (∑ j ∈ N i, propose y θ G j) ≤ η/10 := by
  refine (sum_le_sum (s:=N i) fun j _ => h.dom a hp hp1 hη hs ht G j).trans ?_
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (hr i) (by positivity : 0 ≤ 5*θ)).trans hsmall

theorem Plan.rare (h : Plan D f p η y) (a : Live D f p η)
    (hp : 0 < p) (hp1 : p ≤ 1) (hη : 0 < η) (hs : η ≤ 1/30)
    (ht : 0 ≤ θ) (ht1 : θ ≤ 1/10) (hx : ∀ i, f.x i ≤ μ) (hμ : 5*μ ≤ θ)
    (hsmall : 5*θ*R ≤ η/10) (hr : ∀ i, mass f.x (N i) ≤ R)
    (G : Finset (Cell B k V)) : Rare N (propose y θ G) D θ where
  pos := ht
  small := ht1
  nonneg i := (h.propose_bounds ht G i).1
  tiny i := (h.dom a hp hp1 hη hs ht G i).trans (by
    linarith only [mul_le_mul_of_nonneg_left (hx i) ht,mul_le_mul_of_nonneg_left hμ ht])
  rate := h.propose_rate ht G
  conflicts i := (h.propose_total a hp hp1 hη hs ht hsmall hr G i).trans
    (by linarith only [hs])

end
end CliqueFreePacking.Sharp
