import Conjectures.CliqueFreePackingBoardTests
import Conjectures.CliqueFreePackingSize

/-!
# A single failure bound for one board

Rows, columns, order and rectangles are tested on the same sample.
Only the order statistic can discard the adjustment part of the
sample space in computing its failure probability.
-/

namespace CliqueFreePacking.Drift
open Finset Real Sampling
open scoped Classical
noncomputable section

variable {A B V : Type} [Fintype A] [Fintype B] [Fintype V] {k : ℕ}
    [DecidableEq A] [DecidableEq B] [DecidableEq V]
    {G : SimpleGraph V} {D : B → Board k V}
    {x q b : Cell B k V → ℝ} {J : Cell B k V → Finset A}
    {d : Adjustment (Cell B k V) A} {t : B}
    {θ τ p Λ μ U L P H C K r u α E m n β : ℝ}

def orderGood (G : SimpleGraph V) (D : B → Board k V) (t : B)
    (θ p E : ℝ) (ω : Cell B k V → Bool) :=
  |(leftRows G D ω t).card / (k*(p*(1-θ))) - (D t).rows.card / (k*p)| ≤ E

def boxesGood (G : SimpleGraph V) (D : B → Board k V) (t : B)
    (x q : Cell B k V → ℝ) (d : Adjustment (Cell B k V) A) (J : Cell B k V → Finset A)
    (b : Cell B k V → ℝ) (p E : ℝ) (σ : FlagSample A B k V) :=
  ∀ X ⊆ (D t).rows, ∀ Y ⊆ (D t).cols, 0 < max X.card Y.card →
    together (updateSum (boardNeighbors G D) (fun i => p^2*x i) q (d.realized J b)
      (box (support D t) row col X Y)) σ ≤
    (∑ i ∈ box (support D t) row col X Y, p^2*x i) + E*((max X.card Y.card : ℕ) : ℝ)

def boardGood (G : SimpleGraph V) (D : B → Board k V) (t : B)
    (x q : Cell B k V → ℝ) (d : Adjustment (Cell B k V) A) (J : Cell B k V → Finset A)
    (b : Cell B k V → ℝ) (K θ τ p Λ r u E : ℝ) (σ : FlagSample A B k V) :=
  linesGood G D t x q d J b K θ τ p Λ r u σ ∧
  orderGood G D t θ p E (fun i => σ (.inr i)) ∧
  boxesGood G D t x q d J b p E σ

def orderError (c θ m n β : ℝ) :=
  2 * exp (-(m^2 / (4*(θ*c+m)))) +
  7*(exp (-(3-exp 1)*(n/4)*β/4) + exp (-(3-exp 1)*(n/8)*β/4))

def boardError (c θ τ p Λ μ U L P H r u α E m n β : ℝ) :=
  (2*c)*failureBound (nextCap μ p P Λ) (totalRate (τ*L) θ τ Λ) U Λ H r u α +
  orderError c θ m n β +
  (c+1)^2*(2*(c^2 * rectangleRate E P U μ (τ*L+τ*Λ)))

theorem BoardBounds.boxes (h : BoardBounds G D t x q d J b θ τ p Λ μ U L P C)
    (hE : 0 < E) (small : ((D t).rows.card:ℝ)^2 * rectangleRate E P U μ (τ*L+τ*Λ) ≤ 1) :
    prob (law (Sum.elim (d.probability τ) q)) (univ.filter fun σ =>
      ¬boxesGood G D t x q d J b p E σ) ≤
      ((D t).rows.card+1 : ℝ)^2 *
        (2*(((D t).rows.card:ℝ)^2 * rectangleRate E P U μ (τ*L+τ*Λ))) := by
  refine h.trial.rectangles h.proposals h.caps h.hp.le h.hp' (D t).square h.count
    h.hP h.hU h.hμ h.hL h.hΛ hE h.hx (h.rows t) small _ ?_
  intro σ hσ
  by_contra hn
  exact (mem_filter.mp hσ).2 fun X hx Y hy he =>
    le_of_not_gt fun e => hn ⟨X,hx,Y,hy,he,e⟩

theorem BoardBounds.order (h : BoardBounds G D t x q d J b θ τ p Λ μ U L P C)
    (row_mass : ∀ i ∈ (D t).rows, ∑ a ∈ resource (support D t) row i, q a = θ)
    (hk : 0 < k) (hm : 0 < m) (hn : 0 ≤ n)
    (budget : (D t).rows.card*θ^2 + m + n ≤ E*(k*(p*(1-θ))))
    (small : (2*θ+τ*Λ)*((D t).rows.card*θ) ≤ n/32)
    (hβ : 0 ≤ β) (hβ' : β ≤ 1) (scaled : β*(2*θ+τ*Λ) ≤ 1) :
    prob (law (Sum.elim (d.probability τ) q)) (univ.filter fun σ =>
      ¬orderGood G D t θ p E (fun i => σ (.inr i))) ≤
    orderError (D t).rows.card θ m n β := by
  rw [lift_right_prob (d.probability τ) q (fun ω => ¬orderGood G D t θ p E ω)]
  simp only [orderGood,not_le]
  exact order_tail h.proposals h.hΛ h.caps.exposure row_mass hk h.hp hm hn budget small hβ hβ' scaled

structure TestBounds (c : ℕ) (k : ℕ) (K θ τ p Λ μ U L P H r u α E m n β : ℝ) : Prop where
  hK : 0 < K
  hH : 0 ≤ H
  hlog : log (K*(16*U*μ)) ≤ H
  hr : 0 < r
  hu : 0 ≤ u
  small : (2*θ+τ*Λ)*(2*θ*(2+2*Λ)) ≤ u/32
  ha : 0 ≤ α
  h₁ : α*(μ*(p+4)) ≤ 1
  h₂ : α*((2*θ+τ*Λ)*(μ*(p+4))) ≤ 1
  hE : 0 < E
  boxes : (c:ℝ)^2 * rectangleRate E P U μ (τ*L+τ*Λ) ≤ 1
  hk : 0 < k
  hm : 0 < m
  hn : 0 ≤ n
  budget : c*θ^2 + m + n ≤ E*(k*(p*(1-θ)))
  order : (2*θ+τ*Λ)*(c*θ) ≤ n/32
  hβ : 0 ≤ β
  hβ' : β ≤ 1
  scaled : β*(2*θ+τ*Λ) ≤ 1

theorem BoardBounds.failure (h : BoardBounds G D t x q d J b θ τ p Λ μ U L P C)
    (row_mass : ∀ i ∈ (D t).rows, ∑ a ∈ resource (support D t) row i, q a = θ)
    (s : TestBounds (D t).rows.card k K θ τ p Λ μ U L P H r u α E m n β) :
    prob (law (Sum.elim (d.probability τ) q)) (univ.filter fun σ =>
      ¬boardGood G D t x q d J b K θ τ p Λ r u E σ) ≤
    boardError (D t).rows.card θ τ p Λ μ U L P H r u α E m n β := by
  exact three_tests h.nonneg _ _ _ (fun _ l o a => ⟨l,o,a⟩)
    (h.lines s.hK s.hH s.hlog s.hr s.hu s.small s.ha s.h₁ s.h₂)
    (h.order row_mass s.hk s.hm s.hn s.budget s.order s.hβ s.hβ' s.scaled)
    (h.boxes s.hE s.boxes)

end
end CliqueFreePacking.Drift
