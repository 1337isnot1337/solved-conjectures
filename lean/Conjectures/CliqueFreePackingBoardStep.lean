import Conjectures.CliqueFreePackingBoardFailure

/-!
# The resource, order and rectangle inequalities on a good board

All three kinds of estimates use the same advanced board. The new
weight vanishes off its support, and pruning can only decrease the
raw weight tested on a rectangle.
-/

namespace CliqueFreePacking.Drift
open Finset Real Sampling
open scoped Classical
noncomputable section

variable {A B V : Type} [Fintype A] [Fintype B] [Fintype V] {k : ℕ}
    [DecidableEq A] [DecidableEq B] [DecidableEq V]
    {G : SimpleGraph V} {D : B → Board k V}
    {x q b : Cell B k V → ℝ} {J : Cell B k V → Finset A}
    {d : Adjustment (Cell B k V) A} {t : B} {σ : FlagSample A B k V}
    {θ τ p Λ μ U L P H C K r u E g : ℝ}

def nextWeights (G : SimpleGraph V) (D : B → Board k V) (x q : Cell B k V → ℝ)
    (d : Adjustment (Cell B k V) A) (J : Cell B k V → Finset A)
    (b : Cell B k V → ℝ) (θ μ Λ : ℝ) (σ : FlagSample A B k V) :=
  prune (boardNeighbors G D) μ Λ (updated G D q x (d.realized J b) θ
    (fun i => σ (.inl i)) (fun i => σ (.inr i)))

def nextBoards (G : SimpleGraph V) (D : B → Board k V) (x q : Cell B k V → ℝ)
    (d : Adjustment (Cell B k V) A) (J : Cell B k V → Finset A)
    (b : Cell B k V → ℝ) (θ μ Λ : ℝ) (σ : FlagSample A B k V) :=
  advance G D (fun i => σ (.inr i)) (fun i => 0 < nextWeights G D x q d J b θ μ Λ σ i)

theorem BoardBounds.next_cells (h : BoardBounds G D t x q d J b θ τ p Λ μ U L P C)
    (σ : FlagSample A B k V) (i : Cell B k V) :
    let y := nextWeights G D x q d J b θ μ Λ σ
    let D' := nextBoards G D x q d J b θ μ Λ σ
    0 ≤ y i ∧ (i ∈ support D' i.1 ↔ 0 < y i) ∧
      (0 < y i → y i ≤ μ ∧ load (boardNeighbors G D') y i ≤ Λ) := by
  intro y D'
  have hn := fun j => (updated_bounds h.proposals h.trial.moments.nonneg
    (fun a => σ (.inl a)) (fun j => σ (.inr j)) j).1
  exact ⟨(prune_le hn i).1,pruned_support _ _ _ _ _ _ _ _ _ _ i,
    fun hi => prune_caps hn (advance_neighbors G D (fun j => σ (.inr j)) (fun j => 0 < y j)) hi⟩

private theorem box_mem {I J F : Type} {S : Finset I} {i : I} {X : Finset J} {Y : Finset F}
    {f : I → J} {g : I → F} :
    i ∈ box S f g X Y ↔ i ∈ S ∧ f i ∈ X ∧ g i ∈ Y := mem_filter

theorem boardGood.rectangle (good : boardGood G D t x q d J b K θ τ p Λ r u E σ)
    (h : BoardBounds G D t x q d J b θ τ p Λ μ U L P C)
    {X : Finset (Fin k)} {Y : Finset V} :
    let y := nextWeights G D x q d J b θ μ Λ σ
    let D' := nextBoards G D x q d J b θ μ Λ σ
    X ⊆ (D' t).rows → Y ⊆ (D' t).cols →
      (∑ i ∈ box (support D' t) row col X Y, (p*(1-θ))^2*y i) ≤
      (∑ i ∈ box (support D t) row col X Y, p^2*x i) + E*((max X.card Y.card : ℕ) : ℝ) := by
  intro y D' hx hy
  let R := box (support D t) row col X Y
  let R' := box (support D' t) row col X Y
  have sub : R' ⊆ R := by
    intro i hi
    obtain ⟨hi,hx',hy'⟩ := box_mem.mp hi
    exact box_mem.mpr ⟨advance_subset _ _ _ _ _ hi,hx',hy'⟩
  have ha (i) (hi : i ∈ R) : i ∈ support D i.1 := by
    have hs := (box_mem.mp hi).1
    rw [(supported_iff.mp hs).1]
    exact hs
  have h₁ : X ⊆ (D t).rows := fun _ hi => (mem_sdiff.mp (hx hi)).1
  have h₂ : Y ⊆ (D t).cols := fun _ hi => (mem_sdiff.mp (hy hi)).1
  by_cases e : 0 < max X.card Y.card
  · refine le_trans ?_ (good.2.2 X h₁ Y h₂ e)
    refine le_trans (sum_le_sum_of_subset_of_nonneg sub
      (fun i _ _ => mul_nonneg (sq_nonneg _) (h.next_cells σ i).1)) ?_
    unfold together updateSum
    refine sum_le_sum fun i hi => ?_
    let z := fun a => σ (.inl a)
    let ω := fun i => σ (.inr i)
    have hy₀ := updated_bounds h.proposals h.trial.moments.nonneg z ω
    have hy₁ : y i ≤ normalized (boardNeighbors G D) q x (d.realized J b) θ z ω i :=
      (prune_le (fun i => (hy₀ i).1) i).2.trans ((hy₀ i).2 (ha i hi))
    refine le_trans (mul_le_mul_of_nonneg_left hy₁ (sq_nonneg _)) (le_of_eq ?_)
    have ht : 1-θ ≠ 0 := by linarith only [h.proposals.small]
    unfold normalized updateTerm
    field_simp
    rfl
  have h₀ := Nat.eq_zero_of_not_pos e
  have empty (S : Finset (Cell B k V)) : box S row col X Y = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    have hi' : row i ∈ X := (box_mem.mp hi).2.1
    exact e (lt_of_lt_of_le (card_pos.mpr ⟨_,hi'⟩) (le_max_left _ _))
  rw [empty,empty,sum_empty,sum_empty,h₀,Nat.cast_zero,mul_zero,add_zero]

def LineRoom (G : SimpleGraph V) (D : B → Board k V) (x : Cell B k V → ℝ)
    (K θ τ p Λ μ U L H C r u E : ℝ) (R : Finset (Cell B k V)) :=
  let W := mass p R x
  let Y := p*∑ i ∈ R, x i*load (boardNeighbors G D) x i
  let S := score K p (boardNeighbors G D) R x
  2*θ^2*W + massError U r u ≤ E ∧
  Y*pairLimit θ τ Λ μ C (44*U^2*(τ*L)^2) +
    (W*feeLimit θ τ Λ C (17*U^2*(τ*L)^2) + 2*θ^2*(S-Y)) +
    (Λ/8)*(2*θ^2*W) + scoreError U Λ H r u ≤ E

def LineStep {I : Type} (G : SimpleGraph V) (D D' : B → Board k V) (t : B)
    (x y : Cell B k V → ℝ) (K θ p Λ g E : ℝ) (proj : Cell B k V → I) (a : I) :=
  let R := resource (support D t) proj a
  let R' := resource (support D' t) proj a
  let W := mass p R x
  let Y := p*∑ i ∈ R, x i*load (boardNeighbors G D) x i
  let S := score K p (boardNeighbors G D) R x
  let W' := mass (p*(1-θ)) R' y
  W' ≤ W + E ∧
  score K (p*(1-θ)) (boardNeighbors G D') R' y + (Λ/8)*(W-W') ≤
    S + 2*(g+1)*θ*p*Y + 2*θ*W + E

theorem boardGood.lines (good : boardGood G D t x q d J b K θ τ p Λ r u E σ)
    (h : BoardBounds G D t x q d J b θ τ p Λ μ U L P C)
    (hK : 0 < K) (hH : 0 ≤ H) (hlog : log (K*(16*U*μ)) ≤ H)
    (hτ : τ = 2*θ*p) (hΛ : 1+Λ/8 ≤ Λ) (high : 1+Λ/8 ≤ log (K*μ))
    (budget : ∀ i ∈ support D t, d.Budget (boardNeighbors G D) x Λ g i)
    (rows : ∀ a ∈ (D t).rows, LineRoom G D x K θ τ p Λ μ U L H C r u E
      (resource (support D t) row a))
    (cols : ∀ a ∈ (D t).cols, LineRoom G D x K θ τ p Λ μ U L H C r u E
      (resource (support D t) col a)) :
    let y := nextWeights G D x q d J b θ μ Λ σ
    let D' := nextBoards G D x q d J b θ μ Λ σ
    (∀ a ∈ (D' t).rows, LineStep G D D' t x y K θ p Λ g E row a) ∧
    (∀ a ∈ (D' t).cols, LineStep G D D' t x y K θ p Λ g E col a) := by
  intro y D'
  have hs (R : Finset (Cell B k V)) :
      score K p (boardNeighbors G D) R x =
      (p*∑ i ∈ R, x i*load (boardNeighbors G D) x i) + p*∑ i ∈ R, entropy K (x i) := by
    rw [score,sum_add_distrib,mul_add,add_comm]
  have hm := fun i z => And.intro (h.trial.moments.nonneg i z) (h.trial.bounded i z)
  have hf : 0 ≤ 44*U^2*(τ*L)^2 := by positivity
  let ω := fun i => σ (.inr i)
  constructor
  · intro a ha
    have old : a ∈ (D t).rows := (mem_sdiff.mp ha).1
    have live := survives_row (G:=G) (ω:=ω) (t:=t) (D:=D) ha
    have ok := good.1 (.inl a) (inl_mem_disjSum.mpr old)
    unfold lineTest at ok
    exact resourceGood.step ok (h.row_site old) hm hK h.hU.le hH hlog live row a rfl h.caps
      h.trial.moments hf hτ hΛ h.hμ high (fun i hi => budget i (resource_iff.mp hi).1)
      rfl rfl (hs _) (rows a old).1 (rows a old).2
  intro a ha
  have old : a ∈ (D t).cols := (mem_sdiff.mp ha).1
  have live := survives_col (G:=G) (ω:=ω) (t:=t) (D:=D) ha
  have ok := good.1 (.inr a) (inr_mem_disjSum.mpr old)
  unfold lineTest at ok
  exact resourceGood.step ok (h.col_site old) hm hK h.hU.le hH hlog live col a rfl h.caps
    h.trial.moments hf hτ hΛ h.hμ high (fun i hi => budget i (resource_iff.mp hi).1)
    rfl rfl (hs _) (cols a old).1 (cols a old).2

end
end CliqueFreePacking.Drift
