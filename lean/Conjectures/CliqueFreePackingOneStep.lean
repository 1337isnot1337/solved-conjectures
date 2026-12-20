import Conjectures.CliqueFreePackingBoardStep
import Conjectures.CliqueFreePackingBoardRadius
import Conjectures.CliqueFreePackingReduction

/-!
# One simultaneous step of the packing process

This is the finite step lemma with parameters displayed explicitly.
The hypotheses include the available proposal and adjustment data,
their support bounds, and the numerical inequalities for errors and
failure probabilities. The next boards, weights and successful flag
sample do not occur in the hypotheses.
-/

namespace CliqueFreePacking.Drift
open Finset Real Sampling
open scoped Classical
noncomputable section

variable {B V : Type} [Fintype B] [Fintype V] {k : ℕ}

private theorem box_iff {I J F : Type} {S : Finset I} {a : I} {X : Finset J} {Y : Finset F}
    {f : I → J} {g : I → F} :
    a ∈ box S f g X Y ↔ a ∈ S ∧ f a ∈ X ∧ g a ∈ Y := mem_filter

theorem raw_box (D : B → Board k V) (p : ℝ) (x : Cell B k V → ℝ) (t : B)
    {X : Finset (Fin k)} {Y : Finset V} (hx : X ⊆ (D t).rows) (hy : Y ⊆ (D t).cols) :
    (∑ i ∈ box (support D t) row col X Y, p^2*x i) =
      CliqueFreePacking.mass (raw D p x t) X Y := by
  let S := (X ×ˢ Y).filter fun i => (D t).retained i.1 i.2
  calc
    _ = ∑ i ∈ S, p^2*x (t,i) := by
      refine sum_bij (fun a _ => a.2) ?_ ?_ ?_ ?_
      · intro i hi
        obtain ⟨hs,hr,hc⟩ := box_iff.mp hi
        exact mem_filter.mpr ⟨mem_product.mpr ⟨hr,hc⟩,(supported_iff.mp hs).2.2.2⟩
      · intro i hi j hj e
        exact Prod.ext (((supported_iff.mp (box_iff.mp hi).1).1).trans
          (supported_iff.mp (box_iff.mp hj).1).1.symm) e
      · intro i hi
        obtain ⟨hi,hr⟩ := mem_filter.mp hi
        obtain ⟨ha,hb⟩ := mem_product.mp hi
        exact ⟨(t,i),box_iff.mpr ⟨supported_iff.mpr ⟨rfl,hx ha,hy hb,hr⟩,ha,hb⟩,rfl⟩
      rintro ⟨a,i,v⟩ hi
      have e : a = t := (supported_iff.mp (box_iff.mp hi).1).1
      subst a
      rfl
    _ = _ := by simp only [S,sum_filter,sum_product,CliqueFreePacking.mass,raw]

structure Step (G : SimpleGraph V) (D D' : B → Board k V) (x y : Cell B k V → ℝ)
    (K θ p Λ μ g E : ℝ) : Prop where
  parts : ∀ t, (D' t).part = (D t).part
  safe : SafeOld G D'
  rows : ∀ t, (D' t).rows ⊆ (D t).rows
  cols : ∀ t, (D' t).cols ⊆ (D t).cols
  cells : ∀ i, 0 ≤ y i ∧ (i ∈ support D' i.1 ↔ 0 < y i) ∧
    (0 < y i → y i ≤ μ ∧ load (boardNeighbors G D') y i ≤ Λ)
  row_step : ∀ t, ∀ a ∈ (D' t).rows, LineStep G D D' t x y K θ p Λ g E row a
  col_step : ∀ t, ∀ a ∈ (D' t).cols, LineStep G D D' t x y K θ p Λ g E col a
  order : ∀ t, |(D' t).rows.card / (k*(p*(1-θ))) - (D t).rows.card / (k*p)| ≤ E
  rectangle : ∀ t, ∀ X ⊆ (D' t).rows, ∀ Y ⊆ (D' t).cols,
    CliqueFreePacking.mass (raw D' (p*(1-θ)) y t) X Y ≤
      CliqueFreePacking.mass (raw D p x t) X Y + E*max (X.card:ℝ) Y.card

variable {A : Type} [Fintype A] [DecidableEq A] [DecidableEq B] [DecidableEq V]
    {G : SimpleGraph V} {D : B → Board k V} {x q b : Cell B k V → ℝ}
    {J : Cell B k V → Finset A} {d : Adjustment (Cell B k V) A}
    {center : A → B} {R Δ : ℕ} {θ τ p Λ μ U L P H C K r u α E m n β g : ℝ}

theorem one_step (old : SafeOld G D)
    (h : ∀ t, BoardBounds G D t x q d J b θ τ p Λ μ U L P C)
    (row_mass : ∀ t, ∀ i ∈ (D t).rows, ∑ j ∈ resource (support D t) row i, q j = θ)
    (s : ∀ t, TestBounds (D t).rows.card k K θ τ p Λ μ U L P H r u α E m n β)
    (loc : Located G D center R J) (cap : ∀ t, (closed G D t).card ≤ Δ)
    (rare : ∀ t, 4*(((Δ^(R+2+(R+2)) : ℕ):ℝ)+1)*
      boardError (D t).rows.card θ τ p Λ μ U L P H r u α E m n β ≤ 1)
    (hτ : τ = 2*θ*p) (hΛ : 1+Λ/8 ≤ Λ) (high : 1+Λ/8 ≤ log (K*μ))
    (budget : ∀ t, ∀ i ∈ support D t, d.Budget (boardNeighbors G D) x Λ g i)
    (rows : ∀ t, ∀ a ∈ (D t).rows, LineRoom G D x K θ τ p Λ μ U L H C r u E
      (resource (support D t) row a))
    (cols : ∀ t, ∀ a ∈ (D t).cols, LineRoom G D x K θ τ p Λ μ U L H C r u E
      (resource (support D t) col a)) :
    ∃ D' y, Step G D D' x y K θ p Λ μ g E := by
  obtain ⟨σ,good⟩ := localized_tests h row_mass s loc cap rare
  let y := nextWeights G D x q d J b θ μ Λ σ
  let D' := nextBoards G D x q d J b θ μ Λ σ
  have lines (t) := (good t).lines (h t) (s t).hK (s t).hH (s t).hlog hτ hΛ high
    (budget t) (rows t) (cols t)
  refine ⟨D',y,fun _ => rfl,advance_safe old _ _,fun _ => sdiff_subset,
    fun _ => sdiff_subset,fun i => (h i.1).next_cells σ i,
    fun t => (lines t).1,fun t => (lines t).2,fun t => (good t).2.1,?_⟩
  intro t X hx Y hy
  have hx' : X ⊆ (D t).rows := hx.trans sdiff_subset
  have hy' : Y ⊆ (D t).cols := hy.trans sdiff_subset
  rw [← raw_box D' _ y t hx hy,← raw_box D _ x t hx' hy',← Nat.cast_max]
  exact (good t).rectangle (h t) hx hy

end
end CliqueFreePacking.Drift
