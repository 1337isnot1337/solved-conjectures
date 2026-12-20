import Conjectures.CliqueFreePackingSharpBoxes
import Conjectures.CliqueFreePackingBoardTests

/-! The joint failure event of all the required tests at one board. -/

namespace CliqueFreePacking.Sharp
open Finset Sampling Drift
open scoped Classical
noncomputable section

variable {B V S A : Type} [Fintype B] [Fintype V] [Fintype S]
    [DecidableEq B] [DecidableEq V] {k : ℕ}

section
variable [Fintype A] [DecidableEq A]
    (G : SimpleGraph V) (D : B → Board k V) (f : Weights B k V) (q : Cell B k V → ℝ)
    (M mark Z : Cell B k V → (A → S) → ℝ) (π : S → ℝ) (a : Rates)
    (b : B) (u : Trial A (Cell B k V) S)

def linesGood : Prop :=
  ∀ z ∈ sites D b, ∀ m : Stat, |get m (actualTests G D f q M mark a b z u) -
    mean (trialLaw π q) (fun v => get m (tests (trimmed G D) D f q M mark a b z v))| ≤ a.E/10

def rowsGood : Prop :=
  |rowFlag q D f b (kept G D u.2) - mean (law q) (rowFlag q D f b)| ≤ a.E/10

structure boardGood : Prop where
  lines : linesGood G D f q M mark π a b u
  rows : rowsGood G D f q a b u
  boxes : boxesGood G D f q Z a b u

end

variable [Nonempty S] {G : SimpleGraph V} {D : B → Board k V} {f : Weights B k V}
    {q d : Cell B k V → ℝ} {F : Finset (Finset (Cell B k V))}
    {π : S → ℝ} {M mark Z : Cell B k V → (↥F → S) → ℝ}
    {a : Rates} {U μ p g ε : ℝ}

private theorem lines_tail (safe : Safety D f q a U μ)
    (ld : LocalData (trimmed G D) D f q d (covered F) π M mark a ε U)
    (hg : Groups (trimmed G D) f.x p g F)
    (read : ReadsGroups (trimmed G D) f U a.R F M mark) (h : Raw F π Z U) (b : B) :
    prob (trialLaw π q) (univ.filter fun u => ¬linesGood G D f q M mark π a b u) ≤
      (2*(k:ℝ)*5)*miss U μ a.E := by
  have hn := trialLaw_nonneg (A:=↥F) h.nonneg ld.rare.nonneg (fun i => (ld.rare.lt_one i).le)
  let test (z : (Fin k ⊕ V) × Stat) (u : Trial (↥F) (Cell B k V) S) :=
    |get z.2 (actualTests G D f q M mark a b z.1 u) -
      mean (trialLaw π q) (fun v => get z.2 (tests (trimmed G D) D f q M mark a b z.1 v))| ≤ a.E/10
  refine le_trans (all_tests hn (sites D b ×ˢ allStats) test (C:=miss U μ a.E)
    (fun _ e z hz m => e (z,m) (mem_product.mpr ⟨hz,stat_mem _⟩)) ?_) ?_
  · intro z hz
    simp only [test,not_le]
    exact LocalData.line_tail safe ld h.nonneg h.total hg read (mem_product.mp hz).1 z.2
  apply mul_le_mul_of_nonneg_right _ (miss_nonneg _ _ _)
  rw [card_product,stat_card,sites,card_disjSum,(D b).square]
  push_cast
  linarith only [rows_le D b]

theorem board_tail (safe : Safety D f q a U μ)
    (ld : LocalData (trimmed G D) D f q d (covered F) π M mark a ε U)
    (hg : Groups (trimmed G D) f.x p g F)
    (read : ReadsGroups (trimmed G D) f U a.R F M mark)
    (h : Raw F π Z U) (hw : ∀ i, 0 ≤ f.w i)
    (small : (k:ℝ)^2*tailBase U μ a.E ≤ 1) (b : B) :
    prob (trialLaw π q) (bad (Sharp.boardGood G D f q M mark Z π a) b) ≤
      boardMiss k U μ a.E := by
  have hn := trialLaw_nonneg (A:=↥F) h.nonneg ld.rare.nonneg (fun i => (ld.rare.lt_one i).le)
  have row_bound : prob (trialLaw π q)
      (univ.filter fun u : Trial (↥F) (Cell B k V) S => ¬rowsGood G D f q a b u) ≤
      miss U μ a.E := by
    simp only [rowsGood,not_le]
    exact safe.row_tail h.nonneg h.total ld.rare ld.cap b
  rw [boardMiss,add_mul,one_mul]
  exact three_tests hn (linesGood G D f q M mark π a b) (rowsGood G D f q a b)
    (boxesGood G D f q Z a b) (ok:=Sharp.boardGood G D f q M mark Z π a b)
    (fun _ α β γ => ⟨α,β,γ⟩) (lines_tail safe ld hg read h b) row_bound
    (safe.boxes_tail h ld.rare ld.graph hg ld.pos hw small b)

end
end CliqueFreePacking.Sharp
