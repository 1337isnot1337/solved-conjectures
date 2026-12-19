import Conjectures.JointWordRankOrder

/-! For every original slot use the first g child indices. Assign
equal masses there and zero elsewhere. A fixed pairing of natural
numbers enumerates all possible children. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open Circuits
open scoped Classical
noncomputable section

attribute [local instance] Circuits.compactRanks_space arrayBorel unitSecond
variable {J K : Type} [Fintype J] [Fintype K] {m : ℕ}
variable {x y : RankSpace}
variable {N d n : ℕ}

def piecesOf (x : RankSpace) (g : ℕ → ℕ) (p : ℕ × ℕ) :=
  if p.2 < g p.1 then x p.1 / g p.1 else 0

def childWeights (x : RankSpace) (g : ℕ → ℕ) (i : ℕ) := piecesOf x g (Nat.pairEquiv.symm i)

variable {g : ℕ → ℕ}

theorem child_row (x : RankSpace) (g : ℕ → ℕ) (i : ℕ) {f : ℝ → ℝ} (hf : f 0 = 0) :
    HasSum (fun j => f (piecesOf x g (i,j))) ((g i : ℝ) * f (x i / g i)) := by
  have he : (∑ j ∈ range (g i), f (piecesOf x g (i,j))) = (g i : ℝ) * f (x i / g i) := by
    rw [← nsmul_eq_mul]
    trans ∑ _j ∈ range (g i), f (x i / g i)
    · exact sum_congr rfl (fun j hj => by simp only [piecesOf,ite_eq_left (mem_range.mp hj)])
    rw [sum_const,card_range]
  rw [← he]
  exact hasSum_sum_of_ne_finset_zero fun j hj => by
    simp only [piecesOf,ite_eq_right (mt mem_range.mpr hj),hf]

theorem children_good (hx : GoodMass x) (hg : ∀ i, 0 < g i) : GoodMass (childWeights x g) := by
  have hn : 0 ≤ piecesOf x g := by
    intro p
    exact ite_nonneg (div_nonneg (hx.1 _) (Nat.cast_nonneg _)) le_rfl
  have hs (i) : HasSum (fun j => piecesOf x g (i,j)) (x i) := by
    have h := child_row x g i (f := id) rfl
    have hp : (g i : ℝ) ≠ 0 := by exact_mod_cast (hg i).ne'
    simpa only [id_eq,mul_div_cancel₀ _ hp] using h
  have hv : Summable (piecesOf x g) := (summable_prod_of_nonneg hn).mpr
    ⟨fun i => (hs i).summable,hx.2.summable.congr fun i => (hs i).tsum_eq.symm⟩
  refine ⟨fun i => hn _,Nat.pairEquiv.symm.hasSum_iff.mpr ?_⟩
  have he := hv.hasSum
  rw [hv.tsum_prod] at he
  simp_rw [fun i => (hs i).tsum_eq,hx.2.tsum_eq] at he
  exact he

end
end FerayNonpower.Joint
