import Conjectures.RohrbachBracketMesh
import Conjectures.RohrbachMeasure

namespace Rohrbach
open Finset
noncomputable section

open MeasureTheory Filter
open scoped ENNReal Topology Classical

variable {n m k t s j i z d h q r Q K N : ℕ} {C L c a b δ : ℝ}
  {u v w : ℕ → ℝ} {A B : Finset ℤ}

/-- Use the compact box of coordinate values in [0,1]. Only the
first n coordinates are read by the objective and constraints. -/
abbrev Box := Point × (ℕ → Point)

def value (p : Box) := p.1.val
def entries (p : Box) (i : ℕ) := (p.2 i).val

def feasible (n : ℕ) (S : Set ℝ) : Set Box :=
  {p | total n (entries p) ≤ 1} ∩
    ⋂ i, ⋂ (_ : i < n), {p | value p ≤ n * square (entries p) i} ∩
      {p | entries p i ∈ S}

theorem feasible_iff {S : Set ℝ} {p : Box} :
    p ∈ feasible n S ↔ Fits n (entries p) (value p) ∧ ∀ i < n, entries p i ∈ S := by
  simp only [feasible,Set.mem_inter_iff,Set.mem_iInter,Set.mem_ofPred_eq]
  exact ⟨fun h => ⟨⟨fun i => (p.2 i).property.1,h.1,fun i hi => (h.2 i hi).1⟩,
    fun i hi => (h.2 i hi).2⟩,fun h =>
      ⟨h.1.mass,fun i hi => ⟨h.1.bound _ hi,h.2 _ hi⟩⟩⟩

theorem value_cont : Continuous value :=
  continuous_subtype_val.comp continuous_fst

theorem entries_cont (i : ℕ) : Continuous (fun p => entries p i) :=
  continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd)

theorem compact_feasible (n : ℕ) {S : Set ℝ} (hS : IsClosed S) :
    IsCompact (feasible n S) := by
  have ht : Continuous (fun p => total n (entries p)) :=
    continuous_finsetSum _ fun i _ => entries_cont i
  apply IsClosed.isCompact
  refine (isClosed_le ht continuous_const).inter
    (isClosed_iInter fun i => isClosed_iInter fun _ => ?_)
  have hc : Continuous (fun p => square (entries p) i) :=
    continuous_finsetSum _ fun j _ => (entries_cont j).mul (entries_cont (i-j))
  exact (isClosed_le value_cont (continuous_const.mul hc)).inter
    (hS.preimage (entries_cont i))

def restrictTo (h : Fits n w c) (i : ℕ) : Point :=
  if hi : i < n then ⟨w i,h.pos i,h.at_most hi⟩ else ⟨0,by simp⟩

theorem restrict_ok (h : Fits n w c) (hi : i < n) : (restrictTo h i).val = w i := by
  simp [restrictTo,hi]

theorem in_box (h : Fits n w c) (hc : 0 ≤ c) (hn : 0 < n)
    {S : Set ℝ} (hs : ∀ i < n, w i ∈ S) :
    (⟨c,hc,h.one hn⟩,restrictTo h) ∈ feasible n S := by
  rw [feasible_iff]
  refine ⟨⟨fun i => (restrictTo h i).property.1,?_,fun i hi => ?_⟩,fun i hi => ?_⟩
  · apply le_trans _ h.mass
    exact le_of_eq (sum_congr rfl fun i hi => restrict_ok h (mem_range.mp hi))
  · apply (h.bound i hi).trans
    apply le_of_eq
    congr 1
    apply sum_congr rfl
    intro j hj
    have := mem_range.mp hj
    simp only [entries,restrict_ok h (show j < n by omega),
      restrict_ok h (show i-j < n by omega)]
  simp only [entries,restrict_ok h hi,hs i hi]

end
end Rohrbach
