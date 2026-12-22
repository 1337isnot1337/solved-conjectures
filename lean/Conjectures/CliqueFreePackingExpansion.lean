import Conjectures.CliqueFreePackingLowVariation

/-!
# Neighborhoods enlarged by a weight threshold

A new vertex must see a definite weight in the old set.
Double counting bounds both the weight of the new set and
the number of its vertices in any fixed part.
-/

namespace CliqueFreePacking.Drift
open Finset Real Sampling
open scoped Classical
noncomputable section

namespace Dual

variable {V B : Type} [Fintype V] {G : SimpleGraph V} {q : V → ℝ}
    {p : V → B} {l : ℝ} {S D : Finset V} {i j : V}

def threshold (l : ℝ) := 1/(l^6*exp l)

theorem threshold_pos (hl : 0 < l) : 0 < threshold l := by unfold threshold; positivity

def intoSet (G : SimpleGraph V) (q : V → ℝ) (D : Finset V) (i : V) :=
  ∑ j ∈ Sparse.block G D i, q j

def front (G : SimpleGraph V) (q : V → ℝ) (l : ℝ) (D : Finset V) :=
  univ.filter fun i => threshold l ≤ intoSet G q D i

theorem front_mem : i ∈ front G q l D ↔ threshold l ≤ intoSet G q D i :=
  mem_filter.trans (and_iff_right (mem_univ _))

def expand (G : SimpleGraph V) (q : V → ℝ) (l : ℝ) (i : V) : ℕ → Finset V
  | 0 => neighbors G i
  | n+1 => expand G q l i n ∪ front G q l (expand G q l i n)

theorem front_neighbor (hl : 0 < l) (h : i ∈ front G q l D) :
    ∃ j ∈ D, G.Adj i j := by
  by_contra! no
  have e : Sparse.block G D i = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun j hj => ?_
    exact no j (Sparse.block_mem.mp hj).1 (Sparse.block_mem.mp hj).2
  have m := front_mem.mp h
  rw [intoSet,e,sum_empty] at m
  exact (threshold_pos hl).not_ge m

theorem expand_neighbor (hl : 0 < l) {n : ℕ} (h : j ∈ expand G q l i n) :
    ∃ k, G.Adj k j := by
  induction n with
  | zero => exact ⟨i,adjacent.mp h⟩
  | succ n ih =>
    rcases mem_union.mp h with a|a
    · exact ih a
    obtain ⟨k,_,e⟩ := front_neighbor hl a
    exact ⟨k,e.symm⟩

theorem expand_reach [dv : DecidableEq V] (hl : 0 < l) {n : ℕ} (h : j ∈ expand G q l i n) :
    i ∈ reach (closedNeighbors G) (n+1) j := by
  cases Subsingleton.elim (Classical.typeDecidableEq V) dv
  induction n generalizing j with
  | zero =>
    exact reach_next.mpr ⟨i,closed_adjacent.mpr (.inr (adjacent.mp h).symm),mem_singleton_self _⟩
  | succ n ih =>
    rcases mem_union.mp h with a|a
    · exact reach_next.mpr ⟨j,closed_adjacent.mpr (.inl rfl),ih a⟩
    obtain ⟨k,hk,e⟩ := front_neighbor hl a
    exact reach_next.mpr ⟨k,closed_adjacent.mpr (.inr e),ih hk⟩

omit [Fintype V] in
theorem cross_into (G : SimpleGraph V) (q : V → ℝ) (S D : Finset V) :
    Sparse.cross G q S D = ∑ i ∈ S, q i*intoSet G q D i := by
  simp only [Sparse.cross,Sparse.row,intoSet,Sparse.block,sum_filter,mul_sum,mul_ite,mul_zero]

omit [Fintype V] in
theorem cross_flip (G : SimpleGraph V) (q : V → ℝ) (S D : Finset V) :
    Sparse.cross G q S D = Sparse.cross G q D S := by
  unfold Sparse.cross Sparse.row
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [SimpleGraph.adj_comm,mul_comm]

theorem into_le_load (hq : ∀ i, 0 < q i) (G : SimpleGraph V) (D : Finset V) (i : V) :
    intoSet G q D i ≤ load (neighbors G) q i :=
  sum_le_sum_of_subset_of_nonneg
    (fun _ h => adjacent.mpr (Sparse.block_mem.mp h).2) (fun j _ _ => (hq j).le)

theorem front_mass (hq : ∀ i, 0 < q i) (cap : ∀ i, load (neighbors G) q i ≤ exp l) (D : Finset V) :
    (∑ i ∈ front G q l D, q i)*threshold l ≤ (∑ i ∈ D, q i)*exp l := by
  refine le_trans (b:=Sparse.cross G q (front G q l D) D) ?_ ?_
  · rw [cross_into,sum_mul]
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (front_mem.mp hi) (hq i).le
  rw [cross_flip,cross_into,sum_mul]
  exact sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left ((into_le_load hq G _ i).trans (cap i)) (hq i).le

theorem front_count (hq : ∀ i, 0 < q i) (mat : PartMatching G p)
    (D : Finset V) (b : B) (l : ℝ) :
    (((front G q l D).filter fun i => p i = b).card : ℝ)*threshold l ≤ ∑ i ∈ D, q i := by
  let S := (front G q l D).filter fun i => p i = b
  have first : (S.card : ℝ)*threshold l ≤ ∑ i ∈ S, intoSet G q D i := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun _ h => front_mem.mp (mem_filter.mp h).1
  refine first.trans ?_
  simp only [intoSet,Sparse.block,sum_filter]
  rw [sum_comm]
  refine sum_le_sum fun j _ => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  refine mul_le_of_le_one_left (hq j).le ?_
  rw [Nat.cast_le_one]
  refine card_le_one.mpr fun u hu v hv => ?_
  obtain ⟨a,c⟩ := mem_filter.mp hu
  obtain ⟨d,e⟩ := mem_filter.mp hv
  exact mat j u v c.symm e.symm ((mem_filter.mp a).2.trans (mem_filter.mp d).2.symm)

end Dual

end
end CliqueFreePacking.Drift
