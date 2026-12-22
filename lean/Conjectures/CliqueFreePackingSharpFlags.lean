import Conjectures.CliqueFreePackingSharpProvisional
import Conjectures.CliqueFreePackingTriangle

/-! # Small proposal rates and the normalized retention factors -/

namespace CliqueFreePacking.Sharp
open Finset Sampling Drift
open scoped Classical
noncomputable section

variable {B V : Type} [Fintype B] [Fintype V] {k : ℕ}

/-- Geometry of the active conflict graph. A neighborhood meets
each other board in at most one cell. -/
structure Neighbors (N : Cell B k V → Finset (Cell B k V)) (D : B → Board k V) : Prop where
  mem : ∀ i j, j ∈ N i → j ∈ support D j.1
  external : ∀ i j, j ∈ N i → i.1 ≠ j.1
  symm : ∀ i j, j ∈ N i → i ∈ N j
  unique : ∀ i j l, j ∈ N i → l ∈ N i → j.1 = l.1 → j = l
  free : ∀ i j l, j ∈ N i → l ∈ N i → l ∉ N j

structure Rare (N : Cell B k V → Finset (Cell B k V)) (q : Cell B k V → ℝ)
    (D : B → Board k V) (θ : ℝ) : Prop where
  pos : 0 ≤ θ
  small : θ ≤ 1/10
  nonneg : ∀ i, 0 ≤ q i
  tiny : ∀ i, q i ≤ θ^2
  rate : ∀ b z, rateAt q D b z ≤ θ
  conflicts : ∀ i, (∑ j ∈ N i, q j) ≤ 1/10

variable {N : Cell B k V → Finset (Cell B k V)} {q : Cell B k V → ℝ}
    {D : B → Board k V} {θ : ℝ}

theorem opposite_rate {i : Cell B k V} (z : Fin k ⊕ V) (h : Rare N q D θ) :
    (∑ j ∈ opposite D z i, q j) ≤ θ := by
  cases z with
  | inl _ => exact h.rate i.1 (.inr (col i))
  | inr _ => exact h.rate i.1 (.inl (row i))

theorem opposite_subset (D : B → Board k V) (z : Fin k ⊕ V) (i : Cell B k V) :
    opposite D z i ⊆ support D i.1 := by
  cases z <;> intro j hj <;> exact (resource_iff.mp hj).1

theorem clear_bounds {I : Type} (S : Finset I) (ω : I → Bool) :
    0 ≤ clear S ω ∧ clear S ω ≤ 1 := by
  unfold clear
  split <;> norm_num

namespace Rare
variable (h : Rare N q D θ)
include h

theorem square : θ^2 ≤ 1/100 := by
  have := pow_le_pow_left₀ h.pos h.small 2
  norm_num at this
  exact this

theorem lt_one (i : Cell B k V) : q i < 1 :=
  (h.tiny i).trans_lt (h.square.trans_lt (by norm_num))

theorem idle (i : Cell B k V) : 9/10 ≤ idleMass q (N i) := by
  have b := (idle_bounds h.nonneg (fun i => (h.lt_one i).le) (N i)).1
  linarith only [b,h.conflicts i]

theorem retain_bound {S : Finset (Cell B k V)} (hs : (∑ i ∈ S, q i) ≤ θ)
    (ω : Cell B k V → Bool) : 0 ≤ retain q S ω ∧ retain q S ω ≤ 6/5 := by
  have p : 0 < 1-∑ i ∈ S, q i := by linarith only [h.small,hs]
  exact ⟨div_nonneg (clear_bounds S ω).1 p.le,(div_le_iff₀ p).mpr
    (by linarith only [(clear_bounds S ω).2,h.small,hs])⟩

theorem flag_bound (i : Cell B k V) (ω : Cell B k V → Bool) :
    0 ≤ flag q N i ω ∧ flag q N i ω ≤ 6/5 := by
  have p : 0 < idleMass q (N i) := idle_pos h.lt_one _
  exact ⟨div_nonneg (clear_bounds _ _).1 p.le,(div_le_iff₀ p).mpr
    (by linarith only [(clear_bounds (N i) ω).2,h.idle i])⟩

theorem test_retained_bound (z : Fin k ⊕ V) (i : Cell B k V) (ω ω' : Cell B k V → Bool) :
    0 ≤ testRetained N q D z i ω ω' ∧ testRetained N q D z i ω ω' ≤ 2 := by
  obtain ⟨p,r⟩ := h.flag_bound i ω
  obtain ⟨a,b⟩ := h.retain_bound (opposite_rate (i:=i) z h) ω'
  exact ⟨mul_nonneg p a,(mul_le_mul r b a (by norm_num)).trans (by norm_num)⟩

theorem cell_retained_bound (i : Cell B k V) (ω ω' : Cell B k V → Bool) :
    0 ≤ cellRetained N q D i ω ω' ∧ cellRetained N q D i ω ω' ≤ 2 := by
  obtain ⟨p,r⟩ := h.flag_bound i ω
  have row : ∑ j ∈ rowSet D i, q j ≤ θ := h.rate _ (.inl (Sampling.row i))
  have col : ∑ j ∈ colSet D i, q j ≤ θ := h.rate _ (.inr (Sampling.col i))
  obtain ⟨a,b⟩ := h.retain_bound row ω'
  obtain ⟨c,d⟩ := h.retain_bound col ω'
  exact ⟨mul_nonneg (mul_nonneg p a) c,
    (mul_le_mul (mul_le_mul r b a (by norm_num)) d c (by norm_num)).trans (by norm_num)⟩

theorem test_bound (z : Fin k ⊕ V) (i : Cell B k V) (ω : Cell B k V → Bool) :
    0 ≤ testFlag N q D z i ω ∧ testFlag N q D z i ω ≤ 2 :=
  h.test_retained_bound z i ω ω

theorem cell_bound (i : Cell B k V) (ω : Cell B k V → Bool) :
    0 ≤ cellFlag N q D i ω ∧ cellFlag N q D i ω ≤ 2 :=
  h.cell_retained_bound i ω ω

end Rare
def trimmed (G : SimpleGraph V) (D : B → Board k V) (i : Cell B k V) :=
  if i ∈ support D i.1 then boardNeighbors G D i else ∅

theorem mem_trimmed {G : SimpleGraph V} {i j : Cell B k V} :
    j ∈ trimmed G D i ↔ i ∈ support D i.1 ∧ j ∈ boardNeighbors G D i := by
  by_cases e : i ∈ support D i.1 <;> simp [trimmed,e]

theorem trimmed_neighbors {G : SimpleGraph V} (hm : CoverMatching G D)
    (hf : NoClique G 3) : Neighbors (trimmed G D) D := by
  constructor
  · exact fun _ _ h => neighbor_mem (mem_trimmed.mp h).2
  · exact fun _ _ h => (board_neighbor_iff.mp (mem_trimmed.mp h).2).2.1
  · intro i j h
    obtain ⟨hi,hj⟩ := mem_trimmed.mp h
    exact mem_trimmed.mpr ⟨neighbor_mem hj,reverse_neighbor hi hj⟩
  · intro i j l hj hl e
    obtain ⟨hi,hj⟩ := mem_trimmed.mp hj
    have h := (mem_trimmed.mp hl).2
    exact hm.unique (closed G D) j.1 j (neighbor_mem hj) l
      (by rw [e]; exact neighbor_mem h) i (reverse_neighbor hi hj) (reverse_neighbor hi h)
  intro i j l hj hl h
  exact hf.no_triangle (board_neighbor_iff.mp (mem_trimmed.mp hj).2).2.2.2.2.2.2
    (board_neighbor_iff.mp (mem_trimmed.mp hl).2).2.2.2.2.2.2
    (board_neighbor_iff.mp (mem_trimmed.mp h).2).2.2.2.2.2.2

end
end CliqueFreePacking.Sharp
