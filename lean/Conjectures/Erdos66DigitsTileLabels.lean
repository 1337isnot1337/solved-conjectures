module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/DigitsTileLabels.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66DigitsMatching
public import Conjectures.Erdos66AlgebraHeavy
public import Conjectures.Erdos66AlgebraOuterEstimates

/-! Repeated entries survive the reduction to the inner period. This
argument also includes appended hash labels and a partial final copy. -/

@[expose] public section
open Finset Real
open scoped Classical
noncomputable section

namespace Erdos66.Digit.Encoding
open Plane Remote

variable {m : Fin 16 → ℕ} {p : ℕ} [Fact p.Prime] {Q K H B : ℕ}
    {E : Encoding m p} {θ δ : ℝ}

theorem estimates (E : Encoding m p) (hδ : 0 < δ) (hδ' : δ < 1/2)
    (hθ : θ = δ/1000) (hm : ∀ i, 2 ≤ m i) (hf : 1 ≤ θ * E.f)
    (hp : ∀ i, (m i : ℝ)-2 ≤ θ*p)
    (hB : 1 ≤ θ*B) (hQ : B*E.q ≤ Q) (hK : Q ≤ K*E.q)
    (hA : ∀ i, (E.A i).Good θ) (hsh : PrefixShift E.shifts) :
    E.OuterEstimates Q K θ δ := by
  have h₀ : 0 ≤ θ := by linarith
  have h₁ : θ ≤ 1 := by linarith
  exact E.outer_estimates hδ hδ' hθ hm hf hp hB hQ hK
    (E.inner_card hA hsh) E.q_eq
    (fun _ ht ↦ (E.inner_bounds hA hsh h₀ h₁ ht).1)
    (fun _ ht ↦ (E.inner_bounds hA hsh h₀ h₁ ht).2)

namespace Labeling

variable (Z : E.Labeling Q K H)

theorem mean_eq : (Z.tile.table Z.tile).mean = (#(E.D Q):ℝ)^2/Q := by rw [sq]; rfl

theorem cyclic_eq {n : ℕ} (hn : n < Q) :
    (Z.tile.table Z.tile).cyclic n false = #(E.outer_pairs Q n) := by
  rw [Block.cyclic_eq_card _ hn]
  rfl

theorem duplicate_bad {n : ℕ} {x : ℕ × ℕ} (hx : x ∈ Z.tile.duplicate n) :
    E.remPair x ∈ E.bad ((x.1+x.2)%E.q) := by
  obtain ⟨hx,y,hy,hne,hs,hl,hr⟩ := mem_filter.mp hx
  exact (show Z.Same y x from ⟨(mem_cyclicPairs.mp hy).1,(mem_cyclicPairs.mp hx).1,
    hs,hl,hr⟩).repeated hne

theorem repeated_bound (h : E.OuterEstimates Q K θ δ)
    (hA : ∀ i, (E.A i).Good θ) (hsh : PrefixShift E.shifts) (h₀ : 0 ≤ θ)
    {n : ℕ} (hn : n < Q) :
    ((Z.tile.table Z.tile).heavy n false : ℝ) ≤ δ * (Z.tile.table Z.tile).mean := by
  rw [Z.mean_eq]
  exact (Nat.cast_le.mpr (Z.tile.heavy_le_duplicate hn)).trans
    (h.bad n hn (Z.tile.duplicate n) (filter_subset _ _) E.bad
      (fun _ hx ↦ Z.duplicate_bad hx) (fun _ hv ↦ E.inner_bad hA hsh h₀ hv))

theorem good (h : E.OuterEstimates Q K θ δ) (hA : ∀ i, (E.A i).Good θ)
    (hsh : PrefixShift E.shifts) (h₀ : 0 ≤ θ)
    (hr : log #(Z.tile.table Z.tile).rows ≤ δ * log Q) :
    Z.tile.Good δ (4*K*(I m:ℝ)*(E.f:ℝ)^33) where
  lo := by rw [Z.mean_eq]; exact h.lo
  hi := by rw [Z.mean_eq]; exact h.hi
  det := Z.deterministic
  edge n _ := Z.edge hA hsh n
  flat n hn := by rw [Z.mean_eq,Z.cyclic_eq hn]; exact h.flat n hn
  repeats _ hn := Z.repeated_bound h hA hsh h₀ hn
  records := hr

def row (n : ℕ) := (Z.tile.table Z.tile).entry n false

theorem row_sum {n : ℕ} (hn : n < Q) :
    (∑ e, ∑ u, ∑ v, Z.row n e u v) = #(E.outer_pairs Q n) := by
  rw [← Z.cyclic_eq hn]
  exact sum_congr rfl fun e _ ↦ (Z.tile.table Z.tile).sum_entries n false e

def maxRows (m : Fin 16 → ℕ) (f K : ℕ) := 8*K*I m*f^33

theorem row_total (h : E.OuterEstimates Q K θ δ) (hδ : δ < 1/2)
    {n : ℕ} (hn : n < Q) :
    (∑ e, ∑ u, ∑ v, Z.row n e u v) ≤ maxRows m E.f K := by
  rw [Z.row_sum hn]
  have h₁ := (abs_le.mp (h.flat n hn)).2
  have h₂ := mul_le_mul_of_nonneg_right (show δ ≤ 1 by linarith) (zero_le_one.trans h.lo)
  apply Nat.cast_le (α := ℝ) |>.mp
  unfold maxRows
  simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]
  linarith [h.hi]

end Labeling
end Erdos66.Digit.Encoding
