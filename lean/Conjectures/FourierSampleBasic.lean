import Conjectures.FourierCircuitSample

/-! Bernoulli sampling of the vertices of a graph, with both edge orientations. -/

namespace FourierDim.Sample
open Finset ABSS Circuits
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] {R : Finset (V × V)} {p : ℝ}

def ends (e : V × V) : Finset V := {e.1,e.2}

def seen (e : V × V) (ω : V → Bool) : ℝ := if hit (ends e) ω then 1 else 0

def count (R : Finset (V × V)) (ω : V → Bool) : ℝ := ∑ e ∈ R, seen e ω

theorem seen_iff (e : V × V) (ω : V → Bool) :
    hit (ends e) ω ↔ ω e.1 = true ∧ ω e.2 = true := by
  simp [ends,hit]

theorem count_eq (R : Finset (V × V)) (ω : V → Bool) :
    count R ω = ((R.filter fun e => ω e.1 = true ∧ ω e.2 = true).card:ℝ) := by
  simp only [count,seen,seen_iff,← sum_filter,sum_const,nsmul_eq_mul,mul_one]

theorem two {e : V × V} (loop : e.1 ≠ e.2) : (ends e).card = 2 := by
  simp [ends,loop]

variable [Fintype V]

theorem seen_mean (e : V × V) (p : ℝ) (loop : e.1 ≠ e.2) :
    avg (draw p) (seen e) = p^2 := by
  unfold seen
  rw [← chance_eq,hit_prob,two loop]

theorem mean (R : Finset (V × V)) (p : ℝ) (loop : ∀ e ∈ R, e.1 ≠ e.2) :
    avg (draw p) (count R) = R.card*p^2 := by
  unfold count
  rw [avg_sum (draw p) R seen]
  exact (sum_congr rfl (fun e m => seen_mean e p (loop e m))).trans (by simp)

theorem joint (e f : V × V) (p : ℝ) :
    avg (draw p) (fun ω => seen e ω * seen f ω) = p^(ends e ∪ ends f).card := by
  rw [← hit_prob,chance_eq]
  congr 1
  funext ω
  have eq : hit (ends e ∪ ends f) ω ↔ hit (ends e) ω ∧ hit (ends f) ω := by
    simp only [hit,forall_mem_union]
  simp only [seen,eq]
  split_ifs <;> simp_all

end
end FourierDim.Sample
