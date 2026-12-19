import Conjectures.RohrbachCore
import Mathlib.Analysis.Real.Sqrt

namespace Rohrbach
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N : ℕ} {C L c a : ℝ}
  {w u v : ℕ → ℝ} {A B : Finset ℤ}


/-- We can realize this scaled convolution bound on arbitrarily long grids. -/
def Grids (a c : ℝ) : Prop :=
  ∀ N : ℕ, ∃ n ≥ N, ∃ w : ℕ → ℝ, (∀ i, 0 ≤ w i) ∧ total n w ≤ a ∧
    ∀ s < n, c ≤ n * square w s

def stretch (n : ℕ) (c : ℝ) := Real.sqrt (2/c) * Real.sqrt n

theorem stretch_sq (hc : 0 < c) (n : ℕ) :
    stretch n c ^ 2 = 2/c*n := by
  rw [stretch,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]

theorem normalized (hc : 0 < c) (hp : ∀ i, 0 ≤ w i) (hs : ∀ s < n, c ≤ n * square w s) :
    Weights n (fun i => stretch n c * w i) := by
  refine ⟨fun i => mul_nonneg (by unfold stretch;positivity) (hp i),fun s hz => ?_⟩
  calc
    (2:ℝ) = 2/c*c := (div_mul_cancel₀ _ hc.ne').symm
    _ ≤ 2/c*(n*square w s) := mul_le_mul_of_nonneg_left (hs _ hz) (by positivity)
    _ = _ := by
      rw [← mul_assoc,← stretch_sq hc n,square,square,mul_sum]
      exact sum_congr rfl fun i _ => by ring

theorem pick_grid (p : Grids a c) (hc : 0 < c) (Q T : ℕ) (hq : 0 < Q) :
    ∃ n k : ℕ, ∃ w : ℕ → ℝ, 0 < n ∧ T ≤ k ∧ Weights n w ∧ total n w < k ∧
      (k:ℝ) ≤ (a*Real.sqrt (2/c)+1/(Q:ℝ))*Real.sqrt n := by
  obtain ⟨n,hn,w,hu,ha,hs⟩ := p (((T+2)*Q)^2+1)
  let v := fun i => stretch n c * w i
  let k := ⌊total n v⌋₊ + 1 + T
  have hp : 0 ≤ stretch n c := by unfold stretch; positivity
  have ht : total n v = stretch n c * total n w := by
    unfold total v
    rw [mul_sum]
  have hz : 0 ≤ total n v := by
    rw [ht]
    exact mul_nonneg hp (sum_nonneg fun i _ => hu i)
  refine ⟨n,k,v,by omega,Nat.le_add_left _ _,normalized hc hu hs,?_,?_⟩
  · have := Nat.lt_floor_add_one (total n v)
    unfold k
    push_cast
    linarith [Nat.cast_nonneg (α:=ℝ) T]
  have he : ((T:ℝ)+2)*Q ≤ Real.sqrt n := by
    apply Real.le_sqrt_of_sq_le
    exact_mod_cast (by omega : ((T+2)*Q)^2 ≤ n)
  have he' : (T:ℝ)+2 ≤ (1/(Q:ℝ))*Real.sqrt n := by
    rw [one_div,inv_mul_eq_div,le_div_iff₀ (by positivity : 0 < (Q:ℝ))]
    exact he
  have hw := ht.le.trans (mul_le_mul_of_nonneg_left ha hp)
  have h₁ := Nat.floor_le hz
  unfold stretch at hw
  unfold k
  push_cast
  linarith

end
end Rohrbach
