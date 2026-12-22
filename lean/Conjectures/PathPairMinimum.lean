import Conjectures.PathPairLower
import Conjectures.PathPairMonotone

/-! The minimum degree parameter is attained on the fixed vertex set Fin n.
The upper construction and the uniform lower estimate give the relative limit. -/

namespace PathPair
open Finset Filter SimpleGraph
open scoped Classical
noncomputable section

open scoped Topology

private theorem degree_exists (n : ℕ) :
    ∃ k : ℕ, ∃ G : SimpleGraph (Fin n), PathPairable G ∧ G.maxDegree = k :=
  ⟨_,⊤,pairable_top,rfl⟩

def deltaMin (n : ℕ) := Nat.find (degree_exists n)

theorem minimum_attained (n : ℕ) :
    ∃ G : SimpleGraph (Fin n), PathPairable G ∧ G.maxDegree = deltaMin n :=
  Nat.find_spec (degree_exists n)

theorem minimum_le {n : ℕ} {G : SimpleGraph (Fin n)} (h : PathPairable G) :
    deltaMin n ≤ G.maxDegree :=
  Nat.find_min' (degree_exists n) ⟨G,h,rfl⟩

theorem degree_window (up : Upper) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n →
      1-ε ≤ (deltaMin n:ℝ)/D n ∧ (deltaMin n:ℝ)/D n ≤ 1+ε := by
  filter_upwards [scale_large,lower hε,up ε hε] with n hn lo hi
  intro he
  obtain ⟨G,hG,eq⟩ := minimum_attained n
  obtain ⟨H,hH,cost⟩ := hi he
  exact ⟨(le_div_iff₀ hn.2.2).mpr (by rw [← eq]; exact lo he G hG),
    (div_le_iff₀ hn.2.2).mpr ((Nat.cast_le.mpr (minimum_le hH)).trans cost)⟩

theorem degree_limit (up : Upper) :
    Tendsto (fun n : ℕ => (deltaMin (2*n):ℝ)/D (2*n)) atTop (𝓝 1) := by
  have tend : Tendsto (fun n : ℕ => 2*n) atTop atTop := by
    refine tendsto_atTop.2 (fun b => ?_)
    filter_upwards [eventually_ge_atTop b] with n hn
    omega
  apply tendsto_order.2
  constructor
  · intro x hx
    filter_upwards [tend.eventually (degree_window up (by linarith : 0 < (1-x)/2))]
      with n h
    exact lt_of_lt_of_le (by linarith) (h (even_two_mul n)).1
  · intro x hx
    filter_upwards [tend.eventually (degree_window up (by linarith : 0 < (x-1)/2))]
      with n h
    exact lt_of_le_of_lt (h (even_two_mul n)).2 (by linarith)

end
end PathPair
