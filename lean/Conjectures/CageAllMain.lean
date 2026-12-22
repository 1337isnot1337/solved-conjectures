import Conjectures.CageAllEigen
import Conjectures.CageAllGraph
import Conjectures.CageAllSpectralLaw

/-! The four Moore bound statements and their conditional consequence for BB3.
See the all-girths proof in the Bermond–Bollobás cages result. -/

namespace MooreGap.Cage.All
open Finset SimpleGraph Filter
open scoped Classical
noncomputable section

/-- Statement of the full 4-case all-girths and all-diameters divergence theorem
(`results/bermond-bollobas-cages/all-girths/PROOF.md`). -/
def AllFourDivergeProp (d : ℕ) : Prop :=
  ∀ C : ℝ, ∀ᶠ h : ℕ in atTop,
    ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      let T_h : ℝ := ∑ j ∈ range h, ((d : ℝ) - 1) ^ j
      let M_h : ℝ := 1 + (d : ℝ) * T_h
      ((∀ v, d ≤ G.degree v) → ↑(2 * h + 1 : ℕ) ≤ G.egirth →
        M_h + C ≤ (Fintype.card V : ℝ)) ∧
      ((∀ v, d ≤ G.degree v) → ↑(2 * h : ℕ) ≤ G.egirth →
        2 * T_h + C ≤ (Fintype.card V : ℝ)) ∧
      ((∀ v, G.degree v ≤ d) → G.ediam ≤ ↑h →
        (Fintype.card V : ℝ) + C ≤ M_h) ∧
      ((∀ v, G.degree v ≤ d) → G.IsBipartite → G.ediam ≤ ↑h →
        (Fintype.card V : ℝ) + C ≤ 2 * T_h)

/-- The remaining exclusion problem. The radius may depend on the uniform bound,
but must be fixed before choosing a graph. This is a hypothesis in the reduction below. -/
def ExcludesBoundedErrors (d : ℕ) : Prop :=
  ∀ K : ℝ, 1 ≤ K → ∃ r : ℕ, ∀ᶠ h : ℕ in atTop,
    ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (M B : ℝ),
      M ≤ K → B ≤ K → ¬ Nonempty (ErrorData G d h r M B)

/-- One uniform cutoff handles the four different pairs of matrix bounds. -/
theorem all_four_of_exclusion {d : ℕ} (hd : 3 ≤ d) (ex : ExcludesBoundedErrors d) :
    AllFourDivergeProp d := by
  intro C
  let D := max C 0
  have hc : C ≤ D := le_max_left _ _
  have hd0 : 0 ≤ D := le_max_right _ _
  have hprod : 0 ≤ (d : ℝ) * D := by positivity
  obtain ⟨r, hr⟩ := ex ((d : ℝ) * D + D + 2) (by linarith)
  filter_upwards [eventually_ge_atTop 1, hr, error_of_odd_girth hd D r,
    error_of_even_girth hd D r, error_of_diam hd D r, error_of_bip_diam hd hd0 r]
    with h hh no odd even diam bip V _ _ _ G _
  have hd1 : 1 ≤ d := by omega
  have ht : (EvenWalk.T d (h - 1) : ℝ) = ∑ j ∈ range h, ((d : ℝ) - 1) ^ j := by
    simp only [EvenWalk.T, Nat.sub_add_cancel hh, Nat.cast_sum, Nat.cast_pow,
      Nat.cast_sub hd1, Nat.cast_one]
  have hm : (Walk.M d h : ℝ) = 1 + (d : ℝ) * ∑ j ∈ range h, ((d : ℝ) - 1) ^ j := by
    simp only [Walk.M, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_sum, Nat.cast_pow,
      Nat.cast_sub hd1]
  dsimp only
  rw [← hm, ← ht]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro mind girth
    by_contra! near
    exact no G D 1 (by linarith) (by linarith) (odd G mind girth (by linarith))
  · intro mind girth
    by_contra! near
    exact no G (d * D) 1 (by linarith) (by linarith) (even G mind girth (by linarith))
  · intro maxd dist
    by_contra! near
    exact no G D (D + 1) (by linarith) (by linarith) (diam G maxd dist (by linarith))
  · intro maxd color dist
    by_contra! near
    exact no G (D / 2) (2 * (D / 2 + 1)) (by linarith) (by linarith)
      (bip G maxd color dist (by linarith))

/-- If the four limits hold, every fixed constant is eventually exceeded for both
parities in the minimum-degree girth problem. -/
theorem bb3_false_of_all_four {d : ℕ} (hAll : AllFourDivergeProp d) (C : ℝ) :
    ∃ g₀ : ℕ, ∀ g ≥ g₀,
      ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
        (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ v, d ≤ G.degree v) → ↑g ≤ G.egirth →
        (if Odd g
         then 1 + (d : ℝ) * ∑ j ∈ range (g / 2), ((d : ℝ) - 1) ^ j + C < (Fintype.card V : ℝ)
         else 2 * ∑ j ∈ range (g / 2), ((d : ℝ) - 1) ^ j + C < (Fintype.card V : ℝ)) := by
  obtain ⟨H, hH⟩ := eventually_atTop.mp (hAll (C + 1))
  refine ⟨2 * H, fun g hg V _ _ _ G _ mind girth => ?_⟩
  have hh : H ≤ g / 2 := by omega
  have hcase := hH (g / 2) hh G
  split_ifs with hodd
  · have hg_eq : 2 * (g / 2) + 1 = g := by
      obtain ⟨k, rfl⟩ := hodd
      omega
    have hge := hcase.1 mind (by rwa [hg_eq])
    linarith
  · have hg_eq : 2 * (g / 2) = g := by
      have hev : Even g := Nat.not_odd_iff_even.mp hodd
      obtain ⟨k, rfl⟩ := hev
      omega
    have hge := hcase.2.1 mind (by rwa [hg_eq])
    linarith

end
end MooreGap.Cage.All
