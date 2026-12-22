import Conjectures.TenCycleNegative
import Conjectures.TenCycleOptimal

/-! The ten-cycle obstruction in terms of the actual edge density m/n. -/

namespace DukeErdosRodlTenCycles
open Real Sample

theorem negative_density (β : ℝ) (hl : 1/2 < β) (hu : β < 1) :
    ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ m : ℕ,
      (m = ⌈(n:ℝ)^(2-β)⌉₊ ∨ m = ⌊(n:ℝ)^(2-β)⌋₊) →
      ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V), Fintype.card V = n ∧
        G.edgeSet.ncard = m ∧ G.Colorable 2 ∧
        ∀ H ≤ G, ((Diam5 H ∧ TwoConn H) ∨ TenCycleProperty H) →
          (H.edgeSet.ncard:ℝ) ≤ 4*((m:ℝ)/n)^2*(n:ℝ)^(-η) := by
  obtain ⟨η,hη,N,h⟩ := negative_threshold β hl hu
  refine ⟨η,hη,max N 2,fun n hn m hm => ?_⟩
  obtain ⟨V,f,G,num,size,bip,bnd⟩ := h n ((le_max_left _ _).trans hn) m hm
  refine ⟨V,f,G,num,size,bip,fun H sub ok => (bnd H sub ok).trans ?_⟩
  have h2 : (2:ℝ) ≤ n := by exact_mod_cast (le_max_right N 2).trans hn
  have p : (0:ℝ) < n := by linarith
  have h3 : 2 ≤ (n:ℝ)^(2-β) := h2.trans (by
    simpa using rpow_le_rpow_of_exponent_le (show 1 ≤ (n:ℝ) by linarith)
      (show (1:ℝ) ≤ 2-β by linarith))
  have h4 : (n:ℝ)^(2-β) ≤ 2*m := by
    rcases hm with rfl|rfl
    · linarith [Nat.le_ceil ((n:ℝ)^(2-β))]
    linarith [Nat.lt_floor_add_one ((n:ℝ)^(2-β))]
  have h5 : (n:ℝ)^(1-β) ≤ 2*(m/n:ℝ) := by
    rw [← mul_div_assoc,le_div_iff₀ p,← rpow_add_one p.ne',show 1-β+1=2-β by ring]
    exact h4
  have e : (n:ℝ)^(2-2*β-η) = ((n:ℝ)^(1-β))^2*(n:ℝ)^(-η) := by
    rw [← rpow_mul_natCast p.le,← rpow_add p,Nat.cast_ofNat]
    ring_nf
  rw [e]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact (pow_le_pow_left₀ (by positivity) h5 2).trans_eq (by ring)

end DukeErdosRodlTenCycles
