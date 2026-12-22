import Conjectures.TenCycleSharp

/-! Matching order for both conventions for rounding the edge count. -/

namespace DukeErdosRodlTenCycles.Sharp

open SimpleGraph

/-- For either rounding, some host forces at most `100*n^(2-2β)` edges
in any subgraph satisfying even the ten-cycle condition alone. -/
theorem optimal (β : ℝ) (hp : 0 < β) (hb : β ≤ 1/2) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ m : ℕ,
      (m = ⌈(n:ℝ)^(2-β)⌉₊ ∨ m = ⌊(n:ℝ)^(2-β)⌋₊) →
      ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
        Fintype.card V = n ∧ G.edgeSet.ncard = m ∧
        ∀ H ≤ G, TenCycleProperty H → (H.edgeSet.ncard : ℝ) ≤ 100*(n:ℝ)^(2-2*β) := by
  refine ⟨max 4 ⌈(20:ℝ)^β⁻¹⌉₊, ?_⟩
  intro n hn m hm
  have n4 : (4:ℝ) ≤ n := by exact_mod_cast (le_max_left _ _).trans hn
  have pos : (0:ℝ) < n := by linarith
  have start : (20:ℝ)^β⁻¹ ≤ n :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hn)
  have grow := Real.rpow_le_rpow (by positivity) start hp.le
  rw [Real.rpow_inv_rpow (by positivity) hp.ne'] at grow
  obtain ⟨div, root, sq⟩ := rpow_facts (show (1:ℝ) ≤ n by linarith) hb
  set t := (n:ℝ)^(1-β)
  have t2 : 2 ≤ t := by
    refine le_trans ?_ root
    rw [show (2:ℝ) = Real.sqrt ((2:ℝ)^2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have gap : 20*t ≤ (n:ℝ) := by
    have h := mul_le_mul_of_nonneg_right grow (show 0 ≤ t by linarith)
    unfold t at h
    rw [← Real.rpow_add pos, show β + (1-β) = 1 by ring, Real.rpow_one] at h
    exact h
  have approx : (n:ℝ)^(2-β)-1 ≤ m ∧ (m:ℝ) ≤ (n:ℝ)^(2-β)+1 := by
    have nn : 0 ≤ (n:ℝ)^(2-β) := by positivity
    rcases hm with rfl | rfl
    · constructor
      · linarith [Nat.le_ceil ((n:ℝ)^(2-β))]
      · exact (Nat.ceil_lt_add_one nn).le
    · constructor
      · linarith [Nat.lt_floor_add_one ((n:ℝ)^(2-β))]
      · linarith [Nat.floor_le nn]
  have eq : t*(n:ℝ) = (n:ℝ)^(2-β) := ((div_eq_iff pos.ne').mp div).symm
  have lower : 1 ≤ (m:ℝ)/n := by
    rw [le_div_iff₀ pos]
    nlinarith [approx.1]
  have upper : (m:ℝ)/n ≤ 2*t := by
    rw [div_le_iff₀ pos]
    nlinarith [approx.2]
  obtain ⟨V, f, G, size, edges, bound⟩ := sharp n m lower (by linarith)
  refine ⟨V, f, G, size, edges, fun H sub cyc => (bound H sub cyc).trans ?_⟩
  rw [← sq]
  nlinarith only [pow_le_pow_left₀ (show 0 ≤ (m:ℝ)/n by linarith) upper 2]

end DukeErdosRodlTenCycles.Sharp
