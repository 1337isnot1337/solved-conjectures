import Conjectures.TenCycleCliques

/-! A finite upper bound on the positive order with explicit constants. -/

namespace DukeErdosRodlTenCycles.Sharp

open SimpleGraph

private lemma coverage {n s : ℕ} (hs : 0 < s) (room : 2*s ≤ n) :
    2*n ≤ 3*(n/s*s) := by
  have two := (Nat.le_div_iff_mul_le hs).mpr room
  have rem := Nat.mod_lt n hs
  have cap := Nat.mul_le_mul_right s two
  have eq := Nat.div_add_mod n s
  rw [Nat.mul_comm s] at eq
  omega

/-- Disjoint cliques of order `⌈4m/n⌉`, with isolates to fill the last block.
The hypotheses hold eventually throughout the density range of Section 4. -/
theorem sharp (n m : ℕ) (hl : 1 ≤ (m:ℝ)/n) (hu : 10*((m:ℝ)/n) ≤ n) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      Fintype.card V = n ∧ G.edgeSet.ncard = m ∧
      ∀ H ≤ G, TenCycleProperty H → (H.edgeSet.ncard : ℝ) ≤ 25*((m:ℝ)/n)^2 := by
  set d : ℝ := (m:ℝ)/n
  set s := ⌈4*d⌉₊
  have hn : (0:ℝ) < n := by linarith
  have low : 4*d ≤ s := Nat.le_ceil _
  have high : (s:ℝ) ≤ 5*d := by
    have : (s:ℝ) < 4*d+1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  have pos : 0 < s := by exact_mod_cast (show (0:ℝ) < s by linarith)
  have room : 2*s ≤ n := by exact_mod_cast (show (2:ℝ)*s ≤ n by linarith)
  have cover : (2:ℝ)*n ≤ 3*(↑(n/s)*s : ℝ) := by exact_mod_cast coverage pos room
  have enough : 2*m ≤ n/s*s*(s-1) := by
    have cap : 3*d ≤ (↑(s-1) : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
      linarith
    have density : d*(n:ℝ) = m := div_mul_cancel₀ _ hn.ne'
    have count : (2:ℝ)*m ≤ ↑(n/s)*s*(↑(s-1) : ℝ) := by
      nlinarith only [density, mul_le_mul_of_nonneg_left cover (show 0 ≤ d by linarith),
        mul_le_mul_of_nonneg_left cap (show 0 ≤ (↑(n/s)*s : ℝ) by positivity)]
    exact_mod_cast count
  obtain ⟨G, size, bound⟩ := clique_host (n/s) s (n%s) m pos enough
  refine ⟨Vertex (n/s) s (n%s), inferInstance, G, ?_, size, ?_⟩
  · simpa [Vertex, mul_comm] using Nat.div_add_mod n s
  · intro H sub cyc
    have h : (H.edgeSet.ncard : ℝ) ≤ (s:ℝ)^2 := by exact_mod_cast bound H sub cyc
    nlinarith only [h, pow_le_pow_left₀ (Nat.cast_nonneg _) high 2]

end DukeErdosRodlTenCycles.Sharp
