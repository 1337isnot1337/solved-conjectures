import Conjectures.ErdosHananiSignedCesaro.Consequences
import Conjectures.ErdosHananiSignedCesaro.PowerSaving

/-!
# Further claims of the written pages on signed Cesàro sums
-/

namespace ErdosHananiSignedCesaro

open Filter Finset Topology Asymptotics

/-- Middle equality of (1): `2σ_{2N} - σ_N = (F_{2N} - F_N)/N`. -/
theorem identity_one_middle (a ε : ℕ → ℝ) {N : ℕ} (hN : 0 < N) :
    2 * cesaroMean a ε (2 * N) - cesaroMean a ε N
      = (sumPartial a ε (2 * N) - sumPartial a ε N) / N := by
  have : (N : ℝ) ≠ 0 := by positivity
  unfold cesaroMean
  push_cast
  field_simp

/-- If `σ_n → t` then the left side of (1) tends to `t`. -/
theorem identity_one_tendsto {a ε : ℕ → ℝ} {t : ℝ} (h : Tendsto (cesaroMean a ε) atTop (𝓝 t)) :
    Tendsto (fun N => 2 * cesaroMean a ε (2 * N) - cesaroMean a ε N) atTop (𝓝 t) := by
  have h2 := h.comp (tendsto_id.const_mul_atTop' (show 0 < 2 by norm_num))
  have := (h2.const_mul 2).sub h
  rwa [show 2 * t - t = t by ring] at this

/-- The explicit 1961 counterexample of §5: `b n = ε n a n` with the signing of sum zero. -/
theorem explicit_1961 :
    ∃ b : ℕ → ℝ, (∀ n, 0 < n → 1 ≤ |b n|) ∧
      Tendsto (cesaroMean b fun _ => 1) atTop (𝓝 0) ∧
      cesaroAttainable b = evenIntegers ∧ (1 : ℝ) ∉ cesaroAttainable b := by
  obtain ⟨a, hL, _, hSC⟩ := full_support
  have h0 : (0 : ℝ) ∈ cesaroAttainable (fun j => (a j : ℝ)) := by
    rw [hSC]; exact ⟨0, by simp⟩
  obtain ⟨ε, hε, ht⟩ := h0
  have e : cesaroAttainable (fun j => ε j * (a j : ℝ)) = evenIntegers := by
    rw [cesaroAttainable_eq_of_signs (a := fun j => (a j : ℝ)) hε (fun j _ => rfl), hSC]
  refine ⟨fun j => ε j * (a j : ℝ), fun n hn => ?_, ?_, e, e ▸ one_not_mem_evenIntegers⟩
  · have h1 : |ε n| = 1 := by rcases hε n with h | h <;> simp [h]
    have h2 := hL.2.2.2.2.1 (n - 1)
    rw [show Nat.succ (n - 1) = n by omega] at h2
    rwa [abs_mul, h1, one_mul, Nat.abs_cast]
  · rwa [cesaroMean_congr (a' := fun j => (a j : ℝ)) (ε' := ε) fun j _ => by rw [one_mul]]

/-- §1 with a prescribed lower bound `δ`, keeping both bounds. -/
theorem main_theorem_delta (γ δ : ℝ) (h0 : 0 ≤ γ) (h1 : γ < 1) (hδ : 0 < δ) :
    ∃ a : ℕ → ℝ, ∃ n : ℕ → ℕ, IsLSeries δ a n ∧
      cesaroAttainable a = Set.range (fun z : ℤ => 2 * δ * z) ∧
      ¬ (cesaroAttainable a = ∅ ∨ cesaroAttainable a = Set.univ) ∧
      (fun i => a (n i)) =o[atTop] (fun i => (n i : ℝ) ^ (1 - γ)) ∧
      (γ = 0 → n = Nat.succ) ∧
      (0 < γ → (fun i => (n (i + 1) : ℝ) - n i) =o[atTop] (fun i => (n i : ℝ) ^ γ)) := by
  obtain ⟨a, n, hL, _, hSC, hsize, hzero, hgap⟩ := main_theorem γ h0 h1
  obtain ⟨h2, h3, h4, h5⟩ := rescale hL hSC hδ le_rfl
  refine ⟨_, n, h2, h3, ?_, hsize.const_mul_left δ, hzero, hgap⟩
  rintro (h | h)
  · exact h4.ne_empty h
  · exact h5 h

/-- The remark of REVIEW.md: under alternative (a) `a_{n_i} g_i / n_i → 0` (same for (b)). -/
theorem product_littleO (γ : ℝ) (a g n : ℕ → ℝ) (hn : ∀ i, 0 < n i)
    (h : (g =o[atTop] (fun i => n i ^ γ) ∧ a =O[atTop] (fun i => n i ^ (1 - γ))) ∨
      (g =O[atTop] (fun i => n i ^ γ) ∧ a =o[atTop] (fun i => n i ^ (1 - γ)))) :
    (fun i => a i * g i) =o[atTop] n := by
  have e : (fun i => n i ^ (1 - γ) * n i ^ γ) = n := by
    funext i
    rw [← Real.rpow_add (hn i), sub_add_cancel, Real.rpow_one]
  have : (fun i => a i * g i) =o[atTop] (fun i => n i ^ (1 - γ) * n i ^ γ) := by
    rcases h with ⟨hg, ha⟩ | ⟨hg, ha⟩
    · exact ha.mul_isLittleO hg
    · exact ha.mul_isBigO hg
  rwa [e] at this

/-- The remark of REVIEW.md that zeros matter: `1,0,1` against `1,1`. -/
example : cesaroMean (fun j => if j = 2 then 0 else 1) (fun _ => 1) 3 = 4 / 3 ∧
    cesaroMean (fun _ => 1) (fun _ => 1) 2 = 3 / 2 := by
  constructor <;> norm_num [cesaroMean, sumPartial, partialSum, sum_Icc_succ_top]

end ErdosHananiSignedCesaro
