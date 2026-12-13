import Conjectures.RuzsaBlocksFinite
import Conjectures.RuzsaBlocksCost

/-! The quantitative selector suffices for all spans and all large intervals. -/

namespace RuzsaUniform.Blocks

def PowerSelector : Prop :=
  ∃ C k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
    ∃ T, Selects (k^30) (C*k^26) (2*k^25) T

private theorem at_size (H C k N : ℕ) (hH : 3 ≤ H)
    (hk : 2*((H.factorial+1)^2+1) ≤ k)
    (hs : ∃ T, Selects (k^30) (C*k^26) (2*k^25) T)
    (hN : N ≤ size H.factorial k) :
    ∃ (K : ℕ) (χ : ℤ → ℕ), (∀ x, χ x < K) ∧
      K ≤ 2^(cost (Fintype.card (Shade H)) (H.factorial+1) C * k^31) ∧
      AtMostOneRepeatedPair H N χ := by
  let V := H.factorial + 1
  let q := 1 + H.factorial*k
  have hk₀ : 1 ≤ k := by omega
  have hq : q ≤ V*k := by unfold q V; nlinarith only [hk₀]
  have hc : Nat.Coprime q H.factorial := (Nat.coprime_add_mul_left_left _ _ _).mpr (by simp)
  have hr : (k*q^2+1)*(2*k^25) ≤ k^29 := by
    calc
      _ ≤ ((V^2+1)*k^3)*(2*k^25) := Nat.mul_le_mul_right _ (levels_le hk₀ hq)
      _ = (2*(V^2+1)*k^3)*k^25 := by ring
      _ ≤ (k*k^3)*k^25 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hk)
      _ = _ := by ring
  obtain ⟨T,hT⟩ := hs
  obtain ⟨χ,hχ,hpair⟩ := finiteColoring (by omega : 1 ≤ H) (by unfold q; omega : 0 < q)
    hc hT hr N hN
  refine ⟨_,χ,hχ,?_,hpair⟩
  rw [paletteCard]
  exact bits hk₀ (by unfold q; omega) hq

theorem coloring_of_selector (sel : PowerSelector) : ColoringTheorem := by
  obtain ⟨C,k₀,hsel⟩ := sel
  intro H hH
  let F := H.factorial
  let D := cost (Fintype.card (Shade H)) (F+1) C
  let K₀ := k₀ + 2*((F+1)^2+1) + F + 3
  have hD : 0 < D := by unfold D cost; omega
  have hF : 1 ≤ F := Nat.factorial_pos _
  refine ⟨(D:ℝ)*2^31*65, by positivity, size F K₀+1, fun N hN => ?_⟩
  obtain ⟨k,hk,h₁,h₂⟩ := between F K₀ N hF hN
  unfold K₀ at hk
  obtain ⟨K,χ,hχ,hbits,hpair⟩ := at_size H C (k+1) N hH
    (by change 2*((F+1)^2+1) ≤ k+1; omega) (hsel _ (by omega)) h₂
  refine ⟨K,χ,fun x _ _ => hχ x,?_,hpair⟩
  apply le_trans _ (cost_interpolate (D := D) hF (by omega : 3 ≤ k) (by omega) h₁ h₂)
  exact_mod_cast hbits

end RuzsaUniform.Blocks
