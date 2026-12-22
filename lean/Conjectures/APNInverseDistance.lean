import Conjectures.APNInverseDistance.Dim3
import Conjectures.APNInverseDistance.Dim5
import Conjectures.APNInverseDistance.Dim7
import Conjectures.APNInverseDistance.Dim9

/-! # Distance of APN maps from the binary inverse

Lean formalization of `results/apn-inverse-distance`.  Let `F` be a field of order
`Q = 2^n` with `n ≥ 3` odd, let `I(x) = x⁻¹` (with `I(0) = 0`, Lean's convention), and let
`ℓ = ⌈(Q - 5 - M)/6⌉` with `M = max_{v ≠ 0} |K(v)|` the largest Kloosterman sum.  For every
APN map `G ≠ I`:

* `d(I, G) ≥ ℓ + 1` (Mihaila–Thornburgh, Theorem 1.3; reproved here, no hypotheses);
* `d(I, G) ≥ ℓ + 2`, so the Theorem 1.3 bound is never attained;
* `2ℓ ≤ d + √(2Q + (6√Q + 20) d)`;
* `d(I, G) ≥ Q/3 - 9 Q^{3/4}`.

The two analytic inputs not in Mathlib enter as explicit hypotheses: `WeilBound F n`
(Weil's bound for Artin–Schreier sums with finite simple poles) and `KloostermanBound F n`
(the weak Weil bound `|K(v)| ≤ 2√Q + 1`).  Dimensions `3, 5, 7, 9` of the `ℓ + 2` bound are
settled by kernel-checked finite certificates and use neither hypothesis.
-/

namespace APNInverseDistance

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {n : ℕ}

/-- `d(I, G) ≥ ℓ + 2` in the small dimensions `n ∈ {3, 5, 7, 9}`, unconditionally. -/
theorem ell_add_two_le_dist_of_small (hcard : Fintype.card F = 2 ^ n)
    (hn : n = 3 ∨ n = 5 ∨ n = 7 ∨ n = 9) {G : F → F} (hG : IsAPN G)
    (hne : G ≠ fun x => x⁻¹) :
    ell F n + 2 ≤ (hammingDist G (fun x : F => x⁻¹) : ℤ) := by
  rcases hn with rfl | rfl | rfl | rfl
  · exact ell_add_two_le_dist_3 hcard hG hne
  · exact ell_add_two_le_dist_5 hcard hG hne
  · exact ell_add_two_le_dist_7 hcard hG hne
  · exact ell_add_two_le_dist_9 hcard hG hne

/-- `d(I, G) ≥ ℓ + 2` for every odd `n ≥ 3`. -/
theorem ell_add_two_le_dist (hcard : Fintype.card F = 2 ^ n) (hn : Odd n) (hn3 : 3 ≤ n)
    (hW : WeilBound F n) (hK : KloostermanBound F n) {G : F → F} (hG : IsAPN G)
    (hne : G ≠ fun x => x⁻¹) :
    ell F n + 2 ≤ (hammingDist G (fun x : F => x⁻¹) : ℤ) := by
  by_cases h11 : 11 ≤ n
  · exact ell_add_two_le_dist_of_large hcard hn h11 hW hK hG hne
  · obtain ⟨k, rfl⟩ := hn
    exact ell_add_two_le_dist_of_small hcard (by omega) hG hne

/-- The bound `d(I, G) ≥ ℓ + 1` of Mihaila–Thornburgh, Theorem 1.3, is never attained. -/
theorem dist_ne_ell_add_one (hcard : Fintype.card F = 2 ^ n) (hn : Odd n) (hn3 : 3 ≤ n)
    (hW : WeilBound F n) (hK : KloostermanBound F n) {G : F → F} (hG : IsAPN G)
    (hne : G ≠ fun x => x⁻¹) :
    (hammingDist G (fun x : F => x⁻¹) : ℤ) ≠ ell F n + 1 := by
  have := ell_add_two_le_dist hcard hn hn3 hW hK hG hne
  omega

/-- **Main theorem.**  For `Q = 2^n`, `n ≥ 3` odd, and every APN map `G ≠ I`, with
`d = d(I, G)`:  `d ≥ ℓ + 1` (Theorem 1.3), `d ≥ ℓ + 2`,
`2ℓ ≤ d + √(2Q + (6√Q + 20) d)`, and `d ≥ Q/3 - 9 Q^{3/4}`. -/
theorem apn_inverse_distance (hcard : Fintype.card F = 2 ^ n) (hn : Odd n) (hn3 : 3 ≤ n)
    (hW : WeilBound F n) (hK : KloostermanBound F n) {G : F → F} (hG : IsAPN G)
    (hne : G ≠ fun x => x⁻¹) :
    ell F n + 1 ≤ (hammingDist G (fun x : F => x⁻¹) : ℤ) ∧
    ell F n + 2 ≤ (hammingDist G (fun x : F => x⁻¹) : ℤ) ∧
    2 * (ell F n : ℝ) ≤ (hammingDist G (fun x : F => x⁻¹) : ℝ) +
      Real.sqrt (2 * Fintype.card F + (6 * Real.sqrt (Fintype.card F) + 20) *
        (hammingDist G (fun x : F => x⁻¹) : ℝ)) ∧
    (Fintype.card F : ℝ) / 3 - 9 * (Fintype.card F : ℝ) ^ ((3 : ℝ) / 4) ≤
      (hammingDist G (fun x : F => x⁻¹) : ℝ) :=
  ⟨ell_add_one_le_dist hcard hn hG hne, ell_add_two_le_dist hcard hn hn3 hW hK hG hne,
    two_ell_le hcard hn hW hG hne, dist_ge_asymptotic hcard hn hW hK hG hne⟩

end APNInverseDistance
