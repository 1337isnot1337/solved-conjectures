module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/AlgebraOuterEstimates.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66AlgebraOuterScale

/-!
Section 4.2. The outer radix estimates for arbitrary truncation and any
subfamily supported on the exceptional inner pairs.
-/

@[expose] public section

namespace Erdos66.Digit.Encoding

open Finset Cut

variable {m : Fin 16 → ℕ} {p : ℕ} [Fact p.Prime]

structure OuterEstimates (E : Encoding m p) (Q K : ℕ) (θ δ : ℝ) : Prop where
  lo : 1 ≤ ((E.D Q).card : ℝ) ^ 2 / Q
  hi : ((E.D Q).card : ℝ) ^ 2 / Q ≤ 4 * K * (I m : ℝ) * (E.f : ℝ) ^ 33
  flat : ∀ n < Q, |((E.outer_pairs Q n).card : ℝ) - ((E.D Q).card : ℝ) ^ 2 / Q| ≤
    δ * (((E.D Q).card : ℝ) ^ 2 / Q)
  bad : ∀ n < Q, ∀ T : Finset (ℕ × ℕ), T ⊆ E.outer_pairs Q n →
    ∀ bad : ℕ → Finset (ℕ × ℕ),
      (∀ x ∈ T, (x.1 % E.q, x.2 % E.q) ∈ bad ((x.1 + x.2) % E.q)) →
      (∀ v < E.q, ((bad v).card : ℝ) ≤
        16 * θ * ((1 + θ) ^ 16 * (I m : ℝ) * ((E.f : ℝ) + 1) ^ 33)) →
      (T.card : ℝ) ≤ δ * (((E.D Q).card : ℝ) ^ 2 / Q)

theorem outer_estimates (E : Encoding m p) {δ θ : ℝ}
    (hδ : 0 < δ) (hδ' : δ < 1 / 2) (hθ : θ = δ / 1000)
    (hm : ∀ i, 2 ≤ m i) (hf : 1 ≤ θ * E.f) (hp : ∀ i, (m i : ℝ) - 2 ≤ θ * p)
    {Q B K : ℕ} (hB : 1 ≤ θ * B) (hQ : B * E.q ≤ Q) (hK : Q ≤ K * E.q)
    (hcard : (E.D E.q).card = I m * E.f ^ 33 * ∏ i, (p + m i - 2))
    (hq : E.q = I m * E.f ^ 33 * p ^ 32)
    (hL : ∀ v < E.q, (1 - θ) ^ 16 * (I m : ℝ) * ((E.f : ℝ) - 1) ^ 33 ≤
      ((E.outer_pairs E.q v).card : ℝ))
    (hU : ∀ v < E.q, ((E.outer_pairs E.q v).card : ℝ) ≤
      (1 + θ) ^ 16 * (I m : ℝ) * ((E.f : ℝ) + 1) ^ 33) :
    E.OuterEstimates Q K θ δ := by
  have h : Margin θ := ⟨by linarith, by linarith⟩
  have hn := E.norm_scale h hm hp hB hQ hcard hq
  have hp0 := h.pos
  have h1 : 0 ≤ 1 - θ := sub_nonneg.mpr h.le_one
  have hf1 : 0 ≤ (E.f : ℝ) - 1 :=
    sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ E.f from E.f_pos))
  refine ⟨hn.lo, ?_, ?_, ?_⟩
  · rw [mul_assoc (4 * (K : ℝ))]
    exact hn.hi (E.scale_upper hK)
  · intro n hnt
    exact hn.flat hθ (Nat.cast_nonneg _) (Nat.cast_nonneg _) hf
      (E.outer_lower hnt (by positivity) hL) (E.outer_upper hnt (by positivity) hU)
  · intro n hnt T hT bad hm' hU'
    exact hn.bad hθ (Nat.cast_nonneg _) (Nat.cast_nonneg _) hf
      (E.outer_bad hnt T hT bad hm' (by positivity) hU')

end Erdos66.Digit.Encoding
