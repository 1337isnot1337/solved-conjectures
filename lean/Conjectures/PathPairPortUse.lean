import Conjectures.PathPairMixed

namespace PathPair.Main
open Finset Real PCF
open scoped Classical
noncomputable section

variable {d b : ℕ} {q : Fin d → ℕ} [Nonempty (Word q)] [NeZero b]

theorem capacity_probability (i : Resource q b) :
    ((b:ℝ)^2 * Fintype.card (Word q)) *
      prob (fun z : Port q b × Port q b => i ∈ uses z.1 z.2) = capacity i := by
  let W : ℝ := Fintype.card (Word q)
  have hw : (Fintype.card (Word q):ℝ) ≠ 0 := by positivity
  have hb : (b:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne b
  have h : (b:ℝ)^2 * W * (Fintype.card (Port q b):ℝ)⁻¹ = b := by
    rw [card_port,Nat.cast_mul]
    unfold W
    field_simp
  simp only [mem_uses]
  rcases i with x|y|⟨j,w⟩
  · simp only [takes,capacity,first_uniform]
    exact h
  · simp only [takes,capacity,last_uniform]
    exact h
  · simp only [takes,capacity,mixed_uniform,Nat.cast_pow]
    rw [mul_assoc,mul_inv_cancel₀ hw,mul_one]

theorem uniform {V P : Type} [Fintype V] [Fintype P] {x y : P → V} {ρ : ℝ}
    (inj : Function.Injective (Sum.elim x y))
    (size : (Fintype.card V:ℝ) ≤ 2*ρ*b^2*Fintype.card (Word q))
    (S : Finset P) (i : Resource q b) :
    S.card * prob (fun z : Port q b × Port q b => i ∈ uses z.1 z.2) ≤ ρ * capacity i := by
  have h := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_sum] at h
  have u : (S.card:ℝ) + S.card ≤ Fintype.card V := by
    exact_mod_cast (add_le_add (card_le_univ S) (card_le_univ S)).trans h
  have v : (S.card:ℝ) ≤ ρ*((b:ℝ)^2*Fintype.card (Word q)) := by linarith only [u,size]
  refine (mul_le_mul_of_nonneg_right v (prob_nonneg _)).trans_eq ?_
  rw [mul_assoc,capacity_probability]

end
end PathPair.Main
