import Conjectures.RelayInitialSlope.Blocks

/-!
# Finite relay channels, block codes and the single-letter rate expressions

`K x a (y, z)` is the probability that the destination sees `y` and the relay sees `z` when the
source sends `x` and the relay sends `a`. A block code uses a strictly causal relay. It may also
send an index through a noiseless pipe after the whole block has been observed; the general channel
without a pipe has one index, and the primitive channel has one relay input.
-/

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace RelayInitialSlope

variable {X A Y Z : Type*} [Fintype Y] [Fintype Z] {n M ℓ : ℕ}

/-- A stochastic matrix. -/
def IsChannel {S T : Type*} [Fintype T] (W : S → T → ℝ) : Prop := ∀ s, IsLaw (W s)

/-- A finite relay channel. -/
def IsRelayChannel (K : X → A → Y × Z → ℝ) : Prop := ∀ x a, IsLaw (K x a)

/-- A deterministic block code of length `n` with `M` messages and a pipe carrying one of `ℓ`
indices. The relay input at time `i` is a function of the relay observations before time `i`. -/
structure RelayCode (X A Y Z : Type*) (n M ℓ : ℕ) where
  /-- the codewords -/
  enc : Fin M → Fin n → X
  /-- the strictly causal relay encoders -/
  relay : (i : Fin n) → ({j : Fin n // j < i} → Z) → A
  /-- the index sent through the pipe after the block -/
  index : (Fin n → Z) → Fin ℓ
  /-- the decoder -/
  dec : (Fin n → Y) → Fin ℓ → Fin M

namespace RelayCode

/-- The relay input at time `i` when the relay observes `z`. -/
def act (c : RelayCode X A Y Z n M ℓ) (i : Fin n) (z : Fin n → Z) : A := c.relay i fun j => z j

/-- The probability that the message is `m` and the observations are `y` and `z`, for a uniform
message. -/
noncomputable def joint (c : RelayCode X A Y Z n M ℓ) (K : X → A → Y × Z → ℝ)
    (ω : Fin M × (Fin n → Y) × (Fin n → Z)) : ℝ :=
  (M : ℝ)⁻¹ * ∏ i, K (c.enc ω.1 i) (c.act i ω.2.2) (ω.2.1 i, ω.2.2 i)

/-- The decoder returns the message. -/
def Ok (c : RelayCode X A Y Z n M ℓ) (ω : Fin M × (Fin n → Y) × (Fin n → Z)) : Prop :=
  c.dec ω.2.1 (c.index ω.2.2) = ω.1

/-- The average probability of correct decoding. -/
noncomputable def success (c : RelayCode X A Y Z n M ℓ) (K : X → A → Y × Z → ℝ) : ℝ :=
  ∑ ω, if c.Ok ω then c.joint K ω else 0

end RelayCode

/-! ### Single-letter expressions -/

section expressions
variable {Ω : Type*} [Fintype Ω] {𝒰 : Type*}
  (p : Ω → ℝ) (K : X → A → Y × Z → ℝ) (x : Ω → X) (a : Ω → A) (y : Ω → Y) (z : Ω → Z) (u : Ω → 𝒰)

/-- The divergence `D(Q_{YZ∣XA} ‖ K ∣ Q_{XA})` in bits. It is used only for laws which charge no
impossible transition. -/
noncomputable def DK : ℝ :=
  ∑ ω, p ω * Real.logb 2 (mass p ((y ⋈ z) ⋈ x ⋈ a) ω / mass p (x ⋈ a) ω / K (x ω) (a ω) (y ω, z ω))

/-- The penalty `L = I(U; Y ∣ X, A, Z)`. -/
noncomputable def Lq : ℝ := MIc p u y (x ⋈ a ⋈ z)

/-- The rate expression `F = I(X; Y, Z ∣ A) - I(U; Y ∣ A, Z) - I(X; Z ∣ A, Y, U)`. -/
noncomputable def Fq : ℝ := MIc p x (y ⋈ z) a - MIc p u y (a ⋈ z) - MIc p x z (a ⋈ y ⋈ u)

/-- The rate expression `B = I(X, A; Y) - I(U; Z ∣ X, A, Y)`. -/
noncomputable def Bq : ℝ := MI p (x ⋈ a) y - MIc p u z (x ⋈ a ⋈ y)

/-- The quantity `D_K + max {L, r - F, r - R - B}` which is minimized in the exponent. -/
noncomputable def objective (r R : ℝ) : ℝ :=
  DK p K x a y z + max (Lq p x a y z u) (max (r - Fq p x a y z u) (r - R - Bq p x a y z u))

lemma Fq_eq : Fq p x a y z u = Hc p z a + Hc p y (u ⋈ a) - Hc p z (u ⋈ a)
    + Hc p z (x ⋈ a ⋈ y ⋈ u) - Hc p (y ⋈ z) (x ⋈ a) := by
  unfold Fq MIc Hc
  have e1 : H p (x ⋈ (y ⋈ z) ⋈ a) = H p ((y ⋈ z) ⋈ x ⋈ a) := by hc
  have e2 : H p (u ⋈ y ⋈ a ⋈ z) = H p (z ⋈ y ⋈ u ⋈ a) := by hc
  have e3 : H p (u ⋈ a ⋈ z) = H p (z ⋈ u ⋈ a) := by hc
  have e4 : H p (x ⋈ a ⋈ y ⋈ u) = H p (x ⋈ a ⋈ y ⋈ u) := rfl
  have e5 : H p (x ⋈ z ⋈ a ⋈ y ⋈ u) = H p (z ⋈ x ⋈ a ⋈ y ⋈ u) := by hc
  have e6 : H p (z ⋈ a ⋈ y ⋈ u) = H p (z ⋈ y ⋈ u ⋈ a) := by hc
  have e7 : H p (a ⋈ y ⋈ u) = H p (y ⋈ u ⋈ a) := by hc
  have e8 : H p ((y ⋈ z) ⋈ a) = H p (y ⋈ a ⋈ z) := by hc
  have e9 : H p (a ⋈ z) = H p (z ⋈ a) := by hc
  rw [e1, e2, e3, e5, e6, e7, e8, e9]; ring

lemma Bq_eq : Bq p x a y z u = H p y + Hc p z (x ⋈ a ⋈ y ⋈ u) - Hc p (y ⋈ z) (x ⋈ a) := by
  unfold Bq MIc MI Hc
  have e1 : H p (u ⋈ z ⋈ x ⋈ a ⋈ y) = H p (z ⋈ x ⋈ a ⋈ y ⋈ u) := by hc
  have e2 : H p (u ⋈ x ⋈ a ⋈ y) = H p (x ⋈ a ⋈ y ⋈ u) := by hc
  have e3 : H p (z ⋈ x ⋈ a ⋈ y) = H p ((y ⋈ z) ⋈ x ⋈ a) := by hc
  have e4 : H p ((x ⋈ a) ⋈ y) = H p (x ⋈ a ⋈ y) := by hc
  rw [e1, e2, e3, e4]; ring

lemma Lq_eq : Lq p x a y z u = Hc p (y ⋈ z) (x ⋈ a) - Hc p z (x ⋈ a) - Hc p y (x ⋈ a ⋈ z ⋈ u) := by
  unfold Lq MIc Hc
  have e1 : H p (u ⋈ y ⋈ x ⋈ a ⋈ z) = H p (y ⋈ x ⋈ a ⋈ z ⋈ u) := by hc
  have e2 : H p (u ⋈ x ⋈ a ⋈ z) = H p (x ⋈ a ⋈ z ⋈ u) := by hc
  have e3 : H p (y ⋈ x ⋈ a ⋈ z) = H p ((y ⋈ z) ⋈ x ⋈ a) := by hc
  have e4 : H p (z ⋈ x ⋈ a) = H p (x ⋈ a ⋈ z) := by hc
  rw [e1, e2, e3, e4]; ring

variable {p K x a y z}

lemma DK_eq (hp : IsLaw p) (hK : ∀ ω, 0 < p ω → 0 < K (x ω) (a ω) (y ω, z ω)) :
    DK p K x a y z = -Hc p (y ⋈ z) (x ⋈ a) -
      ∑ ω, p ω * Real.logb 2 (K (x ω) (a ω) (y ω, z ω)) := by
  rw [Hc_eq hp, neg_neg, ← sum_sub_distrib]
  refine sum_congr rfl fun ω _ => ?_
  rcases (hp.nonneg ω).eq_or_lt with h0 | h0
  · simp [← h0]
  · rw [Real.logb_div (div_pos (mass_pos hp _ h0) (mass_pos hp _ h0)).ne' (hK ω h0).ne']; ring

/-- Gibbs' inequality for the channel penalty. -/
lemma DK_nonneg (hp : IsLaw p) (hc : IsRelayChannel K)
    (hK : ∀ ω, 0 < p ω → 0 < K (x ω) (a ω) (y ω, z ω)) : 0 ≤ DK p K x a y z := by
  rw [DK_eq hp hK]
  have := Hc_le_cross hp (f := y ⋈ z) (g := x ⋈ a) (fun yz xa => K xa.1 xa.2 yz)
    (fun yz xa => (hc _ _).nonneg _)
    (fun xa t => (sum_le_sum_of_subset_of_nonneg (subset_univ t) fun i _ _ => (hc _ _).nonneg i).trans_eq
      (hc _ _).sum_one) hK
  simp only [pr_apply] at this
  linarith

lemma Lq_nonneg (hp : IsLaw p) (u : Ω → 𝒰) : 0 ≤ Lq p x a y z u := MIc_nonneg hp _ _ _

end expressions

end RelayInitialSlope
