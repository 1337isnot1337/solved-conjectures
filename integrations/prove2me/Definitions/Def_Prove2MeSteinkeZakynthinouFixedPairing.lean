import Mathlib

namespace Prove2MeSteinkeZakynthinouFixedPairing

abbrev Sample (n : ℕ) (X : Type*) := Fin n → X × Bool
abbrev Pool (n : ℕ) (X : Type*) := Fin n → Bool → X × Bool
abbrev Selector (n : ℕ) := Fin n → Bool

def Shatters {X H : Type*} (predict : H → X → Bool) (S : Finset X) : Prop :=
  ∀ labels : X → Bool, ∃ h : H, ∀ x ∈ S, predict h x=labels x

def VCBound {X H : Type*} (predict : H → X → Bool) (d : ℕ) : Prop :=
  ∀ S : Finset X, Shatters predict S → S.card ≤ d

def sample {n : ℕ} {X : Type*} (Z : Pool n X) (s : Selector n) : Sample n X :=
  fun i => Z i (s i)

noncomputable def marginal {n : ℕ} {X H : Type*} (A : Sample n X → PMF H)
    (Z : Pool n X) (h : H) : ℝ :=
  (∑ s : Selector n, (A (sample Z s) h).toReal)/(2 : ℝ)^n

noncomputable def information {n : ℕ} {X H : Type*} (A : Sample n X → PMF H)
    (Z : Pool n X) : ℝ :=
  (∑ s : Selector n, ∑' h : H,
    let p := (A (sample Z s) h).toReal
    p*Real.log (p/marginal A Z h))/(2 : ℝ)^n

noncomputable def empiricalError {n : ℕ} {X H : Type*} (predict : H → X → Bool)
    (z : Sample n X) (h : H) : ℝ :=
  ((Finset.univ.filter (fun i => predict h (z i).1 ≠ (z i).2)).card : ℝ)/n

end Prove2MeSteinkeZakynthinouFixedPairing
