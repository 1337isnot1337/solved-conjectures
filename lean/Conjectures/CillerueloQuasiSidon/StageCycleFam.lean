import Conjectures.CillerueloQuasiSidon.StageExists
import Conjectures.CillerueloQuasiSidon.StageSameLinkPer
import Conjectures.CillerueloQuasiSidon.StagePlaneChangeOpt
import Mathlib.Tactic

/-!
# Families of option steps from one family of primes

All the sets of option steps of one generation are taken from one injective family `f` of primes in
`(R, 4R]` (`exists_prime_steps`), indexed by blocks, so pairwise coprime and with no carries as soon
as `64 R² < q`. `optSteps_fam`, `optStepsPair_fam` and `optStepsCross_fam` give the three
structures, `optStepsPair_old` the pair with an older set of primes in `(8R, 32R]`.
-/

open Finset

namespace CillerueloQuasiSidon

lemma optSteps_fam {q R k T : ℕ} (hq : 64 * R ^ 2 < q) (f : ℕ → ℕ)
    (hf : ∀ i < T, (f i).Prime ∧ R < f i ∧ f i ≤ 4 * R)
    (hinj : ∀ i < T, ∀ j < T, f i = f j → i = j) (φ : ℕ → ℕ) (hφ : ∀ r < k, φ r < T)
    (hφi : ∀ r < k, ∀ r' < k, φ r = φ r' → r = r') :
    OptSteps q R k (fun r => f (φ r)) := by
  refine ⟨fun r hr r' hr' hne => ?_, fun r hr => ?_, fun r hr => ?_, fun r hr r' hr' => ?_⟩
  · exact (Nat.coprime_primes (hf _ (hφ r hr)).1 (hf _ (hφ r' hr')).1).2 fun h =>
      hne (hφi r hr r' hr' (hinj _ (hφ r hr) _ (hφ r' hr') h))
  · exact (hf _ (hφ r hr)).2.1.le
  · have h1 := hf _ (hφ r hr)
    have : 0 ≤ R := Nat.zero_le _
    refine ⟨by omega, ?_⟩
    nlinarith [h1.2.2]
  · have h1 := hf _ (hφ r hr)
    have h2 := hf _ (hφ r' hr')
    show (f (φ r) + f (φ r')) * R < q
    nlinarith [h1.2.2, h2.2.2, h1.2.1]

lemma optStepsPair_fam {q R k k' T : ℕ} (hq : 64 * R ^ 2 < q) (f : ℕ → ℕ)
    (hf : ∀ i < T, (f i).Prime ∧ R < f i ∧ f i ≤ 4 * R)
    (hinj : ∀ i < T, ∀ j < T, f i = f j → i = j) (φ ψ : ℕ → ℕ) (hφ : ∀ r < k, φ r < T)
    (hψ : ∀ r < k', ψ r < T) (hne : ∀ r < k, ∀ r' < k', φ r ≠ ψ r') :
    (∀ r < k, ∀ r' < k', Nat.Coprime (f (φ r)) (f (ψ r'))) ∧
      ∀ r < k, ∀ r' < k', (f (φ r) + f (ψ r')) * R < q := by
  refine ⟨fun r hr r' hr' => ?_, fun r hr r' hr' => ?_⟩
  · exact (Nat.coprime_primes (hf _ (hφ r hr)).1 (hf _ (hψ r' hr')).1).2 fun h =>
      hne r hr r' hr' (hinj _ (hφ r hr) _ (hψ r' hr') h)
  · have h1 := hf _ (hφ r hr)
    have h2 := hf _ (hψ r' hr')
    nlinarith [h1.2.2, h2.2.2, h1.2.1]

lemma optStepsPair_fam' {q R k T : ℕ} (hq : 64 * R ^ 2 < q) (f : ℕ → ℕ)
    (hf : ∀ i < T, (f i).Prime ∧ R < f i ∧ f i ≤ 4 * R)
    (hinj : ∀ i < T, ∀ j < T, f i = f j → i = j) (φ ψ : ℕ → ℕ) (hφ : ∀ r < k, φ r < T)
    (hψ : ∀ r < k, ψ r < T) (hne : ∀ r < k, ∀ r' < k, φ r ≠ ψ r') :
    OptStepsPair q R k (fun r => f (φ r)) (fun r => f (ψ r)) :=
  ⟨(optStepsPair_fam hq f hf hinj φ ψ hφ hψ hne).1, (optStepsPair_fam hq f hf hinj φ ψ hφ hψ hne).2⟩

lemma optStepsCross_fam {q R k nT T : ℕ} (hq : 64 * R ^ 2 < q) (f : ℕ → ℕ)
    (hf : ∀ i < T, (f i).Prime ∧ R < f i ∧ f i ≤ 4 * R)
    (hinj : ∀ i < T, ∀ j < T, f i = f j → i = j) (φ ψ : ℕ → ℕ) (hφ : ∀ r < k, φ r < T)
    (hψ : ∀ r < nT, ψ r < T) (hne : ∀ r < k, ∀ r' < nT, φ r ≠ ψ r') :
    OptStepsCross q R k nT (fun r => f (φ r)) (fun r => f (ψ r)) :=
  ⟨(optStepsPair_fam hq f hf hinj φ ψ hφ hψ hne).1, (optStepsPair_fam hq f hf hinj φ ψ hφ hψ hne).2⟩

/-- The pair of an older set of primes in `(8R, 32R]` with a set from the family. -/
lemma optStepsPair_old {q R k T : ℕ} (hq : 64 * R ^ 2 < q) (A : ℕ → ℕ)
    (hA : ∀ r < k, 8 * R < A r ∧ A r ≤ 32 * R ∧ (A r).Prime) (f : ℕ → ℕ)
    (hf : ∀ i < T, (f i).Prime ∧ R < f i ∧ f i ≤ 4 * R) (ψ : ℕ → ℕ) (hψ : ∀ r < k, ψ r < T) :
    OptStepsPair q R k A (fun r => f (ψ r)) := by
  refine ⟨fun r hr r' hr' => ?_, fun r hr r' hr' => ?_⟩
  · refine (Nat.coprime_primes (hA r hr).2.2 (hf _ (hψ r' hr')).1).2 fun h => ?_
    have h1 := (hA r hr).1
    have h2 := (hf _ (hψ r' hr')).2.2
    omega
  · have h1 := hA r hr
    have h2 := hf _ (hψ r' hr')
    nlinarith [h1.2.1, h2.2.2, h2.2.1]

end CillerueloQuasiSidon
