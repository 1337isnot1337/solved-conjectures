import Conjectures.CillerueloQuasiSidon.ConsolidationLists
import Conjectures.CillerueloQuasiSidon.ManyPrimes
import Conjectures.CillerueloQuasiSidon.StageExists
import Conjectures.CillerueloQuasiSidon.PackedTriples
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic

/-!
# Parameters of a consolidation

The numbers of positions.md for a consolidation of size `N`: a prime `q` with `N^2/4 < q ≤ N^2/2`
(Bertrand), the range `R = ⌊N/1000⌋`, at most `D = ⌊16 N/1000⌋` differences per old digit set, and
`n' = 3 k 8^k` prime steps in `(N, 4N]` (`many_primes`, in place of the prime number theorem).
`exists_consolidation_params` gives all of them with the arithmetic side conditions, and for every
family of at least `8 k` old digit sets the multiplier and the index maps of
`exists_consolidation_lists`; the chosen steps `step (g j)` are distinct units modulo `q` and
pairwise coprime, which are the hypotheses `hunit`, `hinj` and `hcop` of `Stage.addOptions`.
-/

open Finset

namespace CillerueloQuasiSidon

theorem exists_consolidation_params (k : ℕ) :
    ∃ N₀ : ℕ, ∀ N, N₀ ≤ N → ∃ q R : ℕ, ∃ step : ℕ → ℕ, q.Prime ∧ N ^ 2 / 4 < q ∧
      q ≤ N ^ 2 / 2 ∧ R = N / 1000 ∧ 0 < R ∧ R ≤ q ∧ 4 * R * (16 * N / 1000) ≤ q - 1 ∧
      (∀ j < 3 * k * 8 ^ k, (step j).Prime ∧ N < step j ∧ step j ≤ 4 * N) ∧
      (∀ n, 8 * k ≤ n → ∀ B : ℕ → Finset ℤ,
        (∀ i < n, (diffSet (B i)).card ≤ 16 * N / 1000) →
        ∃ lam : ZMod q, lam ≠ 0 ∧ ∃ f g : ℕ → ℕ, (∀ i < k, f i < n) ∧
          (∀ i < k, ∀ i' < k, f i = f i' → i = i') ∧
          (∀ j < k, g j < 3 * k * 8 ^ k) ∧
          (∀ j < k, (step (g j) : ZMod q) ≠ 0) ∧
          (∀ j < k, ∀ j' < k, (step (g j) : ZMod q) = (step (g j') : ZMod q) → j = j') ∧
          (∀ j < k, ∀ j' < k, j ≠ j' → Nat.Coprime (step (g j)) (step (g j'))) ∧
          ∀ i < k, ∀ j < k, ∀ x < R, ∀ x' < R, ∀ b ∈ B (f i), ∀ b' ∈ B (f i),
            (optDigit q lam (step (g j)) x : ℤ) + b = optDigit q lam (step (g j)) x' + b' →
              x = x' ∧ b = b') := by
  obtain ⟨N₁, hN₁⟩ := many_primes (3 * k * 8 ^ k)
  refine ⟨max N₁ 1000, fun N hN => ?_⟩
  have hN1000 : 1000 ≤ N := le_trans (le_max_right _ _) hN
  obtain ⟨step, hstep, hstepinj⟩ :=
    exists_prime_steps (3 * k * 8 ^ k) N (hN₁ N (le_trans (le_max_left _ _) hN))
  have hsq : 1000 * N ≤ N ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ hN1000
  obtain ⟨q, hq, hq1, hq2⟩ := Nat.exists_prime_lt_and_le_two_mul (N ^ 2 / 4) (by omega)
  have : Fact q.Prime := ⟨hq⟩
  have hstepq : ∀ j < 3 * k * 8 ^ k, step j < q := fun j hj => by
    have := (hstep j hj).2.2
    omega
  have hunit : ∀ j < 3 * k * 8 ^ k, (step j : ZMod q) ≠ 0 := by
    intro j hj h
    rw [ZMod.natCast_eq_zero_iff] at h
    have := Nat.le_of_dvd (hstep j hj).1.pos h
    have := hstepq j hj
    omega
  have hRD : 4 * (N / 1000) * (16 * N / 1000) ≤ q - 1 := by
    have h1 : N / 1000 * 1000 ≤ N := Nat.div_mul_le_self _ _
    have h2 : 16 * N / 1000 * 1000 ≤ 16 * N := Nat.div_mul_le_self _ _
    have h3 : (N / 1000 * 1000) * (16 * N / 1000 * 1000) ≤ N * (16 * N) :=
      Nat.mul_le_mul h1 h2
    have h4 : 1000000 * (4 * (N / 1000) * (16 * N / 1000)) ≤ 64 * N ^ 2 := by
      nlinarith
    omega
  refine ⟨q, N / 1000, step, hq, hq1, by omega, rfl, by omega, by omega, hRD, hstep,
    fun n hn B hB => ?_⟩
  obtain ⟨lam, hlam, f, g, hf, hg, hfinj, hginj, hdec⟩ :=
    exists_consolidation_lists q (N / 1000) (16 * N / 1000) k n (3 * k * 8 ^ k) (by omega) B hB
      step hstepinj hunit hRD hn le_rfl
  refine ⟨lam, hlam, f, g, hf, hfinj, hg, fun j hj => hunit _ (hg j hj), ?_, ?_, hdec⟩
  · intro j hj j' hj' h
    have h1 : step (g j) = step (g j') := by
      have e := (ZMod.natCast_eq_natCast_iff' _ _ q).1 h
      rwa [Nat.mod_eq_of_lt (hstepq _ (hg j hj)), Nat.mod_eq_of_lt (hstepq _ (hg j' hj'))] at e
    exact hginj j hj j' hj' (hstepinj _ (hg j hj) _ (hg j' hj') h1)
  · intro j hj j' hj' hne
    exact (Nat.coprime_primes (hstep _ (hg j hj)).1 (hstep _ (hg j' hj')).1).2
      fun h => hne (hginj j hj j' hj' (hstepinj _ (hg j hj) _ (hg j' hj') h))

/-- **Consolidation of packed triples.** The old digit set of label `i` is the packed triple of an
option (`optDigit q₀ lam₀ (a i)`, `x < ⌊D/1000⌋`) and two lines of slopes `s₂ i`, `s₃ i` over
`𝔽_{p₂}`, `𝔽_{p₃}`, with `L = 2 p₂`, `R = 2 p₃`, `N = D L R`. For `N` large and `n ≥ 8k` old labels,
`exists_consolidation_params` applies with `B i` this triple. -/
theorem exists_consolidation_triples (k : ℕ) :
    ∃ N₀ : ℕ, ∀ (D L R p₂ p₃ q₀ : ℕ) [NeZero q₀] [NeZero p₂] [NeZero p₃], L = 2 * p₂ → R = 2 * p₃ →
      N₀ ≤ D * L * R → ∀ (lam₀ : ZMod q₀) (a : ℕ → ℕ) (s₂ : ℕ → ZMod p₂) (s₃ : ℕ → ZMod p₃)
        (m₁ m₂ : ℤ) (n : ℕ), 8 * k ≤ n →
      ∃ q R' : ℕ, ∃ step : ℕ → ℕ, q.Prime ∧ (D * L * R) ^ 2 / 4 < q ∧ q ≤ (D * L * R) ^ 2 / 2 ∧
        R' = (D * L * R) / 1000 ∧ 0 < R' ∧ R' ≤ q ∧
        (∀ j < 3 * k * 8 ^ k, (step j).Prime ∧ D * L * R < step j ∧ step j ≤ 4 * (D * L * R)) ∧
        ∃ lam : ZMod q, lam ≠ 0 ∧ ∃ f g : ℕ → ℕ, (∀ i < k, f i < n) ∧
          (∀ i < k, ∀ i' < k, f i = f i' → i = i') ∧
          (∀ j < k, g j < 3 * k * 8 ^ k) ∧
          (∀ j < k, (step (g j) : ZMod q) ≠ 0) ∧
          (∀ j < k, ∀ j' < k, (step (g j) : ZMod q) = (step (g j') : ZMod q) → j = j') ∧
          (∀ j < k, ∀ j' < k, j ≠ j' → Nat.Coprime (step (g j)) (step (g j'))) ∧
          ∀ i < k, ∀ j < k, ∀ x < R', ∀ x' < R', ∀ b ∈ packTriple m₁ m₂
              ((range (D / 1000)).image fun x => (optDigit q₀ lam₀ (a (f i)) x : ℤ))
              (lineSet p₂ (s₂ (f i))) (lineSet p₃ (s₃ (f i))),
            ∀ b' ∈ packTriple m₁ m₂
              ((range (D / 1000)).image fun x => (optDigit q₀ lam₀ (a (f i)) x : ℤ))
              (lineSet p₂ (s₂ (f i))) (lineSet p₃ (s₃ (f i))),
            (optDigit q lam (step (g j)) x : ℤ) + b = optDigit q lam (step (g j)) x' + b' →
              x = x' ∧ b = b' := by
  obtain ⟨N₀, hN₀⟩ := exists_consolidation_params k
  refine ⟨N₀, fun D L R p₂ p₃ q₀ _ _ _ hL hR hN lam₀ a s₂ s₃ m₁ m₂ n hn => ?_⟩
  obtain ⟨q, R', step, hq, hq1, hq2, hR', hR'pos, hR'q, -, hstep, hmain⟩ := hN₀ _ hN
  obtain ⟨lam, hlam, f, g, hf, hfinj, hg, hu, hinj, hcop, hdec⟩ := hmain n hn
    (fun i => packTriple m₁ m₂ ((range (D / 1000)).image fun x => (optDigit q₀ lam₀ (a i) x : ℤ))
      (lineSet p₂ (s₂ i)) (lineSet p₃ (s₃ i)))
    (fun i _ => card_triple_diff_le q₀ p₂ p₃ lam₀ (a i) D L R hL hR (s₂ i) (s₃ i) m₁ m₂)
  exact ⟨q, R', step, hq, hq1, hq2, hR', hR'pos, hR'q, hstep, lam, hlam, f, g, hf,
    hfinj, hg, hu, hinj, hcop, hdec⟩

end CillerueloQuasiSidon
