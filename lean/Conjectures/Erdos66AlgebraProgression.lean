module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/AlgebraProgression.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66AlgebraRatios
public import Conjectures.Erdos66PrimeScale

/-!
Section 2. The family, order, bounds and number of bins are all fixed
before the large prime. Only the auxiliary primes need the prescribed
progression. The final specialization uses the same one at both primes.
-/

@[expose] public section

namespace Erdos66.Radicals

open Filter

theorem ratio_coloring_split {I : Type} [Fintype I] {a b : I → ℕ} {q u k : ℕ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (hq : 0 < q) (hu : u.Coprime q)
    (hk : 0 < k)
    (hs : ∀ p : ℕ, ∀ [Fact p.Prime], p ≡ u [MOD q] → ∀ i, SquareMod p (a i * b i)) :
    ∃ L : ℕ, 0 < L ∧ ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime],
      (∀ i, SquareMod p (a i * b i)) → ∃ n : ℕ, ∃ C : ZMod p → Fin n,
        n ^ (k ^ 2) ≤ L * p ∧ RatioBound a b k C := by
  obtain ⟨M, β, c, hβ, hsplit⟩ := family (fun i ↦ a i * b i) (fun i ↦ Nat.mul_pos (ha i) (hb i))
  let w : Coefficients M a b := ⟨β, c, fun i ↦ (hβ i).1, fun i ↦ (hβ i).2⟩
  obtain ⟨H, hH⟩ := w.bounded
  obtain ⟨F, hF⟩ := eventually_atTop.mp (w.regular ha hb)
  obtain ⟨K, _, hK⟩ := ap_auxiliary hq hu (Nat.mul_pos (by decide : 0 < 2) M.radius_pos)
    (pow_pos hk 2)
  obtain ⟨B, hB⟩ := eventually_atTop.mp (hK (max F 3))
  refine ⟨M.factor (k ^ 2) H K + 1, Nat.succ_pos _, ?_⟩
  filter_upwards [eventually_gt_atTop 2, eventually_gt_atTop ((M.C * max B 2) ^ M.D)]
    with p hp hsize
  intro _ hsplitp
  obtain ⟨N, hN, hps, hpl⟩ := M.width (max B 2) (le_max_right _ _) hsize
  obtain ⟨l, hprime, hlmod, hl, hls, hlK⟩ := hB N ((le_max_left _ _).trans hN)
  let : Fact l.Prime := ⟨hprime⟩
  have hl' : 2 < l := (le_max_right F 3).trans hl
  have hpSplit := hsplit p hp hsplitp
  have hlSplit := hsplit l hl' (hs l hlmod)
  obtain ⟨ev, _⟩ := hpSplit
  obtain ⟨j⟩ := M.ne
  rw [mul_assoc] at hls
  obtain ⟨C, hc⟩ := Model.controlled_coloring (ev j) hp hps hpl
    ((le_max_right _ _).trans hN) hl' hls hlK hlSplit H
  refine ⟨_, C, ?_, w.ratio_bound hH (hF l ((le_max_left _ _).trans hl)) hc⟩
  exact (Model.count_le hps hlK H).trans (Nat.mul_le_mul_right _ (Nat.le_succ _))

theorem ratio_coloring {I : Type} [Fintype I] {a b : I → ℕ} {q u k : ℕ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (hq : 0 < q) (hu : u.Coprime q)
    (hk : 0 < k)
    (hs : ∀ p : ℕ, ∀ [Fact p.Prime], p ≡ u [MOD q] → ∀ i, SquareMod p (a i * b i)) :
    ∃ L : ℕ, 0 < L ∧ ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], p ≡ u [MOD q] →
      ∃ n : ℕ, ∃ C : ZMod p → Fin n, n ^ (k ^ 2) ≤ L * p ∧ RatioBound a b k C := by
  obtain ⟨L, hL, h⟩ := ratio_coloring_split ha hb hq hu hk hs
  refine ⟨L, hL, ?_⟩
  filter_upwards [h] with p hp
  exact fun hmod ↦ hp (hs p hmod)

end Erdos66.Radicals
