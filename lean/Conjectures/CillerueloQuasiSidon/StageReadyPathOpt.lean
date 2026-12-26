import Conjectures.CillerueloQuasiSidon.StageTargetOpt
import Conjectures.CillerueloQuasiSidon.StagePlaneChangeOpt
import Conjectures.CillerueloQuasiSidon.StageSchedule
import Mathlib.Tactic

/-!
# Waiting from a ready stage with an options position `2`

`ReadyStageOpt.exists_path` is `ReadyStage.exists_path`: from a ready stage at a large level, a path
of any positive number `N` of unchanged stages leads to a ready stage. The stage number `i` of the
path uses the option steps `B i`, consecutively disjoint and pairwise coprime (`OptStepsPair`).
-/

open Finset

namespace CillerueloQuasiSidon

/-- **Waiting from a given stage with an options position.** -/
theorem ReadyStageOpt.exists_path {p a P M Z : ℕ} {d : ℕ → ℤ × ℤ} [Fact p.Prime] [Fact P.Prime]
    {W : ℕ} {ε : ℝ} {n j q Rd R k : ℕ} [Fact q.Prime] {lam : ZMod q} (e : ℕ)
    (hlam : lam ≠ 0) (hk : 0 < k) (hRq : R ≤ q) (hap : 46 * p ≤ a * n) (hRd16 : Rd ≤ 512 * R ^ 2)
    (hn2 : 2 ≤ n) (hp3 : 3 ≤ p) (h3n : 3 * n ≤ p)
    (hdet : ∀ i < p, ∀ j < p, i ≠ j → det2 (dirZ P d i) (dirZ P d j) ≠ 0)
    (hW : 1 ≤ W) (heW : e ≤ W)
    (he : 1 / (n : ℝ) + 2 * ε + ((n / k + 1 : ℕ) : ℝ) / n ≤ 1 / (e + 1))
    (B : ℕ → ℕ → ℕ) (N H : ℕ) (oB : ∀ i ≤ N, OptSteps q R k (B i))
    (oBp : ∀ i < N, OptStepsPair q R k (B i) (B (i + 1)))
    (hex : ∀ i ≤ N, ∀ h, H ≤ h → ∀ s, ∃ b u : Stage, u.h = h ∧
      ReadyStageOpt p a P M Z d W ε n s q Rd R k lam (B i) b u)
    {bs s : Stage} (hs : ReadyStageOpt p a P M Z d W ε n j q Rd R k lam (B 0) bs s) (hH : H ≤ s.h)
    (hN : 0 < N) :
    ∃ bt t : Stage, ReadyStageOpt p a P M Z d W ε n (j + N) q Rd R k lam (B N) bt t ∧
      t.h = s.h + N * W ∧ Stage.Path (64 * (a : ℝ)) e s t := by
  classical
  have one : ∀ i < N, ∀ (j' : ℕ) (bs' s' : Stage),
      ReadyStageOpt p a P M Z d W ε n j' q Rd R k lam (B i) bs' s' → H ≤ s'.h →
      ∃ bt t : Stage, ReadyStageOpt p a P M Z d W ε n (j' + 1) q Rd R k lam (B (i + 1)) bt t ∧
        t.h = s'.h + W ∧ Stage.Link (64 * (a : ℝ)) e s' t := by
    intro i hi j' bs' s' hs' hH'
    obtain ⟨bt, t, hh, ht⟩ := hex (i + 1) (by omega) (s'.h + W) (by omega) (j' + 1)
    refine ⟨bt, t, ht, hh, Stage.step_of_crs e (by rw [hh, hs'.hW])
      (fun k _ => by rw [hs'.toCoreClassOpt.rad_opt, ht.toCoreClassOpt.rad_opt])
      fun μ μ' ν ν' hc hc' hsum => hs'.crs_inj hlam hk (B i) (B (i + 1))
        (oB i hi.le).hAc (oB (i + 1) hi).hAc hRq (oBp i hi).hco (oB i hi.le).hAR (oB (i + 1) hi).hAR
        (oBp i hi).hAq hap hRd16 hn2 hp3 h3n hdet ht.toCoreClassOpt hh hc hc' hsum, ?_⟩
    refine ⟨?_, by rw [ht.hW]; omega, by rw [ht.hW]; omega, ?_⟩
    · rw [ht.hCv]; push_cast; linarith
    · rw [ht.hfrac]; exact he
  have key : ∀ i, 1 ≤ i → i ≤ N → ∃ bt t : Stage,
      ReadyStageOpt p a P M Z d W ε n (j + i) q Rd R k lam (B i) bt t ∧
        t.h = s.h + i * W ∧ Stage.Path (64 * (a : ℝ)) e s t := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base =>
      intro hiN
      obtain ⟨bt, t, ht, hh, hl⟩ := one 0 (by omega) j bs s hs hH
      exact ⟨bt, t, ht, by rw [hh]; ring, .single hl⟩
    | succ i hi ih =>
      intro hiN
      obtain ⟨bt, t, ht, hh, hp⟩ := ih (by omega)
      obtain ⟨bt', t', ht', hh', hl⟩ := one i (by omega) (j + i) bt t ht (by omega)
      exact ⟨bt', t', ht', by rw [hh', hh]; ring, hp.tail hl⟩
  exact key N hN le_rfl


end CillerueloQuasiSidon
