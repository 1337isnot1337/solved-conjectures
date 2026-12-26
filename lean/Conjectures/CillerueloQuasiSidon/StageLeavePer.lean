import Conjectures.CillerueloQuasiSidon.StageRedig
import Conjectures.CillerueloQuasiSidon.StageSamePathOpt
import Mathlib.Tactic

/-!
# The last stage of a generation with digits periodic in the label

`LeaveLayoutPer`: the layout `LeaveLayoutOpt` in which the label `j` carries the digits of the type
`F j`: the line of slope `m0 + F j` over `𝔽_p` in position `0`, the line of direction `cu + F j` of
the retired plane over `𝔽_Q` in position `1`, the option of step `Al (F j)` in position `2`. The
label points and the active plane stay those of the label `j`. Such a stage is obtained from a
`LeaveLayoutOpt` stage with `nT` labels of pairwise decodable digits by `Stage.reDig`
(`LeaveLayoutOpt.exists_per`). The consolidation of the three lowest positions needs this:
the packed triple of the label `j` lies in a set `B (f (j % k))` which depends on the class of `j`
only (`ConsolidationNumerics.exists_consolidation_opt`).
-/

open Finset

namespace CillerueloQuasiSidon

/-- The layout of the last stage of a generation, periodic in the label through the type map
`F`. -/
structure LeaveLayoutPer (p P M : ℕ) (d : ℕ → ℤ × ℤ) (m0 cu Q L : ℕ) (dQ : ℕ → ℤ × ℤ)
    [Fact Q.Prime] (q Rd : ℕ) (lam : ZMod q) (R' : ℕ) (Al : ℕ → ℕ) (F : ℕ → ℕ) (u : Stage) :
    Prop where
  hP : u.P = P
  hM : u.M = M
  hT : u.T = 6
  hS : u.S = 1
  hU : u.U₂ = 16 * p ^ 2 * P ^ 2 * (4 * Q ^ 2) * (4 * L ^ 2) * Rd
  hrad : u.rad = optSwapRad p P Q L Rd
  hdir : ∀ j, u.dir j = dirZ u.P d (cu + j)
  hlab : ∀ j, u.labDig j = ptPack L (labelPt (((cu + j : ℕ)) : ZMod L))
  hjL : u.jL = 4
  hjA : u.jA = 3
  hjS : u.jS = 5
  hb0 : u.b 0 = p
  hb3 : u.b 1 = Q
  hbD : u.b 2 = R'
  hb : ∀ k, k ≠ 0 → k ≠ 1 → k ≠ 2 → u.b k = 1
  hdg0 : ∀ j x, u.dg 0 j x = Stage.lineDigit p (m0 + F j) x
  hdg3 : ∀ j y, u.dg 1 j y = Stage.planeDigit Q dQ (cu + F j) y
  hdgD : ∀ j x, u.dg 2 j x = optDigit q lam (Al (F j)) x
  hρ : u.ρ = stageDelta / (2 * M * 2 ^ u.W)
  hRd : 2 * q ≤ Rd

/-- The digits of two different types of a `LeaveLayoutOpt` stage can be decoded from their sum. -/
theorem LeaveLayoutOpt.decPair {p P M Q L m0 cu nT Nd q Rd R' : ℕ} {d dQ : ℕ → ℤ × ℤ}
    [Fact p.Prime] [Fact Q.Prime] [Fact q.Prime] {lam : ZMod q} (hlam : lam ≠ 0)
    {A : ℕ → ℕ} {u : Stage} (hu : LeaveLayoutOpt p P M d m0 cu Q L dQ q Rd lam nT R' A u)
    (hdetQ : ∀ i < Nd, ∀ j < Nd, i ≠ j → det2 (dirZ Q dQ i) (dirZ Q dQ j) ≠ 0)
    (hmp : m0 + nT ≤ p) (hcu : cu + nT ≤ Nd) (hA : OptSteps q R' nT A)
    {a b : ℕ} (ha : a < nT) (hb : b < nT) (hab : a ≠ b) : u.DecPair a b := by
  intro k hk h1 h2 h3 c₁ hc₁ c₂ hc₂ c₁' hc₁' c₂' hc₂' h
  rw [hu.hjL] at h1
  rw [hu.hjA] at h2
  rw [hu.hjS] at h3
  rw [hu.hT] at hk
  have hk3 : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hk3 with rfl | rfl | rfl
  · rw [hu.hb0] at hc₁ hc₂ hc₁' hc₂'
    simp only [hu.hdg0] at h ⊢
    have := Stage.lineDigit_add_decode (L := p) (i := m0 + a) (j := m0 + b) (by omega) (by omega)
      (by omega) hc₁ hc₂ hc₁' hc₂' h
    rw [this.1, this.2]
    exact ⟨rfl, rfl⟩
  · rw [hu.hb3] at hc₁ hc₂ hc₁' hc₂'
    simp only [hu.hdg3] at h ⊢
    have := Stage.planeDigit_add_decode (p := Nd) (hdet := hdetQ) (i := cu + a) (j := cu + b)
      (by omega) (by omega) (by omega) hc₁ hc₂ hc₁' hc₂' h
    rw [this.1, this.2]
    exact ⟨rfl, rfl⟩
  · rw [hu.hbD] at hc₁ hc₂ hc₁' hc₂'
    simp only [hu.hdgD, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h ⊢
    have := option_pair_decode_coprime q hlam (hA.hco a ha b hb hab) (hA.hAR a ha) (hA.hAR b hb)
      (hA.hAq a ha b hb) hc₁ hc₁' hc₂ hc₂' h
    rw [this.1, this.2]
    exact ⟨rfl, rfl⟩

/-- **The last stage with periodic digits** from a `LeaveLayoutOpt` stage with `nT` types. -/
theorem LeaveLayoutOpt.exists_per {p P M Q L m0 cu nT Nd q Rd R' : ℕ} {d dQ : ℕ → ℤ × ℤ}
    [Fact p.Prime] [Fact Q.Prime] [Fact q.Prime] {lam : ZMod q} (hlam : lam ≠ 0)
    {A : ℕ → ℕ} {u : Stage} (hu : LeaveLayoutOpt p P M d m0 cu Q L dQ q Rd lam nT R' A u)
    (hdetQ : ∀ i < Nd, ∀ j < Nd, i ≠ j → det2 (dirZ Q dQ i) (dirZ Q dQ j) ≠ 0)
    (hmp : m0 + nT ≤ p) (hcu : cu + nT ≤ Nd) (hA : OptSteps q R' nT A) (hnT : nT ≤ u.n)
    (F : ℕ → ℕ) (hFT : ∀ j, F j < nT) (ex : ℝ) (hex : 0 ≤ ex)
    (hfib : ∀ i < u.n, (Nat.card {j : ℕ // j < u.n ∧ F j = F i} : ℝ) ≤ (u.η + ex) * u.n) :
    ∃ v : Stage, LeaveLayoutPer p P M d m0 cu Q L dQ q Rd lam R' A F v ∧ v.h = u.h ∧
      v.W = u.W ∧ v.n = u.n ∧ v.Z = u.Z ∧ v.ε = u.ε ∧ v.X0 = u.X0 ∧ v.step = u.step ∧
      v.shift = u.shift ∧ v.Cv = u.Cv ∧ v.Aq = u.Aq ∧ v.frac = u.frac + ex ∧
      (∀ c' c₁ n₁ n S τ ordOf, OffTo d c' c₁ n₁ n S τ ordOf u → OffTo d c' c₁ n₁ n S τ ordOf v) ∧
      (∀ c₂ n₂ n S, OffFrom d c₂ n₂ n S u → OffFrom d c₂ n₂ n S v) := by
  have hk3 : ∀ k < u.T, k ≠ u.jL → k ≠ u.jA → k ≠ u.jS → k < 3 := by
    intro k hk h1 h2 h3
    rw [hu.hT] at hk
    rw [hu.hjL] at h1
    rw [hu.hjA] at h2
    rw [hu.hjS] at h3
    omega
  have hFn : ∀ i < u.n, F i < u.n := fun i _ => lt_of_lt_of_le (hFT i) hnT
  have hdec : ∀ i < u.n, ∀ j < u.n, F i ≠ F j → u.DecPair (F i) (F j) := fun i _ j _ hne =>
    hu.decPair hlam hdetQ hmp hcu hA (hFT i) (hFT j) hne
  have hη : 0 ≤ u.η + ex := add_nonneg u.hη hex
  refine ⟨u.reDig F (u.η + ex) hη hFn hk3 hdec hfib, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, ?_, fun _ _ _ _ _ _ _ h => h, fun _ _ _ _ h => h⟩
  · refine ⟨hu.hP, hu.hM, hu.hT, hu.hS, hu.hU, hu.hrad, hu.hdir, hu.hlab, hu.hjL, hu.hjA, hu.hjS,
      hu.hb0, hu.hb3, hu.hbD, hu.hb, ?_, ?_, ?_, hu.hρ, hu.hRd⟩
    · intro j x
      show (if 0 < 3 then u.dg 0 (F j) x else u.dg 0 j x) = _
      simp only [show (0 : ℕ) < 3 by norm_num, ite_true]
      exact hu.hdg0 _ x
    · intro j x
      show (if 1 < 3 then u.dg 1 (F j) x else u.dg 1 j x) = _
      simp only [show (1 : ℕ) < 3 by norm_num, ite_true]
      exact hu.hdg3 _ x
    · intro j x
      show (if 2 < 3 then u.dg 2 (F j) x else u.dg 2 j x) = _
      simp only [show (2 : ℕ) < 3 by norm_num, ite_true]
      rw [hu.hdgD, Nat.mod_eq_of_lt (hFT j)]
  · unfold Stage.frac
    show (1 : ℝ) / u.n + (if u.S = 1 then (0 : ℝ) else 1 / u.S) + (u.η + ex) + 2 * u.ε = _
    ring

end CillerueloQuasiSidon
