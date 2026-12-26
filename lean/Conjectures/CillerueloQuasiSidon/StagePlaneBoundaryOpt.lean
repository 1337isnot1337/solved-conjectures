import Conjectures.CillerueloQuasiSidon.StageSwitchOpt
import Conjectures.CillerueloQuasiSidon.StagePlaneBoundaryData
import Mathlib.Tactic

/-!
# The boundary of a change of plane, with an options position `2`

`Stage.crs_inj_change_opt` is `crs_inj_change` with the radix `Rd` and the decoded digit at
position `2` of `Stage.crs_inj_switch_opt`.
-/

open Finset

namespace CillerueloQuasiSidon

/-- The lower radices at a change of plane with an options position `2` of radix `Rd`. -/
def switchRadOpt (p P P' Rd : ℕ) : ℕ → ℕ := fun k =>
  if k = 2 then Rd else if k = 4 then 1 else switchRad p P P' k

/-- **The boundary of a change of plane** from the facts about the two stages: `s` is active in the
plane `𝔽_P^2` at position `1`, `t` in `𝔽_{P'}^2` at position `3`. -/
lemma crs_inj_change_opt (s t : Stage) {p P P' n D h W Y U Rd : ℕ} [Fact p.Prime] [Fact P.Prime]
    [Fact P'.Prime] (hp3 : 3 ≤ p) (d d' : ℕ → ℤ × ℤ)
    (hdet : ∀ i < p, ∀ j < p, i ≠ j → det2 (dirZ P d i) (dirZ P d j) ≠ 0)
    (hdet' : ∀ i < p, ∀ j < p, i ≠ j → det2 (dirZ P' d' i) (dirZ P' d' j) ≠ 0)
    (c0 : 0 + n ≤ p) (c1 : n + n ≤ p)
    (dj : Disjoint (Set.Ico 0 (0 + n)) (Set.Ico n (n + n)))
    (sB : s.Mk → ℕ) (dO : s.Mk → ℕ) (dN : t.Mk → ℕ)
    (hsB : SwitchOldOpt p P' d d' 0 (switchRadOpt p P P' Rd) s sB dO)
    (hexA : ∃ sA : t.Mk → ℕ, SwitchNewOpt p P d d' n (switchRadOpt p P P' Rd) t sA dN)
    (hdecD : ∀ (μ μ' : s.Mk) (ν ν' : t.Mk), Stage.Crs s t μ ν → Stage.Crs s t μ' ν' →
      μ.1.1 = μ'.1.1 → ν.1.1 = ν'.1.1 → dO μ + dN ν = dO μ' + dN ν' →
      dO μ = dO μ' ∧ dN ν = dN ν')
    (sP : s.P = P) (tP : t.P = P') (hUdef : U = 16 * p ^ 2 * P ^ 2 * (4 * P' ^ 2) * Rd)
    (hDD : 64 * U ≤ D * D) (sU : s.U₂ = U) (tU : t.U₂ = U) (sn : s.n = n)
    (tn : t.n = n) (sh : s.h = h) (th : t.h = h + W) (sW : s.W = W) (sX : s.X0 = 2 ^ h / D)
    (tX : t.X0 = 2 ^ (h + W) / D) (sAq : s.Aq = 4 ^ h / U + 1) (sstep : s.step = stepFun n Y)
    (tstep : t.step = stepFun n (2 ^ (h + W) / D))
    (sstepP : ∀ i < n, (stepFun n Y i).Prime ∧ Y < stepFun n Y i ∧ stepFun n Y i ≤ 4 * Y)
    (vstepP : ∀ i < n, (stepFun n (2 ^ (h + W) / D) i).Prime ∧
      2 ^ (h + W) / D < stepFun n (2 ^ (h + W) / D) i ∧
      stepFun n (2 ^ (h + W) / D) i ≤ 4 * (2 ^ (h + W) / D))
    (sh1 sh2 : ℕ → ℕ → ℕ) (sshift : s.shift = sh1) (tshift : ∀ j < n, t.shift j = sh2 j)
    (hXY : 2 ^ h / D ≤ Y) (hgapY : 4 * Y < 2 ^ (h + W) / D)
    (b3 : 4 * (2 ^ h / D) < 2 ^ (h + W) / D)
    (m1 : ℕ) (wE1 iE1 lE1 : ℕ → ℕ) (τ1 : ℕ → ℕ → ℕ → ℝ)
    (hsh1 : ∀ i < n, ∀ w, sh1 i w ≤ (2 ^ h / D) ^ 2)
    (hsh2 : ∀ i < n, ∀ w, sh2 i w ≤ (2 ^ (h + W) / D) ^ 2)
    (hlev1 : ∀ k < m1, (W + 1) / 2 ≤ lE1 k ∧ lE1 k < W ∧ IsLevel (lE1 k) (wE1 k))
    (hidx1 : ∀ k < m1, iE1 k < 2 ^ h / D)
    (hdist1 : ∀ k < m1, ∀ k' < m1, wE1 k = wE1 k' → iE1 k = iE1 k' → k = k')
    (hcomp1 : ∀ l, (W + 1) / 2 ≤ l → l < W → ∀ w, IsLevel l w → ∀ x < 2 ^ h / D,
      ∃ k < m1, wE1 k = w ∧ iE1 k = x)
    (hτr1 : ∀ i < n, ∀ j < n, ∀ k < m1, 1 / 4 ≤ τ1 i j k ∧ τ1 i j k ≤ 1 / 2)
    (hτsep1 : ∀ i < n, ∀ j < n, ∀ k < m1, ∀ k' < m1, k ≠ k' →
      (∃ u ∈ ({0} : Finset ℤ), ∃ u' ∈ ({0} : Finset ℤ),
        obs (1 * stepFun n (2 ^ (h + W) / D) j) (stepFun n Y i)
          (fun w => (((4 ^ h / U + 1) * w : ℕ) : ℤ)) (sh1 i) (wE1 k) (iE1 k) u =
        obs (1 * stepFun n (2 ^ (h + W) / D) j) (stepFun n Y i)
          (fun w => (((4 ^ h / U + 1) * w : ℕ) : ℤ)) (sh1 i) (wE1 k') (iE1 k') u') →
      1 / 10 ^ 8 * (1 / 2 : ℝ) ^ min (lE1 k) (lE1 k') < |τ1 i j k - τ1 i j k'|)
    (hoff : ∀ i < n, ∀ j < n, ∀ k < m1, ∀ (z : Fin s.Z),
      Near (((crd (s.dir i) (dirZ s.P d (n + j)) (s.off i 0 (wE1 k) (iE1 k) z)).1.val : ℝ) / s.P -
        (((z.val : ℕ) : ℝ) + τ1 i j k) / s.M) s.ρ)
    (hofft : ∀ j < n, ∀ i < n, ∀ w x (z : Fin t.Z),
      Near (((crd (dirZ t.P d' i) (t.dir j) (t.off j 0 w x z)).2.val : ℝ) / t.P -
        ((z.val : ℕ) : ℝ) / t.M) t.ρ)
    (μ μ' : s.Mk) (ν ν' : t.Mk) (hc : Stage.Crs s t μ ν) (hc' : Stage.Crs s t μ' ν')
    (hsum : s.val μ + t.val ν = s.val μ' + t.val ν') : μ = μ' ∧ ν = ν' := by
  classical
  set X := 2 ^ h / D with hXdef
  have : Fact s.P.Prime := ⟨s.hP⟩
  have : Fact t.P.Prime := ⟨t.hP⟩
  obtain ⟨sA, hsA'⟩ := hexA
  have trO : ∀ (q : ℕ) [Fact q.Prime], q = P' →
      SwitchOldOpt p P' d d' 0 (switchRadOpt p P P' Rd) s sB dO →
      SwitchOldOpt p q d d' 0 (switchRadOpt p P P' Rd) s sB dO := by
    intro q _ e h
    subst e
    exact h
  have trN : ∀ (q : ℕ) [Fact q.Prime], q = P →
      SwitchNewOpt p P d d' n (switchRadOpt p P P' Rd) t sA dN →
      SwitchNewOpt p q d d' n (switchRadOpt p P P' Rd) t sA dN := by
    intro q _ e h
    subst e
    exact h
  have hdetq : ∀ (q : ℕ) [Fact q.Prime], q = P → ∀ i < p, ∀ j < p, i ≠ j →
      det2 (dirZ q d i) (dirZ q d j) ≠ 0 := by
    intro q _ e
    subst e
    exact hdet
  have hdetq' : ∀ (q : ℕ) [Fact q.Prime], q = P' → ∀ i < p, ∀ j < p, i ≠ j →
      det2 (dirZ q d' i) (dirZ q d' j) ≠ 0 := by
    intro q _ e
    subst e
    exact hdet'
  refine Stage.crs_inj_switch_opt s t p 0 n hp3 d d' (switchRadOpt p P P' Rd) sB sA dO dN (trO _ tP hsB)
    (trN _ sP hsA') hdecD (by simp [switchRadOpt, switchRad]) (by rw [sP]; simp [switchRadOpt, switchRad])
    (by rw [tP]; simp [switchRadOpt, switchRad])
    (by simp [switchRadOpt])
    (by
      rw [sU]
      simp only [Finset.prod_range_succ, Finset.prod_range_zero]
      show U = 1 * switchRadOpt p P P' Rd 0 * switchRadOpt p P P' Rd 1 * switchRadOpt p P P' Rd 2 *
        switchRadOpt p P P' Rd 3 * switchRadOpt p P P' Rd 4
      rw [hUdef]; simp [switchRadOpt, switchRad]; ring)
    (tU.trans sU.symm) (tn.trans sn.symm) (by rw [sn]; exact c0) (by rw [sn]; exact c1)
    (by rw [sn]; exact dj) (hdetq _ sP) (hdetq' _ tP) ?_ ?_ ?_ ?_
    m1 wE1 iE1 lE1 τ1 (by rw [sW]; exact hlev1) (by rw [sX]; exact hidx1) hdist1
    (by rw [sW, sX]; exact hcomp1) (by rw [sn]; exact hτr1) ?_ ?_ ?_ hc hc' hsum
  · rw [sn, tstep]
    exact fun j hj => (vstepP j hj).1.pos
  · rw [sn, tstep, sstep]
    intro i hi j hj
    rw [ZMod.isUnit_iff_coprime]
    have q1 := sstepP i hi
    have q2 := vstepP j hj
    have q3 : 4 * Y < 2 ^ (h + W) / D := hgapY
    refine Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd q2.1).2 fun hdvd => ?_)
    have := Nat.le_of_dvd q1.1.pos hdvd
    omega
  · rw [sn, tstep, sX]
    intro j hj
    have q2 := vstepP j hj
    have q3 : 4 * (2 ^ h / D) < 2 ^ (h + W) / D := b3
    omega
  · intro μ ν a b ha hμ hb hν
    have q := s.mem_marks.1 hμ
    have q' := t.mem_marks.1 hν
    have hi : μ.1.1 < n := sn ▸ q.1
    have hj : ν.1.1 < n := tn ▸ q'.1
    have hx : μ.2.2.1 < X := by
      have : μ.2.2.1 < s.X0 := q.2.2.2.1
      rwa [sX] at this
    have hy : ν.2.2.1 < 2 ^ (h + W) / D := by
      have : ν.2.2.1 < t.X0 := q'.2.2.2.1
      rwa [tX] at this
    have q3 : 4 * Y < 2 ^ (h + W) / D := hgapY
    have hAq1 : U * s.Aq ≤ 2 * 4 ^ h := by
      have := s.hAq_le
      rwa [sU, sh] at this
    have hAq2 : 4 ^ (h + W) ≤ U * t.Aq := by
      have := t.hAq_ge
      rwa [tU, th] at this
    have etsh : t.shift ν.1.1 = sh2 ν.1.1 := tshift _ hj
    rw [sstep, tstep, sshift, etsh]
    have key := below_arith U s.Aq t.Aq D h W Y (2 ^ (h + W) / D) a μ.2.1
      (stepFun n Y μ.1.1) μ.2.2.1 (sh1 μ.1.1 μ.2.1)
      (stepFun n (2 ^ (h + W) / D) ν.1.1) ν.2.2.1 (sh2 ν.1.1 ν.2.1)
      hDD
      hAq1 hAq2 (Nat.div_mul_le_self _ _) (by omega) (sW ▸ ha) q.2.2.1.2 (sstepP _ hi).2.2 (lt_of_lt_of_le hx hXY)
      (le_trans (hsh1 _ hi _) (by rw [sq]; exact Nat.mul_le_mul hXY hXY)) (vstepP _ hj).2.2 hy
      (by rw [← sq]; exact hsh2 _ hj _)
    rw [add_zero, one_mul, one_mul] at key
    exact key
  · rw [sn, tstep, sstep]
    intro i hi j hj k hk k' hk' hne hobs
    rw [sshift, sAq] at hobs
    refine hτsep1 i hi j hj k hk k' hk' hne ?_
    rw [one_mul]
    exact hobs
  · rw [sn]
    intro i hi j hj k hk z
    exact hoff i hi j hj k hk z
  · rw [sn, tn]
    intro j hj i hi w x z
    rw [Nat.zero_add]
    exact hofft j hj i hi w x z

end CillerueloQuasiSidon
