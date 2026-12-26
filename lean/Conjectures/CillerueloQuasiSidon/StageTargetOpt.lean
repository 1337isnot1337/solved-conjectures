import Conjectures.CillerueloQuasiSidon.StageReadyOptInj
import Conjectures.CillerueloQuasiSidon.StagePlaneInsertionOpt
import Mathlib.Tactic

/-!
# The boundary into the older stage of an insertion, with options

`CoreClassOpt.crs_inj_target` is `ClassStage.crs_inj_target` for stages with an options position
`2`: the older stage `s` (a `CoreClassOpt` stage of class `j` with `j % 3 = 1`) has its data for the
steps of `r`, and `r` is an `InsertionTargetOpt` whose steps are not divisible by the steps of `s`
and whose option steps `Ab` are coprime to those of `s`.
-/

open Finset

namespace CillerueloQuasiSidon

theorem CoreClassOpt.crs_inj_target {p a P M Z : ℕ} {d : ℕ → ℤ × ℤ} [Fact p.Prime] [Fact P.Prime]
    {W : ℕ} {ε : ℝ} {n j q Rd R k : ℕ} [Fact q.Prime] {lam : ZMod q}
    (hlam : lam ≠ 0) (hk : 0 < k) (Aa Ab : ℕ → ℕ)
    (hAc : ∀ r < k, 0 < Aa r ∧ Aa r < q) (hAc' : ∀ r < k, 0 < Ab r ∧ Ab r < q) (hRq : R ≤ q)
    (hAco : ∀ r < k, ∀ r' < k, Nat.Coprime (Aa r) (Ab r'))
    (hAaR : ∀ r < k, R ≤ Aa r) (hAbR : ∀ r < k, R ≤ Ab r)
    (hAq : ∀ r < k, ∀ r' < k, (Aa r + Ab r') * R < q)
    (hap : 46 * p ≤ a * n) (hRd16 : Rd ≤ 512 * R ^ 2)
    (hp3 : 3 ≤ p) (h3n : 3 * n ≤ p) (hj : j % 3 = 1)
    (hdet : ∀ i < p, ∀ j < p, i ≠ j → det2 (dirZ P d i) (dirZ P d j) ≠ 0)
    {bs s r : Stage} (hs : CoreClassOpt p a P M Z d W ε n j q Rd R k lam Aa bs s)
    (ho : OlderData d W n j r.step s)
    (hr : InsertionTargetOpt p a P M Z d n q Rd R k lam Ab s.step r) (hrW : r.W = W)
    (hrn : r.n = n) (hh : r.h = s.h + W) (hgap : 4 * s.X0 < r.X0)
    {μ μ' : s.Mk} {ν ν' : r.Mk} (hc : Stage.Crs s r μ ν) (hc' : Stage.Crs s r μ' ν')
    (hsum : s.val μ + r.val ν = s.val μ' + r.val ν') : μ = μ' ∧ ν = ν' := by
  classical
  obtain ⟨m, wordE, idxE, levE, τ, hlev, hidx, hdist, hcomp, hτr, hτsep, off1⟩ := ho
  obtain ⟨shs, hos⟩ := hs.opt
  have hRd := hos.hRd
  obtain ⟨sb, u, shu, hcore, hopt, hrest⟩ := hr.base
  obtain ⟨st, shf, e1, e2, e3, rfl⟩ := hrest
  have eW : s.W = W := hs.hW
  have en : s.n = n := hs.hn
  have hcl : cls n j = n := by unfold cls; rw [hj, one_mul]
  have hcl1 : cls n (j + 1) = 2 * n := by
    unfold cls; rw [show (j + 1) % 3 = 2 by omega]
  have hsP : s.P = P := hos.hP.trans hs.lay.hP
  have hsM : s.M = M := hos.hM.trans hs.lay.hM
  have huP : u.P = P := hopt.hP.trans hcore.hP
  have huM : u.M = M := hopt.hM.trans hcore.hM
  have hdet' : ∀ (r : ℕ) [Fact r.Prime], r = P → ∀ i < p, ∀ j < p, i ≠ j →
      det2 (dirZ r d i) (dirZ r d j) ≠ 0 := by
    intro r _ e
    subst e
    exact hdet
  have hAc'' := hAc'
  have hUs : s.U₂ = 16 * p ^ 2 * P ^ 2 * Rd := by rw [hos.hU₂, hs.lay.hU]
  have hUu : u.U₂ = 16 * p ^ 2 * P ^ 2 * Rd := by rw [hopt.hU₂, hcore.hU]
  have hUsP : s.U₂ = ∏ k ∈ range 4, optRad p s.P Rd k := by
    rw [prod_optRad, hsP, hUs]
  have hold0 : OlderStage p s.P s.M d n (optRad p s.P Rd) 4 s (s.optOth q lam Aa k) := by
    have := OlderStage.optify_core hs.lay hos hlam hk hAc hRq
    rwa [hcl] at this
  have hyoung0 := (OlderStage.optify_core hcore hopt hlam hk hAc' hRq).restep st shf e1 e2 e3
  have hyoung1 : OlderStage p s.P s.M d (2 * n) (optRad p s.P Rd) 4 (u.restep st shf e1 e2 e3)
      (u.optOth q lam Ab k) :=
    hyoung0.congr_PM (huP.trans hsP.symm) (huM.trans hsM.symm) (by rw [huP, hsP])
  have hUr : (u.restep st shf e1 e2 e3).U₂ = s.U₂ := by
    show u.U₂ = s.U₂
    rw [hUu, hUs]
  have hyoung := hyoung1.toYounger hUsP hUr
  have h2s : 2 < s.T := by rw [hos.hT, hs.lay.hT]; omega
  have h2u : 2 < u.T := by rw [hopt.hT, hcore.hT]; omega
  have hdz : ∀ x ∈ diffSet (diffSet ({0} : Finset ℤ)), x = 0 := by
    intro x hx
    rw [diffSet_singleton_zero, diffSet_singleton_zero] at hx
    simpa using hx
  have hrX : (u.restep st shf e1 e2 e3).X0 = 2 ^ (s.h + W) / (32 * a * n * P * R) := by
    rw [hr.hX, hh]
  have hrpos : ∀ l < n, 0 < (u.restep st shf e1 e2 e3).step l := fun l hl => by
    have := (hr.hstep l hl).1
    omega
  have hDpos : 0 < 32 * a * n * P * R := by
    have := (Fact.out : P.Prime).pos
    have : 0 < a := opt_a_pos (Fact.out : p.Prime).pos hap
    have : 0 < R := by
      rcases Nat.eq_zero_or_pos R with e | e
      · exfalso
        have hq := (Fact.out : q.Prime).pos
        rw [e] at hRd16
        simp at hRd16
        omega
      · exact e
    have : 0 < n := by
      rcases Nat.eq_zero_or_pos n with e | e
      · rw [e] at hap; omega
      · exact e
    positivity
  have hdec : ∀ (μ μ' : s.Mk) (ν ν' : (u.restep st shf e1 e2 e3).Mk), s.Valid μ → s.Valid μ' →
      (u.restep st shf e1 e2 e3).Valid ν → (u.restep st shf e1 e2 e3).Valid ν' →
      μ.1.1 = μ'.1.1 → ν.1.1 = ν'.1.1 →
      (∀ kk, 2 ≤ kk → kk < 4 → s.optOth q lam Aa k μ kk + u.optOth q lam Ab k ν kk =
        s.optOth q lam Aa k μ' kk + u.optOth q lam Ab k ν' kk) →
      ∀ kk, 2 ≤ kk → kk < 4 → s.optOth q lam Aa k μ kk = s.optOth q lam Aa k μ' kk ∧
        u.optOth q lam Ab k ν kk = u.optOth q lam Ab k ν' kk :=
    fun μ μ' ν ν' hμ hμ' hν hν' e1' e2' hsum' =>
      Stage.optCore_hdec hos hopt h2s h2u hlam hk hAco hAaR hAbR hAq μ μ' ν ν' hμ hμ' hν hν'
        e1' e2' hsum'
  have : Fact s.P.Prime := ⟨by rw [hsP]; exact Fact.out⟩
  refine Stage.crs_inj_of s (u.restep st shf e1 e2 e3) p n (2 * n) hp3 d 1 (fun _ => 0)
    (fun _ => {0}) (optRad p s.P Rd) 4 (s.optOth q lam Aa k) (u.optOth q lam Ab k) hold0 hyoung
    hdec (by rw [hrW, eW]) (by rw [hrn, en])
    (by rw [en]; omega) (by rw [en]; omega) (by
      rw [en, Set.disjoint_left]
      intro x h1 h2
      rw [Set.mem_Ico] at h1 h2
      omega) (hdet' _ hsP)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ m wordE idxE levE τ (by rw [eW]; exact hlev) hidx
    hdist (by rw [eW]; exact hcomp) (by rw [en]; exact hτr) ?_ ?_ ?_ hc hc' hsum
  · rw [en]
    exact fun l hl => by simpa using hrpos l hl
  · rw [en]
    intro i hi l hl
    rw [ZMod.isUnit_iff_coprime, one_mul]
    exact (Nat.Prime.coprime_iff_not_dvd (hs.hstepP i hi).1).2 (hr.havoid i hi l hl)
  · rw [en]
    intro i _ l _ x hx hne
    exact absurd (by rw [hdz x hx]; simp) hne
  · rw [en]
    intro l hl
    rw [one_mul]
    exact le_trans (by omega) (hr.hstep l hl).1
  · rw [en]
    intro l hl x hx
    rw [Finset.mem_singleton] at hx
    subst hx
    exact ⟨le_rfl, by have := hrpos l hl; push_cast; omega⟩
  · exact fun _ _ => by simp
  · intro μ ν av bv hav hμ hbv hν
    have q1 := s.mem_marks.1 hμ
    have q' := (u.restep st shf e1 e2 e3).mem_marks.1 hν
    have hi : μ.1.1 < n := en ▸ q1.1
    have hl : ν.1.1 < n := hrn ▸ q'.1
    refine below_arith s.U₂ s.Aq (u.restep st shf e1 e2 e3).Aq (32 * a * n * P * R) s.h W s.X0
      (u.restep st shf e1 e2 e3).X0 av μ.2.1 (s.step μ.1.1) μ.2.2.1 (s.shift μ.1.1 μ.2.1)
      ((u.restep st shf e1 e2 e3).step ν.1.1) ν.2.2.1
      ((u.restep st shf e1 e2 e3).shift ν.1.1 ν.2.1) (by rw [hUs]; exact opt_hDD p a n Rd R P hap hRd16)
      s.hAq_le ?_ ?_ (by omega) (eW ▸ hav) q1.2.2.1.2 (hs.hstepP _ hi).2.2 q1.2.2.2.1 ?_
      (hr.hstep _ hl).2 q'.2.2.2.1 ?_
    · have := (u.restep st shf e1 e2 e3).hAq_ge
      rwa [hh, hUr] at this
    · rw [hrX]
      exact Nat.div_mul_le_self _ _
    · rw [← sq]
      exact hs.hshift _ (en.symm ▸ hi) _
    · rw [← sq]
      exact hr.hshift _ hl _
  · rw [en]
    intro i hi l hl k hk k' hk' hne hobs
    exact hτsep i hi l hl k hk k' hk' hne hobs
  · rw [en]
    intro i hi l hl k hk z
    have := off1 i hi l hl k hk z
    rwa [hcl1] at this
  · rw [en]
    intro l hl σ hσ i hi w x z
    obtain rfl : σ = 0 := by
      have : (u.restep st shf e1 e2 e3).S = 1 := by
        show u.S = 1
        rw [hopt.hS, hcore.hS]
      omega
    exact hr.younger l (hrn ▸ hl) (n + i) (by omega) (by omega) w x z


end CillerueloQuasiSidon
