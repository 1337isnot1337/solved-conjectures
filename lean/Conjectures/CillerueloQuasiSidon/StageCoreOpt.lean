import Conjectures.CillerueloQuasiSidon.StageOptLayout
import Conjectures.CillerueloQuasiSidon.StageSecOptBase
import Conjectures.CillerueloQuasiSidon.OptionPairs
import Mathlib.Tactic

/-!
# Ordinary boundaries between stages with an options position `2` and no line

`OlderStage.toYounger`: an `OlderStage` is a `YoungerStage` with `F₂ = 1` and no inserted digit.
`crs_inj_core_opt` is `Stage.crs_inj` for two stages `Stage.optify`-ed from stages of the layout of
`exists_stage` (`LayoutCore`, four positions: label, plane, options of radix `2 q`, trivial
position): the options of two stages with coprime option steps are decoded from the sum
(`option_pair_decode_coprime`).
-/

open Finset

namespace CillerueloQuasiSidon

/-- An older stage is a younger stage with factor `1` and no inserted digit. -/
lemma OlderStage.toYounger {p P M c U : ℕ} {d : ℕ → ℤ × ℤ} {rad : ℕ → ℕ} {T : ℕ} {u : Stage}
    {oth : u.Mk → ℕ → ℕ} (h : OlderStage p P M d c rad T u oth)
    (hU : U = ∏ k ∈ range T, rad k) (hUu : u.U₂ = U) :
    YoungerStage p P M d c 1 U rad T u (fun _ => 0) oth where
  hP := h.hP
  hM := h.hM
  hsec ν ν' hν hν' _ _ := Stage.sec_eq_of_one h.hS hν hν'
  hdir := h.hdir
  hρ := h.hρ
  hU := hU
  hoth ν kk h2 h4 := h.hoth ν kk h2 h4
  hval ν hν := by rw [Stage.val_eq_newVal u c ν, h.hlower ν hν, hUu]
  hmk a a' ν ν' ha ha' hν hν' e1 e2 e3 e4 e5 _ e7 :=
    h.hmk a a' ν ν' ha ha' hν hν' e1 e2 e3 e4 e5 e7

lemma OlderStage.congr_PM {p P P' M M' c : ℕ} {d : ℕ → ℤ × ℤ} {rad rad' : ℕ → ℕ} {T : ℕ}
    {u : Stage} {oth : u.Mk → ℕ → ℕ} (hP : P = P') (hM : M = M') (hr : rad = rad')
    (h : OlderStage p P M d c rad T u oth) : OlderStage p P' M' d c rad' T u oth := by
  subst hP hM hr; exact h

namespace Stage

lemma OptData.choice2_lt {b u : Stage} {q Rd : ℕ} {lam : ZMod q} {R k : ℕ} {A : ℕ → ℕ} {cA : ℕ}
    {shift : ℕ → ℕ → ℕ} (hu : OptData b q Rd lam R k A cA shift u) (h2T : 2 < u.T) {m : u.Mk}
    (hm : u.Valid m) : m.2.2.2.2 ⟨2, h2T⟩ < R := by
  obtain ⟨a, -, hm⟩ := hm
  have := (u.mem_marks.1 hm).2.2.2.2.2 ⟨2, h2T⟩
  rwa [hu.hb2] at this

/-- The options of two stages with coprime option steps are decoded from the sum of the further
digits. -/
lemma optCore_hdec {bs bt us ut : Stage} {q Rd : ℕ} [Fact q.Prime] {lam : ZMod q} {R k : ℕ}
    {Aa Ab : ℕ → ℕ} {cA cB : ℕ} {shs sht : ℕ → ℕ → ℕ}
    (hos : OptData bs q Rd lam R k Aa cA shs us) (hot : OptData bt q Rd lam R k Ab cB sht ut)
    (h2s : 2 < us.T) (h2t : 2 < ut.T) (hlam : lam ≠ 0) (hk : 0 < k)
    (hAco : ∀ r < k, ∀ r' < k, Nat.Coprime (Aa r) (Ab r'))
    (hAaR : ∀ r < k, R ≤ Aa r) (hAbR : ∀ r < k, R ≤ Ab r)
    (hAq : ∀ r < k, ∀ r' < k, (Aa r + Ab r') * R < q)
    (μ μ' : us.Mk) (ν ν' : ut.Mk) (hμ : us.Valid μ) (hμ' : us.Valid μ') (hν : ut.Valid ν)
    (hν' : ut.Valid ν') (e1 : μ.1.1 = μ'.1.1) (e2 : ν.1.1 = ν'.1.1)
    (hsum : ∀ kk, 2 ≤ kk → kk < 4 →
      us.optOth q lam Aa k μ kk + ut.optOth q lam Ab k ν kk =
        us.optOth q lam Aa k μ' kk + ut.optOth q lam Ab k ν' kk) :
    ∀ kk, 2 ≤ kk → kk < 4 →
      us.optOth q lam Aa k μ kk = us.optOth q lam Aa k μ' kk ∧
        ut.optOth q lam Ab k ν kk = ut.optOth q lam Ab k ν' kk := by
  have h2 := hsum 2 le_rfl (by norm_num)
  rw [us.optOth_two q lam Aa k μ h2s, us.optOth_two q lam Aa k μ' h2s,
    ut.optOth_two q lam Ab k ν h2t, ut.optOth_two q lam Ab k ν' h2t, ← e1, ← e2] at h2
  have hmk := Nat.mod_lt μ.1.1 hk
  have hnk := Nat.mod_lt ν.1.1 hk
  obtain ⟨o1, o2⟩ := option_pair_decode_coprime q hlam (hAco _ hmk _ hnk) (hAaR _ hmk)
    (hAbR _ hnk) (hAq _ hmk _ hnk) (hos.choice2_lt h2s hμ) (hos.choice2_lt h2s hμ')
    (hot.choice2_lt h2t hν) (hot.choice2_lt h2t hν') h2
  intro kk hk2 hk4
  have hk' : kk = 2 ∨ kk = 3 := by omega
  rcases hk' with rfl | rfl
  · rw [us.optOth_two q lam Aa k μ h2s, us.optOth_two q lam Aa k μ' h2s,
      ut.optOth_two q lam Ab k ν h2t, ut.optOth_two q lam Ab k ν' h2t, ← e1, ← e2, o1, o2]
    exact ⟨rfl, rfl⟩
  · rw [us.optOth_ne q lam Aa k μ (by norm_num), us.optOth_ne q lam Aa k μ' (by norm_num),
      ut.optOth_ne q lam Ab k ν (by norm_num), ut.optOth_ne q lam Ab k ν' (by norm_num)]
    exact ⟨rfl, rfl⟩

end Stage

open scoped Classical in
/-- **Injectivity on the retained pairs of an ordinary boundary between two stages with an options
position `2` and no line.** `Stage.crs_inj` for the `Stage.optify` of stages of the layout of
`exists_stage`, with the option steps `Aa`, `Ab`; the younger steps are primes in `(X1, 4 X1]`,
`64 U₂ ≤ D²` and `X1 · D ≤ 2^{h+W}`. -/
theorem crs_inj_core_opt (s t bs bt : Stage) (p P M c c' q Rd k R cA : ℕ) [Fact p.Prime]
    [Fact P.Prime] [Fact q.Prime] (hp3 : 3 ≤ p) (d : ℕ → ℤ × ℤ) (lam : ZMod q) (hlam : lam ≠ 0)
    (hk : 0 < k) (Aa Ab : ℕ → ℕ) (hAc : ∀ r < k, 0 < Aa r ∧ Aa r < q)
    (hAc' : ∀ r < k, 0 < Ab r ∧ Ab r < q) (hRq : R ≤ q)
    (hAco : ∀ r < k, ∀ r' < k, Nat.Coprime (Aa r) (Ab r'))
    (hAaR : ∀ r < k, R ≤ Aa r) (hAbR : ∀ r < k, R ≤ Ab r)
    (hAq : ∀ r < k, ∀ r' < k, (Aa r + Ab r') * R < q) {shs sht : ℕ → ℕ → ℕ}
    (hbs : LayoutCore p P M d c bs) (hbt : LayoutCore p P M d c' bt)
    (hos : Stage.OptData bs q Rd lam R k Aa cA shs s) (hot : Stage.OptData bt q Rd lam R k Ab cA sht t)
    (hW : t.W = s.W) (hn : t.n = s.n) (hh : t.h = s.h + s.W)
    (hcp : c + s.n ≤ p) (hcp' : c' + s.n ≤ p)
    (hdisj : Disjoint (Set.Ico c (c + s.n)) (Set.Ico c' (c' + s.n)))
    (hdet : ∀ i < p, ∀ j < p, i ≠ j → det2 (dirZ P d i) (dirZ P d j) ≠ 0)
    (D X1 : ℕ) (hDD : 64 * s.U₂ ≤ D * D) (hX1 : X1 * D ≤ 2 ^ (s.h + s.W)) (hgap : 4 * s.X0 < X1)
    (hst : ∀ i < s.n, 0 < s.step i ∧ s.step i ≤ 4 * s.X0)
    (hst' : ∀ j < s.n, (t.step j).Prime ∧ X1 < t.step j ∧ t.step j ≤ 4 * X1)
    (hsh : ∀ i < s.n, ∀ w, s.shift i w ≤ s.X0 ^ 2)
    (hsh' : ∀ j < s.n, ∀ w, t.shift j w ≤ X1 ^ 2) (hXt : t.X0 ≤ X1)
    (m : ℕ) (wordE idxE levE : ℕ → ℕ) (τ : ℕ → ℕ → ℕ → ℝ)
    (hlev : ∀ k < m, (s.W + 1) / 2 ≤ levE k ∧ levE k < s.W ∧ IsLevel (levE k) (wordE k))
    (hidx : ∀ k < m, idxE k < s.X0)
    (hdist : ∀ k < m, ∀ k' < m, wordE k = wordE k' → idxE k = idxE k' → k = k')
    (hcomp : ∀ l, (s.W + 1) / 2 ≤ l → l < s.W → ∀ w, IsLevel l w → ∀ x < s.X0,
      ∃ k < m, wordE k = w ∧ idxE k = x)
    (hτr : ∀ i < s.n, ∀ j < s.n, ∀ k < m, 1 / 4 ≤ τ i j k ∧ τ i j k ≤ 1 / 2)
    (hτsep : ∀ i < s.n, ∀ j < s.n, ∀ k < m, ∀ k' < m, k ≠ k' →
        (∃ u ∈ ({0} : Finset ℤ), ∃ u' ∈ ({0} : Finset ℤ),
          obs (1 * t.step j) (s.step i) (fun w => ((s.Aq * w : ℕ) : ℤ)) (s.shift i) (wordE k)
            (idxE k) u =
          obs (1 * t.step j) (s.step i) (fun w => ((s.Aq * w : ℕ) : ℤ)) (s.shift i) (wordE k')
            (idxE k') u') →
        1 / 10 ^ 8 * (1 / 2 : ℝ) ^ min (levE k) (levE k') < |τ i j k - τ i j k'|)
    (hoffs : ∀ i < s.n, ∀ j < s.n, ∀ k < m, ∀ (z : Fin s.Z),
      Near (((crd (s.dir i) (dirZ s.P d (c' + j)) (s.off i 0 (wordE k) (idxE k) z)).1.val : ℝ) / s.P -
        (((z.val : ℕ) : ℝ) + τ i j k) / s.M) s.ρ ∧
      Near (((crd (s.dir i) (dirZ s.P d (c' + j)) (s.off i 0 (wordE k) (idxE k) z)).2.val : ℝ) /
        s.P) s.ρ)
    (hofft : ∀ j < t.n, ∀ i < s.n, ∀ w x (z : Fin t.Z),
      Near (((crd (dirZ t.P d (c + i)) (t.dir j) (t.off j 0 w x z)).1.val : ℝ) / t.P) t.ρ ∧
      Near (((crd (dirZ t.P d (c + i)) (t.dir j) (t.off j 0 w x z)).2.val : ℝ) / t.P -
        ((z.val : ℕ) : ℝ) / t.M) t.ρ)
    {μ μ' : s.Mk} {ν ν' : t.Mk} (hc : Stage.Crs s t μ ν) (hc' : Stage.Crs s t μ' ν')
    (hsum : s.val μ + t.val ν = s.val μ' + t.val ν') : μ = μ' ∧ ν = ν' := by
  have hsP : s.P = P := hos.hP.trans hbs.hP
  have htP : t.P = P := hot.hP.trans hbt.hP
  have hsM : s.M = M := hos.hM.trans hbs.hM
  have htM : t.M = M := hot.hM.trans hbt.hM
  have hTs : s.T = 4 := by rw [hos.hT, hbs.hT]
  have hTt : t.T = 4 := by rw [hot.hT, hbt.hT]
  have hU : s.U₂ = t.U₂ := by rw [hos.hU₂, hot.hU₂, hbs.hU, hbt.hU]
  have hUs : s.U₂ = ∏ k ∈ range 4, optRad p s.P Rd k := by
    rw [prod_optRad, hos.hU₂, hbs.hU, hsP]
  have hdet' : ∀ (r : ℕ) [Fact r.Prime], r = P → ∀ i < p, ∀ j < p, i ≠ j →
      det2 (dirZ r d i) (dirZ r d j) ≠ 0 := by
    intro r _ e
    subst e
    exact hdet
  have hold := OlderStage.optify_core hbs hos hlam hk hAc hRq
  have hold' := OlderStage.optify_core hbt hot hlam hk hAc' hRq
  have hold'' : OlderStage p s.P s.M d c' (optRad p s.P Rd) 4 t (t.optOth q lam Ab k) :=
    hold'.congr_PM (htP.trans hsP.symm) (htM.trans hsM.symm)
      (by rw [htP, hsP])
  refine Stage.crs_inj_prime s t p c c' hp3 d (optRad p s.P Rd) 4 (s.optOth q lam Aa k)
    (t.optOth q lam Ab k) hold (hold''.toYounger hUs hU.symm)
    (fun μ μ' ν ν' hμ hμ' hν hν' e1 e2 hsum =>
      Stage.optCore_hdec hos hot (by omega) (by omega) hlam hk hAco hAaR hAbR hAq μ μ' ν ν' hμ hμ'
        hν hν' e1 e2 hsum)
    hW hn hcp hcp' hdisj (hdet' _ hsP) s.X0 le_rfl D X1 hDD ?_ hX1 hgap hst hst' hsh
    hsh' hXt m wordE idxE levE τ hlev hidx hdist hcomp hτr hτsep hoffs (fun j hj σ hσ => by
      obtain rfl : σ = 0 := by
        have := hot.hS
        have := hbt.hS
        omega
      exact hofft j hj) hc hc' hsum
  have := t.hAq_ge
  rwa [hh, ← hU] at this


end CillerueloQuasiSidon
