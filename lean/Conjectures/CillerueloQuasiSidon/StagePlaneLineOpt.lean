import Conjectures.CillerueloQuasiSidon.StageSecOpt
import Conjectures.CillerueloQuasiSidon.StageSameOpt
import Conjectures.CillerueloQuasiSidon.StagePlaneBoundaryOpt
import Conjectures.CillerueloQuasiSidon.StageSwitchOpt
import Mathlib.Tactic

/-!
# The stages of a change of plane with an options position `2`

`SwitchOldOpt.of_optify`: a stage `u` with `Stage.OptData` of a stage `b` of the layout of the
change of plane (label `0`, plane `1`, trivial secondary position `2`, plane line `3`) satisfies
`SwitchOldOpt` for the radices `switchRadOpt`, with `sB` the choice at `3` and `dO` the option digit
at `2`.
-/

open Finset

namespace CillerueloQuasiSidon

namespace Stage

/-- The packed lower part of a stage with five positions, from its digits. -/
lemma lower_eq_five' (s : Stage) (hT : s.T = 5) (rad : ℕ → ℕ) (hr : ∀ k < 5, rad k = s.rad k)
    (p Q : ℕ) (x : ZMod p) (pt : ZMod Q × ZMod Q) (other : ℕ → ℕ) (m : s.Mk)
    (hd : ∀ k < 5, s.digit m k = lowerDigits p Q x pt other k) :
    s.lower m = lowerOf rad 5 p Q x pt other := by
  unfold lower lowerOf
  refine Eq.trans (congrArg (pack s.rad (s.digit m)) hT) ?_
  simp [pack, Finset.prod_range_succ, hd, hr]

/-- The option digit is injective on `x < q`, for a nonzero multiplier. -/
lemma optDigit_inj {q : ℕ} [Fact q.Prime] {lam : ZMod q} (hlam : lam ≠ 0) {a x x' : ℕ}
    (ha0 : 0 < a) (haq : a < q) (hx : x < q) (hx' : x' < q)
    (h : optDigit q lam a x = optDigit q lam a x') : x = x' := by
  have h1 : lam * (a : ZMod q) * (x : ZMod q) = lam * (a : ZMod q) * (x' : ZMod q) :=
    ZMod.val_injective q h
  have ha : (a : ZMod q) ≠ 0 := by
    intro h0
    rw [ZMod.natCast_eq_zero_iff] at h0
    exact absurd (Nat.le_of_dvd ha0 h0) (by omega)
  have h2 : (x : ZMod q) = (x' : ZMod q) := mul_left_cancel₀ (mul_ne_zero hlam ha) h1
  have : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  exact natCast_inj_of_lt hx hx' h2

end Stage

/-- **The older stage of a change of plane with an options position `2`.** -/
lemma SwitchOldOpt.of_optify {p c P' : ℕ} [Fact p.Prime] [Fact P'.Prime] {d d' : ℕ → ℤ × ℤ}
    {b u : Stage} {q Rd : ℕ} [Fact q.Prime] {lam : ZMod q} {R k : ℕ} {A : ℕ → ℕ} {cA : ℕ}
    {shift : ℕ → ℕ → ℕ}
    (hu : Stage.OptData b q Rd lam R k A cA shift u)
    (hT : b.T = 4) (hjL : b.jL = 0) (hjA : b.jA = 1) (hS : b.S = 1)
    (hdirb : ∀ i, b.dir i = dirZ b.P d (c + i))
    (hlabb : ∀ i, b.labDig i = ptPack p (labelPt (((c + i : ℕ)) : ZMod p)))
    (hsecb : ∀ i, b.secDig i = 0) (hρb : b.ρ = stageDelta / (2 * b.M * 2 ^ b.W))
    (hradb : ∀ k < 4, b.rad k = switchRad p b.P P' k) (hb3 : b.b 3 = P') (hbk : ∀ k, k ≠ 3 → b.b k = 1)
    (hdg3 : ∀ i x, b.dg 3 i x = Stage.planeDigit P' d' (c + i) x) (hlam : lam ≠ 0)
    (hk : 0 < k) (hAc : ∀ r < k, 0 < A r ∧ A r < q) (hRq : R ≤ q) (h3T : 3 < u.T) (h2T : 2 < u.T) :
    SwitchOldOpt p P' d d' c (switchRadOpt p u.P P' Rd) u (fun μ => μ.2.2.2.2 ⟨3, h3T⟩)
      (fun μ => optDigit q lam (A (μ.1.1 % k)) (μ.2.2.2.2 ⟨2, h2T⟩)) := by
  obtain ⟨hT', hjL', hjA', hjS', hh, hW, hn, hS', hP, hM, hZ, hε, hρ, hU, hX0, hstep, hsh, hCv,
    hfr, hAq, hrad, hb, hdg, hdg2, hlab, hsec, -, -, hdir, hRd⟩ := hu
  have hq0 : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  have hbT : b.T = 4 := hT
  have hjLu : u.jL = 0 := by rw [hjL', hjL]
  have hjAu : u.jA = 1 := by rw [hjA', hjA]
  have hjSu : u.jS = 4 := by rw [hjS', hT]
  have hTu : u.T = 5 := by rw [hT', hT]
  have hbu : ∀ k, k ≠ 2 → k ≠ 4 → u.b k = b.b k := fun k h2 h4 => by
    rw [hb k]; simp [h2, hT, h4]
  have hchoice : ∀ μ : u.Mk, u.Valid μ → μ.2.2.2.2 ⟨3, h3T⟩ < P' := by
    rintro μ ⟨a, -, hm⟩
    have := (u.mem_marks.1 hm).2.2.2.2.2 ⟨3, h3T⟩
    rwa [hbu 3 (by omega) (by omega), hb3] at this
  have hradu : ∀ k < 5, switchRadOpt p u.P P' Rd k = u.rad k := by
    intro k hk
    rw [hrad k, hP]
    interval_cases k <;> simp [switchRadOpt, switchRad, hT, hradb]
  have hdgu : ∀ i x, u.dg 3 i x = Stage.planeDigit P' d' (c + i) x := fun i x => by
    rw [hdg 3 (by omega) (by omega), hdg3]
  refine
    { hS := by rw [hS', hS]
      hdir := fun i => by
        have := hdir d (fun i => c + i) i (hdirb i)
        rw [this, hP]
      hρ := by rw [hρ, hM, hW]; exact hρb
      hsB := hchoice
      hdO := fun μ => by
        have : optDigit q lam (A (μ.1.1 % k)) (μ.2.2.2.2 ⟨2, h2T⟩) < q := ZMod.val_lt _
        have h2 : switchRadOpt p u.P P' Rd 2 = Rd := by simp [switchRadOpt]
        rw [h2]
        omega
      hlower := fun μ _ => ?_
      hmk := fun a a' μ μ' _ _ hμ hμ' e1 e2 e3 e4 e5 e6 e7 => ?_ }
  · have h0 : u.digit μ 0 = ptPack p (labelPt (((c + μ.1.1 : ℕ)) : ZMod p)) := by
      have := u.digit_jL μ
      rw [hjLu] at this
      rw [this, hlab]
      exact hlabb _
    have h1 : u.digit μ 1 = ptPack u.P (u.pt μ) := by
      have := u.digit_jA μ
      rwa [hjAu] at this
    have h4 : u.digit μ 4 = 0 := by
      have := u.digit_jS μ
      rw [hjSu] at this
      rw [this, hsec]
      exact hsecb _
    have h3 : u.digit μ 3 = Stage.planeDigit P' d' (c + μ.1.1) (μ.2.2.2.2 ⟨3, h3T⟩) := by
      rw [u.digit_other μ h3T (by omega) (by omega) (by omega), hdgu]
    have h2 : u.digit μ 2 = optDigit q lam (A (μ.1.1 % k)) (μ.2.2.2.2 ⟨2, h2T⟩) := by
      rw [u.digit_other μ h2T (by omega) (by omega) (by omega), hdg2]
    refine u.lower_eq_five' hTu _ hradu p u.P _ _ _ μ fun kk hkk => ?_
    interval_cases kk
    · simpa [lowerDigits] using h0
    · simpa [lowerDigits] using h1
    · simpa [lowerDigits] using h2
    · simpa [lowerDigits, Stage.planeDigit] using h3
    · simpa [lowerDigits] using h4
  · obtain ⟨ma, hma, hmb, hmc, hmd⟩ := (u.mem_marks.1 hμ).2
    have e1' : μ.1.1 = μ'.1.1 := e1
    have hc2 : μ.2.2.2.2 ⟨2, h2T⟩ = μ'.2.2.2.2 ⟨2, h2T⟩ := by
      have hbl : ∀ (ν : u.Mk), ν.1.1 < u.n → A (ν.1.1 % k) > 0 ∧ A (ν.1.1 % k) < q := by
        intro ν hν
        exact hAc _ (Nat.mod_lt _ hk)
      have hi : μ.1.1 < u.n := (u.mem_marks.1 hμ).1
      have hx : μ.2.2.2.2 ⟨2, h2T⟩ < R := by
        have := (u.mem_marks.1 hμ).2.2.2.2.2 ⟨2, h2T⟩
        rwa [hb 2] at this
      have hx' : μ'.2.2.2.2 ⟨2, h2T⟩ < R := by
        have := (u.mem_marks.1 hμ').2.2.2.2.2 ⟨2, h2T⟩
        rwa [hb 2] at this
      refine Stage.optDigit_inj hlam (hbl μ hi).1 (hbl μ hi).2 (by omega) (by omega) ?_
      rw [← e1'] at e7
      exact e7
    exact Stage.mk_ext_triple 2 3 3 (fun kk h1 h2 h3 => by
        by_cases h4 : kk = 4
        · rw [hb kk]; simp [h4, hT]
        · rw [hbu kk h1 h4]; exact hbk kk h2) hμ hμ'
      e1 (by have := (u.mem_marks.1 hμ).2.1; have := (u.mem_marks.1 hμ').2.1; rw [hS', hS] at *; omega) e2 e3 e4 e5
      (fun _ => hc2) (fun _ => e6) (fun _ => e6)

/-- **The younger stage of a change of plane with an options position `2`.** -/
lemma SwitchNewOpt.of_optify {p c P : ℕ} [Fact p.Prime] [Fact P.Prime] {d d' : ℕ → ℤ × ℤ}
    {b u : Stage} {q Rd : ℕ} [Fact q.Prime] {lam : ZMod q} {R k : ℕ} {A : ℕ → ℕ} {cA : ℕ}
    {shift : ℕ → ℕ → ℕ}
    (hu : Stage.OptData b q Rd lam R k A cA shift u)
    (hT : b.T = 4) (hjL : b.jL = 0) (hjA : b.jA = 3) (hS : b.S = 1)
    (hdirb : ∀ i, b.dir i = dirZ b.P d' (c + i))
    (hlabb : ∀ i, b.labDig i = ptPack p (labelPt (((c + i : ℕ)) : ZMod p)))
    (hsecb : ∀ i, b.secDig i = 0) (hρb : b.ρ = stageDelta / (2 * b.M * 2 ^ b.W))
    (hradb : b.rad = switchRad p P b.P) (hb3 : b.b 1 = P) (hbk : ∀ k, k ≠ 1 → b.b k = 1)
    (hdg3 : ∀ i x, b.dg 1 i x = Stage.planeDigit P d (c + i) x) (hlam : lam ≠ 0)
    (hk : 0 < k) (hAc : ∀ r < k, 0 < A r ∧ A r < q) (hRq : R ≤ q) :
    ∃ (sB dO : u.Mk → ℕ), SwitchNewOpt p P d d' c (switchRadOpt p P u.P Rd) u sB dO := by
  obtain ⟨hT', hjL', hjA', hjS', hh, hW, hn, hS', hP, hM, hZ, hε, hρ, hU, hX0, hstep, hsh, hCv,
    hfr, hAq, hrad, hb, hdg, hdg2, hlab, hsec, -, -, hdir, hRd⟩ := hu
  have h3T : (1 : ℕ) < u.T := by omega
  have h2T : (2 : ℕ) < u.T := by omega
  have hq0 : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  have hbT : b.T = 4 := hT
  refine ⟨fun μ => μ.2.2.2.2 ⟨1, h3T⟩,
    fun μ => optDigit q lam (A (μ.1.1 % k)) (μ.2.2.2.2 ⟨2, h2T⟩), ?_⟩
  have hjLu : u.jL = 0 := by rw [hjL', hjL]
  have hjAu : u.jA = 3 := by rw [hjA', hjA]
  have hjSu : u.jS = 4 := by rw [hjS', hT]
  have hTu : u.T = 5 := by rw [hT', hT]
  have hbu : ∀ k, k ≠ 2 → k ≠ 4 → u.b k = b.b k := fun k h2 h4 => by
    rw [hb k]; simp [h2, hT, h4]
  have hchoice : ∀ μ : u.Mk, u.Valid μ → μ.2.2.2.2 ⟨1, h3T⟩ < P := by
    rintro μ ⟨a, -, hm⟩
    have := (u.mem_marks.1 hm).2.2.2.2.2 ⟨1, h3T⟩
    rwa [hbu 1 (by omega) (by omega), hb3] at this
  have hradu : ∀ k < 5, switchRadOpt p P u.P Rd k = u.rad k := by
    intro k hk
    rw [hrad k, hradb, hP]
    interval_cases k <;> simp [switchRadOpt, switchRad, hT]
  have hdgu : ∀ i x, u.dg 1 i x = Stage.planeDigit P d (c + i) x := fun i x => by
    rw [hdg 1 (by omega) (by omega), hdg3]
  refine
    { hS := by rw [hS', hS]
      hdir := fun i => by
        have := hdir d' (fun i => c + i) i (hdirb i)
        rw [this, hP]
      hρ := by rw [hρ, hM, hW]; exact hρb
      hsA := hchoice
      hdN := fun μ => by
        have : optDigit q lam (A (μ.1.1 % k)) (μ.2.2.2.2 ⟨2, h2T⟩) < q := ZMod.val_lt _
        have h2 : switchRadOpt p P u.P Rd 2 = Rd := by simp [switchRadOpt]
        rw [h2]
        omega
      hlower := fun μ _ => ?_
      hmk := fun a a' μ μ' _ _ hμ hμ' e1 e2 e3 e4 e5 e6 e7 => ?_ }
  · have h0 : u.digit μ 0 = ptPack p (labelPt (((c + μ.1.1 : ℕ)) : ZMod p)) := by
      have := u.digit_jL μ
      rw [hjLu] at this
      rw [this, hlab]
      exact hlabb _
    have h3 : u.digit μ 3 = ptPack u.P (u.pt μ) := by
      have := u.digit_jA μ
      rwa [hjAu] at this
    have h4 : u.digit μ 4 = 0 := by
      have := u.digit_jS μ
      rw [hjSu] at this
      rw [this, hsec]
      exact hsecb _
    have h1 : u.digit μ 1 = Stage.planeDigit P d (c + μ.1.1) (μ.2.2.2.2 ⟨1, h3T⟩) := by
      rw [u.digit_other μ h3T (by omega) (by omega) (by omega), hdgu]
    have h2 : u.digit μ 2 = optDigit q lam (A (μ.1.1 % k)) (μ.2.2.2.2 ⟨2, h2T⟩) := by
      rw [u.digit_other μ h2T (by omega) (by omega) (by omega), hdg2]
    refine u.lower_eq_five' hTu _ hradu p P _ _ _ μ fun kk hkk => ?_
    interval_cases kk
    · simpa [lowerDigits] using h0
    · simpa [lowerDigits, Stage.planeDigit] using h1
    · simpa [lowerDigits] using h2
    · simpa [lowerDigits] using h3
    · simpa [lowerDigits] using h4
  · obtain ⟨ma, hma, hmb, hmc, hmd⟩ := (u.mem_marks.1 hμ).2
    have e1' : μ.1.1 = μ'.1.1 := e1
    have hc2 : μ.2.2.2.2 ⟨2, h2T⟩ = μ'.2.2.2.2 ⟨2, h2T⟩ := by
      have hbl : ∀ (ν : u.Mk), ν.1.1 < u.n → A (ν.1.1 % k) > 0 ∧ A (ν.1.1 % k) < q := by
        intro ν hν
        exact hAc _ (Nat.mod_lt _ hk)
      have hi : μ.1.1 < u.n := (u.mem_marks.1 hμ).1
      have hx : μ.2.2.2.2 ⟨2, h2T⟩ < R := by
        have := (u.mem_marks.1 hμ).2.2.2.2.2 ⟨2, h2T⟩
        rwa [hb 2] at this
      have hx' : μ'.2.2.2.2 ⟨2, h2T⟩ < R := by
        have := (u.mem_marks.1 hμ').2.2.2.2.2 ⟨2, h2T⟩
        rwa [hb 2] at this
      refine Stage.optDigit_inj hlam (hbl μ hi).1 (hbl μ hi).2 (by omega) (by omega) ?_
      rw [← e1'] at e7
      exact e7
    exact Stage.mk_ext_triple 2 1 1 (fun kk h1 h2 h3 => by
        by_cases h4 : kk = 4
        · rw [hb kk]; simp [h4, hT]
        · rw [hbu kk h1 h4]; exact hbk kk h3) hμ hμ'
      e1 (by have := (u.mem_marks.1 hμ).2.1; have := (u.mem_marks.1 hμ').2.1; rw [hS', hS] at *; omega) e2 e3 e4 e5
      (fun _ => hc2) (fun _ => e6) (fun _ => e6)


end CillerueloQuasiSidon
