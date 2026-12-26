import Conjectures.CillerueloQuasiSidon.StagePlaneLineOpt
import Conjectures.CillerueloQuasiSidon.StageInsertion
import Conjectures.CillerueloQuasiSidon.StagePlaneLine
import Conjectures.CillerueloQuasiSidon.StageLines
import Mathlib.Tactic

/-!
# Older and younger stages of a boundary with an options position `2`

For a stage `u` obtained by `Stage.optify` (`Stage.OptData`) from a stage `b` of the layout of
`exists_stage` (`LayoutCore`, four positions: label, plane, options, trivial secondary position) or
from one with a line position (`ExtraLayout`, five positions: label, plane, options, line,
trivial secondary position), this file proves the facts about `u` that `Stage.crs_inj_of` uses:
`OlderStage.optify_core`, `YoungerStage.optify_extra`, with the radices `optRad` and the further
digits `Stage.optOth` (the digit of the options position).
-/

open Finset

namespace CillerueloQuasiSidon

/-- The radices of a stage with an options position `2` of radix `2 q` and trivial position `3`. -/
def optRad (p P Rd : ℕ) (k : ℕ) : ℕ := if k = 2 then Rd else if k = 3 then 1 else simpleRad p P k

lemma prod_optRad (p P Rd : ℕ) : ∏ k ∈ range 4, optRad p P Rd k = 16 * p ^ 2 * P ^ 2 * Rd := by
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, optRad, simpleRad]
  norm_num
  left; ring

namespace Stage

/-- The further digits of a stage with an options position `2`: the option digit at `2`. -/
def optOth (u : Stage) (q : ℕ) (lam : ZMod q) (A : ℕ → ℕ) (k : ℕ) (m : u.Mk) (j : ℕ) : ℕ :=
  if h : j = 2 ∧ 2 < u.T then optDigit q lam (A (m.1.1 % k)) (m.2.2.2.2 ⟨2, h.2⟩) else 0

lemma optOth_two (u : Stage) (q : ℕ) (lam : ZMod q) (A : ℕ → ℕ) (k : ℕ) (m : u.Mk)
    (h : 2 < u.T) : u.optOth q lam A k m 2 = optDigit q lam (A (m.1.1 % k)) (m.2.2.2.2 ⟨2, h⟩) := by
  simp [optOth, h]

lemma optOth_ne (u : Stage) (q : ℕ) (lam : ZMod q) (A : ℕ → ℕ) (k : ℕ) (m : u.Mk) {j : ℕ}
    (h : j ≠ 2) : u.optOth q lam A k m j = 0 := by
  simp [optOth, h]

lemma optOth_double_lt (u : Stage) (q Rd : ℕ) [Fact q.Prime] (hRd : 2 * q ≤ Rd) (lam : ZMod q) (A : ℕ → ℕ) (k : ℕ)
    (m : u.Mk) (p P j : ℕ) (hj2 : 2 ≤ j) (hj : j < 4) :
    2 * u.optOth q lam A k m j < optRad p P Rd j := by
  have : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  by_cases h : j = 2
  · subst h
    simp only [optOth, optRad]
    split_ifs with h1
    · have := ZMod.val_lt (lam * (A (m.1.1 % k) : ZMod q) * ((m.2.2.2.2 ⟨2, h1.2⟩ : ℕ) : ZMod q))
      unfold optDigit
      omega
    · have := (Fact.out : q.Prime).pos
      omega
  · have h3 : j = 3 := by omega
    subst h3
    simp [optOth, optRad]

end Stage


/-- **The older stage of an ordinary boundary with an options position `2`**, from `Stage.OptData`
of a stage of the layout of `exists_stage`. -/
lemma OlderStage.optify_core {p P M c : ℕ} [Fact p.Prime] [Fact P.Prime] {d : ℕ → ℤ × ℤ}
    {b u : Stage} {q Rd : ℕ} [Fact q.Prime] {lam : ZMod q} {R k : ℕ} {A : ℕ → ℕ} {cA : ℕ}
    {shift : ℕ → ℕ → ℕ} (hb : LayoutCore p P M d c b)
    (hu : Stage.OptData b q Rd lam R k A cA shift u) (hlam : lam ≠ 0)
    (hk : 0 < k) (hAc : ∀ r < k, 0 < A r ∧ A r < q) (hRq : R ≤ q) :
    OlderStage p u.P u.M d c (optRad p u.P Rd) 4 u (u.optOth q lam A k) := by
  obtain ⟨hT', hjL', hjA', hjS', hh, hW, hn, hS', hP, hM, hZ, hε, hρ, hU, hX0, hstep, hsh, hCv,
    hfr, hAq, hrad, hbb, hdg, hdg2, hlab, hsec, -, -, hdir, hRd⟩ := hu
  have hTu : u.T = 4 := by rw [hT', hb.hT]
  have h2T : 2 < u.T := by omega
  have hjLu : u.jL = 0 := by rw [hjL', hb.hjL]
  have hjAu : u.jA = 1 := by rw [hjA', hb.hjA]
  have hjSu : u.jS = 3 := by rw [hjS', hb.hT]
  have hq0 : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  have hradu : ∀ kk, optRad p u.P Rd kk = u.rad kk := by
    intro kk
    have hPu : u.P = P := hP.trans hb.hP
    rw [hrad kk, hb.hrad, hb.hT, hPu]
    simp [optRad]
  have hbu : ∀ kk, kk ≠ 2 → u.b kk = 1 := by
    intro kk h2
    rw [hbb kk, hb.hT]
    simp [h2, hb.hb]
  refine
    { hP := rfl
      hM := rfl
      hS := by rw [hS', hb.hS]
      hdir := fun i => hdir d (fun i => c + i) i (hb.hdir i)
      hρ := by rw [hρ, hb.hρ, hW, hM, hb.hM]
      hrad0 := by simp [optRad, simpleRad]
      hrad1 := by simp [optRad, simpleRad]
      hT := by norm_num
      hoth := fun μ kk h2 h4 => Stage.optOth_double_lt u q Rd hRd lam A k μ p u.P kk h2 h4
      hlower := fun μ _ => ?_
      hmk := fun a a' μ μ' _ _ hμ hμ' e1 e2 e3 e4 e5 e6 => ?_ }
  · have h0 : u.digit μ 0 = ptPack p (labelPt (((c + μ.1.1 : ℕ)) : ZMod p)) := by
      have := u.digit_jL μ
      rw [hjLu] at this
      rw [this, hlab]
      exact hb.hlab _
    have h1 : u.digit μ 1 = ptPack u.P (u.pt μ) := by
      have := u.digit_jA μ
      rwa [hjAu] at this
    have h3 : u.digit μ 3 = 0 := by
      have := u.digit_jS μ
      rw [hjSu] at this
      rw [this, hsec]
      exact hb.hsec _
    have h2 : u.digit μ 2 = optDigit q lam (A (μ.1.1 % k)) (μ.2.2.2.2 ⟨2, h2T⟩) := by
      rw [u.digit_other μ h2T (by omega) (by omega) (by omega), hdg2]
    refine u.lower_eq_four hTu _ (fun kk _ => hradu kk) p u.P _ _ _ μ fun kk hkk => ?_
    interval_cases kk
    · simpa [lowerDigits] using h0
    · simpa [lowerDigits] using h1
    · simpa [lowerDigits, Stage.optOth_two u q lam A k μ h2T] using h2
    · simpa [lowerDigits, Stage.optOth_ne u q lam A k μ (show (3 : ℕ) ≠ 2 by norm_num)] using h3
  · have hc2 : μ.2.2.2.2 ⟨2, h2T⟩ = μ'.2.2.2.2 ⟨2, h2T⟩ := by
      have h2 := e6 2 le_rfl (by norm_num)
      rw [Stage.optOth_two u q lam A k μ h2T, Stage.optOth_two u q lam A k μ' h2T, e1] at h2
      have hi : μ.1.1 < u.n := (u.mem_marks.1 hμ).1
      have hx : μ.2.2.2.2 ⟨2, h2T⟩ < R := by
        have := (u.mem_marks.1 hμ).2.2.2.2.2 ⟨2, h2T⟩
        rwa [hbb 2] at this
      have hx' : μ'.2.2.2.2 ⟨2, h2T⟩ < R := by
        have := (u.mem_marks.1 hμ').2.2.2.2.2 ⟨2, h2T⟩
        rwa [hbb 2] at this
      have hA := hAc _ (Nat.mod_lt μ'.1.1 hk)
      exact Stage.optDigit_inj hlam hA.1 hA.2 (by omega) (by omega) h2
    exact Stage.mk_ext_triple 2 2 2 (fun kk h1 _ _ => hbu kk h1) hμ hμ'
      e1 (by have := (u.mem_marks.1 hμ).2.1; have := (u.mem_marks.1 hμ').2.1; rw [hS', hb.hS] at *; omega)
      e2 e3 e4 e5 (fun _ => hc2) (fun _ => hc2) (fun _ => hc2)


/-- **The younger stage of an insertion boundary with an options position `2`**, from
`Stage.OptData` of a stage with a line position (`ExtraLayout`): factor `4 L²`, the line digit
inserted above the three lower positions. -/
lemma YoungerStage.optify_extra {p P M c L : ℕ} [Fact p.Prime] [Fact P.Prime] [Fact L.Prime]
    {d : ℕ → ℤ × ℤ} {dig : ℕ → ℕ → ℕ} {b u : Stage} {q Rd : ℕ} [Fact q.Prime] {lam : ZMod q}
    {R k : ℕ} {A : ℕ → ℕ} {cA : ℕ} {shift : ℕ → ℕ → ℕ} (hb : ExtraLayout p P M d c L dig b)
    (hu : Stage.OptData b q Rd lam R k A cA shift u) (hlam : lam ≠ 0)
    (hk : 0 < k) (hAc : ∀ r < k, 0 < A r ∧ A r < q) (hRq : R ≤ q) {U : ℕ}
    (hU : U = 16 * p ^ 2 * u.P ^ 2 * Rd) :
    YoungerStage p u.P u.M d c (4 * L ^ 2) U (optRad p u.P Rd) 4 u (fun ν => u.digit ν 3)
      (u.optOth q lam A k) := by
  obtain ⟨hT', hjL', hjA', hjS', hh, hW, hn, hS', hP, hM, hZ, hε, hρ, hU', hX0, hstep, hsh, hCv,
    hfr, hAq, hrad, hbb, hdg, hdg2, hlab, hsec, -, -, hdir, hRd⟩ := hu
  have hTu : u.T = 5 := by rw [hT', hb.hT]
  have h2T : 2 < u.T := by omega
  have h3T : 3 < u.T := by omega
  have hjLu : u.jL = 0 := by rw [hjL', hb.hjL]
  have hjAu : u.jA = 1 := by rw [hjA', hb.hjA]
  have hjSu : u.jS = 4 := by rw [hjS', hb.hT]
  have hq0 : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  have hbu : ∀ kk, kk ≠ 2 → kk ≠ 3 → u.b kk = 1 := by
    intro kk h2 h3
    rw [hbb kk, hb.hT]
    by_cases h4 : kk = 4
    · simp [h4]
    · simp [h2, h4, hb.hb, h3]
  have hb3 : u.b 3 = L := by
    rw [hbb 3, hb.hT]; simp [hb.hb]
  have hd3 : ∀ ν : u.Mk, u.digit ν 3 = dig (c + ν.1.1) (ν.2.2.2.2 ⟨3, h3T⟩) := by
    intro ν
    rw [u.digit_other ν h3T (by omega) (by omega) (by omega), hdg 3 (by omega) (by omega),
      hb.hdg]
  have hu0 : u.rad 0 = 4 * p ^ 2 := by
    rw [hrad 0, hb.hT, hb.hrad]; simp [lineRad, simpleRad]
  have hPu : u.P = P := hP.trans hb.hP
  have hu1 : u.rad 1 = 4 * u.P ^ 2 := by
    rw [hrad 1, hb.hT, hb.hrad, hPu]; simp [lineRad, simpleRad]
  have hu2 : u.rad 2 = Rd := by rw [hrad 2]; simp
  have hu3 : u.rad 3 = 4 * L ^ 2 := by
    rw [hrad 3, hb.hT, hb.hrad]; simp [lineRad]
  have hu4 : u.rad 4 = 1 := by
    rw [hrad 4, hb.hT]; simp
  have hdd0 : ∀ ν : u.Mk, u.digit ν 0 = ptPack p (labelPt (((c + ν.1.1 : ℕ)) : ZMod p)) := by
    intro ν
    have := u.digit_jL ν
    rw [hjLu] at this
    rw [this, hlab]
    exact hb.hlab _
  have hdd1 : ∀ ν : u.Mk, u.digit ν 1 = ptPack u.P (u.pt ν) := by
    intro ν
    have := u.digit_jA ν
    rwa [hjAu] at this
  have hdd4 : ∀ ν : u.Mk, u.digit ν 4 = 0 := by
    intro ν
    have := u.digit_jS ν
    rw [hjSu] at this
    rw [this, hsec]
    exact hb.hsec _
  have hdd2 : ∀ ν : u.Mk, u.digit ν 2 = optDigit q lam (A (ν.1.1 % k)) (ν.2.2.2.2 ⟨2, h2T⟩) := by
    intro ν
    rw [u.digit_other ν h2T (by omega) (by omega) (by omega), hdg2]
  refine
    { hP := rfl
      hM := rfl
      hsec := fun ν ν' hν hν' _ _ => Stage.sec_eq_of_one (by rw [hS', hb.hS]) hν hν'
      hdir := fun i => hdir d (fun i => c + i) i (hb.hdir i)
      hρ := by rw [hρ, hb.hρ, hW, hM, hb.hM]
      hU := by rw [hU, prod_optRad]
      hoth := fun ν kk h2 h4 => Stage.optOth_double_lt u q Rd hRd lam A k ν p u.P kk h2 h4
      hval := fun ν _ => ?_
      hmk := fun a a' ν ν' _ _ hν hν' e1 e2 e3 e4 e5 e6 e7 => ?_ }
  · have hl : u.lower ν = lowerOf (optRad p u.P Rd) 4 p u.P (((c + ν.1.1 : ℕ)) : ZMod p) (u.pt ν)
        (u.optOth q lam A k ν) + U * u.digit ν 3 := by
      unfold Stage.lower lowerOf
      refine Eq.trans (congrArg (pack u.rad (u.digit ν)) hTu) ?_
      have e0 : optRad p u.P Rd 0 = 4 * p ^ 2 := by simp [optRad, simpleRad]
      have e1 : optRad p u.P Rd 1 = 4 * u.P ^ 2 := by simp [optRad, simpleRad]
      have e2 : optRad p u.P Rd 2 = Rd := by simp [optRad]
      simp [pack, Finset.prod_range_succ, lowerDigits, hdd0, hdd1, hdd4, hu0, hu1, hu2, hu3,
        e0, e1, e2, hU, Stage.optOth_ne u q lam A k ν (show (3 : ℕ) ≠ 2 by norm_num),
        Stage.optOth_two u q lam A k ν h2T, hdd2]
      left; left; ring
    have eU : u.U₂ = U * (4 * L ^ 2) := by rw [hU', hb.hU, hU, hPu]; ring
    unfold Stage.val newVal
    rw [hl, eU]
    simp only [markVal, Nat.add_sub_cancel_left]
    ring
  · have hc2 : ν.2.2.2.2 ⟨2, h2T⟩ = ν'.2.2.2.2 ⟨2, h2T⟩ := by
      have h2 := e7 2 le_rfl (by norm_num)
      rw [Stage.optOth_two u q lam A k ν h2T, Stage.optOth_two u q lam A k ν' h2T, e1] at h2
      have hx : ν.2.2.2.2 ⟨2, h2T⟩ < R := by
        have := (u.mem_marks.1 hν).2.2.2.2.2 ⟨2, h2T⟩
        rwa [hbb 2] at this
      have hx' : ν'.2.2.2.2 ⟨2, h2T⟩ < R := by
        have := (u.mem_marks.1 hν').2.2.2.2.2 ⟨2, h2T⟩
        rwa [hbb 2] at this
      have hA := hAc _ (Nat.mod_lt ν'.1.1 hk)
      exact Stage.optDigit_inj hlam hA.1 hA.2 (by omega) (by omega) h2
    have hc3 : ν.2.2.2.2 ⟨3, h3T⟩ = ν'.2.2.2.2 ⟨3, h3T⟩ := by
      have hx : ν.2.2.2.2 ⟨3, h3T⟩ < L := by
        have := (u.mem_marks.1 hν).2.2.2.2.2 ⟨3, h3T⟩
        rwa [hb3] at this
      have hx' : ν'.2.2.2.2 ⟨3, h3T⟩ < L := by
        have := (u.mem_marks.1 hν').2.2.2.2.2 ⟨3, h3T⟩
        rwa [hb3] at this
      have e := e6
      rw [hd3 ν, hd3 ν', ← e1] at e
      exact hb.hinj _ (by rw [← hn, ← hb.hP] at *; exact (u.mem_marks.1 hν).1) _ hx _ hx' e
    exact Stage.mk_ext_triple 2 3 3 (fun kk h1 h2 _ => hbu kk h1 h2) hν hν'
      e1 (by have := (u.mem_marks.1 hν).2.1; have := (u.mem_marks.1 hν').2.1; rw [hS', hb.hS] at *; omega)
      e2 e3 e4 e5 (fun _ => hc2) (fun _ => hc3) (fun _ => hc3)


namespace Stage

/-- The radices of an `OptData` stage of a stage of the layout of `exists_stage`. -/
lemma OptData.rad_opt {p P M c : ℕ} {d : ℕ → ℤ × ℤ} {b u : Stage} {q Rd : ℕ} {lam : ZMod q}
    {R k : ℕ} {A : ℕ → ℕ} {cA : ℕ} {shift : ℕ → ℕ → ℕ} (hb : LayoutCore p P M d c b)
    (hu : OptData b q Rd lam R k A cA shift u) : u.rad = optRad p P Rd := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hrad, -⟩ := hu
  funext kk
  rw [hrad kk, hb.hrad, hb.hT]
  simp [optRad]

/-- The projections of `OptData` used by the boundaries. -/
lemma OptData.hP {b u : Stage} {q Rd : ℕ} {lam : ZMod q} {R k : ℕ} {A : ℕ → ℕ} {cA : ℕ}
    {shift : ℕ → ℕ → ℕ} (hu : OptData b q Rd lam R k A cA shift u) : u.P = b.P := hu.2.2.2.2.2.2.2.2.1

lemma OptData.hM {b u : Stage} {q Rd : ℕ} {lam : ZMod q} {R k : ℕ} {A : ℕ → ℕ} {cA : ℕ}
    {shift : ℕ → ℕ → ℕ} (hu : OptData b q Rd lam R k A cA shift u) : u.M = b.M :=
  hu.2.2.2.2.2.2.2.2.2.1

lemma OptData.hU₂ {b u : Stage} {q Rd : ℕ} {lam : ZMod q} {R k : ℕ} {A : ℕ → ℕ} {cA : ℕ}
    {shift : ℕ → ℕ → ℕ} (hu : OptData b q Rd lam R k A cA shift u) : u.U₂ = b.U₂ * Rd :=
  hu.2.2.2.2.2.2.2.2.2.2.2.2.2.1

lemma OptData.hh {b u : Stage} {q Rd : ℕ} {lam : ZMod q} {R k : ℕ} {A : ℕ → ℕ} {cA : ℕ}
    {shift : ℕ → ℕ → ℕ} (hu : OptData b q Rd lam R k A cA shift u) : u.h = b.h :=
  hu.2.2.2.2.1

lemma OptData.hW {b u : Stage} {q Rd : ℕ} {lam : ZMod q} {R k : ℕ} {A : ℕ → ℕ} {cA : ℕ}
    {shift : ℕ → ℕ → ℕ} (hu : OptData b q Rd lam R k A cA shift u) : u.W = b.W :=
  hu.2.2.2.2.2.1

lemma OptData.hn {b u : Stage} {q Rd : ℕ} {lam : ZMod q} {R k : ℕ} {A : ℕ → ℕ} {cA : ℕ}
    {shift : ℕ → ℕ → ℕ} (hu : OptData b q Rd lam R k A cA shift u) : u.n = b.n :=
  hu.2.2.2.2.2.2.1

lemma OptData.hZ {b u : Stage} {q Rd : ℕ} {lam : ZMod q} {R k : ℕ} {A : ℕ → ℕ} {cA : ℕ}
    {shift : ℕ → ℕ → ℕ} (hu : OptData b q Rd lam R k A cA shift u) : u.Z = b.Z :=
  hu.2.2.2.2.2.2.2.2.2.2.1

lemma OptData.hX0 {b u : Stage} {q Rd : ℕ} {lam : ZMod q} {R k : ℕ} {A : ℕ → ℕ} {cA : ℕ}
    {shift : ℕ → ℕ → ℕ} (hu : OptData b q Rd lam R k A cA shift u) : u.X0 = autoX b cA R :=
  hu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

lemma OptData.hAq {b u : Stage} {q Rd : ℕ} {lam : ZMod q} {R k : ℕ} {A : ℕ → ℕ} {cA : ℕ}
    {shift : ℕ → ℕ → ℕ} (hu : OptData b q Rd lam R k A cA shift u) :
    u.Aq = 4 ^ b.h / (b.U₂ * Rd) + 1 :=
  hu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

lemma OptData.hCv {b u : Stage} {q Rd : ℕ} {lam : ZMod q} {R k : ℕ} {A : ℕ → ℕ} {cA : ℕ}
    {shift : ℕ → ℕ → ℕ} (hu : OptData b q Rd lam R k A cA shift u) : u.Cv = 2 * cA :=
  hu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

lemma OptData.hfrac {b u : Stage} {q Rd : ℕ} {lam : ZMod q} {R k : ℕ} {A : ℕ → ℕ} {cA : ℕ}
    {shift : ℕ → ℕ → ℕ} (hu : OptData b q Rd lam R k A cA shift u) :
    u.frac = b.frac + ((b.n / k + 1 : ℕ) : ℝ) / b.n :=
  hu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

lemma OptData.hjA {b u : Stage} {q Rd : ℕ} {lam : ZMod q} {R k : ℕ} {A : ℕ → ℕ} {cA : ℕ}
    {shift : ℕ → ℕ → ℕ} (hu : OptData b q Rd lam R k A cA shift u) : u.jA = b.jA :=
  hu.2.2.1

lemma OptData.hT {b u : Stage} {q Rd : ℕ} {lam : ZMod q} {R k : ℕ} {A : ℕ → ℕ} {cA : ℕ}
    {shift : ℕ → ℕ → ℕ} (hu : OptData b q Rd lam R k A cA shift u) : u.T = b.T + 1 := hu.1

lemma OptData.hS {b u : Stage} {q Rd : ℕ} {lam : ZMod q} {R k : ℕ} {A : ℕ → ℕ} {cA : ℕ}
    {shift : ℕ → ℕ → ℕ} (hu : OptData b q Rd lam R k A cA shift u) : u.S = b.S :=
  hu.2.2.2.2.2.2.2.1

lemma OptData.hb2 {b u : Stage} {q Rd : ℕ} {lam : ZMod q} {R k : ℕ} {A : ℕ → ℕ} {cA : ℕ}
    {shift : ℕ → ℕ → ℕ} (hu : OptData b q Rd lam R k A cA shift u) : u.b 2 = R := by
  have := hu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 2
  simpa using this

/-- The line digit of a valid mark of an optified stage with a line position. -/
lemma optExtra_digit3 {p P M c L : ℕ} {d : ℕ → ℤ × ℤ} {dig : ℕ → ℕ → ℕ} {b u : Stage} {q Rd : ℕ}
    {lam : ZMod q} {R k : ℕ} {A : ℕ → ℕ} {cA : ℕ} {shift : ℕ → ℕ → ℕ}
    (hb : ExtraLayout p P M d c L dig b) (hu : OptData b q Rd lam R k A cA shift u)
    (h3 : 3 < u.T) (ν : u.Mk) (hν : u.Valid ν) :
    u.digit ν 3 = dig (c + ν.1.1) (ν.2.2.2.2 ⟨3, h3⟩) ∧ ν.2.2.2.2 ⟨3, h3⟩ < L := by
  obtain ⟨hT', hjL', hjA', hjS', hh, hW, hn, hS', hP, hM, hZ, hε, hρ, hU', hX0, hstep, hsh, hCv,
    hfr, hAq, hrad, hbb, hdg, hdg2, hlab, hsec, -, -, hdir, hRd⟩ := hu
  have hTu : u.T = 5 := by rw [hT', hb.hT]
  have hjLu : u.jL = 0 := by rw [hjL', hb.hjL]
  have hjAu : u.jA = 1 := by rw [hjA', hb.hjA]
  have hjSu : u.jS = 4 := by rw [hjS', hb.hT]
  refine ⟨?_, ?_⟩
  · rw [u.digit_other ν h3 (by omega) (by omega) (by omega), hdg 3 (by omega) (by omega),
      hb.hdg]
  · obtain ⟨a, -, hm⟩ := hν
    have := (u.mem_marks.1 hm).2.2.2.2.2 ⟨3, h3⟩
    rw [hbb 3, hb.hT, hb.hb] at this
    simpa using this

end Stage


/-- Replacing the steps and shifts of a stage does not change the lower layout (older stage). -/
lemma OlderStage.restep {p P M c T : ℕ} {d : ℕ → ℤ × ℤ} {rad : ℕ → ℕ} {u : Stage}
    {oth : u.Mk → ℕ → ℕ} (h : OlderStage p P M d c rad T u oth) (step : ℕ → ℕ)
    (shift : ℕ → ℕ → ℕ) (h1 h2 h3) :
    OlderStage p P M d c rad T (u.restep step shift h1 h2 h3) oth :=
  { hP := h.hP, hM := h.hM, hS := h.hS, hdir := h.hdir, hρ := h.hρ, hrad0 := h.hrad0,
    hrad1 := h.hrad1, hT := h.hT, hoth := h.hoth, hlower := h.hlower, hmk := h.hmk }

/-- Replacing the steps and shifts of a stage does not change the lower layout (younger stage). -/
lemma YoungerStage.restep {p P M c F₂ U T : ℕ} {d : ℕ → ℤ × ℤ} {rad : ℕ → ℕ} {u : Stage}
    {r : u.Mk → ℕ} {oth : u.Mk → ℕ → ℕ} (h : YoungerStage p P M d c F₂ U rad T u r oth)
    (hU₂ : u.U₂ = U * F₂) (step : ℕ → ℕ) (shift : ℕ → ℕ → ℕ) (h1 h2 h3) :
    YoungerStage p P M d c F₂ U rad T (u.restep step shift h1 h2 h3) r oth := by
  refine ⟨h.hP, h.hM, h.hsec, h.hdir, h.hρ, h.hU, h.hoth, fun ν hν => ?_, h.hmk⟩
  have e := h.hval ν hν
  have hl : u.lower ν = U * r ν + lowerOf rad T p u.P (((c + ν.1.1 : ℕ)) : ZMod p) (u.pt ν)
      (oth ν) := by
    unfold Stage.val newVal markVal at e
    rw [hU₂] at e
    simp only [Nat.add_sub_cancel_left] at e
    have e2 : U * F₂ * (u.Aq * ν.2.1 + u.step ν.1.1 * ν.2.2.1 + u.shift ν.1.1 ν.2.1) + u.lower ν
        = U * F₂ * (u.Aq * ν.2.1 + u.step ν.1.1 * ν.2.2.1 + u.shift ν.1.1 ν.2.1) +
          (U * r ν + lowerOf rad T p u.P (((c + ν.1.1 : ℕ)) : ZMod p) (u.pt ν) (oth ν)) := by
      rw [e]; ring
    exact Nat.add_left_cancel e2
  unfold Stage.val newVal markVal
  have e3 : (u.restep step shift h1 h2 h3).U₂ = U * F₂ := hU₂
  have e4 : (u.restep step shift h1 h2 h3).lower ν = u.lower ν := rfl
  have e5 : lowerOf rad T p (u.restep step shift h1 h2 h3).P (((c + ν.1.1 : ℕ)) : ZMod p)
      ((u.restep step shift h1 h2 h3).pt ν) (oth ν) =
      lowerOf rad T p u.P (((c + ν.1.1 : ℕ)) : ZMod p) (u.pt ν) (oth ν) := rfl
  rw [e3, e4, hl, e5]
  simp only [Nat.add_sub_cancel_left]
  ring

end CillerueloQuasiSidon
