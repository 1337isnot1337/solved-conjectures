import Conjectures.CillerueloQuasiSidon.StageBridgeOpt
import Mathlib.Tactic

/-!
# The insertion and change of plane from a ready stage with options

`exists_plane_path_from_opt` is `exists_plane_path_from` for stages with an options position `2`:
from every `ReadyStageOpt` stage `s` at a large level a path of stages of quality `e` leads to a
`LineStartOpt` stage `t` of width `W'` in a new plane. The path is the waiting chain
(`ReadyStageOpt.exists_path`), the older stage `v` of the insertion (`exists_bridge_opt`) and the
stages `r`, `s₁`, `t` of `exists_plane_generation_opt`.

The option steps of the consecutive stages are the sets `B 0, …, B 3` (the waiting chain, whose
length is `3 - j % 3`), `Av` (the older stage `v`) and `A0, A1, A2, A3` (the stages of the plane
change), each a set of `OptSteps`, consecutive ones in `OptStepsPair`.
-/

open Finset

namespace CillerueloQuasiSidon

set_option maxHeartbeats 4000000 in
/-- **The insertion and change of plane from a given ready stage, with options.** -/
theorem exists_plane_path_from_opt (e W W' : ℕ) (hW3 : 3 ≤ W) (hW3' : 3 ≤ W') (heW : e ≤ W)
    (heW' : e ≤ W') (ε : ℝ) (hε : 0 < ε) (ε' : ℝ) (hε' : 0 < ε') (hεε : ε' ≤ ε) (p : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) (n K : ℕ)
    (hn : 2 ≤ n) (h3n : 3 * n ≤ p) (hK : p ≤ K * n) (a : ℕ) (hap : 46 * p ≤ a * n)
    (hWn : 448 * n * n ≤ 2 ^ W) (hn4' : n ≤ 4 ^ W') (Hs Nd : ℕ) (hHs : 1 ≤ Hs) (hpNd : p ≤ Nd)
    (P M Z : ℕ) [Fact P.Prime] (d : ℕ → ℤ × ℤ)
    (hdet : ∀ i < p, ∀ j < p, i ≠ j → det2 (dirZ P d i) (dirZ P d j) ≠ 0)
    (hC : ClassData p P M Z d W ε n K)
    (q Rd : ℕ) [Fact q.Prime] (lam : ZMod q) (hlam : lam ≠ 0) (R k : ℕ) (hk : 0 < k)
    (hRpos : 0 < R) (hRq : R ≤ q) (hRd : 2 * q ≤ Rd) (hRd16 : Rd ≤ 512 * R ^ 2)
    (B : ℕ → ℕ → ℕ) (Av A0 A1 A2 A3 : ℕ → ℕ)
    (oB : ∀ i ≤ 3, OptSteps q R k (B i)) (oBp : ∀ i < 3, OptStepsPair q R k (B i) (B (i + 1)))
    (oBv : ∀ i, 1 ≤ i → i ≤ 3 → OptStepsPair q R k (B i) Av)
    (oV : OptSteps q R k Av) (oV0 : OptStepsPair q R k Av A0)
    (o0 : OptSteps q R k A0) (o1 : OptSteps q R k A1) (o2 : OptSteps q R k A2)
    (o3 : OptSteps q R k A3) (o01 : OptStepsPair q R k A0 A1) (o12 : OptStepsPair q R k A1 A2)
    (o23 : OptStepsPair q R k A2 A3)
    (he : 1 / (n : ℝ) + 1 / n + 2 * ε + ((n / k + 1 : ℕ) : ℝ) / n ≤ 1 / (e + 1)) (Bd : ℕ) :
    ∃ (P' M' Z' : ℕ) (d' : ℕ → ℤ × ℤ) (hP' : P'.Prime), max P Bd < P' ∧
      SecPlane P' M' Z' d' W' ε Hs Nd ∧
      (haveI := Fact.mk hP'; ∀ i < Nd, ∀ j < Nd, i ≠ j → det2 (dirZ P' d' i) (dirZ P' d' j) ≠ 0) ∧
      SecPlane P' M' Z' d' W' ε' Hs Nd ∧ ∃ H : ℕ, ∀ j (bs s : Stage),
      ReadyStageOpt p a P M Z d W ε n j q Rd R k lam (B 0) bs s → H ≤ s.h →
        ∃ t : Stage, Stage.Path (256 * (a : ℝ)) e s t ∧
          LineStartOpt p a P' M' Z' P d' d W' ε n K 1 q Rd R k lam A2 t ∧ s.h < t.h := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have hn4 : n ≤ 4 ^ W := by
    have h1 : n ≤ 2 ^ W := by
      have : n ≤ 448 * n * n := by nlinarith
      omega
    exact le_trans h1 (Nat.pow_le_pow_left (by norm_num) W)
  have hp0 : 0 < p := hp.pos
  have hP0 : 0 < P := (Fact.out : P.Prime).pos
  have hapos : 0 < a := opt_a_pos hp0 hap
  have hDpos : 0 < 32 * a * (n * P * R) := by positivity
  have hE : 32 * a * (n * P * R) = 32 * a * n * P * R := by ring
  have hD : 0 < 32 * a * n * P * R := by rw [← hE]; exact hDpos
  have he0 : 1 / (n : ℝ) + 2 * ε + ((n / k + 1 : ℕ) : ℝ) / n ≤ 1 / (e + 1) := by
    have : (0 : ℝ) ≤ 1 / n := by positivity
    linarith
  have hexall : ∀ i, ∃ H : ℕ, i ≤ 3 → ∀ h, H ≤ h → ∀ s, ∃ b u : Stage, u.h = h ∧
      ReadyStageOpt p a P M Z d W ε n s q Rd R k lam (B i) b u := by
    intro i
    by_cases hi : i ≤ 3
    · obtain ⟨H, hH⟩ := exists_readyStageOpt hC hW3 hn h3n hp3 hn4 q Rd lam hlam R k hk hRpos hRq hRd
        (B i) (oB i hi).hco (oB i hi).hAR (oB i hi).hAq a hap hRd16
      exact ⟨H, fun _ => hH⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose Hf hHf using hexall
  have hbr : ∀ i, ∃ H : ℕ, 1 ≤ i → i ≤ 3 → ∀ (j' : ℕ) (bq qs : Stage), j' % 3 = 0 →
      ReadyStageOpt p a P M Z d W ε n j' q Rd R k lam (B i) bq qs → H ≤ qs.h →
      ∀ r : Stage, r.h = qs.h + W + W → r.W = W → r.n = n →
      InsertionTargetOpt p a P M Z d n q Rd R k lam A0
        (stepFun n (2 ^ (qs.h + W) / (32 * a * n * P * R))) r →
      ∃ v : Stage, Stage.Link (64 * (a : ℝ)) e qs v ∧ Stage.Step e v r ∧ v.h = qs.h + W := by
    intro i
    by_cases hi : 1 ≤ i ∧ i ≤ 3
    · obtain ⟨H, hH⟩ := exists_bridge_opt e W hW3 heW ε p hp3 n K hn h3n hn4 a hap P M Z d hdet hC
        q Rd lam hlam R k hk hRpos hRq hRd hRd16 (B i) Av A0 (oB i hi.2) oV o0 (oBv i hi.1 hi.2) oV0 he0
      exact ⟨H, fun _ _ => hH⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hi⟩
  choose Hb hHb using hbr
  obtain ⟨P', M', Z', d', hP', hPP, ⟨hdet', hC', hSec, hdetNd, hSec'⟩, H₂, hgen⟩ := exists_plane_generation_opt
    W W' hW3 hW3' ε hε ε' hε' hεε p hp hp3 n K hn h3n hK a hap hWn hn4' Hs Nd hHs hpNd P M Z d hdet hC q Rd lam
    hlam R k hk hRpos hRq hRd hRd16 A0 A1 A2 A3 o0 o1 o2 o3 o01 o12 o23 Bd
  have : Fact P'.Prime := ⟨hP'⟩
  obtain ⟨h₁, hb⟩ := boundary_hyps_large W n a (n * P * R) hW3 hDpos
  set C₀ := (2 * P') ^ 2 * n.factorial + 32 * n * n with hC₀
  refine ⟨P', M', Z', d', hP', hPP, hSec, hdetNd, hSec', Hf 0 + Hf 1 + Hf 2 + Hf 3 + Hb 1 + Hb 2 + Hb 3 + H₂ + h₁
    + (32 * a * n * P * R * (C₀ + 1) + 1), fun j bs s hs hH => ?_⟩
  have hs0 : Hf 0 ≤ s.h := by omega
  -- waiting up to a stage of class `0`
  have hN : 0 < 3 - j % 3 := by omega
  obtain ⟨bq, qs, hq, qh, hpath⟩ := ReadyStageOpt.exists_path (e := e) (j := j) (W := W) (ε := ε)
    hlam hk hRq hap hRd16 hn hp3 h3n hdet (by omega) heW he0 B (3 - j % 3) (Hf 0 + Hf 1 + Hf 2 + Hf 3)
    (fun i hi => oB i (by omega)) (fun i hi => oBp i (by omega))
    (fun i hi h hh s' => hHf i (by omega) h (by
      have : Hf i ≤ Hf 0 + Hf 1 + Hf 2 + Hf 3 := by
        have : i ≤ 3 := by omega
        interval_cases i <;> omega
      omega) s') hs (by omega) hN
  have hqh : s.h ≤ qs.h := by
    have := Nat.zero_le ((3 - j % 3) * W); omega
  have hj3 : (j + (3 - j % 3)) % 3 = 0 := by omega
  have hbi : 1 ≤ 3 - j % 3 ∧ 3 - j % 3 ≤ 3 := by omega
  obtain ⟨b1, b2, b3, b4⟩ := hb (qs.h + W) (by omega)
  rw [hE] at b1 b2 b3 b4
  set X := 2 ^ (qs.h + W) / (32 * a * n * P * R) with hX
  obtain ⟨cstep, -⟩ := stepFun_spec b1
  have eh : qs.h + W + W - W = qs.h + W := by omega
  have hXbig : C₀ + 1 ≤ X := by
    refine (Nat.le_div_iff_mul_le hD).2 ?_
    rw [mul_comm]
    exact le_trans (by omega : 32 * a * n * P * R * (C₀ + 1) ≤ qs.h + W)
      (Nat.lt_two_pow_self).le
  obtain ⟨r, s₁, t, -, ⟨r_h, r_W, r_n, -, -, r_Cv, r_frac, rt⟩, ⟨sh, sW, -, -, -, sC, sf⟩,
    ⟨th, tW, -, -, -, tC, tf, tline⟩, -, hrr, hrs, -, hts, hst, -, -, -⟩ :=
    hgen (qs.h + W + W) (by omega) (stepFun n X)
      (fun l hl => ⟨(cstep l hl).1, by have := (cstep l hl).2.1; omega⟩)
  have hHbN : Hb (3 - j % 3) ≤ Hb 1 + Hb 2 + Hb 3 := by
    rcases (by omega : 3 - j % 3 = 1 ∨ 3 - j % 3 = 2 ∨ 3 - j % 3 = 3) with h | h | h <;>
      rw [h] <;> omega
  obtain ⟨v, hqv, hvr, vh⟩ := hHb (3 - j % 3) hbi.1 hbi.2 (j + (3 - j % 3)) bq qs hj3 hq (by omega)
    r (by omega) r_W r_n (by rw [← hX]; exact rt)
  have hle : (64 : ℝ) * a ≤ 256 * a := by
    have : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    linarith
  have hfr1 : r.frac ≤ 1 / ((e : ℝ) + 1) := by rw [r_frac]; exact he0
  have hpt : Stage.Path (256 * (a : ℝ)) e s t := by
    refine ((((hpath.mono hle le_rfl).tail ⟨hqv.1, hqv.2.mono hle le_rfl⟩).tail ⟨hvr, ?_⟩).tail
      ⟨Stage.step_of_crs e (by omega) hrr hrs, ?_⟩).tail ⟨Stage.step_of_crs e (by omega) hts hst, ?_⟩
    · refine ⟨?_, by omega, by omega, hfr1⟩
      rw [r_Cv]; push_cast; linarith
    · refine ⟨?_, by omega, by omega, by rw [sf]; exact he⟩
      rw [sC]; push_cast; linarith
    · refine ⟨?_, by omega, by omega, by rw [tf]; exact he⟩
      rw [tC]; push_cast; linarith
  exact ⟨t, hpt, tline, by omega⟩


end CillerueloQuasiSidon
