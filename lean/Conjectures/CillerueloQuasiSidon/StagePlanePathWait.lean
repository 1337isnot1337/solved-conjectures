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
theorem exists_plane_path_wait (e W W' : ℕ) (hW3 : 3 ≤ W) (hW3' : 3 ≤ W') (heW : e ≤ W)
    (heW' : e ≤ W') (ε : ℝ) (hε : 0 < ε) (ε' : ℝ) (hε' : 0 < ε') (hεε : ε' ≤ ε) (p : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) (n K : ℕ)
    (hn : 2 ≤ n) (h3n : 3 * n ≤ p) (hK : p ≤ K * n) (a : ℕ) (hap : 46 * p ≤ a * n)
    (hWn : 448 * n * n ≤ 2 ^ W) (hn4' : n ≤ 4 ^ W') (Hs Nd : ℕ) (hHs : 1 ≤ Hs) (hpNd : p ≤ Nd)
    (P M Z : ℕ) [Fact P.Prime] (d : ℕ → ℤ × ℤ)
    (hdet : ∀ i < p, ∀ j < p, i ≠ j → det2 (dirZ P d i) (dirZ P d j) ≠ 0)
    (hC : ClassData p P M Z d W ε n K)
    (q Rd : ℕ) [Fact q.Prime] (lam : ZMod q) (hlam : lam ≠ 0) (R k : ℕ) (hk : 0 < k)
    (hRpos : 0 < R) (hRq : R ≤ q) (hRd : 2 * q ≤ Rd) (hRd16 : Rd ≤ 512 * R ^ 2)
    (Bs0 U V Av A0 A1 A2 A3 : ℕ → ℕ)
    (oS0 : OptSteps q R k Bs0) (oU : OptSteps q R k U) (oVV : OptSteps q R k V)
    (pSU : OptStepsPair q R k Bs0 U) (pUV : OptStepsPair q R k U V) (pVU : OptStepsPair q R k V U)
    (pUA : OptStepsPair q R k U Av) (pVA : OptStepsPair q R k V Av)
    (oV : OptSteps q R k Av) (oV0 : OptStepsPair q R k Av A0)
    (o0 : OptSteps q R k A0) (o1 : OptSteps q R k A1) (o2 : OptSteps q R k A2)
    (o3 : OptSteps q R k A3) (o01 : OptStepsPair q R k A0 A1) (o12 : OptStepsPair q R k A1 A2)
    (o23 : OptStepsPair q R k A2 A3)
    (he : 1 / (n : ℝ) + 1 / n + 2 * ε + ((n / k + 1 : ℕ) : ℝ) / n ≤ 1 / (e + 1)) (Bd : ℕ) :
    ∃ (P' M' Z' : ℕ) (d' : ℕ → ℤ × ℤ) (hP' : P'.Prime), max P Bd < P' ∧
      SecPlane P' M' Z' d' W' ε Hs Nd ∧
      (haveI := Fact.mk hP'; ∀ i < Nd, ∀ j < Nd, i ≠ j → det2 (dirZ P' d' i) (dirZ P' d' j) ≠ 0) ∧
      SecPlane P' M' Z' d' W' ε' Hs Nd ∧ ∃ H : ℕ, ∀ (Nw j : ℕ) (bs s : Stage),
      ReadyStageOpt p a P M Z d W ε n j q Rd R k lam Bs0 bs s → H ≤ s.h →
        ∃ t : Stage, Stage.Path (256 * (a : ℝ)) e s t ∧
          LineStartOpt p a P' M' Z' P d' d W' ε n K 1 q Rd R k lam A2 t ∧ s.h + Nw ≤ t.h := by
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
  let Bs : ℕ → ℕ → ℕ := fun c => if c = 0 then Bs0 else if c = 1 then U else V
  let ix : ℕ → ℕ := fun i => if i = 0 then 0 else if i % 2 = 1 then 1 else 2
  have hoS : ∀ c ≤ 2, OptSteps q R k (Bs c) := by
    intro c hc
    interval_cases c <;> simp [Bs, oS0, oU, oVV]
  have hexall : ∀ c, ∃ H : ℕ, c ≤ 2 → ∀ h, H ≤ h → ∀ s, ∃ b u : Stage, u.h = h ∧
      ReadyStageOpt p a P M Z d W ε n s q Rd R k lam (Bs c) b u := by
    intro c
    by_cases hi : c ≤ 2
    · obtain ⟨H, hH⟩ := exists_readyStageOpt hC hW3 hn h3n hp3 hn4 q Rd lam hlam R k hk hRpos hRq hRd
        (Bs c) (hoS c hi).hco (hoS c hi).hAR (hoS c hi).hAq a hap hRd16
      exact ⟨H, fun _ => hH⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose Hf hHf using hexall
  have hbr : ∀ c, ∃ H : ℕ, 1 ≤ c → c ≤ 2 → ∀ (j' : ℕ) (bq qs : Stage), j' % 3 = 0 →
      ReadyStageOpt p a P M Z d W ε n j' q Rd R k lam (Bs c) bq qs → H ≤ qs.h →
      ∀ r : Stage, r.h = qs.h + W + W → r.W = W → r.n = n →
      InsertionTargetOpt p a P M Z d n q Rd R k lam A0
        (stepFun n (2 ^ (qs.h + W) / (32 * a * n * P * R))) r →
      ∃ v : Stage, Stage.Link (64 * (a : ℝ)) e qs v ∧ Stage.Step e v r ∧ v.h = qs.h + W := by
    intro c
    by_cases hi : 1 ≤ c ∧ c ≤ 2
    · have hpv : OptStepsPair q R k (Bs c) Av := by
        have : c = 1 ∨ c = 2 := by omega
        rcases this with h | h <;> subst h <;> simp [Bs, pUA, pVA]
      obtain ⟨H, hH⟩ := exists_bridge_opt e W hW3 heW ε p hp3 n K hn h3n hn4 a hap P M Z d hdet hC
        q Rd lam hlam R k hk hRpos hRq hRd hRd16 (Bs c) Av A0 (hoS c hi.2) oV (o0) hpv oV0 he0
      exact ⟨H, fun _ _ => hH⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hi⟩
  choose Hb hHb using hbr
  obtain ⟨P', M', Z', d', hP', hPP, ⟨hdet', hC', hSec, hdetNd, hSec'⟩, H₂, hgen⟩ := exists_plane_generation_opt
    W W' hW3 hW3' ε hε ε' hε' hεε p hp hp3 n K hn h3n hK a hap hWn hn4' Hs Nd hHs hpNd P M Z d hdet hC q Rd lam
    hlam R k hk hRpos hRq hRd hRd16 A0 A1 A2 A3 o0 o1 o2 o3 o01 o12 o23 Bd
  have : Fact P'.Prime := ⟨hP'⟩
  obtain ⟨h₁, hb⟩ := boundary_hyps_large W n a (n * P * R) hW3 hDpos
  set C₀ := (2 * P') ^ 2 * n.factorial + 32 * n * n with hC₀
  refine ⟨P', M', Z', d', hP', hPP, hSec, hdetNd, hSec', Hf 0 + Hf 1 + Hf 2 + Hb 1 + Hb 2 + H₂ + h₁
    + (32 * a * n * P * R * (C₀ + 1) + 1), fun Nw j bs s hs hH => ?_⟩
  have hs0 : Hf 0 ≤ s.h := by omega
  -- waiting up to a stage of class `0`, of length `N`
  obtain ⟨N, hNdef⟩ : ∃ N, N = (3 - j % 3) + 3 * Nw := ⟨_, rfl⟩
  have hN : 0 < N := by omega
  have hNW : Nw ≤ N * W := by
    have h1 : Nw ≤ N := by omega
    exact le_trans h1 (Nat.le_mul_of_pos_right _ (by omega))
  let Bf : ℕ → ℕ → ℕ := fun i => Bs (ix i)
  have hix : ∀ i, ix i ≤ 2 := by
    intro i; simp only [ix]; split_ifs <;> omega
  have hBf0 : Bf 0 = Bs0 := by simp [Bf, ix, Bs]
  have oBf : ∀ i ≤ N, OptSteps q R k (Bf i) := fun i _ => hoS (ix i) (hix i)
  have oBpf : ∀ i < N, OptStepsPair q R k (Bf i) (Bf (i + 1)) := by
    intro i _
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · subst h0; simpa [Bf, ix, Bs] using pSU
    · rcases Nat.mod_two_eq_zero_or_one i with h2 | h2
      · have e1 : ix i = 2 := by simp [ix, h2]; omega
        have e2 : ix (i + 1) = 1 := by simp [ix]; omega
        simpa [Bf, e1, e2, Bs] using pVU
      · have e1 : ix i = 1 := by simp [ix, h2]; omega
        have e2 : ix (i + 1) = 2 := by simp [ix]; omega
        simpa [Bf, e1, e2, Bs] using pUV
  have hs' : ReadyStageOpt p a P M Z d W ε n j q Rd R k lam (Bf 0) bs s := by rw [hBf0]; exact hs
  obtain ⟨bq, qs, hq, qh, hpath⟩ := ReadyStageOpt.exists_path (e := e) (j := j) (W := W) (ε := ε)
    hlam hk hRq hap hRd16 hn hp3 h3n hdet (by omega) heW he0 Bf N (Hf 0 + Hf 1 + Hf 2)
    oBf oBpf
    (fun i hi h hh s' => hHf (ix i) (hix i) h (by
      have := hix i
      interval_cases hc : ix i <;> omega) s') hs' (by omega) hN
  have hqh : s.h ≤ qs.h := by
    have := Nat.zero_le (N * W); omega
  have hj3 : (j + N) % 3 = 0 := by omega
  have hixN : 1 ≤ ix N ∧ ix N ≤ 2 := by
    have := hix N
    simp only [ix]; split_ifs <;> omega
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
  have hHbN : Hb (ix N) ≤ Hb 1 + Hb 2 := by
    rcases (by omega : ix N = 1 ∨ ix N = 2) with h | h <;> rw [h] <;> omega
  obtain ⟨v, hqv, hvr, vh⟩ := hHb (ix N) hixN.1 hixN.2 (j + N) bq qs hj3 hq (by omega)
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
