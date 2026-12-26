import Conjectures.CillerueloQuasiSidon.StageGenLast
import Conjectures.CillerueloQuasiSidon.StagePlanePathWait
import Conjectures.CillerueloQuasiSidon.StageSwap02Path
import Mathlib.Tactic

/-!
# One whole generation

`generation_step`: from a ready options stage `s` of a generation (plane `P`, label prime `p`, `n`
labels) at a large level, a path `Stage.Path0 C e s.swap02 w.swap02` leads to the exchanged ready
options stage `w` of the next generation (label prime `L`, `m` labels, the new plane `P'` of
`exists_plane_path_wait`, the options `q'`, `Rd'`, `R1`, `lam'`, `A'` of the consolidation), at a
level at least `s.h + Nw` for any `Nw` given in advance. The next generation, including its data
`P' q' lam' A'`, does not depend on `s` or `Nw`; this is what lets the next step choose `Nw` large
against its own thresholds. The chain is: waiting (`exists_plane_path_wait`), the insertion and
change of plane, the line and the two labels, the leave stage, the unchanged stages and the stage
with periodic digits, and the junction (`exists_last_path`).
-/

open Finset

namespace CillerueloQuasiSidon

set_option maxHeartbeats 16000000 in
theorem generation_step (e W W' : ℕ) (hW3 : 3 ≤ W) (hW4' : 4 ≤ W') (heW : e ≤ W) (heW' : e ≤ W')
    (ε : ℝ) (hε : 0 < ε) (ε' : ℝ) (hε' : 0 < ε') (hεε : ε' ≤ ε) (p : ℕ) [Fact p.Prime]
    (hp3 : 3 ≤ p) (n K : ℕ) (hn : 2 ≤ n) (h6n : 6 * n ≤ p) (hK : p ≤ K * n) (a : ℕ)
    (hap : 46 * p ≤ a * n) (hWn : 448 * n * n ≤ 2 ^ W) (hWn' : 448 * n * n ≤ 2 ^ W')
    (hn4' : n ≤ 4 ^ W') (Hs Nd : ℕ) (hHs : 1 ≤ Hs) (hpNd : p ≤ Nd)
    (Hs₂ Nd₂ : ℕ) (hHs₂ : 1 ≤ Hs₂) (hpNd₂ : p ≤ Nd₂) (hNd12 : Nd ≤ Nd₂)
    (P M Z : ℕ) [Fact P.Prime] (d : ℕ → ℤ × ℤ) (hSecP : SecPlane P M Z d W ε Hs Nd)
    (hdetNd : ∀ i < Nd, ∀ j < Nd, i ≠ j → det2 (dirZ P d i) (dirZ P d j) ≠ 0)
    (q Rd : ℕ) [Fact q.Prime] (lam : ZMod q) (hlam : lam ≠ 0) (R k : ℕ) (hk : 0 < k)
    (hRpos : 0 < R) (hRq : R ≤ q) (hRd : 2 * q ≤ Rd) (hRd16 : Rd ≤ 512 * R ^ 2)
    (hRd256 : 256 * R ^ 2 ≤ Rd)
    (Bs0 U V Av A0 A1 A2 A3 : ℕ → ℕ)
    (oS0 : OptSteps q R k Bs0) (oU : OptSteps q R k U) (oVV : OptSteps q R k V)
    (pSU : OptStepsPair q R k Bs0 U) (pUV : OptStepsPair q R k U V) (pVU : OptStepsPair q R k V U)
    (pUA : OptStepsPair q R k U Av) (pVA : OptStepsPair q R k V Av)
    (oV : OptSteps q R k Av) (oV0 : OptStepsPair q R k Av A0)
    (o0 : OptSteps q R k A0) (o1 : OptSteps q R k A1) (o2 : OptSteps q R k A2)
    (o3 : OptSteps q R k A3) (o01 : OptStepsPair q R k A0 A1) (o12 : OptStepsPair q R k A1 A2)
    (o23 : OptStepsPair q R k A2 A3)
    (he : 1 / (n : ℝ) + 1 / n + 2 * ε + ((n / k + 1 : ℕ) : ℝ) / n ≤ 1 / (e + 1))
    (heL : 1 / (n : ℝ) + 1 / n + 1 / n + 2 * ε + ((n / k + 1 : ℕ) : ℝ) / n ≤ 1 / (e + 1))
    (L : ℕ) [Fact L.Prime] (S E K' cu n₃ K₃ m0 : ℕ) (hS1 : 1 ≤ S) (hSH : S ≤ Hs₂) (hSE : S ≤ E)
    (hEK : E ≤ K' * S) (hKS : K' * S ≤ 4 * L) (hLE : 2 * L ≤ E) (hEQ : E ≤ 4 * L * P)
    (hRS : 4 * L ^ 2 ≤ E ^ 2) (hLS : 6 * n + 2 * S ≤ L) (hcuS : 3 * n + S ≤ cu)
    (het : 1 / (n : ℝ) + (if S = 1 then (0 : ℝ) else 1 / S) + 1 / n + 2 * ε +
      ((n / k + 1 : ℕ) : ℝ) / n ≤ 1 / (e + 1))
    (hn₃ : 2 ≤ n₃) (hn₃4 : n₃ ≤ 4 ^ W') (hLN : L ≤ Nd) (hK₃ : 6 * L ≤ K₃ * n₃)
    (hK₃S : K₃ * n₃ ≤ 11 * (K' * S)) (hm0 : 6 * n ≤ m0)
    (hev : 1 / (n₃ : ℝ) + 1 / n₃ + 1 / n₃ + 2 * ε + ((n₃ / k + 1 : ℕ) : ℝ) / n₃ ≤ 1 / (e + 1))
    (N : ℕ) (hN : 1 ≤ N) (hcuNd : cu + (N + 2) * n₃ ≤ Nd) (hcuL : cu + (N + 2) * n₃ ≤ L)
    (hmp : m0 + (N + 2) * n₃ ≤ p)
    (C1 C2 C3 C4 : ℕ → ℕ) (Bn : ℕ → ℕ → ℕ)
    (p01 : OptStepsPair q R k A2 C1) (c1 : OptSteps q R k C1) (c2 : OptSteps q R k C2)
    (c3 : OptSteps q R k C3) (c4 : OptSteps q R k C4)
    (p12 : OptStepsPair q R k C1 C2) (p23 : OptStepsPair q R k C2 C3)
    (p34 : OptStepsPair q R k C3 C4)
    (oBn : ∀ i, i ≤ N → OptSteps q R k (Bn i)) (p4B : OptStepsPair q R k C4 (Bn 0))
    (pBp : ∀ i, i < N → OptStepsPair q R k (Bn i) (Bn (i + 1)))
    (nT : ℕ) (hnT0 : 0 < nT) (hnT : nT ≤ n₃) (kF : ℕ)
    (Al : ℕ → ℕ) (oL : OptSteps q R nT Al) (oX : OptStepsCross q R k nT (Bn N) Al)
    (hevP : 1 / (n₃ : ℝ) + 1 / n₃ + 1 / n₃ + 2 * ε + ((n₃ / nT + 1 : ℕ) : ℝ) / n₃ +
      ((n₃ / kF + 1 : ℕ) : ℝ) / n₃ ≤ 1 / (e + 1))
    (m : ℕ) (hm2 : 2 ≤ m) (hm3 : 3 * m ≤ L) (hm4 : m ≤ 4 ^ W') (Kn a' : ℕ) (hKn : L ≤ Kn * m)
    (ha' : 46 * L ≤ a' * m) (hcs1 : m ≤ cu + (N + 1) * n₃) (hcs2 : cu + (N + 1) * n₃ + n₃ ≤ 2 * m)
    (hkF : 0 < kF) (hnT8 : 8 * kF ≤ nT) (hN0 : consN0 kF ≤ 32 * (p * P * R)) (C : ℝ)
    (hC1 : 1024 * (a : ℝ) * K' + 1024 * K₃ ≤ C) (hC2 : 64 * (a' : ℝ) ≤ C)
    (hfr' : 1 / (m : ℝ) + 2 * ε' + ((m / kF + 1 : ℕ) : ℝ) / m ≤ 1 / (e + 1))
    (hDD : a' * m ≤ 4 * K₃ * n₃) (Bd : ℕ) :
    ∃ (P' M' Z' : ℕ) (d' : ℕ → ℤ × ℤ) (hP' : P'.Prime) (q' : ℕ) (hq' : q'.Prime)
      (Rd' R1 : ℕ) (lam' : ZMod q') (A' : ℕ → ℕ),
      max P Bd < P' ∧ SecPlane P' M' Z' d' W' ε' Hs₂ Nd₂ ∧
      (haveI := Fact.mk hP'; ∀ i < Nd₂, ∀ j < Nd₂, i ≠ j →
        det2 (dirZ P' d' i) (dirZ P' d' j) ≠ 0) ∧
      lam' ≠ 0 ∧ OptSteps q' R1 kF A' ∧ 2 * q' ≤ Rd' ∧ 256 * R1 ^ 2 ≤ Rd' ∧ Rd' ≤ 512 * R1 ^ 2 ∧
      R1 ≤ q' ∧ 0 < R1 ∧ R1 = 4 * (p * P * R) ∧ Rd' = 16 * p ^ 2 * P ^ 2 * Rd ∧
      64 * R1 ^ 2 < q' ∧ (∀ r < kF, 8 * R1 < A' r ∧ A' r ≤ 32 * R1 ∧ (A' r).Prime) ∧
      ∃ H : ℕ, ∀ (Nw j : ℕ) (bs s : Stage),
        ReadyStageOpt p a P M Z d W ε n j q Rd R k lam Bs0 bs s → H ≤ s.h →
        ∃ b w : Stage, s.h + Nw ≤ w.h ∧
          (haveI := Fact.mk hP'; haveI := Fact.mk hq';
            ReadyStageOpt L a' P' M' Z' d' W' ε' m 2 q' Rd' R1 kF lam' A' b w) ∧
          Stage.Path0 C e s.swap02 w.swap02 := by
  classical
  have hp : p.Prime := Fact.out
  have hdet : ∀ i < p, ∀ j < p, i ≠ j → det2 (dirZ P d i) (dirZ P d j) ≠ 0 :=
    fun i hi j hj => hdetNd i (by omega) j (by omega)
  have hC : ClassData p P M Z d W ε n K := hSecP.classData hHs p hp hp3 hpNd n K hn hK
  have hK'1 : 1 ≤ K' := by
    rcases Nat.eq_zero_or_pos K' with h | h
    · subst h; omega
    · exact h
  have h256C : 256 * (a : ℝ) ≤ C := by
    have h1 : (1 : ℝ) ≤ K' := by exact_mod_cast hK'1
    have h2 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    have h3 : (0 : ℝ) ≤ K₃ := Nat.cast_nonneg K₃
    nlinarith
  obtain ⟨P', M', Z', d', hP', hPP, hSec, hdetN', hSec', Hpl, hpl⟩ := exists_plane_path_wait e W W'
    hW3 (by omega) heW heW' ε hε ε' hε' hεε p hp hp3 n K hn (by omega) hK a hap hWn hn4' Hs₂ Nd₂ hHs₂
    hpNd₂ P M Z d hdet hC q Rd lam hlam R k hk hRpos hRq hRd hRd16 Bs0 U V Av A0 A1 A2 A3 oS0 oU oVV
    pSU pUV pVU pUA pVA oV oV0 o0 o1 o2 o3 o01 o12 o23 (by
      have : (0 : ℝ) ≤ 1 / n := by positivity
      linarith) Bd
  have : Fact P'.Prime := ⟨hP'⟩
  obtain ⟨q', hq', Rd', R1, lam', A', hlam', hOS, h2q, h256, h512, hRq', hR1pos, hR1, hRd'e, hq1,
    hAr, Hl, hl⟩ := exists_last_path a e W' hW4' heW' ε p n K hn h6n hK hWn' hn4' k hk heL P' M' Z' d'
    Hs₂ Nd hHs₂ hpNd (hSec.mono_bounds le_rfl hNd12)
    (fun i hi j hj => hdetN' i (by omega) j (by omega)) P d hdetNd L S E K' cu n₃ K₃ m0 hS1 hSH hSE hEK hKS hLE hEQ hRS hLS
    hcuS het hn₃ hn₃4 hLN hK₃ hK₃S hm0 hev N hN hcuNd hcuL hmp q Rd lam hlam R hRpos hRq hRd hap
    hRd16 A2 C1 C2 C3 C4 Bn o2 c1 c2 c3 c4 oBn p01 p12 p23 p34 p4B pBp nT hnT0 hnT kF Al oL oX hevP
    ε' (hSec'.mono_bounds le_rfl hNd12) m hm2 hm3 hm4 Kn a' hKn ha' hcs1 hcs2 hRd256 hkF hnT8 hN0 C hC1 hC2 hfr' hDD
  refine ⟨P', M', Z', d', hP', q', hq', Rd', R1, lam', A', hPP, hSec', hdetN', hlam', hOS, h2q,
    h256, h512, hRq', hR1pos, hR1, hRd'e, hq1, hAr, max Hpl Hl, fun Nw j bs s hs hH => ?_⟩
  obtain ⟨t, hpath, ht, hth⟩ := hpl (Nw + Hl) j bs s hs (by omega)
  obtain ⟨b, w, hwh, hw, hp0⟩ := hl 1 t ht (by omega)
  refine ⟨b, w, by omega, hw, ?_⟩
  exact Relation.TransGen.trans ((hpath.mono h256C le_rfl).swap02.toPath0) hp0


end CillerueloQuasiSidon
