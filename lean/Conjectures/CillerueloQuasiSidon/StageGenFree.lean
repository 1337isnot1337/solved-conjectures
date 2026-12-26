import Conjectures.CillerueloQuasiSidon.StageGenStep
import Mathlib.Tactic

/-!
# The hypotheses of one generation as a structure

`GenFree C e p a P M Z d W n K ε q Rd R k lam Bs0 Hs Nd` collects every hypothesis and every free
parameter of `generation_step` that is not part of the state of the generation: the width `W'`,
the error `ε'`, the label prime `L` and the number `m` of labels of the next generation, the
sets of option steps of the path, the parameters of the unchanged stages and of the consolidation.
`GenFree.step` is `generation_step` for them. The state of the generation (its label prime `p`,
plane `P`, options `q`, `Rd`, `R`, `lam`, `Bs0`, ...) enters as arguments.
-/

open Finset

namespace CillerueloQuasiSidon

structure GenFree (C : ℝ) (e : ℕ) (p a P M Z : ℕ) [Fact p.Prime] [Fact P.Prime]
    (d : ℕ → ℤ × ℤ) (W n K : ℕ) (ε : ℝ) (q Rd R k : ℕ) [Fact q.Prime] (lam : ZMod q)
    (Bs0 : ℕ → ℕ) (Hs Nd : ℕ) where
  W' : ℕ
  hW3 : 3 ≤ W
  hW4' : 4 ≤ W'
  heW : e ≤ W
  heW' : e ≤ W'
  hε : 0 < ε
  ε' : ℝ
  hε' : 0 < ε'
  hεε : ε' ≤ ε
  hp3 : 3 ≤ p
  hn : 2 ≤ n
  h6n : 6 * n ≤ p
  hK : p ≤ K * n
  hap : 46 * p ≤ a * n
  hWn : 448 * n * n ≤ 2 ^ W
  hWn' : 448 * n * n ≤ 2 ^ W'
  hn4' : n ≤ 4 ^ W'
  hHs : 1 ≤ Hs
  hpNd : p ≤ Nd
  Hs₂ : ℕ
  Nd₂ : ℕ
  hHs₂ : 1 ≤ Hs₂
  hpNd₂ : p ≤ Nd₂
  hNd12 : Nd ≤ Nd₂
  hSecP : SecPlane P M Z d W ε Hs Nd
  hdetNd : ∀ i < Nd, ∀ j < Nd, i ≠ j → det2 (dirZ P d i) (dirZ P d j) ≠ 0
  hlam : lam ≠ 0
  hk : 0 < k
  hRpos : 0 < R
  hRq : R ≤ q
  hRd : 2 * q ≤ Rd
  hRd16 : Rd ≤ 512 * R ^ 2
  hRd256 : 256 * R ^ 2 ≤ Rd
  U : ℕ → ℕ
  V : ℕ → ℕ
  Av : ℕ → ℕ
  A0 : ℕ → ℕ
  A1 : ℕ → ℕ
  A2 : ℕ → ℕ
  A3 : ℕ → ℕ
  oS0 : OptSteps q R k Bs0
  oU : OptSteps q R k U
  oVV : OptSteps q R k V
  pSU : OptStepsPair q R k Bs0 U
  pUV : OptStepsPair q R k U V
  pVU : OptStepsPair q R k V U
  pUA : OptStepsPair q R k U Av
  pVA : OptStepsPair q R k V Av
  oV : OptSteps q R k Av
  oV0 : OptStepsPair q R k Av A0
  o0 : OptSteps q R k A0
  o1 : OptSteps q R k A1
  o2 : OptSteps q R k A2
  o3 : OptSteps q R k A3
  o01 : OptStepsPair q R k A0 A1
  o12 : OptStepsPair q R k A1 A2
  o23 : OptStepsPair q R k A2 A3
  he : 1 / (n : ℝ) + 1 / n + 2 * ε + ((n / k + 1 : ℕ) : ℝ) / n ≤ 1 / (e + 1)
  heL : 1 / (n : ℝ) + 1 / n + 1 / n + 2 * ε + ((n / k + 1 : ℕ) : ℝ) / n ≤ 1 / (e + 1)
  L : ℕ
  instL : Fact L.Prime
  S : ℕ
  E : ℕ
  K' : ℕ
  cu : ℕ
  n₃ : ℕ
  K₃ : ℕ
  m0 : ℕ
  hS1 : 1 ≤ S
  hSH : S ≤ Hs₂
  hSE : S ≤ E
  hEK : E ≤ K' * S
  hKS : K' * S ≤ 4 * L
  hLE : 2 * L ≤ E
  hEQ : E ≤ 4 * L * P
  hRS : 4 * L ^ 2 ≤ E ^ 2
  hLS : 6 * n + 2 * S ≤ L
  hcuS : 3 * n + S ≤ cu
  het : 1 / (n : ℝ) + (if S = 1 then (0 : ℝ) else 1 / S) + 1 / n + 2 * ε + ((n / k + 1 : ℕ) : ℝ) / n ≤ 1 / (e + 1)
  hn₃ : 2 ≤ n₃
  hn₃4 : n₃ ≤ 4 ^ W'
  hLN : L ≤ Nd
  hK₃ : 6 * L ≤ K₃ * n₃
  hK₃S : K₃ * n₃ ≤ 11 * (K' * S)
  hm0 : 6 * n ≤ m0
  hev : 1 / (n₃ : ℝ) + 1 / n₃ + 1 / n₃ + 2 * ε + ((n₃ / k + 1 : ℕ) : ℝ) / n₃ ≤ 1 / (e + 1)
  N : ℕ
  hN : 1 ≤ N
  hcuNd : cu + (N + 2) * n₃ ≤ Nd
  hcuL : cu + (N + 2) * n₃ ≤ L
  hmp : m0 + (N + 2) * n₃ ≤ p
  C1 : ℕ → ℕ
  C2 : ℕ → ℕ
  C3 : ℕ → ℕ
  C4 : ℕ → ℕ
  Bn : ℕ → ℕ → ℕ
  p01 : OptStepsPair q R k A2 C1
  c1 : OptSteps q R k C1
  c2 : OptSteps q R k C2
  c3 : OptSteps q R k C3
  c4 : OptSteps q R k C4
  p12 : OptStepsPair q R k C1 C2
  p23 : OptStepsPair q R k C2 C3
  p34 : OptStepsPair q R k C3 C4
  oBn : ∀ i, i ≤ N → OptSteps q R k (Bn i)
  p4B : OptStepsPair q R k C4 (Bn 0)
  pBp : ∀ i, i < N → OptStepsPair q R k (Bn i) (Bn (i + 1))
  nT : ℕ
  hnT0 : 0 < nT
  hnT : nT ≤ n₃
  kF : ℕ
  Al : ℕ → ℕ
  oL : OptSteps q R nT Al
  oX : OptStepsCross q R k nT (Bn N) Al
  hevP : 1 / (n₃ : ℝ) + 1 / n₃ + 1 / n₃ + 2 * ε + ((n₃ / nT + 1 : ℕ) : ℝ) / n₃ + ((n₃ / kF + 1 : ℕ) : ℝ) / n₃ ≤ 1 / (e + 1)
  m : ℕ
  hm2 : 2 ≤ m
  hm3 : 3 * m ≤ L
  hm4 : m ≤ 4 ^ W'
  Kn : ℕ
  a' : ℕ
  hKn : L ≤ Kn * m
  ha' : 46 * L ≤ a' * m
  hcs1 : m ≤ cu + (N + 1) * n₃
  hcs2 : cu + (N + 1) * n₃ + n₃ ≤ 2 * m
  hkF : 0 < kF
  hnT8 : 8 * kF ≤ nT
  hN0 : consN0 kF ≤ 32 * (p * P * R)
  hC1 : 1024 * (a : ℝ) * K' + 1024 * K₃ ≤ C
  hC2 : 64 * (a' : ℝ) ≤ C
  hfr' : 1 / (m : ℝ) + 2 * ε' + ((m / kF + 1 : ℕ) : ℝ) / m ≤ 1 / (e + 1)
  hDD : a' * m ≤ 4 * K₃ * n₃
  Bd : ℕ

set_option maxHeartbeats 16000000 in
theorem GenFree.step {C : ℝ} {e : ℕ} {p a P M Z : ℕ} [Fact p.Prime] [Fact P.Prime]
    {d : ℕ → ℤ × ℤ} {W n K : ℕ} {ε : ℝ} {q Rd R k : ℕ} [Fact q.Prime] {lam : ZMod q}
    {Bs0 : ℕ → ℕ} {Hs Nd : ℕ} (f : GenFree C e p a P M Z d W n K ε q Rd R k lam Bs0 Hs Nd) :
    ∃ (P' M' Z' : ℕ) (d' : ℕ → ℤ × ℤ) (hP' : P'.Prime) (q' : ℕ) (hq' : q'.Prime)
      (Rd' R1 : ℕ) (lam' : ZMod q') (A' : ℕ → ℕ),
      max P f.Bd < P' ∧ SecPlane P' M' Z' d' f.W' f.ε' f.Hs₂ f.Nd₂ ∧
      (haveI := Fact.mk hP'; ∀ i < f.Nd₂, ∀ j < f.Nd₂, i ≠ j →
        det2 (dirZ P' d' i) (dirZ P' d' j) ≠ 0) ∧
      lam' ≠ 0 ∧ OptSteps q' R1 f.kF A' ∧ 2 * q' ≤ Rd' ∧ 256 * R1 ^ 2 ≤ Rd' ∧ Rd' ≤ 512 * R1 ^ 2 ∧
      R1 ≤ q' ∧ 0 < R1 ∧ R1 = 4 * (p * P * R) ∧ Rd' = 16 * p ^ 2 * P ^ 2 * Rd ∧
      64 * R1 ^ 2 < q' ∧ (∀ r < f.kF, 8 * R1 < A' r ∧ A' r ≤ 32 * R1 ∧ (A' r).Prime) ∧
      ∃ H : ℕ, ∀ (Nw j : ℕ) (bs s : Stage),
        ReadyStageOpt p a P M Z d W ε n j q Rd R k lam Bs0 bs s → H ≤ s.h →
        ∃ b w : Stage, s.h + Nw ≤ w.h ∧
          (haveI := Fact.mk hP'; haveI := Fact.mk hq';
            ReadyStageOpt f.L f.a' P' M' Z' d' f.W' f.ε' f.m 2 q' Rd' R1 f.kF lam' A' b w) ∧
          Stage.Path0 C e s.swap02 w.swap02 := by
  have := f.instL
  exact generation_step e W f.W' f.hW3 f.hW4' f.heW f.heW' ε f.hε f.ε' f.hε' f.hεε p f.hp3 n K f.hn f.h6n f.hK a f.hap f.hWn f.hWn' f.hn4' Hs Nd f.hHs f.hpNd f.Hs₂ f.Nd₂ f.hHs₂ f.hpNd₂ f.hNd12 P M Z d f.hSecP f.hdetNd q Rd lam f.hlam R k f.hk f.hRpos f.hRq f.hRd f.hRd16 f.hRd256 Bs0 f.U f.V f.Av f.A0 f.A1 f.A2 f.A3 f.oS0 f.oU f.oVV f.pSU f.pUV f.pVU f.pUA f.pVA f.oV f.oV0 f.o0 f.o1 f.o2 f.o3 f.o01 f.o12 f.o23 f.he f.heL f.L f.S f.E f.K' f.cu f.n₃ f.K₃ f.m0 f.hS1 f.hSH f.hSE f.hEK f.hKS f.hLE f.hEQ f.hRS f.hLS f.hcuS f.het f.hn₃ f.hn₃4 f.hLN f.hK₃ f.hK₃S f.hm0 f.hev f.N f.hN f.hcuNd f.hcuL f.hmp f.C1 f.C2 f.C3 f.C4 f.Bn f.p01 f.c1 f.c2 f.c3 f.c4 f.p12 f.p23 f.p34 f.oBn f.p4B f.pBp f.nT f.hnT0 f.hnT f.kF f.Al f.oL f.oX f.hevP f.m f.hm2 f.hm3 f.hm4 f.Kn f.a' f.hKn f.ha' f.hcs1 f.hcs2 f.hkF f.hnT8 f.hN0 C f.hC1 f.hC2 f.hfr' f.hDD f.Bd


end CillerueloQuasiSidon
