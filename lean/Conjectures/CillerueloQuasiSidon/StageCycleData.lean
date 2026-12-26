import Conjectures.CillerueloQuasiSidon.StageCycleSched
import Conjectures.CillerueloQuasiSidon.StageCycleFam
import Conjectures.CillerueloQuasiSidon.StageCycleNum
import Conjectures.CillerueloQuasiSidon.StageOlderOpt
import Mathlib.Tactic

/-!
# The parameters of the cycle of generations

`GenCur.Valid e c` is the invariant of the state `c` of generation `e`: the label prime `p` and the
number `n` of labels with `12 n ≤ p ≤ 13 n` and `n ≥ 4096 (e + 1)`, the constants `K = 13`,
`a = 598`, the width `W`, the error `ε = epsSeq e = 1 / (16 (e + 1))`, the number `k = 64 (e + 1)`
of option steps, the plane `P` with `Bnd e ≤ P`, the options `q`, `Rd`, `R` with
`mpN (totalP e) ≤ R`, and the step set `A` of primes in `(8R, 32R]`.

`GenCur.exists_free` builds the `GenFree` parameters of the step from a valid state and a prime
`L ∈ (4p, 8p]`: `m = ⌊L/12⌋` labels, `S = ⌊3L/256⌋`, `K' = 256`, `E = 256 S`, `cu = m`,
`n₃ = ⌈14L/2048⌉`, `K₃ = 2048`, `m0 = 6n`, `N = 1`, `kF = 64 (e + 2)`, `nT = 8 kF`, and the sets of
option steps as blocks of one injective family of primes in `(R, 4R]`.
`GenCur.valid_next` shows that the next state is valid, `exists_start` that there is a valid state of
generation `0`.
-/

open Finset

namespace CillerueloQuasiSidon

/-- The threshold of `many_primes`. -/
noncomputable def mpN (k : ℕ) : ℕ := Classical.choose (many_primes k)

lemma mpN_spec (k N : ℕ) (h : mpN k ≤ N) : k ≤ ((Ioc N (4 * N)).filter Nat.Prime).card :=
  Classical.choose_spec (many_primes k) N h

/-- The number of option steps of generation `e`. -/
def kk (e : ℕ) : ℕ := 64 * (e + 1)

/-- The number of primes of one generation. -/
def totalP (e : ℕ) : ℕ := 13 * kk e + 8 * kk (e + 1)

/-- The lower bound of the plane of generation `e`. -/
noncomputable def Bnd (e : ℕ) : ℕ := max (consN0 (kk (e + 1))) (mpN (totalP (e + 1)))

/-- The invariant of the state of generation `e`. -/
structure GenCur.Valid (e : ℕ) (c : GenCur) : Prop where
  hnp1 : 12 * c.n ≤ c.p
  hnp2 : c.p ≤ 13 * c.n
  hn : 4096 * (e + 1) ≤ c.n
  hK : c.K = 13
  ha : c.a = 598
  hW3 : 3 ≤ c.W
  heW : e ≤ c.W
  hWn : 448 * c.n * c.n ≤ 2 ^ c.W
  hε : c.ε = epsSeq e
  hk : c.k = kk e
  hHs : 1 ≤ c.Hs
  hNd : 8 * c.p ≤ c.Nd
  hmp : mpN 1 ≤ c.p
  hSec : (haveI := c.hP; SecPlane c.P c.M c.Z c.d c.W c.ε c.Hs c.Nd)
  hdet : (haveI := c.hP; ∀ i < c.Nd, ∀ j < c.Nd, i ≠ j →
    det2 (dirZ c.P c.d i) (dirZ c.P c.d j) ≠ 0)
  hP : Bnd e ≤ c.P
  hR : mpN (totalP e) ≤ c.R
  hRpos : 0 < c.R
  hRq : c.R ≤ c.q
  hq : 64 * c.R ^ 2 < c.q
  hRd : 2 * c.q ≤ c.Rd
  hRd1 : 256 * c.R ^ 2 ≤ c.Rd
  hRd2 : c.Rd ≤ 512 * c.R ^ 2
  hlam : c.lam ≠ 0
  hos : OptSteps c.q c.R c.k c.A
  hA : ∀ r < c.k, 8 * c.R < c.A r ∧ c.A r ≤ 32 * c.R ∧ (c.A r).Prime

/-- The choices made for the parameters of the step. -/
def GenCur.FreeSpec {C : ℝ} {E : ℕ} (e : ℕ) (c : GenCur) (f : c.Free C E) : Prop :=
  letI := c.hp; letI := c.hP; letI := c.hq
  4 * c.p < f.L ∧ f.L ≤ 8 * c.p ∧ f.m = f.L / 12 ∧ f.W' = 2 * f.m + e + 10 ∧
    f.ε' = epsSeq (e + 1) ∧ f.kF = kk (e + 1) ∧ f.Kn = 13 ∧ f.a' = 598 ∧
    f.Hs₂ = 3 * f.L / 256 + 1 ∧ f.Nd₂ = c.Nd + 16 * f.L ∧ f.Bd = Bnd (e + 1)

lemma blk_lt {k nT b r : ℕ} (hb : b < 13) (hr : r < k) : b * k + r < 13 * k + nT := by
  have : (b + 1) * k ≤ 13 * k := Nat.mul_le_mul_right _ hb
  nlinarith

lemma blk_ne {k b b' r r' : ℕ} (hb : b ≠ b') (hr : r < k) (hr' : r' < k) :
    b * k + r ≠ b' * k + r' := by
  intro h
  have h1 : (b * k + r) / k = b := Nat.div_eq_of_lt_le (by nlinarith) (by nlinarith)
  have h2 : (b' * k + r') / k = b' := Nat.div_eq_of_lt_le (by nlinarith) (by nlinarith)
  rw [h] at h1
  exact hb (h1.symm.trans h2)

set_option maxHeartbeats 4000000 in
theorem GenCur.exists_free (C : ℝ) (hC : (1000000000 : ℝ) ≤ C) (e : ℕ) (c : GenCur)
    (hv : c.Valid e) (L : ℕ) (hL : L.Prime) (hL1 : 4 * c.p < L) (hL2 : L ≤ 8 * c.p) (E : ℕ)
    (hE : E = e) : ∃ f : c.Free C E, c.FreeSpec e f := by
  classical
  subst hE
  have := c.hp
  have := c.hP
  have := c.hq
  obtain ⟨hnp1, hnp2, hn, hK, ha, hW3, heW, hWn, hε, hk, hHs, hNd, hmp, hSec, hdet, hP, hR, hRpos,
    hRq, hq, hRd, hRd1, hRd2, hlam, hos, hA⟩ := hv
  have hk' : c.k = 64 * (E + 1) := by rw [hk]; rfl
  have hpge : 49152 ≤ c.p := by omega
  have hP1 : 1 ≤ c.P := by have := (Fact.out : c.P.Prime).pos; omega
  have hkF : kk (E + 1) = 64 * (E + 2) := by unfold kk; ring
  -- the family of primes
  have hT : totalP E = 13 * c.k + 8 * kk (E + 1) := by unfold totalP; rw [hk]
  have hcard := mpN_spec (totalP E) c.R hR
  rw [hT] at hcard
  obtain ⟨fam, hfam, hfinj⟩ := exists_prime_steps (13 * c.k + 8 * kk (E + 1)) c.R
    (mpN_spec _ _ (by rw [← hT]; exact hR))
  have hq64 := hq
  have oneBlk : ∀ b, b < 13 → OptSteps c.q c.R c.k (fun r => fam (b * c.k + r)) := fun b hb =>
    optSteps_fam hq64 fam hfam hfinj (fun r => b * c.k + r) (fun r hr => blk_lt hb hr)
      (fun r hr r' hr' h => by simpa using h)
  have pairBlk : ∀ b b', b < 13 → b' < 13 → b ≠ b' →
      OptStepsPair c.q c.R c.k (fun r => fam (b * c.k + r)) (fun r => fam (b' * c.k + r)) :=
    fun b b' hb hb' hne =>
    optStepsPair_fam' hq64 fam hfam hfinj (fun r => b * c.k + r) (fun r => b' * c.k + r)
      (fun r hr => blk_lt hb hr) (fun r hr => blk_lt hb' hr)
      (fun r hr r' hr' => blk_ne hne hr hr')
  have oldBlk : ∀ b, b < 13 →
      OptStepsPair c.q c.R c.k c.A (fun r => fam (b * c.k + r)) := fun b hb =>
    optStepsPair_old hq64 c.A hA fam hfam (fun r => b * c.k + r) (fun r hr => blk_lt hb hr)
  have hAl : OptSteps c.q c.R (8 * kk (E + 1)) (fun t => fam (13 * c.k + t)) :=
    optSteps_fam hq64 fam hfam hfinj (fun t => 13 * c.k + t)
      (fun t ht => by omega) (fun r hr r' hr' h => by simpa using h)
  have hX : OptStepsCross c.q c.R c.k (8 * kk (E + 1)) (fun r => fam ((11 + 1) * c.k + r))
      (fun t => fam (13 * c.k + t)) :=
    optStepsCross_fam hq64 fam hfam hfinj (fun r => (11 + 1) * c.k + r) (fun t => 13 * c.k + t)
      (fun r hr => blk_lt (by norm_num) hr) (fun t ht => by omega)
      (fun r hr t ht => by
        omega)
  -- the numbers
  have hm : L / 12 * 12 ≤ L := Nat.div_mul_le_self _ _
  have hW'm : 448 * (L / 12) * (L / 12) ≤ 2 ^ (2 * (L / 12) + E + 10) := exists_width _ _
  have hmW : L / 12 ≤ 4 ^ (2 * (L / 12) + E + 10) :=
    (le_four_pow _).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hnm : c.n ≤ L / 12 := by omega
  refine ⟨{
    W' := 2 * (L / 12) + E + 10
    hW3 := hW3
    hW4' := by omega
    heW := heW
    heW' := by omega
    hε := by rw [hε]; exact epsSeq_pos E
    ε' := epsSeq (E + 1)
    hε' := epsSeq_pos _
    hεε := by rw [hε]; exact epsSeq_succ_le E
    hp3 := by omega
    hn := by omega
    h6n := by omega
    hK := by rw [hK]; omega
    hap := by rw [ha]; omega
    hWn := hWn
    hWn' := (Nat.mul_le_mul (Nat.mul_le_mul_left 448 hnm) hnm).trans hW'm
    hn4' := (hnm.trans hmW)
    hHs := hHs
    hpNd := by omega
    Hs₂ := 3 * L / 256 + 1
    Nd₂ := c.Nd + 16 * L
    hHs₂ := by omega
    hpNd₂ := by omega
    hNd12 := by omega
    hSecP := hSec
    hdetNd := hdet
    hlam := hlam
    hk := by omega
    hRpos := hRpos
    hRq := hRq
    hRd := hRd
    hRd16 := hRd2
    hRd256 := hRd1
    U := fun r => fam (0 * c.k + r)
    V := fun r => fam (1 * c.k + r)
    Av := fun r => fam (2 * c.k + r)
    A0 := fun r => fam (3 * c.k + r)
    A1 := fun r => fam (4 * c.k + r)
    A2 := fun r => fam (5 * c.k + r)
    A3 := fun r => fam (6 * c.k + r)
    oS0 := hos
    oU := oneBlk 0 (by norm_num)
    oVV := oneBlk 1 (by norm_num)
    pSU := oldBlk 0 (by norm_num)
    pUV := pairBlk 0 1 (by norm_num) (by norm_num) (by norm_num)
    pVU := pairBlk 1 0 (by norm_num) (by norm_num) (by norm_num)
    pUA := pairBlk 0 2 (by norm_num) (by norm_num) (by norm_num)
    pVA := pairBlk 1 2 (by norm_num) (by norm_num) (by norm_num)
    oV := oneBlk 2 (by norm_num)
    oV0 := pairBlk 2 3 (by norm_num) (by norm_num) (by norm_num)
    o0 := oneBlk 3 (by norm_num)
    o1 := oneBlk 4 (by norm_num)
    o2 := oneBlk 5 (by norm_num)
    o3 := oneBlk 6 (by norm_num)
    o01 := pairBlk 3 4 (by norm_num) (by norm_num) (by norm_num)
    o12 := pairBlk 4 5 (by norm_num) (by norm_num) (by norm_num)
    o23 := pairBlk 5 6 (by norm_num) (by norm_num) (by norm_num)
    he := by
      have h := budget1 E c.n c.k (by omega) (by omega) 2 (by norm_num) (by norm_num)
      rw [hε]
      have h2 : (2 : ℝ) / c.n = 1 / (c.n : ℝ) + 1 / c.n := by ring
      linarith
    heL := by
      have h := budget1 E c.n c.k (by omega) (by omega) 3 (by norm_num) (by norm_num)
      rw [hε]
      have h2 : (3 : ℝ) / c.n = 1 / (c.n : ℝ) + 1 / c.n + 1 / c.n := by ring
      linarith
    L := L
    instL := ⟨hL⟩
    S := 3 * L / 256
    E := 256 * (3 * L / 256)
    K' := 256
    cu := L / 12
    n₃ := (14 * L + 2047) / 2048
    K₃ := 2048
    m0 := 6 * c.n
    hS1 := by omega
    hSH := by omega
    hSE := by omega
    hEK := le_rfl
    hKS := by omega
    hLE := by omega
    hEQ := (by omega : 256 * (3 * L / 256) ≤ 4 * L).trans (Nat.le_mul_of_pos_right _ hP1)
    hRS := by
      have h : 2 * L ≤ 256 * (3 * L / 256) := by omega
      calc 4 * L ^ 2 = (2 * L) * (2 * L) := by ring
        _ ≤ (256 * (3 * L / 256)) * (256 * (3 * L / 256)) := Nat.mul_le_mul h h
        _ = _ := by ring
    hLS := by omega
    hcuS := by omega
    het := by
      have hS1' : ¬ (3 * L / 256 = 1) := by omega
      rw [hε]
      simp only [hS1', ↓reduceIte]
      exact budget_S E c.n c.k _ (by omega) (by omega) (by omega)
    hn₃ := by omega
    hn₃4 := ((by omega : (14 * L + 2047) / 2048 ≤ L / 12).trans hmW)
    hLN := by omega
    hK₃ := by omega
    hK₃S := by omega
    hm0 := le_rfl
    hev := by
      have h := budget1 E ((14 * L + 2047) / 2048) c.k (by omega) (by omega) 3 (by norm_num)
        (by norm_num)
      rw [hε]
      have h2 : (3 : ℝ) / ((14 * L + 2047) / 2048 : ℕ) =
          1 / (((14 * L + 2047) / 2048 : ℕ) : ℝ) + 1 / (((14 * L + 2047) / 2048 : ℕ) : ℝ) +
            1 / (((14 * L + 2047) / 2048 : ℕ) : ℝ) := by ring
      linarith
    N := 1
    hN := le_rfl
    hcuNd := by omega
    hcuL := by omega
    hmp := by omega
    C1 := fun r => fam (7 * c.k + r)
    C2 := fun r => fam (8 * c.k + r)
    C3 := fun r => fam (9 * c.k + r)
    C4 := fun r => fam (10 * c.k + r)
    Bn := fun i r => fam ((11 + i) * c.k + r)
    p01 := pairBlk 5 7 (by norm_num) (by norm_num) (by norm_num)
    c1 := oneBlk 7 (by norm_num)
    c2 := oneBlk 8 (by norm_num)
    c3 := oneBlk 9 (by norm_num)
    c4 := oneBlk 10 (by norm_num)
    p12 := pairBlk 7 8 (by norm_num) (by norm_num) (by norm_num)
    p23 := pairBlk 8 9 (by norm_num) (by norm_num) (by norm_num)
    p34 := pairBlk 9 10 (by norm_num) (by norm_num) (by norm_num)
    oBn := fun i hi => oneBlk (11 + i) (by omega)
    p4B := pairBlk 10 11 (by norm_num) (by norm_num) (by norm_num)
    pBp := fun i hi => pairBlk (11 + i) (11 + (i + 1)) (by omega) (by omega) (by omega)
    nT := 8 * kk (E + 1)
    hnT0 := by unfold kk; omega
    hnT := by unfold kk; omega
    kF := kk (E + 1)
    Al := fun t => fam (13 * c.k + t)
    oL := hAl
    oX := hX
    hevP := by
      have h := budget_P E ((14 * L + 2047) / 2048) (8 * kk (E + 1)) (kk (E + 1)) (by omega)
        (by unfold kk; omega) (by unfold kk; omega)
      rw [hε]
      have h2 : (3 : ℝ) / ((14 * L + 2047) / 2048 : ℕ) =
          1 / (((14 * L + 2047) / 2048 : ℕ) : ℝ) + 1 / (((14 * L + 2047) / 2048 : ℕ) : ℝ) +
            1 / (((14 * L + 2047) / 2048 : ℕ) : ℝ) := by ring
      linarith
    m := L / 12
    hm2 := by omega
    hm3 := by omega
    hm4 := hmW
    Kn := 13
    a' := 598
    hKn := by omega
    ha' := by omega
    hcs1 := by omega
    hcs2 := by omega
    hkF := by unfold kk; omega
    hnT8 := le_rfl
    hN0 := by
      have h1 : consN0 (kk (E + 1)) ≤ c.P := le_trans (le_max_left _ _) hP
      have h2 : c.P ≤ 32 * (c.p * c.P * c.R) := by
        have h3 : 1 ≤ c.p * c.R := Nat.mul_pos (by omega) hRpos
        have h4 : c.P ≤ c.P * (c.p * c.R) := Nat.le_mul_of_pos_right _ h3
        have e : 32 * (c.p * c.P * c.R) = 32 * (c.P * (c.p * c.R)) := by ring
        omega
      exact h1.trans h2
    hC1 := by
      rw [ha]; push_cast; linarith
    hC2 := by
      push_cast; linarith
    hfr' := by
      exact budget_fr E (L / 12) (kk (E + 1)) (by omega) (by unfold kk; omega)
    hDD := by omega
    Bd := Bnd (E + 1) }, ?_⟩
  refine ⟨hL1, hL2, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩


/-- A valid state has ready stages of its options at every level. -/
theorem GenCur.Valid.ready {e : ℕ} {c : GenCur} (hv : c.Valid e) :
    ∀ H : ℕ, ∃ (j : ℕ) (bs w : Stage), c.Ready j bs w ∧ H ≤ w.h := by
  classical
  have := c.hp
  have := c.hP
  have := c.hq
  have hp : c.p.Prime := Fact.out
  have hn := hv.hn
  have hnp1 := hv.hnp1
  have hnp2 := hv.hnp2
  have hNd := hv.hNd
  have hp3 : 3 ≤ c.p := by omega
  have hn2 : 2 ≤ c.n := by omega
  have h3n : 3 * c.n ≤ c.p := by omega
  have hn4 : c.n ≤ 4 ^ c.W := by
    have h1 : c.n ≤ 448 * c.n * c.n := by nlinarith
    exact (h1.trans hv.hWn).trans (Nat.pow_le_pow_left (by norm_num) _)
  have hC : ClassData c.p c.P c.M c.Z c.d c.W c.ε c.n c.K :=
    hv.hSec.classData hv.hHs c.p hp hp3 (by omega) c.n c.K hn2 (by rw [hv.hK]; omega)
  obtain ⟨H0, hH0⟩ := exists_readyStageOpt hC hv.hW3 hn2 h3n hp3 hn4 c.q c.Rd c.lam hv.hlam c.R
    c.k (by rw [hv.hk]; unfold kk; omega) hv.hRpos hv.hRq hv.hRd c.A hv.hos.hco hv.hos.hAR
    hv.hos.hAq c.a (by rw [hv.ha]; omega) hv.hRd2
  intro H
  obtain ⟨b, u, huh, hu⟩ := hH0 (max H H0) (le_max_right _ _) 0
  exact ⟨0, b, u, hu, by omega⟩

/-- **The next state is valid.** -/
theorem GenCur.valid_next {C : ℝ} {E : ℕ} (e : ℕ) (hE : E = e) (c : GenCur) (hv : c.Valid e)
    (f : c.Free C E) (hs : c.FreeSpec e f) (c' : GenCur) (hn : c.IsNext f c') :
    c'.Valid (e + 1) := by
  subst hE
  have := c.hP
  obtain ⟨hL1, hL2, hm, hW', hε', hkF, hKn, ha', hHs₂, hNd₂, hBd⟩ := hs
  unfold GenCur.IsNext at hn
  obtain ⟨hp, hat, hW, hnn, hK, hε, hk, hHs, hNd, hPlt, hBd', hSec, hdet, hlam, hos, h2q, h256,
    h512, hRq, hRpos, hR, hRd, hq, hA⟩ := hn
  have hP1 : 1 ≤ c.P := by have := (Fact.out : c.P.Prime).pos; omega
  have hpge := hv.hnp1
  have hnge := hv.hn
  have hmp := hv.hmp
  have hRc := hv.hRpos
  have hPR : c.P ≤ c'.R := by
    rw [hR]
    have h3 : 1 ≤ c.p * c.R := Nat.mul_pos (by omega) hRc
    have h4 : c.P ≤ c.P * (c.p * c.R) := Nat.le_mul_of_pos_right _ h3
    have e : 4 * (c.p * c.P * c.R) = 4 * (c.P * (c.p * c.R)) := by ring
    omega
  have hBnd : mpN (totalP (E + 1)) ≤ c.P := (le_max_right _ _).trans hv.hP
  have hnp2 := hv.hnp2
  exact {
    hnp1 := by rw [hnn, hp, hm]; omega
    hnp2 := by rw [hnn, hp, hm]; omega
    hn := by rw [hnn, hm]; omega
    hK := hK.trans hKn
    ha := hat.trans ha'
    hW3 := by rw [hW, hW']; omega
    heW := by rw [hW, hW']; omega
    hWn := by rw [hW, hW', hnn, hm]; exact exists_width _ _
    hε := hε.trans hε'
    hk := hk.trans hkF
    hHs := by rw [hHs, hHs₂]; omega
    hNd := by rw [hNd, hNd₂, hp]; omega
    hmp := by rw [hp]; omega
    hSec := hSec
    hdet := hdet
    hP := by omega
    hR := by omega
    hRpos := hRpos
    hRq := hRq
    hq := hq
    hRd := h2q
    hRd1 := h256
    hRd2 := h512
    hlam := hlam
    hos := hos
    hA := hA }

/-- **A valid state of generation `0`.** -/
theorem exists_start : ∃ c : GenCur, c.Valid 0 := by
  classical
  obtain ⟨p, hpge, hp⟩ := Nat.exists_infinite_primes (max (mpN 1) 49152)
  have : Fact p.Prime := ⟨hp⟩
  have hp1 : mpN 1 ≤ p := (le_max_left _ _).trans hpge
  have hp2 : 49152 ≤ p := (le_max_right _ _).trans hpge
  have hWn : 448 * (p / 12) * (p / 12) ≤ 2 ^ (2 * (p / 12) + 0 + 10) := exists_width _ 0
  obtain ⟨P, M, Z, d, hPp, hB, -, -, hdet, hSec⟩ := exists_secPlane (2 * (p / 12) + 0 + 10)
    (by omega) (epsSeq 0) (epsSeq_pos 0) (Bnd 0) 1 (8 * p)
  have : Fact P.Prime := ⟨hPp⟩
  obtain ⟨R, hR⟩ : ∃ R, R = mpN (totalP 0) + mpN (kk 0) + 1 := ⟨_, rfl⟩
  have hR1 : 1 ≤ R := by omega
  have hRR : R ≤ R ^ 2 := by nlinarith
  obtain ⟨q, hq, hq1, hq2⟩ := Nat.exists_prime_lt_and_le_two_mul (64 * R ^ 2) (by positivity)
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨step, hstep, hstepinj⟩ := exists_prime_steps (kk 0) (8 * R)
    (mpN_spec _ _ (by omega))
  have hos : OptSteps q R (kk 0) step := by
    refine ⟨fun r hr r' hr' hne => ?_, fun r hr => ?_, fun r hr => ?_, fun r hr r' hr' => ?_⟩
    · exact (Nat.coprime_primes (hstep r hr).1 (hstep r' hr').1).2 fun h =>
        hne (hstepinj r hr r' hr' h)
    · have := (hstep r hr).2.1; omega
    · have h1 := hstep r hr
      refine ⟨by omega, ?_⟩
      nlinarith [h1.2.2]
    · have h1 := hstep r hr
      have h2 := hstep r' hr'
      nlinarith [h1.2.2, h2.2.2]
  refine ⟨⟨p, ⟨hp⟩, 598, P, M, Z, ⟨hPp⟩, d, 2 * (p / 12) + 0 + 10, p / 12, 13, epsSeq 0, q, ⟨hq⟩,
    256 * R ^ 2, R, kk 0, 1, step, 1, 8 * p⟩, ?_⟩
  exact {
    hnp1 := by dsimp only; omega
    hnp2 := by dsimp only; omega
    hn := by dsimp only; omega
    hK := rfl
    ha := rfl
    hW3 := by dsimp only; omega
    heW := by dsimp only; omega
    hWn := hWn
    hε := rfl
    hk := rfl
    hHs := le_rfl
    hNd := le_rfl
    hmp := hp1
    hSec := hSec
    hdet := hdet
    hP := hB.le
    hR := by dsimp only; omega
    hRpos := by dsimp only; omega
    hRq := by dsimp only; nlinarith
    hq := by dsimp only; omega
    hRd := by dsimp only; omega
    hRd1 := by dsimp only; omega
    hRd2 := by dsimp only; omega
    hlam := by dsimp only; exact one_ne_zero
    hos := hos
    hA := fun r hr => by
      dsimp only at hr ⊢
      exact ⟨(hstep r hr).2.1, by have := (hstep r hr).2.2; omega, (hstep r hr).1⟩ }

/-- **The data of the cycle of generations.** -/
noncomputable def cycleData : CycleData (1000000000 : ℝ) 0 where
  Valid := GenCur.Valid
  Spec := fun e c f => c.FreeSpec e f
  start := by
    obtain ⟨c, hc⟩ := exists_start
    exact ⟨c, hc, hc.ready⟩
  free := fun e c hv => by
    obtain ⟨L, hL, hL1, hL2⟩ := Nat.exists_prime_lt_and_le_two_mul (4 * c.p)
      (by have := hv.hnp1; have := hv.hn; omega)
    obtain ⟨f, hf⟩ := GenCur.exists_free _ le_rfl e c hv L hL hL1 (by omega) (0 + e) (by simp)
    exact ⟨f, hf⟩
  next := fun e c f c' hv hs hn => GenCur.valid_next e (by simp) c hv f hs c' hn

/-- **The goal.** -/
theorem goal_proved : Goal := cycleData.goal


end CillerueloQuasiSidon
