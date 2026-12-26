import Conjectures.CillerueloQuasiSidon.StageChangeOptAux
import Conjectures.CillerueloQuasiSidon.StagePlaneChange
import Conjectures.CillerueloQuasiSidon.StageGenNumericsOpt
import Conjectures.CillerueloQuasiSidon.StageOptConst
import Conjectures.CillerueloQuasiSidon.StageSecPlaneEps
import Mathlib.Tactic

/-!
# A change of the active plane between concrete stages with options positions

`exists_plane_generation_opt` is `exists_plane_generation` for stages with an options position
`2` (radix `2 q`, `R` choices, the option of label `i` being the one of the step `A (i % k)`): the
stages `r`, `s` in the plane `𝔽_P^2` and `t`, `u` in the plane `𝔽_{P'}^2` use four pairwise
consecutive disjoint, coprime sets of option steps `A0`, `A1`, `A2`, `A3` (`OptSteps`,
`OptStepsPair`), so the options decode at the three boundaries.

* `r` is the stage of `exists_plane_insertion_opt` (`InsertionTargetOpt`), whose steps are not
  divisible by given primes;
* `s` is the `Stage.restep` of the `Stage.optify` of a stage of `exists_stage` with an inactive line
  of `𝔽_{P'}^2` appended;
* `t`, `u` are the exchanges (`Stage.swapPlane5`) of the `Stage.optify` of stages of `exists_stage`
  in the new plane with an inactive line of `𝔽_P^2` appended.

The boundary `(r, s)` is `exists_plane_insertion_opt`; `(s, t)` is `crs_inj_change_opt`; `(t, u)` is
`LineReadyOpt.crs_inj` on the stages before the exchange, carried over by
`Stage.crs_inj_swapPlane5`.
-/

open Finset

namespace CillerueloQuasiSidon

/-- One set of option steps: pairwise coprime, at least `R`, below `q`, sums of two below `q / R`. -/
structure OptSteps (q R k : ℕ) (A : ℕ → ℕ) : Prop where
  hco : ∀ r < k, ∀ r' < k, r ≠ r' → Nat.Coprime (A r) (A r')
  hAR : ∀ r < k, R ≤ A r
  hAc : ∀ r < k, 0 < A r ∧ A r < q
  hAq : ∀ r < k, ∀ r' < k, (A r + A r') * R < q

/-- Two consecutive sets of option steps: disjoint (coprime) and with no carries. -/
structure OptStepsPair (q R k : ℕ) (A B : ℕ → ℕ) : Prop where
  hco : ∀ r < k, ∀ r' < k, Nat.Coprime (A r) (B r')
  hAq : ∀ r < k, ∀ r' < k, (A r + B r') * R < q

lemma SwitchNewOpt.congr_rad {p P : ℕ} [Fact P.Prime] {d d' : ℕ → ℤ × ℤ} {c : ℕ}
    {rad rad' : ℕ → ℕ} {t : Stage} {sA dN : t.Mk → ℕ} (h : rad = rad')
    (H : SwitchNewOpt p P d d' c rad t sA dN) : SwitchNewOpt p P d d' c rad' t sA dN := by
  subst h; exact H

lemma change_bullet_opt (s t : Stage) {p P P' n D h W Y U Rd : ℕ} [Fact p.Prime] [Fact P.Prime]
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
    (ordf : ℕ → ℕ → ℕ) (hordf : ∀ k < m1, ordf (wE1 k) (iE1 k) = k)
    (hOffS : OffTo d 0 n n n 1 (fun g j k => τ1 g (j - n) k) ordf s)
    (hOffT : OffFrom d' 0 n n 1 t)
    (μ μ' : s.Mk) (ν ν' : t.Mk) (hc : Stage.Crs s t μ ν) (hc' : Stage.Crs s t μ' ν')
    (hsum : s.val μ + t.val ν = s.val μ' + t.val ν') : μ = μ' ∧ ν = ν'
:= by
  refine crs_inj_change_opt s t hp3 d d' hdet hdet' c0 c1 dj sB dO dN hsB hexA hdecD sP tP hUdef
    hDD sU tU sn tn sh th sW sX tX sAq sstep tstep sstepP vstepP sh1 sh2 sshift tshift hXY hgapY
    b3 m1 wE1 iE1 lE1 τ1 hsh1 hsh2 hlev1 hidx1 hdist1 hcomp1 hτr1 hτsep1 ?_ ?_ μ μ' ν ν' hc hc'
    hsum
  · intro i hi j hj k hk z
    have := (hOffS i hi 0 (by omega) (n + j) (by omega) (by omega) (wE1 k) (iE1 k) z).1
    simp only [Nat.zero_add, Nat.add_sub_cancel_left, hordf k hk] at this
    exact this
  · intro j hj i hi w x z
    exact (hOffT j hj 0 (by omega) i (by omega) (by omega) w x z).2

lemma Stage.OptData.shift_eq {b u : Stage} {q Rd : ℕ} {lam : ZMod q} {R k : ℕ} {A : ℕ → ℕ}
    {cA : ℕ} {shift : ℕ → ℕ → ℕ} (hu : Stage.OptData b q Rd lam R k A cA shift u) :
    u.shift = shift := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hu
  exact h

set_option linter.all false in
set_option maxHeartbeats 64000000 in
/-- **A change of the active plane between concrete stages with options positions**, preceded by
the insertion of the line of the new plane. See the module docstring. -/
theorem exists_plane_generation_opt (W W' : ℕ) (hW3 : 3 ≤ W) (hW3' : 3 ≤ W') (ε : ℝ) (hε : 0 < ε)
    (ε' : ℝ) (hε' : 0 < ε') (hεε : ε' ≤ ε) (p : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) (n K : ℕ) (hn : 2 ≤ n) (h3n : 3 * n ≤ p)
    (hK : p ≤ K * n) (a : ℕ) (hap : 46 * p ≤ a * n) (hWn : 448 * n * n ≤ 2 ^ W) (hn4' : n ≤ 4 ^ W')
    (Hs Nd : ℕ) (hHs : 1 ≤ Hs) (hpNd : p ≤ Nd)
    (P M Z : ℕ) [Fact P.Prime] (d : ℕ → ℤ × ℤ)
    (hdet : ∀ i < p, ∀ j < p, i ≠ j → det2 (dirZ P d i) (dirZ P d j) ≠ 0)
    (hC : ClassData p P M Z d W ε n K)
    (q Rd : ℕ) [Fact q.Prime] (lam : ZMod q) (hlam : lam ≠ 0) (R k : ℕ) (hk : 0 < k)
    (hRpos : 0 < R) (hRq : R ≤ q) (hRd : 2 * q ≤ Rd) (hRd16 : Rd ≤ 512 * R ^ 2)
    (A0 A1 A2 A3 : ℕ → ℕ) (o0 : OptSteps q R k A0) (o1 : OptSteps q R k A1)
    (o2 : OptSteps q R k A2) (o3 : OptSteps q R k A3)
    (o01 : OptStepsPair q R k A0 A1) (o12 : OptStepsPair q R k A1 A2)
    (o23 : OptStepsPair q R k A2 A3) (Bd : ℕ) :
    ∃ (P' M' Z' : ℕ) (d' : ℕ → ℤ × ℤ) (hP' : P'.Prime), max P Bd < P' ∧
      (haveI := Fact.mk hP'; (∀ i < p, ∀ j < p, i ≠ j → det2 (dirZ P' d' i) (dirZ P' d' j) ≠ 0) ∧
        ClassData p P' M' Z' d' W' ε n K ∧ SecPlane P' M' Z' d' W' ε Hs Nd ∧
        (∀ i < Nd, ∀ j < Nd, i ≠ j → det2 (dirZ P' d' i) (dirZ P' d' j) ≠ 0) ∧
        SecPlane P' M' Z' d' W' ε' Hs Nd) ∧
      ∃ H : ℕ, ∀ h₀, H ≤ h₀ → ∀ c : ℕ → ℕ,
      (∀ l < n, (c l).Prime ∧ (2 * P') ^ 2 * n.factorial + 32 * n * n < c l) → ∃ r s t u : Stage,
      (r.h = h₀ ∧ r.W = W ∧ r.n = n ∧ r.P = P ∧ r.jA = 1 ∧ r.Cv = 2 * ((32 * a : ℕ) : ℝ) ∧
        r.frac = 1 / n + 2 * ε + ((n / k + 1 : ℕ) : ℝ) / n ∧
        InsertionTargetOpt p a P M Z d n q Rd R k lam A0 c r) ∧
      (s.h = h₀ + W ∧ s.W = W ∧ s.n = n ∧ s.P = P ∧ s.jA = 1 ∧ s.Cv = 2 * ((128 * a : ℕ) : ℝ) ∧
        s.frac = 1 / n + 1 / n + 2 * ε + ((n / k + 1 : ℕ) : ℝ) / n) ∧
      (t.h = h₀ + W + W ∧ t.W = W' ∧ t.n = n ∧ t.P = P' ∧ t.jA = 3 ∧
        t.Cv = 2 * ((128 * a : ℕ) : ℝ) ∧
        t.frac = 1 / n + 1 / n + 2 * ε + ((n / k + 1 : ℕ) : ℝ) / n ∧
        LineStartOpt p a P' M' Z' P d' d W' ε n K 1 q Rd R k lam A2 t) ∧
      (u.h = h₀ + W + W + W' ∧ u.W = W' ∧ u.n = n ∧ u.P = P' ∧ u.jA = 3 ∧
        u.Cv = 2 * ((128 * a : ℕ) : ℝ) ∧
        u.frac = 1 / n + 1 / n + 2 * ε + ((n / k + 1 : ℕ) : ℝ) / n) ∧
      (∀ k < 3, r.rad k = s.rad k) ∧
      (∀ (μ μ' : r.Mk) (ν ν' : s.Mk), Stage.Crs r s μ ν → Stage.Crs r s μ' ν' →
        r.val μ + s.val ν = r.val μ' + s.val ν' → μ = μ' ∧ ν = ν') ∧
      (∃ μ ν, Stage.Crs r s μ ν) ∧
      (∀ k < 3, s.rad k = t.rad k) ∧
      (∀ (μ μ' : s.Mk) (ν ν' : t.Mk), Stage.Crs s t μ ν → Stage.Crs s t μ' ν' →
        s.val μ + t.val ν = s.val μ' + t.val ν' → μ = μ' ∧ ν = ν') ∧
      (∃ μ ν, Stage.Crs s t μ ν) ∧ (∃ μ ν, Stage.Crs t u μ ν) ∧
      (∀ (μ μ' : t.Mk) (ν ν' : u.Mk), Stage.Crs t u μ ν → Stage.Crs t u μ' ν' →
        t.val μ + u.val ν = t.val μ' + u.val ν' → μ = μ' ∧ ν = ν') := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have hn4 : n ≤ 4 ^ W := by
    have h1 : n ≤ 2 ^ W := by
      have : n ≤ 448 * n * n := by
        calc n = 1 * n * 1 := by ring
          _ ≤ 448 * n * n := Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) le_rfl) (by omega)
      omega
    exact le_trans h1 (Nat.pow_le_pow_left (by norm_num) W)
  have hPp : P.Prime := Fact.out
  obtain ⟨P', M', Z', d', hPp', hPP, -, -, hdetNd, hSec'⟩ :=
    exists_secPlane W' (by omega) ε' hε' (max P Bd) Hs Nd
  have hSec : SecPlane P' M' Z' d' W' ε Hs Nd := hSec'.mono_eps hεε
  have : Fact P'.Prime := ⟨hPp'⟩
  have hdet' : ∀ i < p, ∀ j < p, i ≠ j → det2 (dirZ P' d' i) (dirZ P' d' j) ≠ 0 :=
    fun i hi j hj hij => hdetNd i (by omega) j (by omega) hij
  have hC' : ClassData p P' M' Z' d' W' ε n K := hSec.classData hHs p hp hp3 hpNd n K hn hK
  have hC'0 := hC'
  have H := hC.baseStage
  have H' := hC'.baseStage
  have hPpos := hPp.pos
  have hPpos' := hPp'.pos
  have hppos : 0 < p := by omega
  have hapos : 0 < a := opt_a_pos hppos hap
  have hnpos : 0 < n := by omega
  -- the three label classes
  have c0 : 0 + n ≤ p := by omega
  have c1 : n + n ≤ p := by omega
  have c2 : 2 * n + n ≤ p := by omega
  have dj : ∀ a b : ℕ, a + n ≤ b ∨ b + n ≤ a →
      Disjoint (Set.Ico a (a + n)) (Set.Ico b (b + n)) := by
    intro a b hab
    rw [Set.disjoint_left]
    intro x h1 h2
    rw [Set.mem_Ico] at h1 h2
    omega
  -- the arithmetic of the options
  have hpq := opt_pq_le p a n Rd R hap hRd16
  have hqR : 10 * (16 * p ^ 2 * P ^ 2 * Rd) ≤ (32 * a * n * P * R) ^ 2 := by
    have e1 : 10 * (16 * p ^ 2 * P ^ 2 * Rd) = P ^ 2 * (160 * (p ^ 2 * Rd)) := by ring
    have e2 : (32 * a * n * P * R) ^ 2 = P ^ 2 * (1024 * (a * n * R) ^ 2) := by ring
    rw [e1, e2]
    exact Nat.mul_le_mul_left _ (by omega)
  have hDD0 : 64 * (16 * p ^ 2 * P ^ 2 * Rd) ≤ (32 * a * n * P * R) * (32 * a * n * P * R) := by
    have e1 : 64 * (16 * p ^ 2 * P ^ 2 * Rd) = P ^ 2 * (1024 * (p ^ 2 * Rd)) := by ring
    have e2 : (32 * a * n * P * R) * (32 * a * n * P * R) = P ^ 2 * (1024 * (a * n * R) ^ 2) := by ring
    rw [e1, e2]
    exact Nat.mul_le_mul_left _ (by omega)
  obtain ⟨g0, hg0⟩ := H 0 n (2 * n) c0 c1 c2 (dj _ _ (by omega)) (dj _ _ (by omega))
    (dj _ _ (by omega))
  obtain ⟨g1, hg1⟩ := H' n (2 * n) 0 c1 c2 c0 (dj _ _ (by omega)) (dj _ _ (by omega))
    (dj _ _ (by omega))
  obtain ⟨g2, hg2⟩ := H' (2 * n) 0 n c2 c0 c1 (dj _ _ (by omega)) (dj _ _ (by omega))
    (dj _ _ (by omega))
  set E := 4 * n * P' * P * R with hEdef
  set D := 32 * a * E with hDdef
  have hE : 0 < E := by positivity
  have hD : 0 < D := by positivity
  obtain ⟨h₁, hb1⟩ := boundary_hyps_large W n a E hW3 hD
  obtain ⟨h₂, hb2⟩ := boundary_hyps_large W' n a E hW3' hD
  obtain ⟨g3, hg3⟩ := hC.optBase hn hp3 q Rd lam hlam R k hk hRpos hRq hRd A0 o0.hco o0.hAR o0.hAq a hap hqR
    (2 * n) 0 n c2 c0 c1 (dj _ _ (by omega)) (dj _ _ (by omega)) (dj _ _ (by omega))
  obtain ⟨g4, hg4⟩ := exists_plane_insertion_opt p a P P' M Z W n q Rd k R hp3 ε d d' lam hlam A0 A1
    hk hRpos hRq hRd o01.hco o0.hAR o1.hAR o01.hAq hdet hn h3n hWn hapos hDD0
  obtain ⟨N₀, hN₀⟩ := many_primes n
  set C₀ := (2 * P') ^ 2 * n.factorial + 32 * n * n with hC₀
  refine ⟨P', M', Z', d', hPp', hPP, ⟨hdet', hC'0, hSec, hdetNd, hSec'⟩, max (max (max (max g0 g1) (max g2 (max h₁ h₂)))
    (max (max g3 g4) (D * (N₀ + 1)))) (W + 32 * a * P * (C₀ + 1)), fun h₀ hh c hcav => ?_⟩
  simp only [max_le_iff] at hh
  obtain ⟨⟨⟨⟨G0, G1⟩, G2, B1, B2⟩, ⟨G3, G4⟩, GN⟩, GC⟩ := hh
  have hcbig : ∀ l < n, (c l).Prime ∧ (2 * P') ^ 2 * n.factorial < c l ∧ 32 * n * n ≤ c l := by
    intro l hl
    obtain ⟨q1, q2⟩ := hcav l hl
    exact ⟨q1, by omega, by omega⟩
  obtain ⟨h, hh₀⟩ : ∃ h, h = h₀ + W := ⟨_, rfl⟩
  replace G0 : g0 ≤ h := by omega
  replace G1 : g1 ≤ h := by omega
  replace G2 : g2 ≤ h := by omega
  replace B1 : h₁ ≤ h := by omega
  replace B2 : h₂ ≤ h := by omega
  rw [← hh₀]
  obtain ⟨b1, b2, b3, b4⟩ := hb1 h B1
  obtain ⟨e1, e2, e3, e4⟩ := hb2 (h + W) (by omega)
  -- the step base of the insertion and the arithmetic of the boundaries
  obtain ⟨hDN, hXY, hYX, hYprimes, hgapY, hU', hUpos, hDs', hDt', hDD, hsq0⟩ :=
    gen_numerics_opt h hh₀ hW3 hn hp3 hWn hap hRd16 (by have := (Fact.out : q.Prime).pos; omega) hPpos hPpos' hRpos hN₀ GN b1
  set X := 2 ^ h / D with hXdef
  set Y := 2 ^ h₀ / (32 * a * n * P * R) * 2 ^ W / (2 * P') with hYdef
  set U := 16 * p ^ 2 * P ^ 2 * (4 * P' ^ 2) * Rd with hUdef
  replace hDN : D * (N₀ + 1) ≤ 2 ^ h₀ := hDN
  replace hXY : X ≤ Y := hXY
  replace hYX : Y ≤ 4 * X := hYX
  replace hYprimes : n ≤ ((Ioc Y (4 * Y)).filter Nat.Prime).card := hYprimes
  replace hgapY : 4 * Y < 2 ^ (h + W) / D := hgapY
  replace hU' : 16 * p ^ 2 * P' ^ 2 * (4 * P ^ 2) * Rd = U := hU'
  replace hUpos : 0 < U := hUpos
  replace hDs' : D = 128 * a * n * P * P' * R := hDs'
  replace hDt' : D = 128 * a * n * P' * P * R := hDt'
  replace hDD : 64 * U ≤ D * D := hDD
  replace hsq0 : 64 * U * (X * X) ≤ 4 ^ h := hsq0
  obtain ⟨sh1, m1, wE1, iE1, lE1, τ1, hsh1, hlev1, hidx1, hdist1, hcomp1, hτr1, hτsep1⟩ :=
    exists_boundary_data_steps W n X Y (2 ^ (h + W) / D) (4 ^ h / U + 1) hn4 hYprimes b2
      (X0_mul_le D h W hD) hgapY b4
  obtain ⟨sh2, m2, wE2, iE2, lE2, τ2, hsh2, hlev2, hidx2, hdist2, hcomp2, hτr2, hτsep2⟩ :=
    exists_boundary_data W' n a E (h + W) (4 ^ (h + W) / U + 1) hD hn4' e1 e2 e3 e4
  simp only [← hDdef] at e1 e3 hsh2 hidx2 hτsep2 hcomp2
  let ord : (ℕ → ℕ) → (ℕ → ℕ) → ℕ → ℕ → ℕ → ℕ := fun wE iE m w x =>
    if hex : ∃ k, k < m ∧ wE k = w ∧ iE k = x then hex.choose else 0
  have hord : ∀ (wE iE : ℕ → ℕ) (m : ℕ),
      (∀ k < m, ∀ k' < m, wE k = wE k' → iE k = iE k' → k = k') →
      ∀ k < m, ord wE iE m (wE k) (iE k) = k := by
    intro wE iE m hdist k hk
    have hex : ∃ k', k' < m ∧ wE k' = wE k ∧ iE k' = iE k := ⟨k, hk, rfl, rfl⟩
    have e : ord wE iE m (wE k) (iE k) = hex.choose := by simp only [ord, hex, dite_true]
    obtain ⟨q1, q2, q3⟩ := hex.choose_spec
    rw [e]
    exact hdist _ q1 _ hk q2 q3
  -- the stages of `exists_stage`
  obtain ⟨s0, s_h, s_W, s_n, -, s_ε, s_X, sc, soff, soff2, -⟩ :=
    hg0 h G0 (fun g j k => τ1 g (j - n) k) (ord wE1 iE1 m1)
  obtain ⟨t0, t_h, t_W, t_n, t_Z, t_ε, t_X, tc, toff, toff', -⟩ :=
    hg1 (h + W) (by omega) (fun g j k => τ2 (g - n) (j - 2 * n) k) (ord wE2 iE2 m2)
  obtain ⟨u0, u_h, u_W, u_n, u_Z, u_ε, u_X, uc, -, uoff', -⟩ :=
    hg2 (h + W + W') (by omega) (fun _ _ _ => 0) (fun _ _ => 0)
  have es : s0.P = P := sc.hP
  have et : t0.P = P' := tc.hP
  have eu : u0.P = P' := uc.hP
  -- room for the primes
  have hbigD : ∀ h', h₀ ≤ h' → D * (N₀ + 1) ≤ 2 ^ h' := fun h' hh' =>
    le_trans hDN (Nat.pow_le_pow_right (by norm_num) hh')
  have hNY : ∀ Dx h', 0 < Dx → Dx ≤ D → h₀ ≤ h' → N₀ ≤ 2 ^ h' / Dx := by
    intro Dx h' hDx hDxD hh'
    refine (Nat.le_div_iff_mul_le hDx).2 ?_
    calc N₀ * Dx ≤ D * (N₀ + 1) := by
          calc N₀ * Dx ≤ N₀ * D := Nat.mul_le_mul_left _ hDxD
            _ ≤ D * (N₀ + 1) := by rw [mul_comm D]; exact Nat.mul_le_mul_right _ (Nat.le_succ _)
      _ ≤ 2 ^ h' := hbigD h' hh'
  have hpan : p ≤ a * n := by omega
  have hDsL : 128 * p * P * P' ≤ D := by
    rw [hDs']
    calc 128 * p * P * P' ≤ 128 * (a * n) * P * P' :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpan))
      _ ≤ 128 * (a * n) * P * P' * R := Nat.le_mul_of_pos_right _ hRpos
      _ = _ := by ring
  have hDtL : 128 * p * P' * P ≤ D := by
    rw [hDt']
    calc 128 * p * P' * P ≤ 128 * (a * n) * P' * P :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpan))
      _ ≤ 128 * (a * n) * P' * P * R := Nat.le_mul_of_pos_right _ hRpos
      _ = _ := by ring
  -- the lines
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, Ls⟩ :=
    exists_lineStage s0 p P M P' K 0 (128 * p * P * P') n (2 ^ s0.h / (128 * p * P * P')) d d' sc
      s_n c0 hPpos hK hp3 hdet' rfl (by rw [s_h]; exact s_X) le_rfl
      (Nat.le_mul_of_pos_left _ (by norm_num))
      (by
        refine hN₀ _ ?_
        rw [s_h]
        exact hNY _ _ (by positivity) hDsL (by omega))
      (fun _ _ => 0) (fun _ _ _ => Nat.zero_le _)
  set vS := s0.addPlaneLine a1 a2 a3 a4 p 0 P' d' a5 hdet' (2 ^ s0.h / (128 * p * P * P'))
    (stepFun n (2 ^ s0.h / (128 * p * P * P'))) (fun _ _ => 0) (512 * (K : ℝ)) a6 a7 a8 a9 a10
    a11 a12 a13 a14 with hvS
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, Lt⟩ :=
    exists_lineStage t0 p P' M' P K n (128 * p * P' * P) n (2 ^ t0.h / (128 * p * P' * P)) d' d tc
      t_n c1 hPpos' hK hp3 hdet rfl (by rw [t_h]; exact t_X) le_rfl
      (Nat.le_mul_of_pos_left _ (by norm_num))
      (by
        refine hN₀ _ ?_
        rw [t_h]
        exact hNY _ _ (by positivity) hDtL (by omega))
      (fun _ _ => 0) (fun _ _ _ => Nat.zero_le _)
  set vT := t0.addPlaneLine a1 a2 a3 a4 p n P d a5 hdet (2 ^ t0.h / (128 * p * P' * P))
    (stepFun n (2 ^ t0.h / (128 * p * P' * P))) (fun _ _ => 0) (512 * (K : ℝ)) a6 a7 a8 a9 a10
    a11 a12 a13 a14 with hvT
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, Lu⟩ :=
    exists_lineStage u0 p P' M' P K (2 * n) (128 * p * P' * P) n (2 ^ u0.h / (128 * p * P' * P)) d'
      d uc u_n c2 hPpos' hK hp3 hdet rfl (by rw [u_h]; exact u_X) le_rfl
      (Nat.le_mul_of_pos_left _ (by norm_num))
      (by
        refine hN₀ _ ?_
        rw [u_h]
        exact hNY _ _ (by positivity) hDtL (by omega))
      (fun _ _ => 0) (fun _ _ _ => Nat.zero_le _)
  set vU := u0.addPlaneLine a1 a2 a3 a4 p (2 * n) P d a5 hdet (2 ^ u0.h / (128 * p * P' * P))
    (stepFun n (2 ^ u0.h / (128 * p * P' * P))) (fun _ _ => 0) (512 * (K : ℝ)) a6 a7 a8 a9 a10
    a11 a12 a13 a14 with hvU
  -- the facts about the three stages before the options
  have sh : vS.h = h := s_h
  have sW : vS.W = W := s_W
  have sn : vS.n = n := s_n
  have vh : vT.h = h + W := t_h
  have vW : vT.W = W' := t_W
  have vn : vT.n = n := t_n
  have yh : vU.h = h + W + W' := u_h
  have yW : vU.W = W' := u_W
  have yn : vU.n = n := u_n
  have bigS : 128 * a * vS.n * 1 * P * (P' * R) * (N₀ + 1) ≤ 2 ^ vS.h := by
    have e : 128 * a * vS.n * 1 * P * (P' * R) = D := by rw [sn, hDs']; ring
    rw [e, sh]; exact hbigD h (by omega)
  have bigT : 128 * a * vT.n * 1 * P' * (P * R) * (N₀ + 1) ≤ 2 ^ vT.h := by
    have e : 128 * a * vT.n * 1 * P' * (P * R) = D := by rw [vn, hDt']; ring
    rw [e, vh]; exact hbigD _ (by omega)
  have bigU : 128 * a * vU.n * 1 * P' * (P * R) * (N₀ + 1) ≤ 2 ^ vU.h := by
    have e : 128 * a * vU.n * 1 * P' * (P * R) = D := by rw [yn, hDt']; ring
    rw [e, yh]; exact hbigD _ (by omega)
  -- the options positions
  obtain ⟨uS, hOS⟩ := exists_optify_line Ls.lay (by rw [sn]; exact hn) hPpos hPpos' q Rd lam hlam R k
    hk hRpos hRq hRd A1 o1.hco o1.hAR o1.hAq hppos a (by rw [sn]; exact hap) N₀ (fun N hN => by rw [sn]; exact hN₀ N hN)
    Ls.hX bigS hRd16 (fun _ _ => 0) (fun _ _ => Nat.zero_le _)
  set sh2' : ℕ → ℕ → ℕ := fun i w => if i < n then sh2 i w else 0 with hsh2'def
  have hsh2' : ∀ i w, sh2' i w ≤ (2 ^ vT.h / (128 * a * vT.n * P' * P * R)) ^ 2 := by
    intro i w
    have e : 128 * a * vT.n * P' * P * R = D := by rw [vn, hDt']
    rw [e, vh]
    simp only [hsh2'def]
    split_ifs with hi
    · exact hsh2 i hi w
    · exact Nat.zero_le _
  obtain ⟨uT, hOT⟩ := exists_optify_line Lt.lay (by rw [vn]; exact hn) hPpos' hPpos q Rd lam hlam R k
    hk hRpos hRq hRd A2 o2.hco o2.hAR o2.hAq hppos a (by rw [vn]; exact hap) N₀ (fun N hN => by rw [vn]; exact hN₀ N hN)
    Lt.hX bigT hRd16 sh2' hsh2'
  obtain ⟨uU, hOU⟩ := exists_optify_line Lu.lay (by rw [yn]; exact hn) hPpos' hPpos q Rd lam hlam R k
    hk hRpos hRq hRd A3 o3.hco o3.hAR o3.hAq hppos a (by rw [yn]; exact hap) N₀ (fun N hN => by rw [yn]; exact hN₀ N hN)
    Lu.hX bigU hRd16 (fun _ _ => 0) (fun _ _ => Nat.zero_le _)
  -- the older stage of the change of plane
  have uSX : uS.X0 = X := by
    rw [hOS.X0_line Ls.lay, sn, sh, hXdef, hDs']
  have uSAq : uS.Aq = 4 ^ h / U + 1 := by
    rw [hOS.hAq, Ls.lay.hU, sh]
  have hstepY := stepFun_spec hYprimes
  have hr1 : ∀ i < uS.n, uS.X0 ≤ stepFun n Y i := by
    intro i hi
    have hn' : uS.n = n := hOS.hn.trans sn
    rw [hn'] at hi
    rw [uSX]
    exact le_trans hXY (hstepY.1 i hi).2.1.le
  have hr2 : ∀ i < uS.n, ∀ j < uS.n, i ≠ j → Nat.Coprime (stepFun n Y i) (stepFun n Y j) := by
    have hn' : uS.n = n := hOS.hn.trans sn
    rw [hn']
    exact fun i hi j hj hij => (Nat.coprime_primes (hstepY.1 i hi).1 (hstepY.1 j hj).1).2
      (fun e => hij (hstepY.2 i hi j hj e))
  have hr3 : ∀ i < uS.n, ∀ w, ∀ x < uS.X0, 2 * (stepFun n Y i * x + sh1 i w) < uS.Aq := by
    have hn' : uS.n = n := hOS.hn.trans sn
    intro i hi w x hx
    rw [hn'] at hi
    rw [uSX] at hx
    rw [uSAq]
    refine Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hUpos).2 ?_)
    have h1 : stepFun n Y i * x ≤ 16 * (X * X) := by
      have e : 16 * (X * X) = (4 * (4 * X)) * X := by ring
      rw [e]
      exact Nat.mul_le_mul (le_trans (hstepY.1 i hi).2.2 (Nat.mul_le_mul_left _ hYX)) hx.le
    have h2 := hsh1 i hi w
    rw [sq] at h2
    calc 2 * (stepFun n Y i * x + sh1 i w) * U ≤ 34 * (X * X) * U := by
          refine Nat.mul_le_mul_right _ ?_
          omega
      _ = 34 * ((X * X) * U) := by ring
      _ ≤ 64 * ((X * X) * U) := Nat.mul_le_mul_right _ (by norm_num)
      _ = 64 * U * (X * X) := by ring
      _ ≤ 4 ^ h := hsq0
  set s := uS.restep (stepFun n Y) sh1 hr1 hr2 hr3 with hsdef
  have sX : s.X0 = 2 ^ (h₀ + W) / (128 * a * n * P * P' * R) := by
    rw [← hDs', ← hh₀]; exact uSX
  obtain ⟨r, r_h, r_W, r_n, r_P, r_jA, r_Cv, r_frac, rtarget, rsinj⟩ :=
    hg4 h₀ G4 vS uS s (128 * a) (fun _ _ => 0) Ls.lay hOS ⟨_, _, _, _, _, rfl⟩
      (by rw [← hh₀]; exact (hOS.hh.trans sh)) (hOS.hW.trans sW) (hOS.hn.trans sn) sX rfl
      (fun i hi w => by
        show sh1 i w ≤ s.X0 ^ 2
        rw [sX, ← hDs', ← hh₀]
        exact hsh1 i hi w)
      (fun j hj i hi w x z => by
        have hoff : OffFrom d (2 * n) n n 1 uS := hOS.offFrom (fun i hi σ hσ j h1 h2 w x z => by
          obtain rfl : σ = 0 := Nat.lt_one_iff.1 hσ
          exact soff2 i hi j h1 h2 w x z)
        exact hoff j hj 0 (by omega) (2 * n + i) (by omega) (by omega) w x z)
      (fun shift τ ordOf hsh => hg3 h₀ G3 shift τ ordOf hsh) c hcbig
  -- the stages with the options position
  have hLs : OptLineLayout p P M d 0 P' (Stage.planeDigit P' d') q Rd lam k R A1 uS :=
    Stage.OptLineLayout.of_optData Ls.lay hOS
  have hLsR := hLs.restep (stepFun n Y) sh1 hr1 hr2 hr3
  have hLT : OptLineLayout p P' M' d' n P (Stage.planeDigit P d) q Rd lam k R A2 uT :=
    Stage.OptLineLayout.of_optData Lt.lay hOT
  have hLU : OptLineLayout p P' M' d' (2 * n) P (Stage.planeDigit P d) q Rd lam k R A3 uU :=
    Stage.OptLineLayout.of_optData Lu.lay hOU
  have hcls1 : cls n 1 = n := by simp [cls]
  have hcls2 : cls n (1 + 1) = 2 * n := by simp [cls]
  have hcls3 : cls n (1 + 2) = 0 := by simp [cls]
  have hcls4 : cls n (1 + 1 + 2) = n := by simp [cls]
  have uTh : uT.h = h + W := hOT.hh.trans vh
  have uTX : uT.X0 = 2 ^ (h + W) / D := by
    rw [hOT.X0_line Lt.lay, vn, vh, hDt']
  have uTAq : uT.Aq = 4 ^ (h + W) / U + 1 := by
    rw [hOT.hAq, Lt.lay.hU, vh, hU']
  have uTshift : ∀ i < n, uT.shift i = sh2 i := by
    intro i hi
    rw [hOT.shift_eq]
    funext w
    simp only [hsh2'def, hi, ite_true]
  have uUX : uU.X0 = 2 ^ (h + W + W') / D := by
    rw [hOU.X0_line Lu.lay, yn, yh, hDt']
  -- the stage `t`
  have clT : LineClassOpt p a P' M' Z' P d' d W' ε n K 1 q Rd R k lam A2 vT uT :=
    LineClassOpt.of_data (by rw [hcls1]; exact Lt.lay) hOT vh vW vn t_Z
      (by rw [Lt.hfrac, vn]; show _ + 2 * t0.ε = _; rw [t_ε])
      (by rw [← hDt']; exact e1)
      (fun i w => by have := hsh2' i w; rwa [vh, vn] at this)
      (fun i hi l hl1 hl2 w x z => by
        rw [hcls3] at hl1 hl2
        have hoff : OffFrom d' 0 n n 1 uT := hOT.offFrom (fun i hi σ hσ j h1 h2 w x z => by
          obtain rfl : σ = 0 := Nat.lt_one_iff.1 hσ
          exact toff' i hi j h1 h2 w x z)
        exact hoff i hi 0 (by omega) l (by omega) (by omega) w x z)
  have hrdT : LineReadyOpt p a P' M' Z' P d' d W' ε n K 1 q Rd R k lam A2 vT uT :=
    ⟨clT, ⟨m2, wE2, iE2, lE2, τ2, hlev2, by rw [uTX]; exact hidx2, hdist2,
      by rw [uTX]; exact hcomp2, hτr2,
      (fun i hi l hl k hk k' hk' hne hobs => by
        rw [uTh, ← hDt', clT.hstep, uTX, uTAq, uTshift i hi] at hobs
        exact hτsep2 i hi l hl k hk k' hk' hne hobs),
      (fun i hi l hl k hk z => by
        have hoff : OffTo d' n (2 * n) n n 1 (fun g j k => τ2 (g - n) (j - 2 * n) k)
            (ord wE2 iE2 m2) uT := hOT.offTo (fun i hi σ hσ j h1 h2 w x z => by
          obtain rfl : σ = 0 := Nat.lt_one_iff.1 hσ
          exact toff i hi j h1 h2 w x z)
        have := hoff i hi 0 (by omega) (2 * n + l) (by omega) (by omega) (wE2 k) (iE2 k) z
        rw [hord wE2 iE2 m2 hdist2 k hk] at this
        simp only [Nat.add_sub_cancel_left] at this
        rw [hcls2]
        exact this)⟩,
      by rw [uTX, uTh, ← hDt']; exact e3⟩
  -- the stage `u`
  have clU : LineClassOpt p a P' M' Z' P d' d W' ε n K (1 + 1) q Rd R k lam A3 vU uU :=
    LineClassOpt.of_data (by rw [hcls2]; exact Lu.lay) hOU yh yW yn u_Z
      (by rw [Lu.hfrac, yn]; show _ + 2 * u0.ε = _; rw [u_ε])
      (by rw [← hDt']; exact e2)
      (fun i w => Nat.zero_le _)
      (fun i hi l hl1 hl2 w x z => by
        rw [hcls4] at hl1 hl2
        have hoff : OffFrom d' n n n 1 uU := hOU.offFrom (fun i hi σ hσ j h1 h2 w x z => by
          obtain rfl : σ = 0 := Nat.lt_one_iff.1 hσ
          exact uoff' i hi j h1 h2 w x z)
        exact hoff i hi 0 (by omega) l hl1 hl2 w x z)
  -- the exchange of the positions
  set t := uT.swapPlane5 hLT.hT hLT.hjL hLT.hjA hLT.hjS with htdef
  set u := uU.swapPlane5 hLU.hT hLU.hjL hLU.hjA hLU.hjS with hudef
  have hs2 : 2 < s.T := by show 2 < uS.T; rw [hLs.hT]; omega
  have ht2 : 2 < t.T := by show 2 < uT.T; rw [hLT.hT]; omega
  refine ⟨r, s, t, u, ⟨r_h, r_W, r_n, r_P, r_jA, r_Cv, r_frac, rtarget⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, rfl, ?_, ?_,
      vT, uT, hLT.hT, hLT.hjL, hLT.hjA, hLT.hjS, rfl, hrdT⟩, ⟨?_, ?_, ?_, ?_, rfl, ?_, ?_⟩,
    (fun k hk => by
      rw [rtarget.rad_opt]
      show _ = uS.rad k
      rw [hLs.hrad]
      interval_cases k <;> simp [optRad, lineOptRad, simpleRad]), rsinj,
    Stage.exists_crs r s (by rw [r_W]; omega) (by show 1 ≤ uS.W; rw [hOS.hW, sW]; omega), ?_, ?_,
    Stage.exists_crs s t (by show 2 ≤ uS.W; rw [hOS.hW, sW]; omega)
      (by show 1 ≤ uT.W; rw [clT.hW]; omega),
    Stage.exists_crs t u (by show 2 ≤ uT.W; rw [clT.hW]; omega)
      (by show 1 ≤ uU.W; rw [clU.hW]; omega), ?_⟩
  · show uS.h = _
    rw [hOS.hh, sh, hh₀]
  · show uS.W = _
    rw [hOS.hW, sW]
  · show uS.n = _
    rw [hOS.hn, sn]
  · show uS.P = _
    rw [hLs.hP]
  · exact hLs.hjA
  · exact hOS.hCv
  · show uS.frac = _
    rw [hOS.hfrac, Ls.hfrac, sn]
    show _ + 2 * s0.ε + _ = _
    rw [s_ε]
  · show uT.h = _
    rw [uTh, hh₀]
  · show uT.W = _
    exact clT.hW
  · show uT.n = _
    exact clT.hn
  · show uT.P = _
    exact hLT.hP
  · exact clT.hCv
  · exact clT.hfrac
  · show uU.h = _
    rw [hOU.hh, yh, hh₀]
  · show uU.W = _
    exact clU.hW
  · show uU.n = _
    exact clU.hn
  · show uU.P = _
    exact hLU.hP
  · exact clU.hCv
  · exact clU.hfrac
  · -- the radices
    intro k hk
    show uS.rad k = uT.rad (Equiv.swap 1 3 k)
    rw [hLs.hrad, hLT.hrad]
    interval_cases k <;> simp [Equiv.swap_apply_def, lineOptRad, simpleRad]
  · -- the change of plane
    have hsw := ExtraLayout.switchOldOpt Ls.lay hOS hlam hk o1.hAc hRq
      (by rw [hLs.hT]; omega) (by rw [hLs.hT]; omega)
    rw [hLs.hP] at hsw
    have hsB0 := hsw.restep (stepFun n Y) sh1 hr1 hr2 hr3
    have hLT' : OptLineLayout p uT.P uT.M d' n P (Stage.planeDigit P d) q Rd lam k R A2 uT := by
      rw [hLT.hP, hLT.hM]; exact hLT
    have hsw2 := (SwitchNewOpt.of_swapPlane5 hLT' hlam hk o2.hAc hRq).congr_rad
      (by rw [hLT.hP])
    have hdecD := hdecD_opt hlam hk A1 A2 o12.hco o1.hAR o2.hAR o12.hAq hs2 ht2
      (fun μ hμ => hLsR.choice2_lt hμ) (fun ν hν => Stage.swapPlane5_choice2_lt hLT hν ht2)
    have hOffS : OffTo d 0 n n n 1 (fun g j k => τ1 g (j - n) k) (ord wE1 iE1 m1) uS :=
      hOS.offTo (fun i hi σ hσ j h1 h2 w x z => by
        obtain rfl : σ = 0 := Nat.lt_one_iff.1 hσ
        exact soff i hi j h1 h2 w x z)
    have hOffT : OffFrom d' 0 n n 1 uT := hOT.offFrom (fun i hi σ hσ j h1 h2 w x z => by
      obtain rfl : σ = 0 := Nat.lt_one_iff.1 hσ
      exact toff' i hi j h1 h2 w x z)
    intro μ μ' ν ν' hc hc' hsum
    exact change_bullet_opt (p := p) (P := P) (P' := P') (n := n) (Rd := Rd) (U := U) (D := D)
      (h := h) (W := W) (Y := Y) s t hp3 d d' hdet hdet' c0 c1 (dj _ _ (by omega)) _ _ _ hsB0
      ⟨_, hsw2⟩ hdecD (hOS.hP.trans Ls.lay.hP) hLT.hP hUdef hDD
      (by show uS.U₂ = U; rw [hOS.hU₂, Ls.lay.hU])
      (by show uT.U₂ = U; rw [hOT.hU₂, Lt.lay.hU]; exact hU')
      (hOS.hn.trans sn) clT.hn (hOS.hh.trans sh) (by show uT.h = _; rw [uTh]) (hOS.hW.trans sW)
      uSX uTX uSAq rfl (by show uT.step = _; rw [clT.hstep, uTX]) hstepY.1
      (stepFun_spec e1).1 sh1 sh2 rfl (fun j hj => by show uT.shift j = _; exact uTshift j hj)
      hXY hgapY b3 m1 wE1 iE1 lE1 τ1 hsh1 hsh2 hlev1 hidx1 hdist1 hcomp1 hτr1 hτsep1
      (ord wE1 iE1 m1) (hord wE1 iE1 m1 hdist1) hOffS hOffT μ μ' ν ν' hc hc' hsum
  · -- the boundary after the change, on the stages before the exchange
    intro μ μ' ν ν' hc hc' hsum
    refine Stage.crs_inj_swapPlane5 uT uU hLT.hT hLT.hjL hLT.hjA hLT.hjS hLU.hT hLU.hjL hLU.hjA
      hLU.hjS (hLU.hU.trans hLT.hU.symm) (hLU.hrad.trans hLT.hrad.symm)
      (fun μ μ' ν ν' hc hc' hsum =>
        LineReadyOpt.crs_inj hlam hk A2 A3 o2.hAc o3.hAc hRq o23.hco o2.hAR o3.hAR o23.hAq hap hRd16 hn
          hp3 h3n hdet' hdet hrdT clU (by rw [hOU.hh, yh, uTh]) hc hc' hsum)
      μ μ' ν ν' hc hc' hsum

end CillerueloQuasiSidon

