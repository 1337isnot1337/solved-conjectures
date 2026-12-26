import Conjectures.CillerueloQuasiSidon.StageSamePathPer
import Conjectures.CillerueloQuasiSidon.StageJunction
import Conjectures.CillerueloQuasiSidon.StageBdNumerics
import Conjectures.CillerueloQuasiSidon.StageSecPlaneEps
import Conjectures.CillerueloQuasiSidon.OptionAssignment
import Conjectures.CillerueloQuasiSidon.StageJunction
import Conjectures.CillerueloQuasiSidon.ConsolidationNumerics
import Conjectures.CillerueloQuasiSidon.StageSecPlane
import Conjectures.CillerueloQuasiSidon.StageOlderOpt
import Conjectures.CillerueloQuasiSidon.StageFiber
import Mathlib.Tactic

/-!
# The last path of a generation and the junction into the next one

`exists_last_path`: from a `LineStartOpt` stage `u` at a large level, the path of
`exists_same_path_per` to the stage `v` with periodic digits, then the junction (`junction_step0`)
into the exchange `w.swap02` of a ready options stage `w` of the next generation, as a path
`Stage.Path0 C e u.swap02 w.swap02` in the mirror layout. The next generation has the label prime
`L`, the labels `[2m, 3m)`, the plane and codes of `v` (recorded with the error `ε'` of the next
generation) and the options of `exists_consolidation_opt`.
-/

open Finset

namespace CillerueloQuasiSidon

/-- The threshold of `exists_consolidation_opt`. -/
noncomputable def consN0 (k : ℕ) : ℕ := Classical.choose (exists_consolidation_opt k)

set_option maxHeartbeats 16000000 in
theorem exists_last_path (κ : ℕ) (e W : ℕ) (hW4 : 4 ≤ W) (heW : e ≤ W) (ε : ℝ) (p : ℕ)
    [Fact p.Prime] (n K : ℕ) (hn : 2 ≤ n) (h6n : 6 * n ≤ p) (hK : p ≤ K * n)
    (hWn : 448 * n * n ≤ 2 ^ W) (hn4 : n ≤ 4 ^ W)
    (ko : ℕ) (hko : 0 < ko)
    (he : 1 / (n : ℝ) + 1 / n + 1 / n + 2 * ε + ((n / ko + 1 : ℕ) : ℝ) / n ≤ 1 / (e + 1))
    (P M Z : ℕ) [Fact P.Prime] (d : ℕ → ℤ × ℤ)
    (Hs Nd : ℕ) (hHs : 1 ≤ Hs) (hpNd : p ≤ Nd) (hSec : SecPlane P M Z d W ε Hs Nd)
    (hdetN : ∀ i < Nd, ∀ j < Nd, i ≠ j → det2 (dirZ P d i) (dirZ P d j) ≠ 0)
    (Q : ℕ) [Fact Q.Prime] (dQ : ℕ → ℤ × ℤ)
    (hdetQ : ∀ i < Nd, ∀ j < Nd, i ≠ j → det2 (dirZ Q dQ i) (dirZ Q dQ j) ≠ 0)
    (L : ℕ) [Fact L.Prime] (S E K' cu n₃ K₃ m0 : ℕ) (hS1 : 1 ≤ S) (hSH : S ≤ Hs) (hSE : S ≤ E)
    (hEK : E ≤ K' * S) (hKS : K' * S ≤ 4 * L) (hLE : 2 * L ≤ E) (hEQ : E ≤ 4 * L * Q) (hRS : 4 * L ^ 2 ≤ E ^ 2)
    (hLS : 6 * n + 2 * S ≤ L) (hcuS : 3 * n + S ≤ cu)
    (het : 1 / (n : ℝ) + (if S = 1 then (0 : ℝ) else 1 / S) + 1 / n + 2 * ε +
      ((n / ko + 1 : ℕ) : ℝ) / n ≤ 1 / (e + 1))
    (hn₃ : 2 ≤ n₃) (hn₃4 : n₃ ≤ 4 ^ W) (hLN : L ≤ Nd) (hK₃ : 6 * L ≤ K₃ * n₃)
    (hK₃S : K₃ * n₃ ≤ 11 * (K' * S))
    (hm0 : 6 * n ≤ m0)
    (hev : 1 / (n₃ : ℝ) + 1 / n₃ + 1 / n₃ + 2 * ε + ((n₃ / ko + 1 : ℕ) : ℝ) / n₃ ≤ 1 / (e + 1))
    (N : ℕ) (hN : 1 ≤ N) (hcuNd : cu + (N + 2) * n₃ ≤ Nd) (hcuL : cu + (N + 2) * n₃ ≤ L)
    (hmp : m0 + (N + 2) * n₃ ≤ p)
    (q Rd : ℕ) [Fact q.Prime] (lam : ZMod q) (hlam : lam ≠ 0) (R : ℕ) (hRpos : 0 < R) (hRq : R ≤ q) (hRd : 2 * q ≤ Rd)
    (hκp : 46 * p ≤ κ * n) (hRd16 : Rd ≤ 512 * R ^ 2) (A0 A1 A2 A3 A4 : ℕ → ℕ) (B : ℕ → ℕ → ℕ)
    (o0 : OptSteps q R ko A0) (o1 : OptSteps q R ko A1) (o2 : OptSteps q R ko A2)
    (o3 : OptSteps q R ko A3) (o4 : OptSteps q R ko A4)
    (oB : ∀ i, i ≤ N → OptSteps q R ko (B i))
    (o01 : OptStepsPair q R ko A0 A1) (o12 : OptStepsPair q R ko A1 A2)
    (o23 : OptStepsPair q R ko A2 A3) (o34 : OptStepsPair q R ko A3 A4)
    (o4B : OptStepsPair q R ko A4 (B 0))
    (oBp : ∀ i, i < N → OptStepsPair q R ko (B i) (B (i + 1)))
    (nT : ℕ) (hnT0 : 0 < nT) (hnT : nT ≤ n₃) (kF : ℕ)
    (Al : ℕ → ℕ) (oL : OptSteps q R nT Al) (oX : OptStepsCross q R ko nT (B N) Al)
    (hevP : 1 / (n₃ : ℝ) + 1 / n₃ + 1 / n₃ + 2 * ε + ((n₃ / nT + 1 : ℕ) : ℝ) / n₃ +
      ((n₃ / kF + 1 : ℕ) : ℝ) / n₃ ≤ 1 / (e + 1))
    (ε' : ℝ) (hSec' : SecPlane P M Z d W ε' Hs Nd)
    (m : ℕ) (hm2 : 2 ≤ m) (hm3 : 3 * m ≤ L) (hm4 : m ≤ 4 ^ W) (Kn a' : ℕ) (hKn : L ≤ Kn * m)
    (ha' : 46 * L ≤ a' * m) (hcs1 : m ≤ cu + (N + 1) * n₃) (hcs2 : cu + (N + 1) * n₃ + n₃ ≤ 2 * m)
    (hRd256 : 256 * R ^ 2 ≤ Rd) (hkF : 0 < kF) (hnT8 : 8 * kF ≤ nT)
    (hN0 : consN0 kF ≤ 32 * (p * Q * R)) (C : ℝ)
    (hC1 : 1024 * (κ : ℝ) * K' + 1024 * K₃ ≤ C) (hC2 : 64 * (a' : ℝ) ≤ C)
    (hfr' : 1 / (m : ℝ) + 2 * ε' + ((m / kF + 1 : ℕ) : ℝ) / m ≤ 1 / (e + 1))
    (hDD : a' * m ≤ 4 * K₃ * n₃) :
    ∃ (q' : ℕ) (hq' : q'.Prime) (Rd' R1 : ℕ) (lam' : ZMod q') (A' : ℕ → ℕ),
      lam' ≠ 0 ∧ OptSteps q' R1 kF A' ∧ 2 * q' ≤ Rd' ∧ 256 * R1 ^ 2 ≤ Rd' ∧ Rd' ≤ 512 * R1 ^ 2 ∧
      R1 ≤ q' ∧ 0 < R1 ∧ R1 = 4 * (p * Q * R) ∧ Rd' = 16 * p ^ 2 * Q ^ 2 * Rd ∧ 64 * R1 ^ 2 < q' ∧
      (∀ r < kF, 8 * R1 < A' r ∧ A' r ≤ 32 * R1 ∧ (A' r).Prime) ∧
      ∃ H : ℕ, ∀ j (u : Stage), LineStartOpt p κ P M Z Q d dQ W ε n K j q Rd R ko lam A0 u → H ≤ u.h →
        ∃ b w : Stage, w.h = u.h + 5 * W + (N + 1) * W + W ∧
        (haveI := Fact.mk hq'; ReadyStageOpt L a' P M Z d W ε' m 2 q' Rd' R1 kF lam' A' b w) ∧
        Stage.Path0 C e u.swap02 w.swap02 := by
  classical
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have hQ0 : 0 < Q := (Fact.out : Q.Prime).pos
  have hL0 : 0 < L := (Fact.out : L.Prime).pos
  have hP0 : 0 < P := (Fact.out : P.Prime).pos
  have hq0 : 0 < q := (Fact.out : q.Prime).pos
  have : NeZero p := ⟨hp0.ne'⟩
  have : NeZero q := ⟨hq0.ne'⟩
  have hK₃0 : 0 < K₃ := by
    rcases Nat.eq_zero_or_pos K₃ with h | h
    · subst h; omega
    · exact h
  have ha'0 : 0 < a' := by
    rcases Nat.eq_zero_or_pos a' with h | h
    · subst h; omega
    · exact h
  have hL3 : 3 ≤ L := by omega
  have hNe : (N + 1) * n₃ = N * n₃ + n₃ := by ring
  -- the consolidation of the three lowest positions
  let Bt : ℕ → Finset ℤ := fun t => packTriple (Rd : ℤ) ((4 * Q ^ 2 : ℕ) : ℤ)
    ((range R).image fun x => (optDigit q lam (Al t) x : ℤ))
    (planeSet Q (dirZ Q dQ (cu + (N + 1) * n₃ + t))) (lineSet p ((m0 + (N + 1) * n₃ + t : ℕ) : ZMod p))
  have hBc : ∀ i < nT, (diffSet (Bt i)).card ≤ 64 * (R * p * Q) := fun i _ =>
    card_triple_diff_opt q p Q lam (Al i) R _ _ _ _
  obtain ⟨q', R', step, hq', hq1, hq2, hR', h2q, h256, h512, hRq', hstep, hstepinj, lam', hlam',
    f, g, hf, hfinj, hg, hginj, hdec⟩ :=
    (Classical.choose_spec (exists_consolidation_opt kF)) R p Q Rd hRpos hp0 hQ0 hRd256 hRd16 hN0
      nT hnT8 Bt hBc
  subst hR'
  have : Fact q'.Prime := ⟨hq'⟩
  obtain ⟨Rd', hRd'⟩ : ∃ Rd', Rd' = Rd * (4 * Q ^ 2) * (4 * p ^ 2) := ⟨_, rfl⟩
  have hRd'e : 16 * p ^ 2 * Q ^ 2 * Rd = Rd' := by rw [hRd']; ring
  rw [hRd'e] at h2q h256 h512
  let A' : ℕ → ℕ := fun r => step (g r)
  have hR'pos : 0 < 4 * (p * Q * R) := by positivity
  have hpQR : 0 < p * Q * R := by positivity
  have hAbd : ∀ r < kF, 32 * (p * Q * R) < A' r ∧ A' r ≤ 4 * (32 * (p * Q * R)) ∧ (A' r).Prime :=
    fun r hr => ⟨(hstep _ (hg r hr)).2.1, (hstep _ (hg r hr)).2.2, (hstep _ (hg r hr)).1⟩
  have hOS : OptSteps q' (4 * (p * Q * R)) kF A' := by
    refine ⟨fun r hr r' hr' hne => ?_, fun r hr => ?_, fun r hr => ?_, fun r hr r' hr' => ?_⟩
    · refine (Nat.coprime_primes (hAbd r hr).2.2 (hAbd r' hr').2.2).2 fun h => hne ?_
      exact hginj r hr r' hr' (hstepinj _ (hg r hr) _ (hg r' hr') h)
    · have := (hAbd r hr).1; omega
    · have h1 := hAbd r hr
      have : 0 < 32 * (p * Q * R) := by omega
      constructor
      · omega
      · have hXX : p * Q * R ≤ (p * Q * R) ^ 2 := by rw [sq]; exact Nat.le_mul_self _
        omega
    · have h1 := hAbd r hr
      have h2 := hAbd r' hr'
      have hle : (A' r + A' r') * (4 * (p * Q * R)) ≤ (256 * (p * Q * R)) * (4 * (p * Q * R)) :=
        Nat.mul_le_mul_right _ (by omega)
      have e : (256 * (p * Q * R)) * (4 * (p * Q * R)) = 1024 * (p * Q * R) ^ 2 := by ring
      omega
  -- the periodic type map
  let F : ℕ → ℕ := fun j => f (j % kF)
  have hFT : ∀ j, F j < nT := fun j => hf _ (Nat.mod_lt _ hkF)
  have hfibP : ∀ i < n₃, Nat.card {j : ℕ // j < n₃ ∧ F j = F i} ≤ n₃ / kF + 1 :=
    fun i _ => fiber_card_le n₃ kF hkF f hfinj i
  -- the plane of the next generation
  have hC : ClassData L P M Z d W ε' m Kn :=
    hSec'.classData hHs L (Fact.out : L.Prime) hL3 hLN m Kn hm2 hKn
  have hW3 : 3 ≤ W := by omega
  have hRd2 : 2 * q' ≤ Rd' := h2q
  obtain ⟨H3, hH3⟩ := exists_readyStageOpt hC hW3 hm2 hm3 hL3 hm4 q' Rd' lam'
    hlam' (4 * (p * Q * R)) kF hkF hR'pos hRq' hRd2 A' hOS.hco hOS.hAR hOS.hAq a' ha' (by omega)
  -- the boundary data towards the next generation
  let X0f : ℕ → ℕ := fun h => 2 ^ h / (512 * K₃ * n₃ * P * (p * Q * R))
  let X1f : ℕ → ℕ := fun h => 2 ^ (h + W) / (32 * a' * m * P * (4 * (p * Q * R)))
  let Aqf : ℕ → ℕ := fun h => 4 ^ h / (16 * p ^ 2 * P ^ 2 * (4 * Q ^ 2) * (4 * L ^ 2) * Rd) + 1
  have hD0 : 0 < 512 * K₃ * n₃ * P * (p * Q * R) := by positivity
  have hD1 : 0 < 32 * a' * m * P * (4 * (p * Q * R)) := by positivity
  have hD10 : 32 * a' * m * P * (4 * (p * Q * R)) ≤ 512 * K₃ * n₃ * P * (p * Q * R) := by
    have e1 : 32 * a' * m * P * (4 * (p * Q * R)) = (a' * m) * (128 * P * (p * Q * R)) := by ring
    have e2 : 512 * K₃ * n₃ * P * (p * Q * R) = (4 * K₃ * n₃) * (128 * P * (p * Q * R)) := by ring
    rw [e1, e2]
    exact Nat.mul_le_mul_right _ hDD
  have hW8 : 8 ≤ 2 ^ W := by
    calc 8 ≤ 2 ^ 4 := by norm_num
      _ ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hW4
  obtain ⟨H1, hH1⟩ := bd_numerics W _ _ n₃ m hD0 hD1 hD10 hW8
  obtain ⟨shiftX0, mmX, wordX, idxX, levX, τX0, ordX0, hbd⟩ := exists_boundary_funs W n₃ m X0f X0f
    X1f Aqf H1 hm4 (fun h hh => (hH1 h hh).1) (fun h hh => (hH1 h hh).2.1)
    (fun h hh => (hH1 h hh).2.2.1) (fun h hh => (hH1 h hh).2.2.2.1)
    (fun h hh => (hH1 h hh).2.2.2.2)
  let shiftX : ℕ → ℕ → ℕ → ℕ := fun h i w => if H1 ≤ h ∧ i < n₃ then shiftX0 h i w else 0
  have hshX : ∀ h i w, shiftX h i w ≤ (2 ^ h / (512 * K₃ * n₃ * P * (p * Q * R))) ^ 2 := by
    intro h i w
    by_cases hh : H1 ≤ h ∧ i < n₃
    · have h0 : shiftX h i w = shiftX0 h i w := by simp [shiftX, hh]
      rw [h0]
      exact (hbd h hh.1).hsh i hh.2 w
    · have h0 : shiftX h i w = 0 := by simp [shiftX, hh]
      rw [h0]
      exact Nat.zero_le _
  let τX : ℕ → ℕ → ℕ → ℕ → ℝ := fun h g' j k => τX0 h (g' - (cu + (N + 1) * n₃)) (j - 2 * m) k
  have hdn1 : Disjoint (Set.Ico (cu + (N + 1) * n₃) (cu + (N + 1) * n₃ + n₃)) (Set.Ico (2 * m) (2 * m + m)) :=
    Set.disjoint_left.2 fun x hx hy => by simp only [Set.mem_Ico] at hx hy; omega
  have hdn2 : Disjoint (Set.Ico (2 * m) (2 * m + m)) (Set.Ico (cu + N * n₃) (cu + N * n₃ + n₃)) :=
    Set.disjoint_left.2 fun x hx hy => by simp only [Set.mem_Ico] at hx hy; omega
  obtain ⟨H2, hH2⟩ := exists_same_path_per κ e W hW4 heW ε p n K hn h6n hK hWn hn4 ko hko he P M Z d
    Hs Nd hHs hpNd hSec hdetN Q dQ hdetQ L S E K' cu n₃ K₃ m0 hS1 hSH hSE hEK hKS hLE hEQ hRS hLS
    hcuS het hn₃ hn₃4 hLN hK₃ hK₃S hm0 hev N hN hcuNd hcuL hmp q Rd lam hlam R hRpos hRq hRd hκp
    hRd16 A0 A1 A2 A3 A4 B o0 o1 o2 o3 o4 oB o01 o12 o23 o34 o4B oBp nT hnT0 hnT F hFT kF hfibP Al
    oL oX hevP (2 * m) m (by omega) hdn1 hdn2 shiftX hshX τX ordX0
  refine ⟨q', hq', Rd', 4 * (p * Q * R), lam', A', hlam', hOS, h2q, h256, h512, hRq', hR'pos, rfl,
    by rw [hRd']; ring, (by have e : 64 * (4 * (p * Q * R)) ^ 2 = 1024 * (p * Q * R) ^ 2 := (by ring); omega),
    fun r hr => ⟨by have := (hAbd r hr).1; omega, by have := (hAbd r hr).2.1; omega,
      (hAbd r hr).2.2⟩, max H1 (max H2 H3), fun j u hu hH => ?_⟩
  obtain ⟨v, hv, hvh, hvW, hvn, hvZ, hvε, hvX0, hvstep, hvCv, hvfrac, hvshift, hvAq, hvOff,
    hpath⟩ := hH2 j u hu (by omega)
  have hH1v : H1 ≤ v.h := by omega
  obtain ⟨bb, w, hwh, hw⟩ := hH3 (v.h + W) (by omega) 2
  have hwh' : w.h = v.h + v.W := by rw [hwh, hvW]
  have hwX0 : w.X0 = X1f v.h := by
    rw [hw.hX, hwh]
  have hvX0' : v.X0 = X0f v.h := hvX0
  have hvAq' : v.Aq = Aqf v.h := hvAq
  have hbd' : BoundaryData v.W v.n m v.X0 v.X0 w.X0 v.Aq (shiftX0 v.h) (mmX v.h) (wordX v.h)
      (idxX v.h) (levX v.h) (τX0 v.h) (ordX0 v.h) := by
    rw [hvW, hvn, hvX0', hwX0, hvAq']
    exact hbd v.h hH1v
  have hcnv : v.n ≤ ((Ioc v.X0 (4 * v.X0)).filter Nat.Prime).card := by
    rw [hvn, hvX0']; exact (hH1 v.h hH1v).1
  have hgap0 : 4 * v.X0 < w.X0 := by
    rw [hwX0, hvX0']; exact (hH1 v.h hH1v).2.2.2.1
  have hvshift' : ∀ i < v.n, v.shift i = shiftX0 v.h i := by
    intro i hi
    rw [hvshift]
    funext w'
    have : i < n₃ := by rw [← hvn]; exact hi
    simp [shiftX, hH1v, this]
  have hOff' : OffTo d (cu + (N + 1) * n₃) (2 * m) m v.n 1
      (fun g' j k => τX0 v.h (g' - (cu + (N + 1) * n₃)) (j - 2 * m) k) (ordX0 v.h) v := by
    rw [hvn]; exact hvOff
  have hvstep' : v.step = stepFun v.n v.X0 := by rw [hvstep, hvn, hvX0']
  have hstep0 : Stage.Step0 e v.swap02 w.swap02 :=
    junction_step0 e hv hw hvW.symm hwh' hRd' rfl (by omega) (by rw [hvn]; omega) hL3 hkF hm3 Nd
      (by omega) hdetN f (fun i => rfl) Bt (fun t => rfl) hdec (by omega) (by omega) hvstep' hcnv hgap0
      (shiftX0 v.h) (mmX v.h) (wordX v.h) (idxX v.h) (levX v.h) (τX0 v.h) (ordX0 v.h) hbd' hvshift'
      hOff'
  have hfine : Stage.Fine C e w.swap02 := by
    refine Stage.Fine.swap02 ⟨?_, ?_, ?_, ?_⟩
    · rw [hw.hCv]; push_cast; linarith
    · rw [hw.hW]; omega
    · rw [hw.hW]; exact heW
    · rw [hw.hfrac]; exact hfr'
  have hpath' : Stage.Path0 C e u.swap02 v.swap02 :=
    (hpath.mono hC1 le_rfl).swap02.toPath0
  exact ⟨bb, w, by omega, hw, Relation.TransGen.tail hpath' ⟨hstep0, hfine⟩⟩

end CillerueloQuasiSidon
