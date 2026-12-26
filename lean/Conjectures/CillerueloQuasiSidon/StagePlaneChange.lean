import Conjectures.CillerueloQuasiSidon.StageLineReady
import Conjectures.CillerueloQuasiSidon.StagePlaneBoundaryData
import Conjectures.CillerueloQuasiSidon.StageSwap
import Conjectures.CillerueloQuasiSidon.StageLines
import Conjectures.CillerueloQuasiSidon.StageBase
import Conjectures.CillerueloQuasiSidon.BoundaryArith
import Conjectures.CillerueloQuasiSidon.StagePlaneInsertion
import Conjectures.CillerueloQuasiSidon.StageSecPlane
import Mathlib.Tactic

/-!
# A change of the active plane between concrete stages

`exists_plane_generation`: for widths `W`, `W'` and given planes and codes `P, M, Z, d`
(`ClassData`), there is a plane prime `P' > P` such that for all large first levels `h` there are
concrete stages `r`, `s`, `t`, `u` with `r`, `s` in the plane `𝔽_P^2` and `t`,
`u` in the plane `𝔽_{P'}^2`, with first levels `h`, `h + W`, `h + 2W`, `h + 2W + W'`, such that the
sum is injective on the retained pairs of the insertion of the line of the new plane `(r, s)`, of
the change of plane `(s, t)` and of the following boundary `(t, u)`.

* `r` is a stage of `exists_stage` (`exists_plane_insertion`), an `InsertionTarget` whose steps are
  not divisible by given primes, so that a stage can be put before it;
* `s` is a stage of `exists_stage` with an inactive line of `𝔽_{P'}^2` appended;
* `t`, `u` are stages of `exists_stage` in the new plane with an inactive line of `𝔽_P^2` appended
  and the positions `1`, `3` exchanged, so the active plane is at position `3`.

The boundary `(r, s)` is `exists_plane_insertion`; `(s, t)` is `crs_inj_change`; `(t, u)` is `LineReady.crs_inj` on the stages before
the exchange, carried over by `Stage.crs_inj_swapPlane`. The stage `t` is a `LineStart` stage, which unchanged stages can
continue. The stages `s`, `t`, `u` have
indices `X = ⌊2^{level} / (128 p P P')⌋`; `t`, `u` have prime steps in `(X, 4X]`, and `s` in
`(Y, 4Y]` for the step base `Y` of the insertion, `X ≤ Y ≤ 4X`. All three boundaries have retained
pairs (`Stage.exists_crs`). This is one change of plane, not a `StageSeq`.
-/

open Finset

namespace CillerueloQuasiSidon

namespace Stage

/-- A stage has marks of every level. -/
lemma marks_nonempty (s : Stage) {a : ℕ} (ha : a < s.W) : (s.marks a).Nonempty := by
  have hR : 0 < s.R a := by
    rcases Nat.eq_zero_or_pos (s.R a) with h | h
    · have := s.hR_lo a ha
      rw [h] at this
      simp only [Nat.cast_zero, zero_mul, mul_zero] at this
      have h1 : (0 : ℝ) < stageDelta := by unfold stageDelta; positivity
      have h2 : (0 : ℝ) < s.P := by exact_mod_cast s.hP.pos
      exact absurd this (not_le.2 (mul_pos h1 h2))
    · exact h
  refine ⟨((0, 0, ⟨0, s.hZ⟩), (4 ^ a, 0, 0, fun _ => 0)), s.mem_marks.2 ?_⟩
  have hn := s.hn
  have hS := s.hS
  have h4 : 0 < 4 ^ a := by positivity
  exact ⟨by show 0 < s.n; omega, hS, mem_stageWords.1 (show 4 ^ a ∈ stageWords a by
    unfold stageWords; rw [Finset.mem_Ico]; omega), s.hX0, hR, fun k => s.hb _⟩

/-- Two consecutive stages have retained pairs. -/
lemma exists_crs (s t : Stage) (hs : 2 ≤ s.W) (ht : 1 ≤ t.W) : ∃ μ ν, Crs s t μ ν := by
  obtain ⟨μ, hμ⟩ := s.marks_nonempty (a := s.W - 1) (by omega)
  obtain ⟨ν, hν⟩ := t.marks_nonempty (a := 0) (by omega)
  exact ⟨μ, ν, ⟨s.W - 1, by omega, by omega, hμ⟩, 0, by omega, hν⟩

end Stage

set_option maxHeartbeats 1600000 in
/-- **A change of the active plane between concrete stages**, preceded by the insertion of the line
of the new plane. See the module docstring. -/
theorem exists_plane_generation (W W' : ℕ) (hW3 : 3 ≤ W) (hW3' : 3 ≤ W') (ε : ℝ) (hε : 0 < ε)
    (p : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) (n K : ℕ) (hn : 2 ≤ n) (h3n : 3 * n ≤ p)
    (hK : p ≤ K * n) (hWn : 448 * n * n ≤ 2 ^ W) (hn4' : n ≤ 4 ^ W')
    (Hs Nd : ℕ) (hHs : 1 ≤ Hs) (hpNd : p ≤ Nd)
    (P M Z : ℕ) [Fact P.Prime] (d : ℕ → ℤ × ℤ)
    (hdet : ∀ i < p, ∀ j < p, i ≠ j → det2 (dirZ P d i) (dirZ P d j) ≠ 0)
    (hC : ClassData p P M Z d W ε n K) :
    ∃ (P' M' Z' : ℕ) (d' : ℕ → ℤ × ℤ) (hP' : P'.Prime), P < P' ∧
      (haveI := Fact.mk hP'; (∀ i < p, ∀ j < p, i ≠ j → det2 (dirZ P' d' i) (dirZ P' d' j) ≠ 0) ∧
        ClassData p P' M' Z' d' W' ε n K ∧ SecPlane P' M' Z' d' W' ε Hs Nd) ∧ ∃ H : ℕ, ∀ h₀, H ≤ h₀ → ∀ c : ℕ → ℕ,
      (∀ l < n, (c l).Prime ∧ 2 ^ (h₀ - W) / (32 * p * P) < c l) → ∃ r s t u : Stage,
      (r.h = h₀ ∧ r.W = W ∧ r.n = n ∧ r.P = P ∧ r.jA = 1 ∧ r.Cv = 64 * (K : ℝ) ∧
        r.frac = 1 / n + 2 * ε ∧ InsertionTarget p P M Z d n c r) ∧
      (s.h = h₀ + W ∧ s.W = W ∧ s.n = n ∧ s.P = P ∧ s.jA = 1 ∧ s.Cv = 512 * (K : ℝ) ∧
        s.frac = 1 / n + 1 / n + 2 * ε) ∧
      (t.h = h₀ + W + W ∧ t.W = W' ∧ t.n = n ∧ t.P = P' ∧ t.jA = 3 ∧ t.Cv = 512 * (K : ℝ) ∧
        t.frac = 1 / n + 1 / n + 2 * ε ∧
        LineStart p P' M' Z' P d' d W' ε n K 1 t) ∧
      (u.h = h₀ + W + W + W' ∧ u.W = W' ∧ u.n = n ∧ u.P = P' ∧ u.jA = 3 ∧ u.Cv = 512 * (K : ℝ) ∧
        u.frac = 1 / n + 1 / n + 2 * ε) ∧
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
      have : n ≤ 448 * n * n := by nlinarith
      omega
    exact le_trans h1 (Nat.pow_le_pow_left (by norm_num) W)
  have hPp : P.Prime := Fact.out
  obtain ⟨P', M', Z', d', hPp', hPP, -, -, hdetNd, hSec⟩ :=
    exists_secPlane W' (by omega) ε hε P Hs Nd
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
  obtain ⟨g0, hg0⟩ := H 0 n (2 * n) c0 c1 c2 (dj _ _ (by omega)) (dj _ _ (by omega))
    (dj _ _ (by omega))
  obtain ⟨g1, hg1⟩ := H' n (2 * n) 0 c1 c2 c0 (dj _ _ (by omega)) (dj _ _ (by omega))
    (dj _ _ (by omega))
  obtain ⟨g2, hg2⟩ := H' (2 * n) 0 n c2 c0 c1 (dj _ _ (by omega)) (dj _ _ (by omega))
    (dj _ _ (by omega))
  set D := 32 * p * (4 * P' * P) with hDdef
  have hD : 0 < D := by positivity
  obtain ⟨h₁, hb1⟩ := boundary_hyps_large W n p (4 * P' * P) hW3 hD
  obtain ⟨h₂, hb2⟩ := boundary_hyps_large W' n p (4 * P' * P) hW3' hD
  obtain ⟨g3, hg3⟩ := H (2 * n) 0 n c2 c0 c1 (dj _ _ (by omega)) (dj _ _ (by omega))
    (dj _ _ (by omega))
  obtain ⟨g4, hg4⟩ := exists_plane_insertion p P P' M Z W n K hp3 ε d d' hdet hn h3n hWn
  obtain ⟨N₀, hN₀⟩ := many_primes n
  set C₀ := (2 * P') ^ 2 * n.factorial + 32 * n * n with hC₀
  refine ⟨P', M', Z', d', hPp', hPP, ⟨hdet', hC'0, hSec⟩, max (max (max (max g0 g1) (max g2 (max h₁ h₂))) (max (max g3 g4)
    (D * (N₀ + 1)))) (W + 32 * p * P * (C₀ + 1)), fun h₀ hh c hcav => ?_⟩
  simp only [max_le_iff] at hh
  obtain ⟨⟨⟨⟨G0, G1⟩, G2, B1, B2⟩, ⟨G3, G4⟩, GN⟩, GC⟩ := hh
  have hcbig : ∀ l < n, (c l).Prime ∧ (2 * P') ^ 2 * n.factorial < c l ∧ 32 * n * n ≤ c l := by
    intro l hl
    have h1 : C₀ + 1 ≤ 2 ^ (h₀ - W) / (32 * p * P) := by
      refine (Nat.le_div_iff_mul_le (by positivity)).2 ?_
      rw [mul_comm]
      exact le_trans (by omega : 32 * p * P * (C₀ + 1) ≤ h₀ - W) (Nat.lt_two_pow_self).le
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
  -- the step base of the insertion
  set X := 2 ^ h / D with hXdef
  set Y := 2 ^ h₀ / (32 * p * P) * 2 ^ W / (2 * P') with hYdef
  have hXpos : 0 < X := by
    rcases Nat.eq_zero_or_pos X with e | e
    · rw [e] at b1
      simp at b1
      omega
    · exact e
  have hDN : D * (N₀ + 1) ≤ 2 ^ h₀ := le_trans GN (Nat.lt_two_pow_self).le
  have hXN : N₀ ≤ X := (Nat.le_div_iff_mul_le hD).2 (by
    rw [mul_comm]
    have : 2 ^ h₀ ≤ 2 ^ h := Nat.pow_le_pow_right (by norm_num) (by omega)
    have : D * N₀ ≤ D * (N₀ + 1) := Nat.mul_le_mul_left _ (by omega)
    omega)
  have hDsplit : D = 32 * p * P * (4 * P') := by rw [hDdef]; ring
  have hE : 0 < 32 * p * P := by positivity
  set X₀ := 2 ^ h₀ / (32 * p * P) with hX₀
  set X' := 2 ^ h / (32 * p * P) with hX'
  have hXX' : X = X' / (4 * P') := by
    rw [hXdef, hX', Nat.div_div_eq_div_mul, hDsplit]
  have hmul : X₀ * 2 ^ W ≤ X' := by
    rw [hX', hh₀]; exact X0_mul_le _ h₀ W hE
  have hup' : X' < 2 ^ W * (X₀ + 1) := by
    obtain ⟨-, q⟩ := div_bounds (2 ^ h₀) (32 * p * P) hE
    rw [← hX₀] at q
    rw [hX', Nat.div_lt_iff_lt_mul hE, hh₀, pow_add]
    calc 2 ^ h₀ * 2 ^ W < (X₀ + 1) * (32 * p * P) * 2 ^ W :=
          Nat.mul_lt_mul_of_pos_right q (by positivity)
      _ = 2 ^ W * (X₀ + 1) * (32 * p * P) := by ring
  have hXmul : X * (4 * P') ≤ X' := by rw [hXX']; exact Nat.div_mul_le_self _ _
  have hX₀pos : 0 < X₀ := by
    refine (Nat.le_div_iff_mul_le hE).2 ?_
    have q1 : 32 * p * P ≤ D := by rw [hDsplit]; exact Nat.le_mul_of_pos_right _ (by omega)
    have q2 : D ≤ D * (N₀ + 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hYmul : Y * (2 * P') ≤ X₀ * 2 ^ W := Nat.div_mul_le_self _ _
  have hXY : X ≤ Y := by
    refine (Nat.le_div_iff_mul_le (by positivity)).2 ?_
    have q1 : 2 ^ W * (X₀ + 1) ≤ 2 * (X₀ * 2 ^ W) := by
      have : 2 ^ W * 1 ≤ 2 ^ W * X₀ := Nat.mul_le_mul_left _ hX₀pos
      have e : 2 * (X₀ * 2 ^ W) = 2 ^ W * X₀ + 2 ^ W * X₀ := by ring
      rw [e, mul_add]
      omega
    have e : X * (4 * P') = 2 * (X * (2 * P')) := by ring
    have q2 : X * (4 * P') < 2 * (X₀ * 2 ^ W) := lt_of_le_of_lt hXmul (lt_of_lt_of_le hup' q1)
    rw [e] at q2
    exact (Nat.lt_of_mul_lt_mul_left q2).le
  have hYX : Y ≤ 4 * X := by
    have q1 : X' < (X + 1) * (4 * P') := by
      rw [hXX']; exact (div_bounds X' (4 * P') (by positivity)).2
    have q2 : Y * (2 * P') < (2 * X + 2) * (2 * P') := by
      have e : (X + 1) * (4 * P') = (2 * X + 2) * (2 * P') := by ring
      omega
    have := Nat.lt_of_mul_lt_mul_right q2
    omega
  have hYprimes : n ≤ ((Ioc Y (4 * Y)).filter Nat.Prime).card := hN₀ Y (le_trans hXN hXY)
  have hgapY : 4 * Y < 2 ^ (h + W) / D := by
    refine (Nat.le_div_iff_mul_le hD).2 ?_
    have hY1 : 1 ≤ Y := le_trans hXpos hXY
    have q1 : (4 * Y + 1) * D ≤ 5 * Y * D := Nat.mul_le_mul_right _ (by omega)
    have q2 : 5 * Y * D = 10 * (Y * (2 * P') * (32 * p * P)) := by rw [hDsplit]; ring
    have q3 : Y * (2 * P') * (32 * p * P) ≤ 2 ^ h :=
      le_trans (Nat.mul_le_mul_right _ (le_trans hYmul hmul)) (Nat.div_mul_le_self _ _)
    have q4 : 10 ≤ 2 ^ W := by
      have : 10 ≤ 448 * n * n := by nlinarith
      omega
    have q5 : 10 * 2 ^ h ≤ 2 ^ (h + W) := by
      rw [pow_add, mul_comm (2 ^ h)]; exact Nat.mul_le_mul_right _ q4
    show (4 * Y + 1) * D ≤ 2 ^ (h + W)
    omega
  -- the boundary data of the two boundaries
  set U := 16 * p ^ 2 * P ^ 2 * (4 * P' ^ 2) with hUdef
  have hU' : 16 * p ^ 2 * P' ^ 2 * (4 * P ^ 2) = U := by rw [hUdef]; ring
  obtain ⟨sh1, m1, wE1, iE1, lE1, τ1, hsh1, hlev1, hidx1, hdist1, hcomp1, hτr1, hτsep1⟩ :=
    exists_boundary_data_steps W n X Y (2 ^ (h + W) / D) (4 ^ h / U + 1) hn4 hYprimes b2
      (X0_mul_le D h W hD) hgapY b4
  obtain ⟨sh2, m2, wE2, iE2, lE2, τ2, hsh2, hlev2, hidx2, hdist2, hcomp2, hτr2, hτsep2⟩ :=
    exists_boundary_data W' n p (4 * P' * P) (h + W) (4 ^ (h + W) / U + 1) hD hn4' e1 e2 e3 e4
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
  -- the lines
  have hDs : D = 128 * p * P * P' := by rw [hDdef]; ring
  have hDt : D = 128 * p * P' * P := by rw [hDdef]; ring
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, Ls⟩ :=
    exists_lineStage s0 p P M P' K 0 D n Y d d' sc s_n c0 hPpos hK hp3 hdet' hDs
      (by rw [s_h]; exact s_X) (by rw [s_h]; exact hXY) (by rw [s_h]; exact hYX) hYprimes sh1
      (by rw [s_h]; exact hsh1)
  set s := s0.addPlaneLine a1 a2 a3 a4 p 0 P' d' a5 hdet' (2 ^ s0.h / D)
    (stepFun n Y) sh1 (512 * (K : ℝ)) a6 a7 a8 a9 a10 a11 a12 a13 a14 with hs
  obtain ⟨sB, hsB⟩ := SwitchOld.addPlaneLine (p := p) (c := 0) (P' := P') (M := M) (d := d)
    (d' := d') (s := s0) (by rw [es]; exact sc) a5 hdet' (2 ^ s0.h / D)
    (stepFun n Y) sh1 (512 * (K : ℝ)) a6 a7 a8 a9 a10 a11 a12 a13 a14
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, Lt⟩ :=
    exists_lineStage t0 p P' M' P K n D n (2 ^ t0.h / D) d' d tc t_n c1 hPpos' hK hp3 hdet hDt
      (by rw [t_h]; exact t_X) le_rfl (Nat.le_mul_of_pos_left _ (by norm_num))
      (by rw [t_h]; exact e1) sh2 (by rw [t_h]; exact hsh2)
  set v := t0.addPlaneLine a1 a2 a3 a4 p n P d a5 hdet (2 ^ t0.h / D)
    (stepFun n (2 ^ t0.h / D)) sh2 (512 * (K : ℝ)) a6 a7 a8 a9 a10 a11 a12 a13 a14 with hv
  have hexA := SwitchNew.swapPlane (p := p) (c := n) (P := P) (M := M') (d := d)
    (d' := d') (t := t0) (by rw [et]; exact tc) a5 hdet (2 ^ t0.h / D)
    (stepFun n (2 ^ t0.h / D)) sh2 (512 * (K : ℝ)) a6 a7 a8 a9 a10 a11 a12 a13 a14
  have huprimes : n ≤ ((Ioc (2 ^ (h + W + W') / D) (4 * (2 ^ (h + W + W') / D))).filter
      Nat.Prime).card := (hb2 (h + W) (by omega)).2.1
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, Lu⟩ :=
    exists_lineStage u0 p P' M' P K (2 * n) D n (2 ^ u0.h / D) d' d uc u_n c2 hPpos' hK hp3 hdet
      hDt (by rw [u_h]; exact u_X) le_rfl (Nat.le_mul_of_pos_left _ (by norm_num))
      (by rw [u_h]; exact huprimes) (fun _ _ => 0)
      (fun _ _ _ => Nat.zero_le _)
  set y := u0.addPlaneLine a1 a2 a3 a4 p (2 * n) P d a5 hdet (2 ^ u0.h / D)
    (stepFun n (2 ^ u0.h / D)) (fun _ _ => 0) (512 * (K : ℝ)) a6 a7 a8 a9 a10 a11 a12 a13 a14
    with hy
  -- the facts about the three stages before the exchange
  have sh : s.h = h := s_h
  have sW : s.W = W := s_W
  have sn : s.n = n := s_n
  have sP : s.P = P := es
  have vh : v.h = h + W := t_h
  have vW : v.W = W' := t_W
  have vn : v.n = n := t_n
  have vP : v.P = P' := et
  have yh : y.h = h + W + W' := u_h
  have yW : y.W = W' := u_W
  have yn : y.n = n := u_n
  have yP : y.P = P' := eu
  have sX : s.X0 = 2 ^ h / D := by rw [Ls.hX, sh]
  have vX : v.X0 = 2 ^ (h + W) / D := by rw [Lt.hX, vh]
  have yX : y.X0 = 2 ^ (h + W + W') / D := by rw [Lu.hX, yh]
  have sstep : s.step = stepFun n Y := rfl
  have vstep : v.step = stepFun n (2 ^ (h + W) / D) := by
    show stepFun n (2 ^ t0.h / D) = _
    rw [t_h]
  have ystep : y.step = stepFun n (2 ^ (h + W + W') / D) := by
    show stepFun n (2 ^ u0.h / D) = _
    rw [u_h]
  have sAq : s.Aq = 4 ^ h / U + 1 := by rw [Ls.hAq, sh]
  have vAq : v.Aq = 4 ^ (h + W) / U + 1 := by rw [Lt.hAq, vh, hU']
  have sU : s.U₂ = U := Ls.lay.hU
  have vU : v.U₂ = U := Lt.lay.hU.trans hU'
  have yU : y.U₂ = U := Lu.lay.hU.trans hU'
  obtain ⟨sstepP, -⟩ := stepFun_spec hYprimes
  obtain ⟨vstepP, -⟩ := stepFun_spec e1
  obtain ⟨ystepP, -⟩ := stepFun_spec huprimes
  have vshift : ∀ j < n, v.shift j = sh2 j := fun _ _ => rfl
  -- the exchange of positions
  set t := v.swapPlane rfl Lt.lay.hjL Lt.lay.hjA Lt.lay.hjS with ht
  set u := y.swapPlane rfl Lu.lay.hjL Lu.lay.hjA Lu.lay.hjS with hu
  -- the stage after the change can be continued
  have hcls1 : cls n 1 = n := by simp [cls]
  have hcls2 : cls n 2 = 2 * n := by simp [cls]
  have hcls3 : cls n (1 + 2) = 0 := by simp [cls]
  have hD4 : 32 * p * (4 * P * P') = D := by rw [hDdef]; ring
  have vready : LineReady p P' M' Z' P d' d W' ε n K 1 v := by
    refine LineReady.of_data (D := D) (H := h + W) (by rw [hDdef]; ring) vh
      ⟨vW, vn, Lt.hCv, by
        rw [Lt.hfrac, vn]
        show _ + 2 * t0.ε = _
        rw [t_ε]⟩ (by rw [hcls1]; exact Lt.lay) t_Z vX vstep e1 sh2 vshift (by rw [vAq, hU'])
      (fun i hi l hl1 hl2 w x z => by
        rw [hcls3] at hl1 hl2
        exact toff' i hi l hl1 hl2 w x z) m2 wE2 iE2 lE2 τ2 hsh2 hlev2 hidx2 hdist2 hcomp2 hτr2
      (by rw [hU']; exact hτsep2) e3 ?_
    intro i hi l hl k hk z
    have := toff i hi (2 * n + l) (by omega) (by omega) (wE2 k) (iE2 k) z
    rw [hord wE2 iE2 m2 hdist2 k hk] at this
    simp only [Nat.add_sub_cancel_left] at this
    rw [hcls2]
    exact this
  -- the insertion of the line
  obtain ⟨r, r_h, r_W, r_n, r_P, r_jA, r_Cv, r_frac, rtarget, rsinj⟩ :=
    hg4 h₀ G4 s (by omega) sW sn Ls.lay (by rw [sX, hh₀, hDs]) sstep
      (fun i hi w => by rw [sX]; exact hsh1 i hi w)
      (fun j hj i hi w x z => soff2 j hj (2 * n + i) (by omega) (by omega) w x z)
      (hg3 h₀ G3) c hcbig
  refine ⟨r, s, t, u, ⟨r_h, r_W, r_n, r_P, r_jA, r_Cv, r_frac, rtarget⟩, ⟨sh, sW, sn, sP, Ls.lay.hjA, Ls.hCv, ?_⟩,
    ⟨vh, vW, vn, vP, rfl, Lt.hCv, ?_, v, rfl, Lt.lay.hjL, Lt.lay.hjA, Lt.lay.hjS, rfl, vready⟩, ⟨yh, yW, yn, yP, rfl, Lu.hCv, ?_⟩,
    fun k hk => by
      rw [rtarget.core.hrad, Ls.lay.hrad]
      simp [lineRad, show k ≠ 3 by omega], rsinj,
    Stage.exists_crs r s (by rw [r_W]; omega) (by rw [sW]; omega), ?_, ?_,
    Stage.exists_crs s t (by rw [sW]; omega) (by change 1 ≤ v.W; rw [vW]; omega),
    Stage.exists_crs t u (by change 2 ≤ v.W; rw [vW]; omega)
      (by change 1 ≤ y.W; rw [yW]; omega), ?_⟩
  · rw [Ls.hfrac, sn]
    show _ + 2 * s0.ε = _
    rw [s_ε]
  · show v.frac = _
    rw [Lt.hfrac, vn]
    show _ + 2 * t0.ε = _
    rw [t_ε]
  · show y.frac = _
    rw [Lu.hfrac, yn]
    show _ + 2 * u0.ε = _
    rw [u_ε]
  · -- the radices
    intro k hk
    show s.rad k = v.rad (Equiv.swap 1 3 k)
    rw [Ls.lay.hrad, Lt.lay.hrad]
    interval_cases k <;> simp [Equiv.swap_apply_def, lineRad, simpleRad]
  · -- the change of plane
    intro μ μ' ν ν' hc hc' hsum
    have hsB0 : SwitchOld p P' d d' 0 (switchRad p P P') s sB := by
      have tr : ∀ q, q = P → SwitchOld p P' d d' 0 (switchRad p q P') s sB →
          SwitchOld p P' d d' 0 (switchRad p P P') s sB := by
        intro q e q'
        subst e
        exact q'
      exact tr _ es hsB
    have hexA0 : ∃ sA : t.Mk → ℕ, SwitchNew p P d d' n (switchRad p P P') t sA := by
      have tr : ∀ q, q = P' →
          (∃ sA : t.Mk → ℕ, SwitchNew p P d d' n (switchRad p P q) t sA) →
          ∃ sA : t.Mk → ℕ, SwitchNew p P d d' n (switchRad p P P') t sA := by
        intro q e q'
        subst e
        exact q'
      exact tr _ et hexA
    refine crs_inj_change (U := U) (D := D) (h := h) (W := W) (Y := Y) s t hp3 d d' hdet hdet' c0
      c1 (dj _ _ (by omega)) sB hsB0 hexA0 sP vP hUdef hDdef sU vU sn vn sh vh sW sX vX sAq sstep
      vstep sstepP vstepP sh1 sh2 rfl vshift hXY hgapY b3 m1 wE1 iE1 lE1 τ1 hsh1 hsh2 hlev1 hidx1
      hdist1 hcomp1 hτr1 hτsep1 ?_ ?_ μ μ' ν ν' hc hc' hsum
    · intro i hi j hj k hk z
      have := (soff i hi (n + j) (by omega) (by omega) (wE1 k) (iE1 k) z).1
      rw [hord wE1 iE1 m1 hdist1 k hk] at this
      simp only [Nat.zero_add, Nat.add_sub_cancel_left] at this
      exact this
    · intro j hj i hi w x z
      have := (toff' j hj (0 + i) (by omega) (by omega) w x z).2
      rw [Nat.zero_add] at this
      exact this
  · -- the boundary after the change, on the stages before the exchange
    intro μ μ' ν ν' hc hc' hsum
    have hcls2' : cls n (1 + 1) = 2 * n := by simp [cls]
    have hcls4 : cls n (1 + 1 + 2) = n := by simp [cls]
    have yfrac : y.frac = 1 / n + 1 / n + 2 * ε := by
      rw [Lu.hfrac, yn]
      show _ + 2 * u0.ε = _
      rw [u_ε]
    have yclass : LineClass p P' M' Z' P d' d W' ε n K (1 + 1) y :=
      { basic := ⟨yW, yn, Lu.hCv, yfrac⟩
        lay := by rw [hcls2']; exact Lu.lay
        hZ := u_Z
        hX := by rw [hD4, yX, yh]
        hstep := by rw [ystep, yX]
        hstepP := by rw [ystep, yX]; exact ystepP
        hshift := fun _ _ _ => Nat.zero_le _
        hAq := by rw [Lu.hAq, yh, hU']
        younger := by
          intro i hi l hl1 hl2 w x z
          rw [hcls4] at hl1 hl2
          exact uoff' i hi l hl1 hl2 w x z }
    refine Stage.crs_inj_swapPlane v y rfl Lt.lay.hjL Lt.lay.hjA Lt.lay.hjS rfl Lu.lay.hjL
      Lu.lay.hjA Lu.lay.hjS (yU.trans vU.symm) (by rw [Lu.lay.hrad, Lt.lay.hrad])
      (fun μ μ' ν ν' hc hc' hsum =>
        vready.crs_inj hp3 h3n hdet' hdet yclass (by omega) hc hc' hsum)
      μ μ' ν ν' hc hc' hsum

end CillerueloQuasiSidon
