import Conjectures.CillerueloQuasiSidon.StageGeneration
import Conjectures.CillerueloQuasiSidon.StageSwap
import Conjectures.CillerueloQuasiSidon.StageLines
import Conjectures.CillerueloQuasiSidon.StagePlaneLine
import Conjectures.CillerueloQuasiSidon.BoundaryArith
import Mathlib.Tactic

/-!
# Waiting stages with a line of a second plane

After a change of plane a stage has four lower positions: the label, an inactive line of the old
plane, radix `1`, and the new active plane. This file gives the analogue of `ReadyStage` for this
layout, on the stage before the positions `1`, `3` are exchanged (`LineReady`), and after the
exchange (`LineStart`): such stages exist at every large level (`exists_lineOlderStage`), two
consecutive ones satisfy the injectivity of the sum (`LineReady.crs_inj`), and from a given one
there is a path of any length (`LineStart.exists_path`).
-/

open Finset

namespace CillerueloQuasiSidon

namespace Stage

/-- The stage with a line of the plane `𝔽_Q^2` appended is an `ExtraLayout` stage, with the digits
`planeDigit`. -/
lemma addPlaneLine_extraLayout (s : Stage) {p P M c Q : ℕ} [Fact Q.Prime] {d dQ : ℕ → ℤ × ℤ}
    (h : LayoutCore p P M d c s) (hcp : c + s.n ≤ p)
    (hdet : ∀ i < p, ∀ j < p, i ≠ j → det2 (dirZ Q dQ i) (dirZ Q dQ j) ≠ 0)
    (X0 : ℕ) (step : ℕ → ℕ) (shift : ℕ → ℕ → ℕ) (Cv : ℝ)
    (hCv : 0 < Cv) (hX0 : 0 < X0) (hX0le : X0 ≤ s.X0) (hXstep : ∀ i < s.n, X0 ≤ step i)
    (hcop : ∀ i < s.n, ∀ j < s.n, i ≠ j → Nat.Coprime (step i) (step j))
    (hU : s.U₂ * (4 * Q ^ 2) ≤ 4 ^ s.h)
    (hup : ∀ i < s.n, ∀ w, ∀ x < X0,
      2 * (step i * x + shift i w) < 4 ^ s.h / (s.U₂ * (4 * Q ^ 2)) + 1)
    (hvol_ge : (2 : ℝ) ^ s.h ≤ Cv * ((s.n : ℝ) * s.S * X0 * s.P * Q))
    (hvol_le : (s.n : ℝ) * s.S * X0 * s.P * Q ≤ Cv * 2 ^ s.h) :
    ExtraLayout p P M d c Q (planeDigit Q dQ)
      (s.addPlaneLine h.hT h.hjL h.hjA h.hjS p c Q dQ hcp hdet X0 step shift Cv hCv hX0 hX0le
        hXstep hcop hU hup hvol_ge hvol_le) where
  hP := h.hP
  hM := h.hM
  hS := h.hS
  hT := rfl
  hU := by
    show s.U₂ * (4 * Q ^ 2) = _
    rw [h.hU]
  hrad := by
    funext k
    show (if k = 3 then 4 * Q ^ 2 else s.rad k) = lineRad p P Q k
    rw [h.hrad]
    rfl
  hdir := h.hdir
  hlab := h.hlab
  hjL := h.hjL
  hjA := h.hjA
  hjS := h.hjS
  hsec := h.hsec
  hb := fun _ => rfl
  hdg := fun _ _ _ => rfl
  hsmall := fun _ _ => by
    have : NeZero Q := ⟨(Fact.out : Q.Prime).ne_zero⟩
    exact ptPack_double_lt _
  hinj := fun i hi x hx y hy e => by
    have hi' : i < s.n := hi
    have hn := s.hn
    obtain ⟨j, hj, hij⟩ : ∃ j < s.n, i ≠ j := by
      by_cases h0 : i = 0
      · exact ⟨1, by omega, by omega⟩
      · exact ⟨0, by omega, h0⟩
    exact planeDigit_inj hdet (i := c + i) (j := c + j) (by omega) (by omega) (by omega) hx hy e
  hρ := h.hρ

end Stage

/-- A stage of `exists_stage` with a line of a second plane appended, for given indices, prime steps
and shifts. -/
structure LineStage (p P M Q : ℕ) [Fact Q.Prime] (d dQ : ℕ → ℤ × ℤ) (c K D : ℕ) (w : Stage) : Prop where
  lay : ExtraLayout p P M d c Q (Stage.planeDigit Q dQ) w
  hX : w.X0 = 2 ^ w.h / D
  hAq : w.Aq = 4 ^ w.h / (16 * p ^ 2 * P ^ 2 * (4 * Q ^ 2)) + 1
  hCv : w.Cv = 512 * (K : ℝ)
  hfrac : w.frac = 1 / w.n + 1 / w.n + 2 * w.ε

/-- **Appending the line to a stage of `exists_stage`.** The arithmetic conditions of `addPos` hold
for `X = ⌊2^h / (128 p P Q)⌋`, primes in `(Y, 4Y]` with `X ≤ Y ≤ 4X` and shifts at most `X²`. -/
lemma exists_lineStage (st : Stage) (p P M Q K c D n Y : ℕ) [Fact Q.Prime]
    (d dQ : ℕ → ℤ × ℤ) (h : LayoutCore p P M d c st) (hn : st.n = n) (hcp : c + n ≤ p)
    (hP : 0 < P) (hK : p ≤ K * n) (hp3 : 3 ≤ p)
    (hdet : ∀ i < p, ∀ j < p, i ≠ j → det2 (dirZ Q dQ i) (dirZ Q dQ j) ≠ 0)
    (hD : D = 128 * p * P * Q) (hX0 : st.X0 = 2 ^ st.h / (32 * p * P))
    (hXY : 2 ^ st.h / D ≤ Y) (hY4 : Y ≤ 4 * (2 ^ st.h / D))
    (hprimes : n ≤ ((Ioc Y (4 * Y)).filter Nat.Prime).card)
    (shift : ℕ → ℕ → ℕ) (hsh : ∀ i < n, ∀ w, shift i w ≤ (2 ^ st.h / D) ^ 2) :
    ∃ (hT : st.T = 3) (hL : st.jL = 0) (hA : st.jA = 1) (hS : st.jS = 2) (hcp' : c + st.n ≤ p)
      (hCv : (0 : ℝ) < 512 * (K : ℝ)) (hXpos : 0 < 2 ^ st.h / D) (hX0le : 2 ^ st.h / D ≤ st.X0)
      (hXstep : ∀ i < st.n, 2 ^ st.h / D ≤ stepFun n Y i)
      (hcop : ∀ i < st.n, ∀ j < st.n, i ≠ j →
        Nat.Coprime (stepFun n Y i) (stepFun n Y j))
      (hU : st.U₂ * (4 * Q ^ 2) ≤ 4 ^ st.h)
      (hup : ∀ i < st.n, ∀ w, ∀ x < 2 ^ st.h / D,
        2 * (stepFun n Y i * x + shift i w) <
          4 ^ st.h / (st.U₂ * (4 * Q ^ 2)) + 1)
      (hvol_ge : (2 : ℝ) ^ st.h ≤
        512 * (K : ℝ) * ((st.n : ℝ) * st.S * ((2 ^ st.h / D : ℕ) : ℝ) * st.P * Q))
      (hvol_le : (st.n : ℝ) * st.S * ((2 ^ st.h / D : ℕ) : ℝ) * st.P * Q ≤
        512 * (K : ℝ) * 2 ^ st.h),
      LineStage p P M Q d dQ c K D
        (st.addPlaneLine hT hL hA hS p c Q dQ hcp' hdet (2 ^ st.h / D)
          (stepFun n Y) shift (512 * (K : ℝ)) hCv hXpos hX0le hXstep hcop hU hup
          hvol_ge hvol_le) := by
  have hQpos : 0 < Q := (Fact.out : Q.Prime).pos
  have hppos : 0 < p := by omega
  have hDpos : 0 < D := by rw [hD]; positivity
  have hKpos : 0 < K := by
    rcases Nat.eq_zero_or_pos K with e | e
    · rw [e, zero_mul] at hK
      omega
    · exact e
  have hn2 : 2 ≤ n := hn ▸ st.hn
  set X := 2 ^ st.h / D with hX
  obtain ⟨hstep, hinj⟩ := stepFun_spec hprimes
  have hXpos : 0 < X := by
    rcases Nat.eq_zero_or_pos X with e | e
    · have q := hstep 0 (by omega)
      have : Y = 0 := by omega
      rw [this] at q
      omega
    · exact e
  set U := 16 * p ^ 2 * P ^ 2 with hUdef
  have hUpos : 0 < U := by positivity
  have hXD : X * D ≤ 2 ^ st.h := Nat.div_mul_le_self _ _
  have hsq : X * D * (X * D) ≤ 4 ^ st.h := by
    have h4 : (4 : ℕ) ^ st.h = 2 ^ st.h * 2 ^ st.h := by rw [← mul_pow]; norm_num
    rw [h4]; exact Nat.mul_le_mul hXD hXD
  have hUD : 34 * (U * (4 * Q ^ 2)) ≤ D * D := by
    have : D * D = 256 * (U * (4 * Q ^ 2)) := by rw [hD, hUdef]; ring
    omega
  have hbig : 34 * (X * X) * (U * (4 * Q ^ 2)) ≤ 4 ^ st.h := by
    calc 34 * (X * X) * (U * (4 * Q ^ 2)) = (X * X) * (34 * (U * (4 * Q ^ 2))) := by ring
      _ ≤ (X * X) * (D * D) := Nat.mul_le_mul_left _ hUD
      _ = X * D * (X * D) := by ring
      _ ≤ 4 ^ st.h := hsq
  have hUh : st.U₂ * (4 * Q ^ 2) ≤ 4 ^ st.h := by
    rw [h.hU]
    refine le_trans ?_ hbig
    have : 0 < X * X := Nat.mul_pos hXpos hXpos
    exact Nat.le_mul_of_pos_left _ (by omega)
  have hup : ∀ i < st.n, ∀ w : ℕ, ∀ x < X, 2 * (stepFun n Y i * x + shift i w) <
      4 ^ st.h / (st.U₂ * (4 * Q ^ 2)) + 1 := by
    intro i hi w x hx
    rw [hn] at hi
    rw [h.hU]
    refine Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le (by positivity)).2 ?_)
    refine le_trans (Nat.mul_le_mul_right _ ?_) hbig
    have h1 : stepFun n Y i * x ≤ 16 * (X * X) := by
      have e : 16 * (X * X) = (4 * (4 * X)) * X := by ring
      rw [e]
      exact Nat.mul_le_mul (le_trans (hstep i hi).2.2 (Nat.mul_le_mul_left _ hY4)) hx.le
    have h2 := hsh i hi w
    rw [sq] at h2
    omega
  have hvol1 : 2 ^ st.h ≤ 512 * K * (n * 1 * X * P * Q) := by
    have h1 : 2 ^ st.h < (X + 1) * D := (div_bounds (2 ^ st.h) D hDpos).2
    have h2 : (X + 1) * D ≤ 2 * X * D := Nat.mul_le_mul_right _ (by omega)
    have h3 : 2 * X * D = 256 * (p * (X * P * Q)) := by rw [hD]; ring
    have h4 : p * (X * P * Q) ≤ K * n * (X * P * Q) := Nat.mul_le_mul_right _ hK
    have h5 : 512 * K * (n * 1 * X * P * Q) = 512 * (K * n * (X * P * Q)) := by ring
    omega
  have hvol2 : n * 1 * X * P * Q ≤ 512 * K * 2 ^ st.h := by
    have h1 : n * 1 * X * P * Q ≤ X * D := by
      have e1 : n * 1 * X * P * Q = n * (X * P * Q) := by ring
      have e2 : X * D = 128 * p * (X * P * Q) := by rw [hD]; ring
      rw [e1, e2]
      exact Nat.mul_le_mul_right _ (by omega)
    have h2 : 2 ^ st.h ≤ 512 * K * 2 ^ st.h := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hCvpos : (0 : ℝ) < 512 * (K : ℝ) := by
    have : (0 : ℝ) < K := by exact_mod_cast hKpos
    positivity
  have hX0le : X ≤ st.X0 := by
    rw [hX0]
    refine Nat.div_le_div_left ?_ (by positivity)
    have e : D = 32 * p * P * (4 * Q) := by rw [hD]; ring
    rw [e]
    exact Nat.le_mul_of_pos_right _ (by omega)
  have hXstep : ∀ i < st.n, X ≤ stepFun n Y i := by
    rw [hn]; exact fun i hi => le_trans hXY (hstep i hi).2.1.le
  have hcop : ∀ i < st.n, ∀ j < st.n, i ≠ j →
      Nat.Coprime (stepFun n Y i) (stepFun n Y j) := by
    rw [hn]
    exact fun i hi j hj hij => (Nat.coprime_primes (hstep i hi).1 (hstep j hj).1).2
      (fun e => hij (hinj i hi j hj e))
  have hvol_ge : (2 : ℝ) ^ st.h ≤
      512 * (K : ℝ) * ((st.n : ℝ) * st.S * (X : ℝ) * st.P * Q) := by
    rw [hn, h.hS, h.hP]; exact_mod_cast hvol1
  have hvol_le : (st.n : ℝ) * st.S * (X : ℝ) * st.P * Q ≤ 512 * (K : ℝ) * 2 ^ st.h := by
    rw [hn, h.hS, h.hP]; exact_mod_cast hvol2
  have hcp' : c + st.n ≤ p := by rw [hn]; exact hcp
  refine ⟨h.hT, h.hjL, h.hjA, h.hjS, hcp', hCvpos, hXpos, hX0le, hXstep, hcop, hUh, hup,
    hvol_ge, hvol_le, ?_⟩
  refine
    { lay := Stage.addPlaneLine_extraLayout st h hcp' hdet _ _ _ _ _ _ _ _ _ _ _ _ _
      hX := rfl
      hAq := by
        show 4 ^ st.h / (st.U₂ * (4 * Q ^ 2)) + 1 = _
        rw [h.hU]
        rfl
      hCv := rfl
      hfrac := by
        show 1 / (st.n : ℝ) + (if st.S = 1 then (0 : ℝ) else 1 / st.S) + 1 / st.n + 2 * st.ε = _
        rw [h.hS]
        simp
        rfl }

/-- A stage of the generation in the plane `𝔽_R^2` (codes `M, Z, d`) which carries an inactive
line of the plane `𝔽_L^2` (directions `dL`), with labels in the class `cls n j` and its offsets for
the stage before it. -/
structure LineClass (p R M Z L : ℕ) [Fact L.Prime] (d dL : ℕ → ℤ × ℤ) (W : ℕ) (ε : ℝ)
    (n K j : ℕ) (v : Stage) : Prop where
  basic : v.W = W ∧ v.n = n ∧ v.Cv = 512 * (K : ℝ) ∧ v.frac = 1 / n + 1 / n + 2 * ε
  lay : ExtraLayout p R M d (cls n j) L (Stage.planeDigit L dL) v
  hZ : v.Z = Z
  hX : v.X0 = 2 ^ v.h / (32 * p * (4 * L * R))
  hstep : v.step = stepFun n v.X0
  hstepP : ∀ i < n, (v.step i).Prime ∧ v.X0 < v.step i ∧ v.step i ≤ 4 * v.X0
  hshift : ∀ i < n, ∀ w, v.shift i w ≤ v.X0 ^ 2
  hAq : v.Aq = 4 ^ v.h / (16 * p ^ 2 * R ^ 2 * (4 * L ^ 2)) + 1
  younger : ∀ i < n, ∀ l, cls n (j + 2) ≤ l → l < cls n (j + 2) + n → ∀ w x (z : Fin v.Z),
    Near (((crd (dirZ v.P d l) (v.dir i) (v.off i 0 w x z)).1.val : ℝ) / v.P) v.ρ ∧
    Near (((crd (dirZ v.P d l) (v.dir i) (v.off i 0 w x z)).2.val : ℝ) / v.P -
      ((z.val : ℕ) : ℝ) / v.M) v.ρ

/-- A `LineClass` stage which can be continued by unchanged stages. -/
structure LineReady (p R M Z L : ℕ) [Fact L.Prime] (d dL : ℕ → ℤ × ℤ) (W : ℕ) (ε : ℝ)
    (n K j : ℕ) (v : Stage) : Prop extends LineClass p R M Z L d dL W ε n K j v where
  older : OlderData d W n j (stepFun n (2 ^ (v.h + W) / (32 * p * (4 * L * R)))) v
  gap : 4 * v.X0 < 2 ^ (v.h + W) / (32 * p * (4 * L * R))

/-- A `LineReady` stage from the data of an ordinary boundary, given as in `exists_boundary_data`
with the step base `X = ⌊2^H / D⌋`. -/
lemma LineReady.of_data {p R M Z L D H : ℕ} [Fact L.Prime] {d dL : ℕ → ℤ × ℤ} {W : ℕ} {ε : ℝ}
    {n K j : ℕ} {v : Stage} (hD : 32 * p * (4 * L * R) = D) (vh : v.h = H)
    (basic : v.W = W ∧ v.n = n ∧ v.Cv = 512 * (K : ℝ) ∧ v.frac = 1 / n + 1 / n + 2 * ε)
    (lay : ExtraLayout p R M d (cls n j) L (Stage.planeDigit L dL) v) (hZ : v.Z = Z)
    (vX : v.X0 = 2 ^ H / D) (vstep : v.step = stepFun n (2 ^ H / D))
    (hprimes : n ≤ ((Ioc (2 ^ H / D) (4 * (2 ^ H / D))).filter Nat.Prime).card)
    (sh : ℕ → ℕ → ℕ) (vshift : ∀ i < n, v.shift i = sh i)
    (vAq : v.Aq = 4 ^ H / (16 * p ^ 2 * R ^ 2 * (4 * L ^ 2)) + 1)
    (younger : ∀ i < n, ∀ l, cls n (j + 2) ≤ l → l < cls n (j + 2) + n → ∀ w x (z : Fin v.Z),
      Near (((crd (dirZ v.P d l) (v.dir i) (v.off i 0 w x z)).1.val : ℝ) / v.P) v.ρ ∧
      Near (((crd (dirZ v.P d l) (v.dir i) (v.off i 0 w x z)).2.val : ℝ) / v.P -
        ((z.val : ℕ) : ℝ) / v.M) v.ρ)
    (m : ℕ) (wordE idxE levE : ℕ → ℕ) (τ : ℕ → ℕ → ℕ → ℝ)
    (hsh : ∀ i < n, ∀ w, sh i w ≤ (2 ^ H / D) ^ 2)
    (hlev : ∀ k < m, (W + 1) / 2 ≤ levE k ∧ levE k < W ∧ IsLevel (levE k) (wordE k))
    (hidx : ∀ k < m, idxE k < 2 ^ H / D)
    (hdist : ∀ k < m, ∀ k' < m, wordE k = wordE k' → idxE k = idxE k' → k = k')
    (hcomp : ∀ l, (W + 1) / 2 ≤ l → l < W → ∀ w, IsLevel l w → ∀ x < 2 ^ H / D,
      ∃ k < m, wordE k = w ∧ idxE k = x)
    (hτr : ∀ i < n, ∀ l < n, ∀ k < m, 1 / 4 ≤ τ i l k ∧ τ i l k ≤ 1 / 2)
    (hτsep : ∀ i < n, ∀ l < n, ∀ k < m, ∀ k' < m, k ≠ k' →
      (∃ u ∈ ({0} : Finset ℤ), ∃ u' ∈ ({0} : Finset ℤ),
        obs (1 * stepFun n (2 ^ (H + W) / D) l) (stepFun n (2 ^ H / D) i)
          (fun w => (((4 ^ H / (16 * p ^ 2 * R ^ 2 * (4 * L ^ 2)) + 1) * w : ℕ) : ℤ)) (sh i)
          (wordE k) (idxE k) u =
        obs (1 * stepFun n (2 ^ (H + W) / D) l) (stepFun n (2 ^ H / D) i)
          (fun w => (((4 ^ H / (16 * p ^ 2 * R ^ 2 * (4 * L ^ 2)) + 1) * w : ℕ) : ℤ)) (sh i)
          (wordE k') (idxE k') u') →
      1 / 10 ^ 8 * (1 / 2 : ℝ) ^ min (levE k) (levE k') < |τ i l k - τ i l k'|)
    (gap : 4 * (2 ^ H / D) < 2 ^ (H + W) / D)
    (off : ∀ i < n, ∀ l < n, ∀ k < m, ∀ (z : Fin v.Z),
      Near (((crd (v.dir i) (dirZ v.P d (cls n (j + 1) + l))
        (v.off i 0 (wordE k) (idxE k) z)).1.val : ℝ) / v.P -
        (((z.val : ℕ) : ℝ) + τ i l k) / v.M) v.ρ ∧
      Near (((crd (v.dir i) (dirZ v.P d (cls n (j + 1) + l))
        (v.off i 0 (wordE k) (idxE k) z)).2.val : ℝ) / v.P) v.ρ) :
    LineReady p R M Z L d dL W ε n K j v := by
  obtain ⟨hstep, -⟩ := stepFun_spec hprimes
  subst hD
  refine
    { basic := basic
      lay := lay
      hZ := hZ
      hX := by rw [vX, vh]
      hstep := by rw [vstep, vX]
      hstepP := by rw [vstep, vX]; exact hstep
      hshift := by
        intro i hi w
        rw [vX, vshift i hi]
        exact hsh i hi w
      hAq := by rw [vAq, vh]
      younger := younger
      older := ⟨m, wordE, idxE, levE, τ, hlev, by rw [vX]; exact hidx, hdist,
        by rw [vX]; exact hcomp, hτr, ?_, off⟩
      gap := by rw [vX, vh]; exact gap }
  intro i hi l hl k hk k' hk' hne hobs
  rw [vh, vstep, vshift i hi, vAq] at hobs
  exact hτsep i hi l hl k hk k' hk' hne hobs

/-- Line stages with any shifts and older data: for every large level, every class and all data of
an ordinary boundary for younger steps `nstep`, a `LineClass` stage carrying them. -/
theorem exists_lineOlderStage {p R M Z L : ℕ} {d dL : ℕ → ℤ × ℤ} [Fact p.Prime] [Fact R.Prime]
    [Fact L.Prime] {W : ℕ} {ε : ℝ} {n K : ℕ} (hC : ClassData p R M Z d W ε n K)
    (hW3 : 3 ≤ W) (hp3 : 3 ≤ p) (h3n : 3 * n ≤ p) (hK : p ≤ K * n)
    (hdetL : ∀ i < p, ∀ j < p, i ≠ j → det2 (dirZ L dL i) (dirZ L dL j) ≠ 0) :
    ∃ g : ℕ, ∀ h, g ≤ h → ∀ (s : ℕ) (nstep : ℕ → ℕ) (shift : ℕ → ℕ → ℕ) (m : ℕ)
      (wordE idxE levE : ℕ → ℕ) (τ : ℕ → ℕ → ℕ → ℝ),
      (∀ i < n, ∀ w, shift i w ≤ (2 ^ h / (32 * p * (4 * L * R))) ^ 2) →
      (∀ k < m, (W + 1) / 2 ≤ levE k ∧ levE k < W ∧ IsLevel (levE k) (wordE k)) →
      (∀ k < m, idxE k < 2 ^ h / (32 * p * (4 * L * R))) →
      (∀ k < m, ∀ k' < m, wordE k = wordE k' → idxE k = idxE k' → k = k') →
      (∀ l, (W + 1) / 2 ≤ l → l < W → ∀ w, IsLevel l w → ∀ x < 2 ^ h / (32 * p * (4 * L * R)),
        ∃ k < m, wordE k = w ∧ idxE k = x) →
      (∀ i < n, ∀ l < n, ∀ k < m, 1 / 4 ≤ τ i l k ∧ τ i l k ≤ 1 / 2) →
      (∀ i < n, ∀ l < n, ∀ k < m, ∀ k' < m, k ≠ k' →
        (∃ u ∈ ({0} : Finset ℤ), ∃ u' ∈ ({0} : Finset ℤ),
          obs (1 * nstep l) (stepFun n (2 ^ h / (32 * p * (4 * L * R))) i)
            (fun w => (((4 ^ h / (16 * p ^ 2 * R ^ 2 * (4 * L ^ 2)) + 1) * w : ℕ) : ℤ)) (shift i)
            (wordE k) (idxE k) u =
          obs (1 * nstep l) (stepFun n (2 ^ h / (32 * p * (4 * L * R))) i)
            (fun w => (((4 ^ h / (16 * p ^ 2 * R ^ 2 * (4 * L ^ 2)) + 1) * w : ℕ) : ℤ)) (shift i)
            (wordE k') (idxE k') u') →
        1 / 10 ^ 8 * (1 / 2 : ℝ) ^ min (levE k) (levE k') < |τ i l k - τ i l k'|) →
      ∃ v : Stage, v.h = h ∧ LineClass p R M Z L d dL W ε n K s v ∧ OlderData d W n s nstep v ∧
        v.X0 = 2 ^ h / (32 * p * (4 * L * R)) := by
  classical
  have hPpos : 0 < R := (Fact.out : R.Prime).pos
  have hLpos : 0 < L := (Fact.out : L.Prime).pos
  have hppos : 0 < p := by omega
  set D := 32 * p * (4 * L * R) with hDdef
  have hD : 0 < D := by positivity
  obtain ⟨g₁, hg⟩ := hC.classStage h3n
  obtain ⟨g₂, hb⟩ := boundary_hyps_large W n p (4 * L * R) hW3 hD
  refine ⟨g₁ + g₂, fun h hh s nstep shift m wordE idxE levE τ hsh hlev hidx hdist hcomp hτr
    hτsep => ?_⟩
  set ordOf : ℕ → ℕ → ℕ := fun w x =>
    if h : ∃ k, k < m ∧ wordE k = w ∧ idxE k = x then h.choose else 0 with hordOf
  have hord : ∀ k < m, ordOf (wordE k) (idxE k) = k := by
    intro k hk
    have hex : ∃ k', k' < m ∧ wordE k' = wordE k ∧ idxE k' = idxE k := ⟨k, hk, rfl, rfl⟩
    have e : ordOf (wordE k) (idxE k) = hex.choose := by simp only [hordOf, hex, dite_true]
    obtain ⟨q1, q2, q3⟩ := hex.choose_spec
    rw [e]
    exact hdist _ q1 _ hk q2 q3
  set τ' : ℕ → ℕ → ℕ → ℝ := fun g j k => τ (g - cls n s) (j - cls n (s + 1)) k with hτ'
  obtain ⟨st, hst⟩ := hg h (by omega) s (fun _ _ => 0) τ' ordOf (fun _ _ => Nat.zero_le _)
  obtain ⟨e_h, e_W, e_n, e_S, e_T, e_P, e_M, e_Z, e_ε, -, -, -, e_U, e_X, e_rad, e_dir,
    e_lab, -, -, -, off1, off2, e_jL, e_jA, e_jS, e_sec, e_b, e_ρ, -⟩ := hst
  have hcp : cls n s + n ≤ p := by
    have : (s % 3) * n ≤ 2 * n := Nat.mul_le_mul_right _ (by omega)
    unfold cls
    omega
  have core : LayoutCore p R M d (cls n s) st :=
    { hP := e_P, hM := e_M, hS := e_S, hT := e_T, hU := e_U, hrad := e_rad,
      hdir := e_dir, hlab := e_lab, hjL := e_jL, hjA := e_jA, hjS := e_jS,
      hsec := fun i => congrFun e_sec i, hb := e_b, hρ := by rw [e_ρ, e_W] }
  obtain ⟨b1, -, -, -⟩ := hb h (by omega)
  obtain ⟨hstep, -⟩ := stepFun_spec b1
  have hDs : D = 128 * p * R * L := by rw [hDdef]; ring
  have hXe : 2 ^ st.h / D = 2 ^ h / D := by rw [e_h]
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, Ls⟩ :=
    exists_lineStage st p R M L K (cls n s) D n (2 ^ h / D) d dL core e_n hcp hPpos hK hp3 hdetL
      hDs (by rw [e_h]; exact e_X) hXe.le (by rw [hXe]; omega) b1 shift
      (by rw [hXe]; exact hsh)
  set v := st.addPlaneLine a1 a2 a3 a4 p (cls n s) L dL a5 hdetL (2 ^ st.h / D)
    (stepFun n (2 ^ h / D)) shift (512 * (K : ℝ)) a6 a7 a8 a9 a10 a11 a12 a13 a14 with hv
  have vh : v.h = h := e_h
  have vW : v.W = W := e_W
  have vn : v.n = n := e_n
  have vZ : v.Z = Z := e_Z
  have vX : v.X0 = 2 ^ h / D := by rw [Ls.hX, vh]
  have vstep : v.step = stepFun n (2 ^ h / D) := rfl
  have vshift : v.shift = shift := rfl
  have vAq : v.Aq = 4 ^ h / (16 * p ^ 2 * R ^ 2 * (4 * L ^ 2)) + 1 := by rw [Ls.hAq, vh]
  have vfrac : v.frac = 1 / n + 1 / n + 2 * ε := by
    rw [Ls.hfrac, vn]
    change _ + 2 * st.ε = _
    rw [e_ε]
  have cl : LineClass p R M Z L d dL W ε n K s v :=
    { basic := ⟨vW, vn, Ls.hCv, vfrac⟩
      lay := Ls.lay
      hZ := vZ
      hX := by rw [vX, vh]
      hstep := by rw [vstep, vX]
      hstepP := by rw [vstep, vX]; exact hstep
      hshift := by rw [vX, vshift]; exact hsh
      hAq := by rw [vAq, vh]
      younger := off2 }
  refine ⟨v, vh, cl, ⟨m, wordE, idxE, levE, τ, hlev, by rw [vX]; exact hidx, hdist,
    by rw [vX]; exact hcomp, hτr, ?_, ?_⟩, vX⟩
  · intro i hi l hl k hk k' hk' hne hobs
    rw [vstep, vshift, vAq] at hobs
    exact hτsep i hi l hl k hk k' hk' hne hobs
  · intro i hi l hl k hk z
    have := off1 i hi (cls n (s + 1) + l) (Nat.le_add_right _ _) (by omega) (wordE k) (idxE k) z
    simp only [hτ', hord k hk, Nat.add_sub_cancel_left] at this
    exact this

/-- Ready line stages of every class exist at every large level. -/
theorem exists_lineReady {p R M Z L : ℕ} {d dL : ℕ → ℤ × ℤ} [Fact p.Prime] [Fact R.Prime]
    [Fact L.Prime] {W : ℕ} {ε : ℝ} {n K : ℕ} (hC : ClassData p R M Z d W ε n K)
    (hW3 : 3 ≤ W) (hp3 : 3 ≤ p) (h3n : 3 * n ≤ p) (hK : p ≤ K * n) (hn4 : n ≤ 4 ^ W)
    (hdetL : ∀ i < p, ∀ j < p, i ≠ j → det2 (dirZ L dL i) (dirZ L dL j) ≠ 0) :
    ∃ H : ℕ, ∀ h, H ≤ h → ∀ s, ∃ v : Stage, v.h = h ∧ LineReady p R M Z L d dL W ε n K s v := by
  have hD : 0 < 32 * p * (4 * L * R) := by
    have := (Fact.out : R.Prime).pos
    have := (Fact.out : L.Prime).pos
    have := (Fact.out : p.Prime).pos
    positivity
  obtain ⟨g, hg⟩ := exists_lineOlderStage hC hW3 hp3 h3n hK hdetL
  obtain ⟨h₁, hb⟩ := boundary_hyps_large W n p (4 * L * R) hW3 hD
  refine ⟨g + h₁, fun h hh s => ?_⟩
  obtain ⟨b1, b2, b3, b4⟩ := hb h (by omega)
  obtain ⟨shift, m, wordE, idxE, levE, τ, hsh, hlev, hidx, hdist, hcomp, hτr, hτsep⟩ :=
    exists_boundary_data W n p (4 * L * R) h
      (4 ^ h / (16 * p ^ 2 * R ^ 2 * (4 * L ^ 2)) + 1) hD hn4 b1 b2 b3 b4
  obtain ⟨v, vh, hc, ho, vX⟩ := hg h (by omega) s
    (stepFun n (2 ^ (h + W) / (32 * p * (4 * L * R)))) shift m wordE idxE levE τ hsh hlev hidx
    hdist hcomp hτr hτsep
  exact ⟨v, vh, { hc with older := vh ▸ ho, gap := by rw [vX, vh]; exact b3 }⟩

/-- **The boundary of two line stages**: the sum is injective on the retained pairs. -/
theorem LineReady.crs_inj {p R M Z L : ℕ} {d dL : ℕ → ℤ × ℤ} [Fact p.Prime] [Fact R.Prime]
    [Fact L.Prime] {W : ℕ} {ε : ℝ} {n K j : ℕ} (hp3 : 3 ≤ p) (h3n : 3 * n ≤ p)
    (hdet : ∀ i < p, ∀ j < p, i ≠ j → det2 (dirZ R d i) (dirZ R d j) ≠ 0)
    (hdetL : ∀ i < p, ∀ j < p, i ≠ j → det2 (dirZ L dL i) (dirZ L dL j) ≠ 0)
    {s t : Stage} (hs : LineReady p R M Z L d dL W ε n K j s)
    (ht : LineClass p R M Z L d dL W ε n K (j + 1) t) (hh : t.h = s.h + W)
    {μ μ' : s.Mk} {ν ν' : t.Mk} (hc : Stage.Crs s t μ ν) (hc' : Stage.Crs s t μ' ν')
    (hsum : s.val μ + t.val ν = s.val μ' + t.val ν') : μ = μ' ∧ ν = ν' := by
  classical
  obtain ⟨m, wordE, idxE, levE, τ, hlev, hidx, hdist, hcomp, hτr, hτsep, off1⟩ := hs.older
  have hgap := hs.gap
  have eP : s.P = R := hs.lay.hP
  have eM : s.M = M := hs.lay.hM
  have eW : s.W = W := hs.basic.1
  have en : s.n = n := hs.basic.2.1
  have tn : t.n = n := ht.basic.2.1
  have : Fact s.P.Prime := ⟨s.hP⟩
  have tr : ∀ (a b : ℕ), a = R → b = M → ∀ (c : ℕ) (w : Stage),
      ExtraLayout p R M d c L (Stage.planeDigit L dL) w →
      ExtraLayout p a b d c L (Stage.planeDigit L dL) w := by
    intro a b ea eb c w hw
    subst ea eb
    exact hw
  have hdet' : ∀ (q : ℕ) [Fact q.Prime], q = R → ∀ i < p, ∀ j < p, i ≠ j →
      det2 (dirZ q d i) (dirZ q d j) ≠ 0 := by
    intro q _ e
    subst e
    exact hdet
  have hclp : ∀ j, cls n j + n ≤ p := by
    intro j
    have : (j % 3) * n ≤ 2 * n := Nat.mul_le_mul_right _ (by omega)
    unfold cls
    omega
  have hcl3 : cls n (j + 1 + 2) = cls n j := by
    unfold cls
    rw [show j + 1 + 2 = j + 3 by ring, Nat.add_mod_right]
  have hcld : Disjoint (Set.Ico (cls n j) (cls n j + n))
      (Set.Ico (cls n (j + 1)) (cls n (j + 1) + n)) :=
    disjoint_Ico_class (by omega)
  have tX : t.X0 = 2 ^ (s.h + W) / (32 * p * (4 * L * R)) := by rw [ht.hX, hh]
  refine Stage.crs_inj_extra s t p (cls n j) (cls n (j + 1)) L hp3 d (Stage.planeDigit L dL)
    (tr _ _ eP eM _ s hs.lay) (tr _ _ eP eM _ t ht.lay)
    (fun i hi j hj hij x hx y' hy x' hx' z hz e =>
      Stage.planeDigit_add_decode hdetL hi hj hij hx hy hx' hz e)
    (by rw [ht.basic.1, eW]) (by rw [tn, en]) (by rw [hh, eW]) (by rw [en]; exact hclp j)
    (by rw [en]; exact hclp _) (by rw [en]; exact hcld) (hdet' _ eP)
    t.X0 ?_ (by rw [tX]; exact hgap) ?_ ?_ ?_ ?_ le_rfl
    m wordE idxE levE τ (by rw [eW]; exact hlev) hidx hdist (by rw [eW]; exact hcomp)
    (by rw [en]; exact hτr) ?_ ?_ ?_ hc hc' hsum
  · rw [eP, eW, tX]
    refine le_trans (Nat.mul_le_mul_left _ ?_) (Nat.div_mul_le_self _ (32 * p * (4 * L * R)))
    have e : 32 * p * (4 * L * R) = 64 * p * R * L * 2 := by ring
    omega
  · rw [en]
    exact fun i hi => ⟨(hs.hstepP i hi).1.pos, (hs.hstepP i hi).2.2⟩
  · rw [en]
    exact ht.hstepP
  · rw [en]
    exact hs.hshift
  · rw [en]
    exact fun i hi => ht.hshift i hi
  · rw [en, ht.hstep, tX]
    exact hτsep
  · rw [en]
    exact off1
  · rw [tn, en]
    intro l hl i hi w x z
    exact ht.younger l hl (cls n j + i) (by rw [hcl3]; omega) (by rw [hcl3]; omega) w x z

/-- A line stage after the exchange of the positions `1` and `3`, so that the active plane is at
position `3`, which can be continued: the exchange of a `LineReady` stage. -/
def LineStart (p R M Z L : ℕ) [Fact L.Prime] (d dL : ℕ → ℤ × ℤ) (W : ℕ) (ε : ℝ) (n K j : ℕ)
    (u : Stage) : Prop :=
  ∃ (v : Stage) (hT : v.T = 4) (hL : v.jL = 0) (hA : v.jA = 1) (hS : v.jS = 2),
    u = v.swapPlane hT hL hA hS ∧ LineReady p R M Z L d dL W ε n K j v

/-- **Waiting after a change of plane**: from a `LineStart` stage at a large level, a chain of any
positive number `N` of unchanged stages leads to a `LineStart` stage. -/
theorem LineStart.exists_chain {p R M Z L : ℕ} {d dL : ℕ → ℤ × ℤ} [Fact p.Prime] [Fact R.Prime]
    [Fact L.Prime] {W : ℕ} {ε : ℝ} {n K j H : ℕ} (hp3 : 3 ≤ p) (h3n : 3 * n ≤ p)
    (hdet : ∀ i < p, ∀ j < p, i ≠ j → det2 (dirZ R d i) (dirZ R d j) ≠ 0)
    (hdetL : ∀ i < p, ∀ j < p, i ≠ j → det2 (dirZ L dL i) (dirZ L dL j) ≠ 0)
    (hex : ∀ h, H ≤ h → ∀ s, ∃ v : Stage, v.h = h ∧ LineReady p R M Z L d dL W ε n K s v)
    {u : Stage} (hu : LineStart p R M Z L d dL W ε n K j u) (hH : H ≤ u.h) {N : ℕ} (hN : 0 < N)
    (Q : Stage → Stage → Prop)
    (hQ : ∀ x y : Stage, y.h = x.h + x.W → (∀ k < 3, x.rad k = y.rad k) →
      (∀ (μ μ' : x.Mk) (ν ν' : y.Mk), Stage.Crs x y μ ν → Stage.Crs x y μ' ν' →
        x.val μ + y.val ν = x.val μ' + y.val ν' → μ = μ' ∧ ν = ν') →
      y.W = W → y.Cv = 512 * (K : ℝ) → y.frac = 1 / n + 1 / n + 2 * ε → Q x y) :
    ∃ t : Stage, LineStart p R M Z L d dL W ε n K (j + N) t ∧ t.h = u.h + N * W ∧
      Relation.TransGen Q u t := by
  have one : ∀ (j : ℕ) (u : Stage), LineStart p R M Z L d dL W ε n K j u → H ≤ u.h →
      ∃ t : Stage, LineStart p R M Z L d dL W ε n K (j + 1) t ∧ t.h = u.h + W ∧ Q u t := by
    rintro j u ⟨v, hT, hL, hA, hS, rfl, hv⟩ hH
    change H ≤ v.h at hH
    obtain ⟨w, wh, hw⟩ := hex (v.h + W) (by omega) (j + 1)
    obtain ⟨wW, -, wC, wf⟩ := hw.basic
    refine ⟨w.swapPlane hw.lay.hT hw.lay.hjL hw.lay.hjA hw.lay.hjS, ⟨w, _, _, _, _, rfl, hw⟩, wh,
      hQ _ _ ?_ ?_ ?_ wW wC wf⟩
    · change w.h = v.h + v.W
      rw [wh, hv.basic.1]
    · intro k _
      change v.rad (Equiv.swap 1 3 k) = w.rad (Equiv.swap 1 3 k)
      rw [hw.lay.hrad, hv.lay.hrad]
    · exact Stage.crs_inj_swapPlane v w hT hL hA hS hw.lay.hT hw.lay.hjL hw.lay.hjA hw.lay.hjS
        (by rw [hw.lay.hU, hv.lay.hU]) (by rw [hw.lay.hrad, hv.lay.hrad])
        fun μ μ' ν ν' hc hc' hsum =>
          hv.crs_inj hp3 h3n hdet hdetL hw.toLineClass wh hc hc' hsum
  induction N, hN using Nat.le_induction with
  | base =>
    obtain ⟨t, ht, th, hl⟩ := one j u hu hH
    exact ⟨t, ht, by rw [th, show Nat.succ 0 = 1 from rfl, one_mul], .single hl⟩
  | succ N _ ih =>
    obtain ⟨t, ht, th, hpath⟩ := ih
    obtain ⟨y, hy, yh, hl⟩ := one (j + N) t ht (by omega)
    exact ⟨y, hy, by rw [yh, th]; ring, hpath.tail hl⟩

end CillerueloQuasiSidon
