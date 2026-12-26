import Conjectures.CillerueloQuasiSidon.StageSwapLab
import Conjectures.CillerueloQuasiSidon.StageSwapGen
import Conjectures.CillerueloQuasiSidon.StageTwoLabelStage

/-!
# The stage after the stage with two labels, in the exchanged coordinates

`exists_leave_of_sec`: from a stage `s` of `exists_sec_stage` of the label prime `L` (three positions,
`n` labels `cu + j`, one secondary label) there is a stage `u` with five positions: a line of
slope `m0 + j` of `𝔽_p^2` in position `0` (`Stage.appendLine`), the active plane at `1`, radix
`1` at `2`, the line of the retired plane `𝔽_Q^2` at `3` (`Stage.addPlaneLine`) and the principal
label of `𝔽_L^2` in position `4` (`Stage.swapLab`). These are the radices `twoLineRad p P Q L` of
the stage `t` with two labels, the younger stage of `Stage.crs_inj_leave_five`.
-/

open Finset

namespace CillerueloQuasiSidon

/-- The radices of the exchanged layout `Stage.swapG` of `twoLineRad`: the line of `𝔽_Q²` at
position `1` and the active plane at position `3`. -/
def swapRad (p P Q L : ℕ) (k : ℕ) : ℕ := twoLineRad p P Q L (Equiv.swap 1 3 k)

/-- The layout of the stage after the stage with two labels, in the exchanged coordinates. -/
structure LeaveLayout (p P M : ℕ) (d : ℕ → ℤ × ℤ) (m0 cu Q L : ℕ) (dQ : ℕ → ℤ × ℤ)
    [Fact Q.Prime] (u : Stage) : Prop where
  hP : u.P = P
  hM : u.M = M
  hT : u.T = 5
  hS : u.S = 1
  hU : u.U₂ = 16 * p ^ 2 * P ^ 2 * (4 * Q ^ 2) * (4 * L ^ 2)
  hrad : u.rad = swapRad p P Q L
  hdir : ∀ j, u.dir j = dirZ u.P d (cu + j)
  hlab : ∀ j, u.labDig j = ptPack L (labelPt (((cu + j : ℕ)) : ZMod L))
  hjL : u.jL = 4
  hjA : u.jA = 3
  hjS : u.jS = 2
  hb0 : u.b 0 = p
  hb3 : u.b 1 = Q
  hb : ∀ k, k ≠ 0 → k ≠ 1 → u.b k = 1
  hdg0 : ∀ j x, u.dg 0 j x = Stage.lineDigit p (m0 + j) x
  hdg3 : ∀ j y, u.dg 1 j y = Stage.planeDigit Q dQ (cu + j) y
  hρ : u.ρ = stageDelta / (2 * M * 2 ^ u.W)

set_option maxHeartbeats 4000000 in
theorem exists_leave_of_sec (s : Stage) (p P M Q L n cu m0 Nd K₃ : ℕ) [Fact p.Prime]
    [Fact Q.Prime] [Fact L.Prime] (d dQ : ℕ → ℤ × ℤ)
    (hT : s.T = 3) (hL : s.jL = 0) (hA : s.jA = 1) (hS2 : s.jS = 2)
    (hPs : s.P = P) (hMs : s.M = M) (hSs : s.S = 1) (hns : s.n = n)
    (hUs : s.U₂ = 16 * L ^ 2 * P ^ 2 * 1)
    (hrads : s.rad = secRad L P 2 1)
    (hdirs : ∀ j, s.dir j = dirZ s.P d (cu + j))
    (hlabs : ∀ j, s.labDig j = ptPack L (labelPt (((cu + j : ℕ)) : ZMod L)))
    (hρs : s.ρ = stageDelta / (2 * M * 2 ^ s.W))
    (hcL : cu + n ≤ L) (hmp : m0 + n ≤ p) (hLN : L ≤ Nd) (hn : 2 ≤ n)
    (hK : L ≤ K₃ * n)
    (hdetQ : ∀ i < Nd, ∀ j < Nd, i ≠ j → det2 (dirZ Q dQ i) (dirZ Q dQ j) ≠ 0)
    (hX : s.X0 = 2 ^ s.h / (32 * L * P))
    (hbig : 128 * p * P * Q * L ≤ 2 ^ s.h)
    (hprimes : n ≤ ((Ioc (2 ^ s.h / (128 * p * P * Q * L))
      (4 * (2 ^ s.h / (128 * p * P * Q * L)))).filter Nat.Prime).card)
    (shift : ℕ → ℕ → ℕ)
    (hsh : ∀ i w, shift i w ≤ (2 ^ s.h / (128 * p * P * Q * L)) ^ 2)
    (c₂ n₂ : ℕ) (o2 : OffFrom d c₂ n₂ n 1 s) (c₁ n₁ : ℕ) (τ : ℕ → ℕ → ℕ → ℝ)
    (ordOf : ℕ → ℕ → ℕ) (o1 : OffTo d cu c₁ n₁ n 1 τ ordOf s) :
    ∃ u : Stage, LeaveLayout p P M d m0 cu Q L dQ u ∧
      u.h = s.h ∧ u.W = s.W ∧ u.n = n ∧ u.Z = s.Z ∧ u.ε = s.ε ∧
      u.X0 = 2 ^ s.h / (128 * p * P * Q * L) ∧
      u.step = stepFun n (2 ^ s.h / (128 * p * P * Q * L)) ∧ u.shift = shift ∧
      u.Cv = 256 * (K₃ : ℝ) ∧ HEq u.off s.off ∧ HEq u.dir s.dir ∧ u.ρ = s.ρ ∧
      u.Aq = 4 ^ s.h / (16 * p ^ 2 * P ^ 2 * (4 * Q ^ 2) * (4 * L ^ 2)) + 1 ∧
      u.frac = 1 / n + 1 / n + 1 / n + 2 * s.ε ∧
      OffFrom d c₂ n₂ n 1 u ∧ OffTo d cu c₁ n₁ n 1 τ ordOf u := by
  classical
  have hPp : P.Prime := hPs ▸ s.hP
  have : Fact P.Prime := ⟨hPp⟩
  have hQ : 0 < Q := (Fact.out : Q.Prime).pos
  have hL0 : 0 < L := (Fact.out : L.Prime).pos
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have hP0 : 0 < P := hPp.pos
  have hK0 : 0 < K₃ := by
    rcases Nat.eq_zero_or_pos K₃ with e | e
    · rw [e, zero_mul] at hK; omega
    · exact e
  set h := s.h with hh
  set X := 2 ^ h / (128 * p * P * Q * L) with hXdef
  have hD : 0 < 128 * p * P * Q * L := by positivity
  have hXpos : 0 < X := Nat.div_pos hbig hD
  have hXs : X ≤ s.X0 := by
    rw [hX]
    refine Nat.div_le_div_left ?_ (by positivity)
    calc 32 * L * P = (32 * L * P) * 1 := by ring
      _ ≤ (32 * L * P) * (4 * p * Q) := Nat.mul_le_mul_left _ (by
        have : 0 < p * Q := Nat.mul_pos hp0 hQ
        nlinarith)
      _ = 128 * p * P * Q * L := by ring
  obtain ⟨hstep, hinj⟩ := stepFun_spec hprimes
  have hXstep : ∀ i < s.n, X ≤ stepFun n X i := by
    rw [hns]; exact fun i hi => (hstep i hi).2.1.le
  have hcop : ∀ i < s.n, ∀ j < s.n, i ≠ j → Nat.Coprime (stepFun n X i) (stepFun n X j) := by
    rw [hns]
    exact fun i hi j hj hij => (Nat.coprime_primes (hstep i hi).1 (hstep j hj).1).2
      (fun e => hij (hinj i hi j hj e))
  have hXD : X * (128 * p * P * Q * L) ≤ 2 ^ h := Nat.div_mul_le_self _ _
  have hsq : (X * (128 * p * P * Q * L)) * (X * (128 * p * P * Q * L)) ≤ 4 ^ h := by
    have h4 : (4 : ℕ) ^ h = 2 ^ h * 2 ^ h := by rw [← mul_pow]; norm_num
    rw [h4]; exact Nat.mul_le_mul hXD hXD
  have hU1 : s.U₂ * (4 * Q ^ 2) = 64 * L ^ 2 * P ^ 2 * Q ^ 2 := by rw [hUs]; ring
  have hU2 : s.U₂ * (4 * Q ^ 2) * (4 * p ^ 2) = 256 * p ^ 2 * L ^ 2 * P ^ 2 * Q ^ 2 := by
    rw [hUs]; ring
  have hG : 0 < L ^ 2 * P ^ 2 * Q ^ 2 := by positivity
  set T := X * X * (L ^ 2 * P ^ 2 * Q ^ 2) with hT'
  have hsqT : (X * (128 * p * P * Q * L)) * (X * (128 * p * P * Q * L)) = 16384 * (p ^ 2 * T) := by
    rw [hT']; ring
  have hpT : T ≤ p ^ 2 * T := Nat.le_mul_of_pos_left _ (by positivity)
  have hkey1 : 10 * (X * X) * (s.U₂ * (4 * Q ^ 2)) ≤ 4 ^ h := by
    refine le_trans ?_ hsq
    have e : 10 * (X * X) * (s.U₂ * (4 * Q ^ 2)) = 640 * T := by rw [hU1, hT']; ring
    rw [e, hsqT]; omega
  have hkey2 : 10 * (X * X) * (s.U₂ * (4 * Q ^ 2) * (4 * p ^ 2)) ≤ 4 ^ h := by
    refine le_trans ?_ hsq
    have e : 10 * (X * X) * (s.U₂ * (4 * Q ^ 2) * (4 * p ^ 2)) = 2560 * (p ^ 2 * T) := by
      rw [hU2, hT']; ring
    rw [e, hsqT]; omega
  have hXpos2 : 0 < X * X := Nat.mul_pos hXpos hXpos
  have hD1pos : 0 < s.U₂ * (4 * Q ^ 2) := by rw [hU1]; positivity
  have hD2pos : 0 < s.U₂ * (4 * Q ^ 2) * (4 * p ^ 2) := by rw [hU2]; positivity
  have hUb1 : s.U₂ * (4 * Q ^ 2) ≤ 4 ^ h :=
    le_trans (Nat.le_mul_of_pos_left _ (by omega : 0 < 10 * (X * X))) hkey1
  have hUb2 : s.U₂ * (4 * Q ^ 2) * (4 * p ^ 2) ≤ 4 ^ h :=
    le_trans (Nat.le_mul_of_pos_left _ (by omega : 0 < 10 * (X * X))) hkey2
  have hup : ∀ (U : ℕ), 0 < U → 10 * (X * X) * U ≤ 4 ^ h → ∀ i < n, ∀ w, ∀ x < X,
      2 * (stepFun n X i * x + shift i w) < 4 ^ h / U + 1 := by
    intro U hU hbU i hi w x hx
    refine Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hU).2 ?_)
    refine le_trans (Nat.mul_le_mul_right _ ?_) hbU
    have h1 : stepFun n X i * x ≤ 4 * (X * X) := by
      rw [← mul_assoc]; exact Nat.mul_le_mul (hstep i hi).2.2 hx.le
    have h2 := hsh i w
    rw [sq] at h2
    omega
  have hvolN : 2 ^ h ≤ 256 * p * K₃ * (n * X * P * Q) := by
    have h1 : 2 ^ h < (X + 1) * (128 * p * P * Q * L) := (div_bounds (2 ^ h) _ hD).2
    have h2 : (X + 1) * (128 * p * P * Q * L) ≤ 2 * X * (128 * p * P * Q * L) :=
      Nat.mul_le_mul_right _ (by omega)
    have h3 : 2 * X * (128 * p * P * Q * L) = 256 * p * (L * (X * P * Q)) := by ring
    have h4 : L * (X * P * Q) ≤ K₃ * n * (X * P * Q) := Nat.mul_le_mul_right _ hK
    have h5 : 256 * p * (K₃ * n * (X * P * Q)) = 256 * p * K₃ * (n * X * P * Q) := by ring
    have h6 : 256 * p * (L * (X * P * Q)) ≤ 256 * p * (K₃ * n * (X * P * Q)) :=
      Nat.mul_le_mul_left _ h4
    omega
  have hvolN2 : n * X * P * (Q * p) ≤ 2 ^ h := by
    have h1 : n * X * P * (Q * p) ≤ X * (128 * p * P * Q * L) := by
      have e1 : n * X * P * (Q * p) = n * (X * P * Q * p) := by ring
      have e2 : X * (128 * p * P * Q * L) = 128 * L * (X * P * Q * p) := by ring
      rw [e1, e2]
      exact Nat.mul_le_mul_right _ (by omega)
    omega
  have hvolM : 2 ^ h ≤ 256 * K₃ * (n * X * P * (Q * p)) := by
    have e : 256 * p * K₃ * (n * X * P * Q) = 256 * K₃ * (n * X * P * (Q * p)) := by ring
    omega
  have hvolM2 : n * X * P * Q ≤ 2 ^ h := by
    have : n * X * P * Q ≤ n * X * P * (Q * p) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hp0)
    omega
  set Cv1 : ℝ := 256 * (p : ℝ) * K₃ with hCv1
  set Cv : ℝ := 256 * (K₃ : ℝ) with hCv
  have hCvpos : (0 : ℝ) < Cv := by
    have : (0 : ℝ) < K₃ := by exact_mod_cast hK0
    positivity
  have hCv1pos : (0 : ℝ) < Cv1 := by
    have : (0 : ℝ) < K₃ := by exact_mod_cast hK0
    have : (0 : ℝ) < p := by exact_mod_cast hp0
    positivity
  have hCv1ge : (1 : ℝ) ≤ Cv1 := by
    have : (1 : ℝ) ≤ K₃ := by exact_mod_cast hK0
    have : (1 : ℝ) ≤ p := by exact_mod_cast hp0
    rw [hCv1]; nlinarith
  have hCvge : (1 : ℝ) ≤ Cv := by
    have : (1 : ℝ) ≤ K₃ := by exact_mod_cast hK0
    rw [hCv]; nlinarith
  have hvg1 : (2 : ℝ) ^ h ≤ Cv1 * ((s.n : ℝ) * s.S * X * s.P * Q) := by
    rw [hns, hSs, hPs]; have := (by exact_mod_cast hvolN : ((2 ^ h : ℕ) : ℝ) ≤ ((256 * p * K₃ * (n * X * P * Q) : ℕ) : ℝ))
    push_cast at this ⊢
    rw [hCv1]; linarith
  have hvl1 : (s.n : ℝ) * s.S * X * s.P * Q ≤ Cv1 * 2 ^ h := by
    rw [hns, hSs, hPs]
    have : ((n * X * P * Q : ℕ) : ℝ) ≤ ((2 ^ h : ℕ) : ℝ) := by exact_mod_cast hvolM2
    push_cast at this ⊢
    calc (n : ℝ) * 1 * X * P * Q = (n : ℝ) * X * P * Q := by ring
      _ ≤ 2 ^ h := this
      _ ≤ Cv1 * 2 ^ h := le_mul_of_one_le_left (by positivity) hCv1ge
  set v1 := s.addPlaneLine hT hL hA hS2 L cu Q dQ (by rw [hns]; exact hcL)
    (fun i hi j hj hij => hdetQ i (by omega) j (by omega) hij) X (stepFun n X) shift Cv1 hCv1pos
    hXpos hXs hXstep hcop hUb1 (hup _ hD1pos hkey1 |> fun f => fun i hi w x hx => f i (by rw [← hns]; exact hi) w x hx)
    hvg1 hvl1 with hv1
  have hT1 : v1.T = 4 := rfl
  have hb1 : ∀ k, v1.b k = if k = 3 then Q else 1 := fun k => rfl
  have hpb : (∏ k ∈ range v1.T, (v1.b k : ℝ)) = Q := by
    rw [hT1]; simp [hb1]
  have hU1' : v1.U₂ = s.U₂ * (4 * Q ^ 2) := rfl
  have hv1h : v1.h = h := rfl
  have hv1n : v1.n = n := hns
  have hv1S : v1.S = 1 := hSs
  have hv1P : v1.P = P := hPs
  set v2 := v1.appendLine m0 p (by rw [hv1n]; exact hmp) X (stepFun n X) shift Cv hCvpos hXpos
    le_rfl hXstep hcop (by rw [hU1']; exact hUb2)
    (fun i hi w x hx => by
      rw [hU1']
      exact hup _ hD2pos hkey2 i (by rw [← hv1n]; exact hi) w x hx)
    (by
      rw [hpb, hv1n, hv1S, hv1P, hv1h]
      have : ((2 ^ h : ℕ) : ℝ) ≤ ((256 * K₃ * (n * X * P * (Q * p)) : ℕ) : ℝ) := by
        exact_mod_cast hvolM
      push_cast at this ⊢
      rw [hCv]; linarith)
    (by
      rw [hpb, hv1n, hv1S, hv1P, hv1h]
      have : ((n * X * P * (Q * p) : ℕ) : ℝ) ≤ ((2 ^ h : ℕ) : ℝ) := by exact_mod_cast hvolN2
      push_cast at this ⊢
      calc (n : ℝ) * 1 * X * P * (Q * p) = (n : ℝ) * X * P * (Q * p) := by ring
        _ ≤ 2 ^ h := this
        _ ≤ Cv * 2 ^ h := le_mul_of_one_le_left (by positivity) hCvge) with hv2
  have hk4 : 4 < v2.T := by show 4 < v1.T + 1; rw [hT1]; omega
  set v3 := v2.swapG (by show 4 ≤ v1.T + 1; rw [hT1]; omega) hL hA
    (by show s.jS ≠ 3; omega) with hv3
  have hk4' : 4 < v3.T := hk4
  refine ⟨v3.swapLab 4 hk4' (by show 4 ≠ s.jS; omega) (by show 4 ≠ 3; omega),
    ?_, rfl, rfl, hns, rfl, rfl, rfl, rfl, rfl, rfl, HEq.rfl, HEq.rfl, rfl, ?_, ?_, o2, o1⟩
  · have e0 : Equiv.swap 1 3 (Equiv.swap s.jL 4 0) = 4 := by
      rw [hL]; simp [Equiv.swap_apply_def]
    have e1 : Equiv.swap 1 3 (Equiv.swap s.jL 4 1) = 3 := by
      rw [hL]; simp [Equiv.swap_apply_def]
    refine
      { hP := hPs
        hM := hMs
        hT := rfl
        hS := hSs
        hU := ?_
        hrad := ?_
        hdir := hdirs
        hlab := hlabs
        hjL := rfl
        hjA := rfl
        hjS := hS2
        hb0 := ?_
        hb3 := ?_
        hb := ?_
        hdg0 := fun j x => ?_
        hdg3 := fun j y => ?_
        hρ := ?_ }
    · show s.U₂ * (4 * Q ^ 2) * (4 * p ^ 2) = _
      rw [hUs]; ring
    · funext k
      show (if Equiv.swap 1 3 (Equiv.swap s.jL 4 k) = 4 then 4 * p ^ 2
        else if Equiv.swap 1 3 (Equiv.swap s.jL 4 k) = 3 then 4 * Q ^ 2
        else s.rad (Equiv.swap 1 3 (Equiv.swap s.jL 4 k))) = swapRad p P Q L k
      rw [hL, hrads]
      simp only [Equiv.swap_apply_def, swapRad, twoLineRad, secRad, simpleRad]
      split_ifs <;> first | rfl | omega | contradiction
    · show v2.b (Equiv.swap 1 3 (Equiv.swap s.jL 4 0)) = p
      rw [e0]; rfl
    · show v2.b (Equiv.swap 1 3 (Equiv.swap s.jL 4 1)) = Q
      rw [e1]; rfl
    · intro k h0 h1
      show (if Equiv.swap 1 3 (Equiv.swap s.jL 4 k) = 4 then p
        else if Equiv.swap 1 3 (Equiv.swap s.jL 4 k) = 3 then Q else 1) = _
      rw [hL]
      simp only [Equiv.swap_apply_def]
      split_ifs <;> first | rfl | omega | contradiction
    · show v2.dg (Equiv.swap 1 3 (Equiv.swap s.jL 4 0)) j x = _
      rw [e0]; rfl
    · show v2.dg (Equiv.swap 1 3 (Equiv.swap s.jL 4 1)) j y = _
      rw [e1]; rfl
    · exact hρs
  · show 4 ^ s.h / (s.U₂ * (4 * Q ^ 2) * (4 * p ^ 2)) + 1 = _
    rw [hUs]
    congr 2
    ring
  · show 1 / (s.n : ℝ) + (if s.S = 1 then (0 : ℝ) else 1 / s.S) + (1 / (s.n : ℝ) + 1 / (s.n : ℝ)) +
      2 * s.ε = _
    rw [hns, hSs]
    simp
    ring

end CillerueloQuasiSidon
