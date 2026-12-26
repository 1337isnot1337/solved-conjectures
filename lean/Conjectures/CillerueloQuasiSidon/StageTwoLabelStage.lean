import Conjectures.CillerueloQuasiSidon.StageSwapSec
import Conjectures.CillerueloQuasiSidon.StageAppend
import Conjectures.CillerueloQuasiSidon.StageSecPlane
import Conjectures.CillerueloQuasiSidon.StageLineReady
import Conjectures.CillerueloQuasiSidon.StageTwoLines
import Mathlib.Tactic

/-!
# The stage with two labels from a stage with a secondary label

`exists_twoLabel_of_sec`: from a stage `s` of `exists_sec_stage` (three positions, secondary position
`2` of radix `4 L^2`, `S` secondary labels) there is a stage `t` with the layout `TwoLabelLayout`:
the line of the old plane `𝔽_Q^2` is appended at position `3` (`Stage.addPlaneLine`), a position of
radix `1` at position `4` (`Stage.appendPos`) and the positions `2`, `4` are exchanged
(`Stage.swapSec`), so that the secondary label is the position `4`, the line of `𝔽_L^2`. The offsets
and codes of `s` are unchanged. The steps are the primes in `(Y, 4Y]`.
-/

open Finset

namespace CillerueloQuasiSidon

/-- The offsets of a stage towards the directions `j ∈ [c₁, c₁ + n₁)` of a later class, with the
numbers `τ`. -/
def OffTo (d : ℕ → ℤ × ℤ) (c' c₁ n₁ n S : ℕ) (τ : ℕ → ℕ → ℕ → ℝ) (ordOf : ℕ → ℕ → ℕ)
    (s : Stage) : Prop :=
  ∀ i < n, ∀ σ < S, ∀ j, c₁ ≤ j → j < c₁ + n₁ → ∀ w x (z : Fin s.Z),
    Near (((crd (s.dir i) (dirZ s.P d j) (s.off i σ w x z)).1.val : ℝ) / s.P -
      (((z.val : ℕ) : ℝ) + τ (c' + i) j (ordOf w x)) / s.M) s.ρ ∧
    Near (((crd (s.dir i) (dirZ s.P d j) (s.off i σ w x z)).2.val : ℝ) / s.P) s.ρ

/-- The offsets of a stage towards the directions `j ∈ [c₂, c₂ + n₂)` of an earlier class. -/
def OffFrom (d : ℕ → ℤ × ℤ) (c₂ n₂ n S : ℕ) (s : Stage) : Prop :=
  ∀ i < n, ∀ σ < S, ∀ j, c₂ ≤ j → j < c₂ + n₂ → ∀ w x (z : Fin s.Z),
    Near (((crd (dirZ s.P d j) (s.dir i) (s.off i σ w x z)).1.val : ℝ) / s.P) s.ρ ∧
    Near (((crd (dirZ s.P d j) (s.dir i) (s.off i σ w x z)).2.val : ℝ) / s.P -
      ((z.val : ℕ) : ℝ) / s.M) s.ρ

theorem exists_twoLabel_of_sec (s : Stage) (p P M Q L E K K' n S c' : ℕ) [Fact Q.Prime]
    [Fact L.Prime] (d dQ : ℕ → ℤ × ℤ) (sd : ℕ → ℕ)
    (hT : s.T = 3) (hL : s.jL = 0) (hA : s.jA = 1) (hS2 : s.jS = 2)
    (hPs : s.P = P) (hMs : s.M = M) (hSs : s.S = S) (hns : s.n = n)
    (hUs : s.U₂ = 16 * p ^ 2 * P ^ 2 * (4 * L ^ 2))
    (hrads : s.rad = secRad p P 2 (4 * L ^ 2))
    (hdirs : ∀ i, s.dir i = dirZ s.P d (c' + i))
    (hlabs : ∀ i, s.labDig i = ptPack p (labelPt (((c' + i : ℕ)) : ZMod p)))
    (hsecs : ∀ σ, s.secDig σ = sd σ)
    (hρs : s.ρ = stageDelta / (2 * M * 2 ^ s.W))
    (hp3 : 3 ≤ p) (hnp : n ≤ p) (hcp : c' + n ≤ p) (hK : p ≤ K * n)
    (hdetQ : ∀ i < p, ∀ j < p, i ≠ j → det2 (dirZ Q dQ i) (dirZ Q dQ j) ≠ 0)
    (hSE : S ≤ E) (hEK : E ≤ K' * S) (hLE : 2 * L ≤ E)
    (hX : s.X0 = 2 ^ s.h / (32 * p * P * E))
    (hbig : 128 * p * P * Q * E ≤ 2 ^ s.h)
    (hprimes : n ≤ ((Ioc (2 ^ s.h / (128 * p * P * Q * L))
      (4 * (2 ^ s.h / (128 * p * P * Q * L)))).filter Nat.Prime).card)
    (shift : ℕ → ℕ → ℕ)
    (hsh : ∀ i w, shift i w ≤ (2 ^ s.h / (128 * p * P * Q * L)) ^ 2)
    (c₁ n₁ c₂ n₂ : ℕ) (τ : ℕ → ℕ → ℕ → ℝ) (ordOf : ℕ → ℕ → ℕ)
    (o1 : OffTo d c' c₁ n₁ n S τ ordOf s) (o2 : OffFrom d c₂ n₂ n S s) :
    ∃ t : Stage, TwoLabelLayout p P M d c' Q L (Stage.planeDigit Q dQ) sd t ∧
      t.h = s.h ∧ t.W = s.W ∧ t.n = n ∧ t.S = S ∧ t.Z = s.Z ∧ t.ε = s.ε ∧
      t.X0 = 2 ^ s.h / (128 * p * P * Q * E) ∧
      t.step = stepFun n (2 ^ s.h / (128 * p * P * Q * L)) ∧ t.shift = shift ∧
      t.Cv = 256 * (K : ℝ) * K' ∧ HEq t.off s.off ∧ HEq t.dir s.dir ∧ t.P = s.P ∧ t.M = s.M ∧ t.ρ = s.ρ ∧
      t.Aq = 4 ^ s.h / (16 * p ^ 2 * P ^ 2 * (4 * Q ^ 2) * (4 * L ^ 2)) + 1 ∧
      t.frac = 1 / n + (if S = 1 then (0 : ℝ) else 1 / S) + 1 / n + 2 * s.ε ∧
      OffTo d c' c₁ n₁ n S τ ordOf t ∧ OffFrom d c₂ n₂ n S t := by
  classical
  have hPp : P.Prime := hPs ▸ s.hP
  have : Fact P.Prime := ⟨hPp⟩
  have hQ : 0 < Q := (Fact.out : Q.Prime).pos
  have hL0 : 0 < L := (Fact.out : L.Prime).pos
  have hP0 : 0 < P := hPp.pos
  have hp0 : 0 < p := by omega
  have hE0 : 0 < E := by omega
  have hK0 : 0 < K := by
    rcases Nat.eq_zero_or_pos K with e | e
    · rw [e, zero_mul] at hK; omega
    · exact e
  have hK'0 : 0 < K' := by
    rcases Nat.eq_zero_or_pos K' with e | e
    · rw [e, zero_mul] at hEK; omega
    · exact e
  have hn2 : 2 ≤ n := hns ▸ s.hn
  set h := s.h with hh
  set Y := 2 ^ h / (128 * p * P * Q * L) with hYdef
  set X := 2 ^ h / (128 * p * P * Q * E) with hXdef
  have hD : 0 < 128 * p * P * Q * E := by positivity
  have hDL : 0 < 128 * p * P * Q * L := by positivity
  have hXpos : 0 < X := Nat.div_pos hbig hD
  have hDle : 128 * p * P * Q * L ≤ 128 * p * P * Q * E :=
    Nat.mul_le_mul_left _ (by omega)
  have hXY : X ≤ Y := Nat.div_le_div_left hDle hDL
  have hXs : X ≤ s.X0 := by
    rw [hX]
    refine Nat.div_le_div_left ?_ (by positivity)
    calc 32 * p * P * E = (32 * p * P * E) * 1 := by ring
      _ ≤ (32 * p * P * E) * (4 * Q) := Nat.mul_le_mul_left _ (by omega)
      _ = 128 * p * P * Q * E := by ring
  obtain ⟨hstep, hinj⟩ := stepFun_spec hprimes
  have hXstep : ∀ i < s.n, X ≤ stepFun n Y i := by
    rw [hns]; exact fun i hi => le_trans hXY (hstep i hi).2.1.le
  have hcop : ∀ i < s.n, ∀ j < s.n, i ≠ j → Nat.Coprime (stepFun n Y i) (stepFun n Y j) := by
    rw [hns]
    exact fun i hi j hj hij => (Nat.coprime_primes (hstep i hi).1 (hstep j hj).1).2
      (fun e => hij (hinj i hi j hj e))
  have hYb : Y * (128 * p * P * Q * L) ≤ 2 ^ h := Nat.div_mul_le_self _ _
  have hsq : (Y * (128 * p * P * Q * L)) * (Y * (128 * p * P * Q * L)) ≤ 4 ^ h := by
    have h4 : (4 : ℕ) ^ h = 2 ^ h * 2 ^ h := by rw [← mul_pow]; norm_num
    rw [h4]; exact Nat.mul_le_mul hYb hYb
  have hD1 : s.U₂ * (4 * Q ^ 2) = 256 * p ^ 2 * P ^ 2 * L ^ 2 * Q ^ 2 := by rw [hUs]; ring
  have hkey : 64 * (Y * Y) * (s.U₂ * (4 * Q ^ 2)) ≤ 4 ^ h := by
    refine le_trans (le_of_eq ?_) hsq
    rw [hD1]; ring
  have hYpos : 0 < Y := lt_of_lt_of_le hXpos hXY
  have hD1pos : 0 < s.U₂ * (4 * Q ^ 2) := by rw [hD1]; positivity
  have hUb : s.U₂ * (4 * Q ^ 2) ≤ 4 ^ h := by
    refine le_trans ?_ hkey
    have : 1 ≤ 64 * (Y * Y) := by have := Nat.mul_pos hYpos hYpos; omega
    exact Nat.le_mul_of_pos_left _ (by omega)
  have hup : ∀ i < s.n, ∀ w, ∀ x < X,
      2 * (stepFun n Y i * x + shift i w) < 4 ^ h / (s.U₂ * (4 * Q ^ 2)) + 1 := by
    intro i hi w x hx
    rw [hns] at hi
    refine Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hD1pos).2 ?_)
    refine le_trans (Nat.mul_le_mul_right _ ?_) (le_trans (Nat.mul_le_mul_right _
      (show 10 * (Y * Y) ≤ 64 * (Y * Y) by omega)) hkey)
    have h1 : stepFun n Y i * x ≤ (4 * Y) * Y :=
      Nat.mul_le_mul (hstep i hi).2.2 (by omega)
    have h2 := hsh i w
    rw [sq] at h2
    have e : (4 * Y) * Y = 4 * (Y * Y) := by ring
    linarith
  have hDp : (128 * p * P * Q * E) * (K * n * (K' * S)) ≥ 0 := Nat.zero_le _
  have hvol1 : 2 ^ h ≤ 256 * K * K' * (n * S * X * P * Q) := by
    have h1 : 2 ^ h < (X + 1) * (128 * p * P * Q * E) := (div_bounds (2 ^ h) _ hD).2
    have h2 : (X + 1) * (128 * p * P * Q * E) ≤ 2 * X * (128 * p * P * Q * E) :=
      Nat.mul_le_mul_right _ (by omega)
    have h3 : p * E ≤ (K * n) * (K' * S) := Nat.mul_le_mul hK hEK
    have h4 : 2 * X * (128 * p * P * Q * E) = 256 * (p * E) * (X * P * Q) := by ring
    have h5 : 256 * (p * E) * (X * P * Q) ≤ 256 * ((K * n) * (K' * S)) * (X * P * Q) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h3)
    have h6 : 256 * ((K * n) * (K' * S)) * (X * P * Q) = 256 * K * K' * (n * S * X * P * Q) := by
      ring
    omega
  have hvol2 : n * S * X * P * Q ≤ 256 * K * K' * 2 ^ h := by
    have h1 : n * S * X * P * Q ≤ X * (128 * p * P * Q * E) := by
      have h3 : n * S ≤ p * E := Nat.mul_le_mul hnp hSE
      have e1 : n * S * X * P * Q = (n * S) * (X * P * Q) := by ring
      have e2 : X * (128 * p * P * Q * E) = 128 * (p * E) * (X * P * Q) := by ring
      rw [e1, e2]
      exact Nat.mul_le_mul_right _ (by omega)
    have h2 : X * (128 * p * P * Q * E) ≤ 2 ^ h := Nat.div_mul_le_self _ _
    have h3 : 2 ^ h ≤ 256 * K * K' * 2 ^ h := by
      refine Nat.le_mul_of_pos_left _ ?_
      positivity
    omega
  have hCvpos : (0 : ℝ) < 256 * (K : ℝ) * K' := by
    have : (0 : ℝ) < K := by exact_mod_cast hK0
    have : (0 : ℝ) < K' := by exact_mod_cast hK'0
    positivity
  have hvol_ge : (2 : ℝ) ^ h ≤ 256 * (K : ℝ) * K' * ((s.n : ℝ) * s.S * (X : ℝ) * s.P * Q) := by
    rw [hns, hSs, hPs]; exact_mod_cast hvol1
  have hvol_le : (s.n : ℝ) * s.S * (X : ℝ) * s.P * Q ≤ 256 * (K : ℝ) * K' * 2 ^ h := by
    rw [hns, hSs, hPs]; exact_mod_cast hvol2
  have hcp' : c' + s.n ≤ p := by rw [hns]; exact hcp
  set Cv : ℝ := 256 * (K : ℝ) * K' with hCvdef
  set v1 := s.addPlaneLine hT hL hA hS2 p c' Q dQ hcp' hdetQ X (stepFun n Y) shift Cv hCvpos
    hXpos hXs hXstep hcop hUb hup hvol_ge hvol_le with hv1
  have hT1 : v1.T = 4 := rfl
  have hb1 : ∀ k, v1.b k = if k = 3 then Q else 1 := fun k => rfl
  have hpb : (∏ k ∈ range v1.T, (v1.b k : ℝ)) = Q := by
    rw [hT1]; simp [hb1]
  have hU1 : v1.U₂ = s.U₂ * (4 * Q ^ 2) := rfl
  have hv1h : v1.h = h := rfl
  have hv1n : v1.n = n := hns
  have hv1S : v1.S = S := hSs
  have hv1P : v1.P = P := hPs
  set v2 := v1.appendPos 1 1 one_pos one_pos 0 le_rfl (fun _ _ => 0)
    (fun i _ c' hc' => by omega) (fun i _ c₁ hc₁ c₂ hc₂ _ => by omega)
    (fun i hi => by
      have : IsEmpty {j : ℕ // j < v1.n ∧ ¬ ∀ c₁ < 1, ∀ c₂ < 1, ∀ c₁' < 1, ∀ c₂' < 1,
          (fun _ _ => 0 : ℕ → ℕ → ℕ) i c₁ + (fun _ _ => 0 : ℕ → ℕ → ℕ) j c₂ =
            (fun _ _ => 0 : ℕ → ℕ → ℕ) i c₁' + (fun _ _ => 0 : ℕ → ℕ → ℕ) j c₂' →
          (fun _ _ => 0 : ℕ → ℕ → ℕ) i c₁ = (fun _ _ => 0 : ℕ → ℕ → ℕ) i c₁' ∧
            (fun _ _ => 0 : ℕ → ℕ → ℕ) j c₂ = (fun _ _ => 0 : ℕ → ℕ → ℕ) j c₂'} :=
        ⟨fun ⟨j, _, hj⟩ => hj fun _ _ _ _ _ _ _ _ _ => ⟨rfl, rfl⟩⟩
      rw [Nat.card_of_isEmpty]; simp)
    X (stepFun n Y) shift Cv hCvpos hXpos le_rfl hXstep hcop
    (by rw [hU1, mul_one]; exact hUb)
    (fun i hi w x hx => by rw [hU1, mul_one]; exact hup i hi w x hx)
    (by rw [hpb, Nat.cast_one, mul_one]; exact hvol_ge)
    (by rw [hpb, Nat.cast_one, mul_one]; exact hvol_le) with hv2
  have hk4 : 4 < v2.T := by show 4 < v1.T + 1; rw [hT1]; omega
  refine ⟨v2.swapSec 4 hk4 (by show 4 ≠ s.jL; omega) (by show 4 ≠ s.jA; omega),
    ?_, rfl, rfl, hns, hSs, rfl, rfl, rfl, rfl, rfl, rfl, HEq.rfl, HEq.rfl, rfl, rfl, rfl, ?_, ?_, o1, o2⟩
  · have e3 : Equiv.swap 2 4 3 = 3 := Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
    refine
      { hP := hPs
        hM := hMs
        hT := rfl
        hU := by
          show s.U₂ * (4 * Q ^ 2) * 1 = _
          rw [hUs]; ring
        hrad := ?_
        hdir := hdirs
        hlab := hlabs
        hjL := hL
        hjA := hA
        hjS := rfl
        hsec := hsecs
        hb := ?_
        hdg3 := fun i x => ?_
        hinj := fun i hi x hx y hy e => ?_
        hρ := hρs }
    · funext k
      show (if Equiv.swap s.jS 4 k = 4 then 1 else if Equiv.swap s.jS 4 k = 3 then 4 * Q ^ 2
        else s.rad (Equiv.swap s.jS 4 k)) = twoLineRad p P Q L k
      rw [hS2, hrads]
      simp only [Equiv.swap_apply_def, twoLineRad, secRad, simpleRad]
      split_ifs <;> first | rfl | omega | contradiction
    · intro k
      show (if Equiv.swap s.jS 4 k = 4 then 1 else if Equiv.swap s.jS 4 k = 3 then Q else 1) = _
      rw [hS2]
      simp only [Equiv.swap_apply_def]
      split_ifs <;> omega
    · show v2.dg (Equiv.swap s.jS 4 3) i x = _
      rw [hS2, e3]
      rfl
    · have hn := s.hn
      have hi' : i < s.n := hi
      obtain ⟨j, hj, hij⟩ : ∃ j < s.n, i ≠ j := by
        by_cases h0 : i = 0
        · exact ⟨1, by omega, by omega⟩
        · exact ⟨0, by omega, h0⟩
      exact Stage.planeDigit_inj hdetQ (i := c' + i) (j := c' + j) (by omega) (by omega)
        (by omega) hx hy e
  · show 4 ^ s.h / (s.U₂ * (4 * Q ^ 2) * 1) + 1 = _
    rw [hUs]
    congr 2
    ring
  · show 1 / (s.n : ℝ) + (if s.S = 1 then (0 : ℝ) else 1 / s.S) + (1 / (s.n : ℝ) + 0) +
      2 * s.ε = _
    rw [hns, hSs]
    ring

end CillerueloQuasiSidon
