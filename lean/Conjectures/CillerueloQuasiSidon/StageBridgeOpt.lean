import Conjectures.CillerueloQuasiSidon.StageReadyPathOpt
import Conjectures.CillerueloQuasiSidon.CrossArith
import Mathlib.Tactic

/-!
# The two boundaries before an insertion, with options

`exists_bridge_opt`: from a ready stage `qs` of a class `j' ≡ 0 (mod 3)` at a large level, and any
stage `r` of an insertion (`InsertionTargetOpt`) two generations later (level `qs.h + 2 W`) with
the steps `stepFun n X` of the older stage excluded (`c = stepFun n X`, `X = 2^(qs.h+W) / D`),
there is the older stage `v` of the insertion between them: `qs → v` is the boundary of
`ReadyStageOpt.crs_inj` and `v → r` that of `CoreClassOpt.crs_inj_target`. This is the
`hv`, `hqv`, `hvr` part of `exists_plane_path_from`.
-/

open Finset

namespace CillerueloQuasiSidon

set_option maxHeartbeats 4000000 in
theorem exists_bridge_opt (e W : ℕ) (hW3 : 3 ≤ W) (heW : e ≤ W) (ε : ℝ) (p : ℕ) [Fact p.Prime]
    (hp3 : 3 ≤ p) (n K : ℕ) (hn : 2 ≤ n) (h3n : 3 * n ≤ p) (hn4 : n ≤ 4 ^ W) (a : ℕ)
    (hap : 46 * p ≤ a * n) (P M Z : ℕ) [Fact P.Prime] (d : ℕ → ℤ × ℤ)
    (hdet : ∀ i < p, ∀ j < p, i ≠ j → det2 (dirZ P d i) (dirZ P d j) ≠ 0)
    (hC : ClassData p P M Z d W ε n K)
    (q Rd : ℕ) [Fact q.Prime] (lam : ZMod q) (hlam : lam ≠ 0) (R k : ℕ) (hk : 0 < k)
    (hRpos : 0 < R) (hRq : R ≤ q) (hRd : 2 * q ≤ Rd) (hRd16 : Rd ≤ 512 * R ^ 2) (Bq Av A0 : ℕ → ℕ)
    (oq : OptSteps q R k Bq) (oV : OptSteps q R k Av) (o0 : OptSteps q R k A0)
    (oqv : OptStepsPair q R k Bq Av) (ov0 : OptStepsPair q R k Av A0)
    (he : 1 / (n : ℝ) + 2 * ε + ((n / k + 1 : ℕ) : ℝ) / n ≤ 1 / (e + 1)) :
    ∃ H : ℕ, ∀ (j' : ℕ) (bq qs : Stage), j' % 3 = 0 →
      ReadyStageOpt p a P M Z d W ε n j' q Rd R k lam Bq bq qs → H ≤ qs.h →
      ∀ r : Stage, r.h = qs.h + W + W → r.W = W → r.n = n →
      InsertionTargetOpt p a P M Z d n q Rd R k lam A0
        (stepFun n (2 ^ (qs.h + W) / (32 * a * n * P * R))) r →
      ∃ v : Stage, Stage.Link (64 * (a : ℝ)) e qs v ∧ Stage.Step e v r ∧ v.h = qs.h + W := by
  classical
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have hP0 : 0 < P := (Fact.out : P.Prime).pos
  have hapos : 0 < a := opt_a_pos hp0 hap
  have hDpos : 0 < 32 * a * (n * P * R) := by positivity
  have hE : 32 * a * (n * P * R) = 32 * a * n * P * R := by ring
  have hD : 0 < 32 * a * n * P * R := by rw [← hE]; exact hDpos
  obtain ⟨g, hold⟩ := exists_olderStageOpt hC h3n hp3 q Rd lam hlam R k hk hRpos hRq hRd Av oV.hco oV.hAR
    oV.hAq a hap hRd16
  obtain ⟨h₁, hb⟩ := boundary_hyps_large W n a (n * P * R) hW3 hDpos
  refine ⟨max g h₁, fun j' bq qs hj hqs hH r r_h r_W r_n rt => ?_⟩
  obtain ⟨b1, b2, b3, b4⟩ := hb (qs.h + W) (by have := le_max_right g h₁; omega)
  rw [hE] at b1 b2 b3 b4
  set X := 2 ^ (qs.h + W) / (32 * a * n * P * R) with hX
  obtain ⟨cstep, -⟩ := stepFun_spec b1
  have rX : r.X0 = 2 ^ (qs.h + W + W) / (32 * a * n * P * R) := by rw [rt.hX, r_h]
  have hrlo : ∀ l < n, 2 ^ (qs.h + W + W) / (32 * a * n * P * R) ≤ r.step l := fun l hl =>
    rX ▸ (rt.hstep l hl).1
  have hrhi : ∀ l < n, r.step l ≤ 4 * (2 ^ (qs.h + W + W) / (32 * a * n * P * R)) := fun l hl =>
    rX ▸ (rt.hstep l hl).2
  have hmul : X * 2 ^ W ≤ 2 ^ (qs.h + W + W) / (32 * a * n * P * R) := by
    rw [hX]; exact X0_mul_le _ _ W hD
  have hXX : X ≤ 2 ^ (qs.h + W + W) / (32 * a * n * P * R) :=
    le_trans (Nat.le_mul_of_pos_right _ (by positivity)) hmul
  have hXpos : 0 < X := by
    rcases Nat.eq_zero_or_pos X with h | h
    · rw [h] at b4; omega
    · exact h
  have hrpos : ∀ l < n, 0 < r.step l := fun l hl =>
    lt_of_lt_of_le hXpos (le_trans hXX (hrlo l hl))
  have hdz : ∀ x ∈ diffSet (diffSet ({0} : Finset ℤ)), x = 0 := by
    intro x hx
    rw [diffSet_singleton_zero, diffSet_singleton_zero] at hx
    simpa using hx
  obtain ⟨shift, m, wordE, idxE, levE, τ, hsh, hlev, hidx, hdist, hcomp, hτr, hτsep⟩ :=
    exists_shifts_tau W n n X X (X * X + 1) 1
      (4 ^ (qs.h + W) / (16 * p ^ 2 * P ^ 2 * Rd) + 1)
      (stepFun n X) r.step (fun _ => {0}) (Nat.succ_pos _) le_rfl hn4
      (fun i hi l hl => by
        rw [one_mul, ZMod.isUnit_iff_coprime]
        exact (Nat.Prime.coprime_iff_not_dvd (cstep i hi).1).2 (rt.havoid i hi l hl))
      (fun i _ l _ x hx hne => absurd (by rw [hdz x hx]; simp) hne)
      (fun l hl => ⟨by rw [one_mul]; exact hrpos l hl, by
        rw [one_mul]; have := hrhi l hl; omega⟩)
      (fun l hl => by rw [one_mul]; exact le_trans hXX (hrlo l hl))
      (fun l hl x hx => by
        rw [Finset.mem_singleton] at hx
        subst hx
        exact ⟨le_rfl, by have := hrpos l hl; push_cast; omega⟩)
      (fun l hl => by
        rw [diffSet_singleton_zero, Finset.card_singleton, one_mul]
        have := le_trans hmul (hrlo l hl)
        calc 4 * X * 1 * 2 ^ W = 4 * (X * 2 ^ W) := by ring
          _ ≤ 10 * r.step l := Nat.mul_le_mul (by norm_num) this)
  obtain ⟨bv, v, vh, hv, hvo, vshift⟩ := hold (qs.h + W) (by have := le_max_left g h₁; omega)
    (j' + 1) r.step shift m wordE idxE levE τ
    (fun i hi w => by
      have := hsh i hi w
      rw [← hX, sq]
      omega) hlev hidx hdist hcomp hτr hτsep
  have vX : v.X0 = X := by rw [hv.hX, vh]
  have vstep : v.step = stepFun n X := by rw [hv.hstep, vX]
  have hAcB := oq.hAc
  have hqv : Stage.Step e qs v := Stage.step_of_crs e (by rw [vh, hqs.hW])
    (fun k _ => by rw [hqs.rad_opt, hv.rad_opt])
    fun μ μ' ν ν' hc hc' hsum => hqs.crs_inj hlam hk Bq Av oq.hAc oV.hAc hRq oqv.hco oq.hAR oV.hAR
      oqv.hAq hap hRd16 hn hp3 h3n hdet hv vh hc hc' hsum
  have hvr : Stage.Step e v r := Stage.step_of_crs e (by rw [r_h, vh, hv.hW])
    (fun k _ => by rw [hv.rad_opt, rt.rad_opt])
    fun μ μ' ν ν' hc hc' hsum => hv.crs_inj_target hlam hk Av A0 oV.hAc o0.hAc hRq ov0.hco
      oV.hAR o0.hAR ov0.hAq hap hRd16 hp3 h3n (by omega) hdet hvo (vstep ▸ rt) r_W r_n
      (by rw [r_h, vh]) (by rw [vX, rX, hX]; exact b3) hc hc' hsum
  refine ⟨v, ⟨hqv, ?_, by rw [hv.hW]; omega, by rw [hv.hW]; omega, ?_⟩, hvr, vh⟩
  · rw [hv.hCv]; push_cast; linarith
  · rw [hv.hfrac]; exact he


end CillerueloQuasiSidon
