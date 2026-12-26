import Conjectures.CillerueloQuasiSidon.StageOptify
import Conjectures.CillerueloQuasiSidon.StageSameLinkOpt
import Conjectures.CillerueloQuasiSidon.StageLeaveStage
import Mathlib.Tactic

/-!
# The options position `2` for the stages after the stage with two labels

`LeaveLayout.optify`: a stage of `LeaveLayout` becomes a stage of `LeaveLayoutOpt` by
`Stage.optify`, with the progression data of `Stage.autoX` for one constant `c`. The offsets towards
and from other classes are unchanged (`OffTo`, `OffFrom` are statements on `off`, `dir`).
-/

open Finset

namespace CillerueloQuasiSidon

lemma prod_b_leave {p P M Q L m0 cu : ℕ} {d dQ : ℕ → ℤ × ℤ} [Fact Q.Prime] {u : Stage}
    (hu : LeaveLayout p P M d m0 cu Q L dQ u) : ∏ k ∈ range u.T, u.b k = p * Q := by
  rw [hu.hT]
  simp [Finset.prod_range_succ, hu.hb0, hu.hb3, hu.hb 2 (by norm_num) (by norm_num),
    hu.hb 3 (by norm_num) (by norm_num), hu.hb 4 (by norm_num) (by norm_num)]

/-- **The stage after the stage with two labels, with an options position `2`.** -/
theorem LeaveLayout.optify {p P M Q L m0 cu : ℕ} {d dQ : ℕ → ℤ × ℤ} [Fact Q.Prime]
    {u : Stage} (hu : LeaveLayout p P M d m0 cu Q L dQ u) (q Rd : ℕ) [hq : Fact q.Prime]
    (lam : ZMod q) (hlam : lam ≠ 0) (R k : ℕ) (hk : 0 < k) (hRpos : 0 < R) (hR : R ≤ q) (hRd : 2 * q ≤ Rd)
    (A : ℕ → ℕ) (hco : ∀ r < k, ∀ r' < k, r ≠ r' → Nat.Coprime (A r) (A r'))
    (hAR : ∀ r < k, R ≤ A r) (hAq : ∀ r < k, ∀ r' < k, (A r + A r') * R < q)
    (c : ℕ) (hc : 0 < c)
    (hX : c * u.n * P * (p * Q * R) ≤ 2 ^ u.h)
    (hDD : 10 * (u.U₂ * Rd) ≤ (c * u.n * P * (p * Q * R)) ^ 2)
    (hX0le : 2 ^ u.h / (c * u.n * P * (p * Q * R)) ≤ u.X0)
    (hpr : u.n ≤ ((Ioc (2 ^ u.h / (c * u.n * P * (p * Q * R)))
      (4 * (2 ^ u.h / (c * u.n * P * (p * Q * R))))).filter Nat.Prime).card)
    (shift : ℕ → ℕ → ℕ) (hshift : ∀ i w, shift i w ≤ (2 ^ u.h / (c * u.n * P * (p * Q * R))) ^ 2) :
    ∃ w : Stage, LeaveLayoutOpt p P M d m0 cu Q L dQ q Rd lam k R A w ∧ w.h = u.h ∧ w.W = u.W ∧
      w.n = u.n ∧ w.Z = u.Z ∧ w.ε = u.ε ∧ w.X0 = 2 ^ u.h / (c * u.n * P * (p * Q * R)) ∧
      w.step = stepFun u.n (2 ^ u.h / (c * u.n * P * (p * Q * R))) ∧ w.shift = shift ∧
      w.Cv = 2 * c ∧ w.frac = u.frac + ((u.n / k + 1 : ℕ) : ℝ) / u.n ∧
      w.Aq = 4 ^ u.h / (u.U₂ * Rd) + 1 ∧
      (∀ c' c₁ n₁ n S τ ordOf, OffTo d c' c₁ n₁ n S τ ordOf u → OffTo d c' c₁ n₁ n S τ ordOf w) ∧
      (∀ c₂ n₂ n S, OffFrom d c₂ n₂ n S u → OffFrom d c₂ n₂ n S w) := by
  have hrad2 : u.rad u.jS = 1 := by
    rw [hu.hjS, hu.hrad]
    have h2 : Equiv.swap 1 3 2 = 2 := Equiv.swap_apply_of_ne_of_ne (by norm_num) (by norm_num)
    simp [swapRad, twoLineRad, simpleRad, h2]
  have hpb := prod_b_leave hu
  have hXe : Stage.autoX u c R = 2 ^ u.h / (c * u.n * P * (p * Q * R)) := by
    unfold Stage.autoX
    rw [hpb, hu.hS, hu.hP]
    congr 1
    ring
  obtain ⟨w, hT, hjL, hjA, hjS, hh, hW, hn, hS, hP, hM, hZ, hε, hρ, hU, hX0, hstep, hsh, hCv,
    hfr, hAq', hrad, hb, hdg, hdg2, hlab, hsec, hoT, hoF, hdir, -⟩ :=
    Stage.exists_optify u hrad2 hu.hjS q Rd lam hlam R k hk hRpos hR hRd A hco hAR hAq c hc
      (by rw [hpb, hu.hS, hu.hP]; calc _ = c * u.n * P * (p * Q * R) := by ring
            _ ≤ _ := hX)
      (by rw [hpb, hu.hS, hu.hP]; calc _ ≤ _ := hDD
            _ = _ := by ring)
      (by rw [hXe]; exact hX0le) (by rw [hXe]; exact hpr) shift (by rw [hXe]; exact hshift)
  rw [hXe] at hX0 hstep
  refine ⟨w, ?_, hh, hW, hn, hZ, hε, hX0, hstep, hsh, hCv, hfr, ?_, fun c' c₁ n₁ n S τ ordOf => hoT d c' c₁ n₁ n S τ ordOf,
    fun c₂ n₂ n S => hoF d c₂ n₂ n S⟩
  · have hT5 : u.T = 5 := hu.hT
    have hjL5 : u.jL = 4 := hu.hjL
    have hjA5 : u.jA = 3 := hu.hjA
    have hPw : w.P = P := hP.trans hu.hP
    have hb' : ∀ k', w.b k' = if k' = 2 then R else if k' = 5 then 1 else u.b k' := by
      intro k'; rw [hb k', hT5]
    refine ⟨hPw, hM.trans hu.hM, by rw [hT, hT5], by rw [hS, hu.hS], by rw [hU, hu.hU], ?_,
      ?_, ?_, by rw [hjL, hjL5], by rw [hjA, hjA5], by rw [hjS, hT5], ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, hRd⟩
    · funext k'
      rw [hrad k', hT5, hu.hrad]
      by_cases h2 : k' = 2
      · simp [optSwapRad, h2]
      · by_cases h5 : k' = 5
        · subst h5
          have h5' : Equiv.swap 1 3 5 = 5 := Equiv.swap_apply_of_ne_of_ne (by norm_num) (by norm_num)
          simp [optSwapRad, swapRad, twoLineRad, simpleRad, h5']
        · simp [optSwapRad, h2, h5]
    · intro j
      have := hdir d (fun j => cu + j) j (by rw [hu.hdir j])
      rw [this, hPw]
    · intro j; rw [hlab]; exact hu.hlab j
    · rw [hb']; simpa using hu.hb0
    · rw [hb']; simpa using hu.hb3
    · rw [hb']; simp
    · intro k' h0 h1' h2
      rw [hb']
      by_cases h5 : k' = 5
      · simp [h5]
      · simp [h2, h5, hu.hb k' h0 h1']
    · intro j x; rw [hdg 0 (by norm_num) (by rw [hT5]; norm_num)]; exact hu.hdg0 j x
    · intro j y; rw [hdg 1 (by norm_num) (by rw [hT5]; norm_num)]; exact hu.hdg3 j y
    · exact hdg2
    · rw [hρ, hW]; exact hu.hρ
  · exact hAq'

end CillerueloQuasiSidon
