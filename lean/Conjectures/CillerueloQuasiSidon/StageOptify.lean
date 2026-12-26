import Conjectures.CillerueloQuasiSidon.StageFill
import Conjectures.CillerueloQuasiSidon.StageTwoLabelStage
import Mathlib.Tactic

/-!
# The options position `2` of a stage

`Stage.optify` turns a stage whose secondary label position is the trivial position `2` into one
with an options position `2` (radix `2 q`, `R` choices, the option of label `i` being the one of the
step `A (i % k)`) and the trivial secondary label position `T`. It is `Stage.addTrivSec` followed by
`Stage.fillOptionsAssignedAuto`. The progression data are those of `Stage.autoX` for one constant
`c`; the discarded proportion grows by the proportion of the labels sharing an option.
-/

open Finset

namespace CillerueloQuasiSidon

lemma prod_addTrivSec_b (s : Stage) :
    ∏ k ∈ range (s.T + 1), (if k = s.T then 1 else s.b k) = ∏ k ∈ range s.T, s.b k := by
  rw [Finset.prod_range_succ, ite_eq_left rfl, mul_one]
  exact Finset.prod_congr rfl fun k hk => ite_eq_right (by rw [mem_range] at hk; omega)

namespace Stage

lemma prod_b_addTrivSec (s : Stage) (h1 : s.rad s.jS = 1) :
    ∏ k ∈ range (s.addTrivSec h1).T, (s.addTrivSec h1).b k = ∏ k ∈ range s.T, s.b k :=
  prod_addTrivSec_b s

lemma autoX_addTrivSec (s : Stage) (h1 : s.rad s.jS = 1) (c R : ℕ) :
    autoX (s.addTrivSec h1) c R = autoX s c R := by
  unfold autoX
  rw [prod_b_addTrivSec s h1]
  rfl

/-- **The stage with an options position `2`.** See the module docstring. -/
noncomputable def optify (s : Stage) (h1 : s.rad s.jS = 1) (hjS : s.jS = 2) (q Rd : ℕ)
    [hq : Fact q.Prime] (lam : ZMod q) (hlam : lam ≠ 0) (R k : ℕ) (hk : 0 < k) (hRpos : 0 < R)
    (hR : R ≤ q) (hRd : 2 * q ≤ Rd) (A : ℕ → ℕ) (hco : ∀ r < k, ∀ r' < k, r ≠ r' → Nat.Coprime (A r) (A r'))
    (hAR : ∀ r < k, R ≤ A r) (hAq : ∀ r < k, ∀ r' < k, (A r + A r') * R < q)
    (c : ℕ) (hc : 0 < c)
    (hX : c * s.n * s.S * s.P * ((∏ k ∈ range s.T, s.b k) * R) ≤ 2 ^ s.h)
    (hDD : 10 * (s.U₂ * Rd) ≤ (c * s.n * s.S * s.P * ((∏ k ∈ range s.T, s.b k) * R)) ^ 2)
    (hX0le : autoX s c R ≤ s.X0)
    (hpr : s.n ≤ ((Ioc (autoX s c R) (4 * autoX s c R)).filter Nat.Prime).card)
    (shift : ℕ → ℕ → ℕ) (hshift : ∀ i w, shift i w ≤ autoX s c R ^ 2) : Stage :=
  have hb2 : (s.addTrivSec h1).b 2 = 1 := by
    have := s.hb_spec.2.2
    rw [hjS] at this
    show (if 2 = s.T then 1 else s.b 2) = 1
    split_ifs
    · rfl
    · exact this
  have hT3 : 2 < s.T := by have := s.hjS; omega
  have e1 : c * (s.addTrivSec h1).n * (s.addTrivSec h1).S * (s.addTrivSec h1).P *
      ((∏ k ∈ range (s.addTrivSec h1).T, (s.addTrivSec h1).b k) * R) ≤ 2 ^ (s.addTrivSec h1).h := by
    rw [prod_b_addTrivSec s h1]; exact hX
  have e2 : 10 * ((s.addTrivSec h1).U₂ * Rd) ≤ (c * (s.addTrivSec h1).n *
      (s.addTrivSec h1).S * (s.addTrivSec h1).P *
      ((∏ k ∈ range (s.addTrivSec h1).T, (s.addTrivSec h1).b k) * R)) ^ 2 := by
    rw [prod_b_addTrivSec s h1]; exact hDD
  have e3 : autoX (s.addTrivSec h1) c R ≤ (s.addTrivSec h1).X0 := by
    rw [autoX_addTrivSec]; exact hX0le
  have e4 : (s.addTrivSec h1).n ≤ ((Ioc (autoX (s.addTrivSec h1) c R)
      (4 * autoX (s.addTrivSec h1) c R)).filter Nat.Prime).card := by
    rw [autoX_addTrivSec]; exact hpr
  have e5 : ∀ i w, shift i w ≤ autoX (s.addTrivSec h1) c R ^ 2 := by
    rw [autoX_addTrivSec]; exact hshift
  (s.addTrivSec h1).fillOptionsAssignedAuto 2 (by show 2 < s.T + 1; omega)
    (by show 2 ≠ s.jL; have := s.hLS; omega) (by show 2 ≠ s.jA; have := s.hAS; omega)
    (by show 2 ≠ s.T; omega)
    (by show (if 2 = s.T then 1 else s.rad 2) = 1; rw [ite_eq_right (by omega), ← hjS]; exact h1)
    hb2 q lam hlam R k Rd hk hRpos hR hRd A hco hAR hAq c hc e1 e2 e3 e4 shift e5

/-- **The data of `Stage.optify`.** -/
theorem exists_optify (s : Stage) (h1 : s.rad s.jS = 1) (hjS : s.jS = 2) (q Rd : ℕ)
    [hq : Fact q.Prime] (lam : ZMod q) (hlam : lam ≠ 0) (R k : ℕ) (hk : 0 < k) (hRpos : 0 < R)
    (hR : R ≤ q) (hRd : 2 * q ≤ Rd) (A : ℕ → ℕ) (hco : ∀ r < k, ∀ r' < k, r ≠ r' → Nat.Coprime (A r) (A r'))
    (hAR : ∀ r < k, R ≤ A r) (hAq : ∀ r < k, ∀ r' < k, (A r + A r') * R < q)
    (c : ℕ) (hc : 0 < c)
    (hX : c * s.n * s.S * s.P * ((∏ k ∈ range s.T, s.b k) * R) ≤ 2 ^ s.h)
    (hDD : 10 * (s.U₂ * Rd) ≤ (c * s.n * s.S * s.P * ((∏ k ∈ range s.T, s.b k) * R)) ^ 2)
    (hX0le : autoX s c R ≤ s.X0)
    (hpr : s.n ≤ ((Ioc (autoX s c R) (4 * autoX s c R)).filter Nat.Prime).card)
    (shift : ℕ → ℕ → ℕ) (hshift : ∀ i w, shift i w ≤ autoX s c R ^ 2) :
    ∃ u : Stage, u.T = s.T + 1 ∧ u.jL = s.jL ∧ u.jA = s.jA ∧ u.jS = s.T ∧ u.h = s.h ∧
      u.W = s.W ∧ u.n = s.n ∧ u.S = s.S ∧ u.P = s.P ∧ u.M = s.M ∧ u.Z = s.Z ∧ u.ε = s.ε ∧
      u.ρ = s.ρ ∧ u.U₂ = s.U₂ * Rd ∧ u.X0 = autoX s c R ∧
      u.step = stepFun s.n (autoX s c R) ∧ u.shift = shift ∧ u.Cv = 2 * c ∧
      u.frac = s.frac + ((s.n / k + 1 : ℕ) : ℝ) / s.n ∧
      u.Aq = 4 ^ s.h / (s.U₂ * Rd) + 1 ∧
      (∀ k', u.rad k' = if k' = 2 then Rd else if k' = s.T then 1 else s.rad k') ∧
      (∀ k', u.b k' = if k' = 2 then R else if k' = s.T then 1 else s.b k') ∧
      (∀ k', k' ≠ 2 → k' ≠ s.T → u.dg k' = s.dg k') ∧
      (∀ i x, u.dg 2 i x = optDigit q lam (A (i % k)) x) ∧
      u.labDig = s.labDig ∧ u.secDig = s.secDig ∧
      (∀ d c' c₁ n₁ n S τ ordOf, OffTo d c' c₁ n₁ n S τ ordOf s → OffTo d c' c₁ n₁ n S τ ordOf u) ∧
      (∀ d c₂ n₂ n S, OffFrom d c₂ n₂ n S s → OffFrom d c₂ n₂ n S u) ∧
      (∀ d (f : ℕ → ℕ) i, s.dir i = dirZ s.P d (f i) → u.dir i = dirZ u.P d (f i)) ∧ 2 * q ≤ Rd := by
  refine ⟨s.optify h1 hjS q Rd lam hlam R k hk hRpos hR hRd A hco hAR hAq c hc hX hDD hX0le hpr shift
    hshift, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, rfl,
    rfl, ?_, rfl, ?_, ?_, ?_, fun _ _ => rfl, rfl, rfl, fun _ _ _ _ _ _ _ _ h => h,
    fun _ _ _ _ _ h => h, fun _ _ _ h => h, hRd⟩
  · exact autoX_addTrivSec s h1 c R
  · show stepFun (s.addTrivSec h1).n (autoX (s.addTrivSec h1) c R) = _
    rw [autoX_addTrivSec]; rfl
  · show (1 : ℝ) / s.n + (if s.S = 1 then (0 : ℝ) else 1 / s.S) + (s.η + ((s.n / k + 1 : ℕ) : ℝ) / s.n)
      + 2 * s.ε = _
    unfold frac
    ring
  · intro k'
    rfl
  · intro k'
    rfl
  · intro k' h2 hT
    show (if k' = 2 then _ else (if k' = s.T ∨ k' = s.jS then fun _ _ => 0 else s.dg k')) = s.dg k'
    simp [h2, hT, hjS]

end Stage

end CillerueloQuasiSidon
