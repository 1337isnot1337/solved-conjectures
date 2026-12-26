import Conjectures.CillerueloQuasiSidon.StagePlaneInsertionOpt
import Conjectures.CillerueloQuasiSidon.StageOptConst
import Mathlib.Tactic

/-!
# The first stage of a generation with an options position `2`, as an `OptBase`

`SecPlane.optBase` is `SecPlane.opt` with the facts packaged as `OptBase`: the stage `sb` is of the
layout of `exists_stage` (`LayoutCore`), `u` is its `Stage.optify`, and the offsets of `u` towards
the classes `c₁` and `c₂` are those of `SecPlane`.
-/

open Finset

namespace CillerueloQuasiSidon

namespace Stage

lemma OptData.offTo {b u : Stage} {q Rd : ℕ} {lam : ZMod q} {R k : ℕ} {A : ℕ → ℕ} {cA : ℕ}
    {shift : ℕ → ℕ → ℕ} (hu : OptData b q Rd lam R k A cA shift u) {d : ℕ → ℤ × ℤ}
    {c' c₁ n₁ n S : ℕ} {τ : ℕ → ℕ → ℕ → ℝ} {ordOf : ℕ → ℕ → ℕ}
    (h : OffTo d c' c₁ n₁ n S τ ordOf b) : OffTo d c' c₁ n₁ n S τ ordOf u := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hOT, -, -⟩ := hu
  exact hOT d c' c₁ n₁ n S τ ordOf h

lemma OptData.offFrom {b u : Stage} {q Rd : ℕ} {lam : ZMod q} {R k : ℕ} {A : ℕ → ℕ} {cA : ℕ}
    {shift : ℕ → ℕ → ℕ} (hu : OptData b q Rd lam R k A cA shift u) {d : ℕ → ℤ × ℤ}
    {c₂ n₂ n S : ℕ} (h : OffFrom d c₂ n₂ n S b) : OffFrom d c₂ n₂ n S u := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hOF, -⟩ := hu
  exact hOF d c₂ n₂ n S h

end Stage

/-- **The first stage of a generation with an options position `2`, from `ClassData`.** -/
theorem ClassData.optBase {p P M Z W n K : ℕ} {d : ℕ → ℤ × ℤ} {ε : ℝ} [Fact p.Prime]
    [Fact P.Prime] (hC : ClassData p P M Z d W ε n K) (hn : 2 ≤ n) (hp3 : 3 ≤ p) (q Rd : ℕ)
    [Fact q.Prime] (lam : ZMod q) (hlam : lam ≠ 0) (R k : ℕ) (hk : 0 < k) (hRpos : 0 < R)
    (hR : R ≤ q) (hRd : 2 * q ≤ Rd) (A : ℕ → ℕ) (hco : ∀ r < k, ∀ r' < k, r ≠ r' → Nat.Coprime (A r) (A r'))
    (hAR : ∀ r < k, R ≤ A r) (hAq : ∀ r < k, ∀ r' < k, (A r + A r') * R < q)
    (a : ℕ) (hap : 46 * p ≤ a * n)
    (hqR : 10 * (16 * p ^ 2 * P ^ 2 * Rd) ≤ (32 * a * n * P * R) ^ 2)
    (c c₁ c₂ : ℕ) (h0 : c + n ≤ p) (h1 : c₁ + n ≤ p) (h2 : c₂ + n ≤ p)
    (d1 : Disjoint (Set.Ico c (c + n)) (Set.Ico c₁ (c₁ + n)))
    (d2 : Disjoint (Set.Ico c (c + n)) (Set.Ico c₂ (c₂ + n)))
    (d3 : Disjoint (Set.Ico c₁ (c₁ + n)) (Set.Ico c₂ (c₂ + n))) :
    ∃ g : ℕ, ∀ h, g ≤ h → ∀ (shift : ℕ → ℕ → ℕ) (τ : ℕ → ℕ → ℕ → ℝ) (ordOf : ℕ → ℕ → ℕ),
      (∀ i w, shift i w ≤ (2 ^ h / (32 * a * n * P * R)) ^ 2) →
      ∃ sb u, OptBase p a P M Z W n q Rd R k lam A d ε c c₁ c₂ h shift τ ordOf sb u := by
  obtain ⟨g0, hg0⟩ := hC.baseStage c c₁ c₂ h0 h1 h2 d1 d2 d3
  obtain ⟨N₀, hN₀⟩ := many_primes n
  refine ⟨max g0 ((32 * a * n * 1 * P * (1 * R)) * (N₀ + 1)), fun h hh shift τ ordOf hshift => ?_⟩
  have hh1 : g0 ≤ h := le_trans (le_max_left _ _) hh
  have hh2 : (32 * a * n * 1 * P * (1 * R)) * (N₀ + 1) ≤ h := le_trans (le_max_right _ _) hh
  obtain ⟨s, e1, e2, e3, e4, e5, e6, core, o1, o2, e7, e8, e9⟩ := hg0 h hh1 τ ordOf
  have hPpos : 0 < P := (Fact.out : P.Prime).pos
  have hpos : 0 < p := by omega
  have hapos : 0 < a := opt_a_pos hpos hap
  have hprod : ∏ k ∈ range s.T, s.b k = 1 := Finset.prod_eq_one fun k _ => core.hb k
  have hSs := core.hS
  have hPs := core.hP
  have hD : 32 * a * n * 1 * P * (1 * R) = 32 * a * s.n * s.S * s.P * ((∏ k ∈ range s.T, s.b k) * R) := by
    rw [hprod, e3, hSs, hPs]
  have hpow : h < 2 ^ h := Nat.lt_two_pow_self
  have hpan : p ≤ a * n := by omega
  have hDle : 32 * p * P ≤ 32 * a * s.n * s.S * s.P * ((∏ k ∈ range s.T, s.b k) * R) := by
    rw [hprod, e3, hSs, hPs]
    have : 1 ≤ n := by omega
    have : 1 ≤ R := hRpos
    calc 32 * p * P ≤ 32 * (a * n) * P := Nat.mul_le_mul_right _ (by omega)
      _ ≤ 32 * (a * n) * P * R := Nat.le_mul_of_pos_right _ hRpos
      _ = _ := by ring
  obtain ⟨cX, cX0, cpr⟩ := auto_conds s (32 * a) R N₀ (32 * p * P) (by positivity)
    (by simpa only [mul_assoc] using hDle) (by rw [e1]; exact e6)
    (by rw [← hD, e1]; exact le_trans hh2 hpow.le) (fun N hN => by rw [e3]; exact hN₀ N hN)
  have hjS2 : s.jS = 2 := core.hjS
  have hrad1 : s.rad s.jS = 1 := by rw [core.hjS, core.hrad]; simp [simpleRad]
  have hautoX : Stage.autoX s (32 * a) R = 2 ^ h / (32 * a * n * P * R) := by
    unfold Stage.autoX
    rw [hprod, e1, e3, hSs, hPs]
    congr 1
    ring
  have hU' : 10 * (s.U₂ * Rd) ≤ (32 * a * s.n * s.S * s.P * ((∏ k ∈ range s.T, s.b k) * R)) ^ 2 := by
    rw [core.hU, hprod, e3, hSs, hPs]
    calc _ = 10 * (16 * p ^ 2 * P ^ 2 * Rd) := by ring
      _ ≤ _ := hqR
      _ = _ := by ring
  obtain ⟨u, hu⟩ := Stage.optData_of_optify s hrad1 hjS2 q Rd lam hlam R k hk hRpos hR hRd A hco hAR hAq
    (32 * a) (by omega) cX hU' cX0 (by simpa using cpr) shift
    (by rw [hautoX]; exact hshift)
  refine ⟨s, u, ?_⟩
  exact
    { core := core
      opt := hu
      hh := e1
      hW := e2
      hn := e3
      hZ := e4
      hε := e5
      hfrac := e9
      off1 := hu.offTo (fun i hi σ hσ => (Nat.lt_one_iff.1 hσ) ▸ o1 i hi)
      off2 := hu.offFrom (fun i hi σ hσ => (Nat.lt_one_iff.1 hσ) ▸ o2 i hi) }

end CillerueloQuasiSidon
