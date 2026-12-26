import Conjectures.CillerueloQuasiSidon.StageOptify
import Conjectures.CillerueloQuasiSidon.StageSecPlane
import Conjectures.CillerueloQuasiSidon.OldStageArith
import Conjectures.CillerueloQuasiSidon.StageOptConst
import Mathlib.Tactic

/-!
# The first stage of a generation with an options position `2`

`SecPlane.opt`: the stage of `SecPlane` with one secondary label (`S = 1`, `jS = 2`, `RS = 1`) and
the stage `Stage.optify` of it, with the options position `2` of radix `2 q`.
-/

open Finset

namespace CillerueloQuasiSidon

namespace Stage

/-- The data of a stage `u` obtained from `s` by `Stage.optify`. -/
def OptData (s : Stage) (q Rd : ℕ) (lam : ZMod q) (R k : ℕ) (A : ℕ → ℕ) (c : ℕ) (shift : ℕ → ℕ → ℕ)
    (u : Stage) : Prop :=
  u.T = s.T + 1 ∧ u.jL = s.jL ∧ u.jA = s.jA ∧ u.jS = s.T ∧ u.h = s.h ∧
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
      (∀ d (f : ℕ → ℕ) i, s.dir i = dirZ s.P d (f i) → u.dir i = dirZ u.P d (f i)) ∧
      2 * q ≤ Rd

lemma OptData.hRd {s u : Stage} {q Rd : ℕ} {lam : ZMod q} {R k : ℕ} {A : ℕ → ℕ} {c : ℕ}
    {shift : ℕ → ℕ → ℕ} (hu : OptData s q Rd lam R k A c shift u) : 2 * q ≤ Rd :=
  hu.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem optData_of_optify (s : Stage) (h1 : s.rad s.jS = 1) (hjS : s.jS = 2) (q Rd : ℕ)
    [hq : Fact q.Prime] (lam : ZMod q) (hlam : lam ≠ 0) (R k : ℕ) (hk : 0 < k) (hRpos : 0 < R)
    (hR : R ≤ q) (hRd : 2 * q ≤ Rd) (A : ℕ → ℕ) (hco : ∀ r < k, ∀ r' < k, r ≠ r' → Nat.Coprime (A r) (A r'))
    (hAR : ∀ r < k, R ≤ A r) (hAq : ∀ r < k, ∀ r' < k, (A r + A r') * R < q)
    (c : ℕ) (hc : 0 < c)
    (hX : c * s.n * s.S * s.P * ((∏ k ∈ range s.T, s.b k) * R) ≤ 2 ^ s.h)
    (hDD : 10 * (s.U₂ * Rd) ≤ (c * s.n * s.S * s.P * ((∏ k ∈ range s.T, s.b k) * R)) ^ 2)
    (hX0le : autoX s c R ≤ s.X0)
    (hpr : s.n ≤ ((Ioc (autoX s c R) (4 * autoX s c R)).filter Nat.Prime).card)
    (shift : ℕ → ℕ → ℕ) (hshift : ∀ i w, shift i w ≤ autoX s c R ^ 2) :
    ∃ u, OptData s q Rd lam R k A c shift u :=
  exists_optify s h1 hjS q Rd lam hlam R k hk hRpos hR hRd A hco hAR hAq c hc hX hDD hX0le hpr shift
    hshift

end Stage

/-- **The first stage of a generation, with an options position `2`.** -/
theorem SecPlane.opt {P M Z : ℕ} [Fact P.Prime] {d : ℕ → ℤ × ℤ} {W : ℕ} {ε : ℝ} {H Nd : ℕ}
    (hS : SecPlane P M Z d W ε H Nd) (hH : 1 ≤ H) (p : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p)
    (n c K : ℕ) (hn : 2 ≤ n) (hnp : n ≤ p) (hcNd : c + n ≤ Nd) (hK : p ≤ K * n)
    (c₁ n₁ c₂ n₂ : ℕ) (h1 : c₁ + n₁ ≤ Nd) (h2 : c₂ + n₂ ≤ Nd)
    (d1 : Disjoint (Set.Ico c (c + n)) (Set.Ico c₁ (c₁ + n₁)))
    (d2 : Disjoint (Set.Ico c (c + n)) (Set.Ico c₂ (c₂ + n₂)))
    (d3 : Disjoint (Set.Ico c₁ (c₁ + n₁)) (Set.Ico c₂ (c₂ + n₂)))
    (q Rd : ℕ) [hq : Fact q.Prime] (lam : ZMod q) (hlam : lam ≠ 0) (R k : ℕ) (hk : 0 < k)
    (hRpos : 0 < R) (hR : R ≤ q) (hRd : 2 * q ≤ Rd) (A : ℕ → ℕ)
    (hco : ∀ r < k, ∀ r' < k, r ≠ r' → Nat.Coprime (A r) (A r'))
    (hAR : ∀ r < k, R ≤ A r) (hAq : ∀ r < k, ∀ r' < k, (A r + A r') * R < q)
    (a : ℕ) (hap : 46 * p ≤ a * n)
    (hqR : 10 * (16 * p ^ 2 * P ^ 2 * Rd) ≤ (32 * a * n * P * R) ^ 2) :
    ∃ h₀ : ℕ, ∀ h, h₀ ≤ h → ∀ (shift : ℕ → ℕ → ℕ) (τ : ℕ → ℕ → ℕ → ℝ) (ordOf : ℕ → ℕ → ℕ),
      (∀ i w, shift i w ≤ (2 ^ h / (32 * a * n * P * R)) ^ 2) →
      ∃ s u : Stage, s.h = h ∧ s.W = W ∧ s.n = n ∧ s.S = 1 ∧ s.T = 3 ∧ s.P = P ∧ s.M = M ∧
        s.Z = Z ∧ s.ε = ε ∧ s.η = 0 ∧ s.jL = 0 ∧ s.jA = 1 ∧ s.jS = 2 ∧
        s.U₂ = 16 * p ^ 2 * P ^ 2 * 1 ∧ s.X0 = 2 ^ h / (32 * p * P * 1) ∧
        s.rad = secRad p P 2 1 ∧ (∀ i, s.dir i = dirZ s.P d (c + i)) ∧
        (∀ i, s.labDig i = ptPack p (labelPt (((c + i : ℕ)) : ZMod p))) ∧
        s.ρ = stageDelta / (2 * M * 2 ^ W) ∧
        OffTo d c c₁ n₁ n 1 τ ordOf s ∧ OffFrom d c₂ n₂ n 1 s ∧
        Stage.OptData s q Rd lam R k A (32 * a) (shift) u := by
  obtain ⟨N₀, hN₀⟩ := many_primes n
  obtain ⟨h₀, H'⟩ := hS p hp hp3 n c K hn hnp hcNd hK c₁ n₁ c₂ n₂ h1 h2 d1 d2 d3 1 1 1 2 1
    (fun _ => 0) le_rfl hH le_rfl le_rfl le_rfl one_pos (by norm_num)
    (fun _ _ => by norm_num) (fun i hi j hj k hk l hl _ => by omega)
  refine ⟨max h₀ ((32 * a * n * 1 * P * (1 * R)) * (N₀ + 1)), fun h hh shift τ ordOf hshift => ?_⟩
  have hh1 : h₀ ≤ h := le_trans (le_max_left _ _) hh
  have hh2 : (32 * a * n * 1 * P * (1 * R)) * (N₀ + 1) ≤ h := le_trans (le_max_right _ _) hh
  have hPpos : 0 < P := (Fact.out : P.Prime).pos
  have hpos : 0 < p := by omega
  have hpan : p ≤ a * n := by omega
  have hapos : 0 < a := opt_a_pos hpos hap
  have hsh1 : ∀ i w, shift i w ≤ (2 ^ h / (32 * p * P * 1)) ^ 2 := by
    intro i w
    refine le_trans (hshift i w) (Nat.pow_le_pow_left (Nat.div_le_div_left ?_ (by positivity)) 2)
    calc 32 * p * P * 1 = 32 * p * P * 1 * 1 := by ring
      _ ≤ 32 * a * n * P * R := by
        have : 1 ≤ n := by omega
        have : 1 ≤ R := hRpos
        calc 32 * p * P * 1 * 1 = 32 * p * P := by ring
          _ ≤ 32 * (a * n) * P := Nat.mul_le_mul_right _ (by omega)
          _ ≤ 32 * (a * n) * P * R := Nat.le_mul_of_pos_right _ hRpos
          _ = _ := by ring
  obtain ⟨s, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18,
    e19, e20, o1, o2, f1, f2, f3, f4, f5, f6, f7⟩ := H' h hh1 shift τ ordOf hsh1
  have hprod : ∏ k ∈ range s.T, s.b k = 1 := Finset.prod_eq_one fun k _ => f5 k
  have hD : 32 * a * n * 1 * P * (1 * R) = 32 * a * s.n * s.S * s.P * ((∏ k ∈ range s.T, s.b k) * R) := by
    rw [hprod, e3, e4, e6]
  have hpow : h < 2 ^ h := Nat.lt_two_pow_self
  have hDle : 32 * p * P * 1 ≤ 32 * a * s.n * s.S * s.P * ((∏ k ∈ range s.T, s.b k) * R) := by
    rw [hprod, e3, e4, e6]
    have : 1 ≤ n := by omega
    have : 1 ≤ R := hRpos
    calc 32 * p * P * 1 = 32 * p * P := by ring
      _ ≤ 32 * (a * n) * P := Nat.mul_le_mul_right _ (by omega)
      _ ≤ 32 * (a * n) * P * R := Nat.le_mul_of_pos_right _ hRpos
      _ = _ := by ring
  obtain ⟨cX, cX0, cpr⟩ := auto_conds s (32 * a) R N₀ (32 * p * P * 1) (by positivity)
    (by simpa only [mul_assoc] using hDle) (by rw [e1]; exact e14)
    (by rw [← hD, e1]; exact le_trans hh2 hpow.le) (fun N hN => by rw [e3]; exact hN₀ N hN)
  have hjS2 : s.jS = 2 := f3
  have hrad1 : s.rad s.jS = 1 := by rw [f3, e15]; simp [secRad]
  have hautoX : Stage.autoX s (32 * a) R = 2 ^ h / (32 * a * n * P * R) := by
    unfold Stage.autoX
    rw [hprod, e1, e3, e4, e6]
    congr 1
    ring
  have hU' : 10 * (s.U₂ * Rd) ≤ (32 * a * s.n * s.S * s.P * ((∏ k ∈ range s.T, s.b k) * R)) ^ 2 := by
    rw [e13, ← hD]
    calc _ = 10 * (16 * p ^ 2 * P ^ 2 * Rd) := by ring
      _ ≤ _ := hqR
      _ = _ := by ring
  obtain ⟨u, hu⟩ := Stage.optData_of_optify s hrad1 hjS2 q Rd lam hlam R k hk hRpos hR hRd A hco hAR hAq
    (32 * a) (by omega) cX hU' cX0 (by simpa using cpr) shift
    (by rw [hautoX]; exact hshift)
  exact ⟨s, u, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, f1, f2, f3, e13, e14, e15, e16, e17, f6,
    fun i hi σ hσ => o1 i hi σ hσ, fun i hi σ hσ => o2 i hi σ hσ, hu⟩

end CillerueloQuasiSidon
