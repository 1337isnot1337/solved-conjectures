import Conjectures.CillerueloQuasiSidon.StageBase
import Mathlib.Tactic

/-!
# Planes with room for many secondary labels

`SecPlane P M Z d W ε H Nd` is the property of a plane prime `P` with codes `M, Z` and directions
`d` proved by `exists_sec_stage`: for every label prime `p`, label classes inside `Nd` directions and
every number `S ≤ H` of secondary labels there are concrete stages of the plane. `exists_secPlane`
gives such planes above any bound, and `SecPlane.classData` shows that they carry the stages of
`exists_stage` (`ClassData`) for every label prime `p ≤ Nd`: `exists_stage` is the case `S = 1` of
`exists_sec_stage`, with `H = 1`. A change of plane that takes its new plane from `exists_secPlane`
instead of `exists_classData` therefore keeps `ClassData` and gains the stages with two labels
(secondary labels `S ≤ H`), which need the same modulus `M` and the same plane on both sides of the
boundary.
-/

open Finset

namespace CillerueloQuasiSidon

/-- A plane with codes for stages with up to `H` secondary labels. See the module docstring. -/
def SecPlane (P M Z : ℕ) (d : ℕ → ℤ × ℤ) (W : ℕ) (ε : ℝ) (H Nd : ℕ) : Prop :=
    ∀ (p : ℕ), p.Prime → 3 ≤ p → ∀ (n c K : ℕ), 2 ≤ n → n ≤ p → c + n ≤ Nd → p ≤ K * n →
    ∀ (c₁ n₁ c₂ n₂ : ℕ), c₁ + n₁ ≤ Nd → c₂ + n₂ ≤ Nd →
      Disjoint (Set.Ico c (c + n)) (Set.Ico c₁ (c₁ + n₁)) →
      Disjoint (Set.Ico c (c + n)) (Set.Ico c₂ (c₂ + n₂)) →
      Disjoint (Set.Ico c₁ (c₁ + n₁)) (Set.Ico c₂ (c₂ + n₂)) →
    ∀ (S E K' jS RS : ℕ) (sd : ℕ → ℕ), 1 ≤ S → S ≤ H → S ≤ E → E ≤ K' * S → 2 ≤ jS → 0 < RS →
      RS ≤ E ^ 2 → (∀ i < S, 2 * sd i < RS) →
      (∀ i < S, ∀ j < S, ∀ k < S, ∀ l < S, sd i + sd j = sd k + sd l →
        (i = k ∧ j = l) ∨ (i = l ∧ j = k)) →
    ∃ h₀ : ℕ, ∀ h, h₀ ≤ h → ∀ (shift : ℕ → ℕ → ℕ) (τ : ℕ → ℕ → ℕ → ℝ)
      (ordOf : ℕ → ℕ → ℕ), (∀ i w, shift i w ≤ (2 ^ h / (32 * p * P * E)) ^ 2) →
      ∃ s : Stage, s.h = h ∧ s.W = W ∧ s.n = n ∧ s.S = S ∧ s.T = jS + 1 ∧ s.P = P ∧ s.M = M ∧
        s.Z = Z ∧ s.ε = ε ∧ s.η = 0 ∧ s.Cv = 64 * (K : ℝ) * K' ∧ s.shift = shift ∧
        s.U₂ = 16 * p ^ 2 * P ^ 2 * RS ∧ s.X0 = 2 ^ h / (32 * p * P * E) ∧
        s.rad = secRad p P jS RS ∧ (∀ i, s.dir i = dirZ s.P d (c + i)) ∧
        (∀ i, s.labDig i = ptPack p (labelPt (((c + i : ℕ)) : ZMod p))) ∧
        s.step = stepFun n s.X0 ∧
        (∀ i < n, (s.step i).Prime ∧ s.X0 < s.step i ∧ s.step i ≤ 4 * s.X0) ∧
        s.frac = 1 / n + (if S = 1 then (0 : ℝ) else 1 / S) + 2 * ε ∧
        (∀ i < n, ∀ σ < S, ∀ j, c₁ ≤ j → j < c₁ + n₁ → ∀ w x (z : Fin s.Z),
          Near (((crd (s.dir i) (dirZ s.P d j) (s.off i σ w x z)).1.val : ℝ) / s.P -
            (((z.val : ℕ) : ℝ) + τ (c + i) j (ordOf w x)) / s.M) s.ρ ∧
          Near (((crd (s.dir i) (dirZ s.P d j) (s.off i σ w x z)).2.val : ℝ) / s.P) s.ρ) ∧
        (∀ i < n, ∀ σ < S, ∀ j, c₂ ≤ j → j < c₂ + n₂ → ∀ w x (z : Fin s.Z),
          Near (((crd (dirZ s.P d j) (s.dir i) (s.off i σ w x z)).1.val : ℝ) / s.P) s.ρ ∧
          Near (((crd (dirZ s.P d j) (s.dir i) (s.off i σ w x z)).2.val : ℝ) / s.P -
            ((z.val : ℕ) : ℝ) / s.M) s.ρ) ∧
        s.jL = 0 ∧ s.jA = 1 ∧ s.jS = jS ∧ s.secDig = sd ∧ (∀ k, s.b k = 1) ∧
        s.ρ = stageDelta / (2 * M * 2 ^ W) ∧ s.Aq = 4 ^ h / (16 * p ^ 2 * P ^ 2 * RS) + 1

/-- Planes with room for `H` secondary labels exist above any bound. -/
theorem exists_secPlane (W : ℕ) (hW : 1 ≤ W) (ε : ℝ) (hε : 0 < ε) (B H Nd : ℕ) :
    ∃ (P M Z : ℕ) (d : ℕ → ℤ × ℤ) (hPp : P.Prime), B < P ∧ 0 < Z ∧ Z ≤ M ∧
    (haveI := Fact.mk hPp; ∀ i < Nd, ∀ j < Nd, i ≠ j → det2 (dirZ P d i) (dirZ P d j) ≠ 0) ∧
    SecPlane P M Z d W ε H Nd :=
  exists_sec_stage W hW ε hε B H Nd

/-- **A plane with room for secondary labels carries the stages of `exists_stage`**: `exists_stage`
is the case of one secondary label (`S = 1`, `jS = 2`, `RS = 1`) of `exists_sec_stage`. -/
theorem SecPlane.classData {P M Z : ℕ} [Fact P.Prime] {d : ℕ → ℤ × ℤ} {W : ℕ} {ε : ℝ}
    {H Nd : ℕ} (hS : SecPlane P M Z d W ε H Nd) (hH : 1 ≤ H) (p : ℕ) (hp : p.Prime)
    (hp3 : 3 ≤ p) (hpNd : p ≤ Nd) (n K : ℕ) (hn : 2 ≤ n) (hK : p ≤ K * n) :
    ClassData p P M Z d W ε n K := by
  intro c c₁ c₂ h0 h1 h2 d1 d2 d3
  obtain ⟨h₀, H'⟩ := hS p hp hp3 n c K hn (by omega) (by omega) hK c₁ n c₂ n (by omega)
    (by omega) d1 d2 d3 1 1 1 2 1 (fun _ => 0) le_rfl hH le_rfl le_rfl le_rfl one_pos
    (by norm_num) (fun _ _ => by norm_num) (fun i hi j hj k hk l hl _ => by omega)
  refine ⟨h₀, fun h hh shift τ ordOf hshift => ?_⟩
  obtain ⟨s, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18,
    e19, e20, o1, o2, f1, f2, f3, f4, f5, f6, f7⟩ := H' h hh shift τ ordOf (by
      simpa only [mul_one] using hshift)
  have hrad : secRad p P 2 1 = simpleRad p P := by
    funext k
    simp only [secRad, simpleRad]
    split_ifs <;> rfl
  refine ⟨s, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, by simpa using e11, e12, by simpa using e13,
    by simpa using e14, e15.trans hrad, e16, e17, e18, e19, by simpa using e20,
    fun i hi => o1 i hi 0 one_pos, fun i hi => o2 i hi 0 one_pos, f1, f2, f3, f4, f5, f6,
    by simpa using f7⟩

end CillerueloQuasiSidon
