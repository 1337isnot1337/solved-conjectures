module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/SlopePrime.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66SlopeMarkers
public import Conjectures.Erdos66SlopeQR
public import Conjectures.Erdos66AlgebraSigns

/-! All sixteen arithmetic progressions can realize their signs simultaneously. -/

@[expose] public section
noncomputable section
open Finset Filter Real
open scoped Classical
namespace Erdos66
open Slope
variable {I : Type*} [Fintype I]

theorem slope_progression (m : I → ℕ) (ε : ∀ i, Fin (m i) → ℤ)
    (hsign : ∀ i j, ε i j = 1 ∨ ε i j = -1) :
    ∃ q a : ℕ, ∃ t : I → ℕ, 0 < q ∧ a.Coprime q ∧ (∀ i, 0 < t i) ∧
      ∀ p : ℕ, ∀ [Fact p.Prime], p ≡ a [MOD q] → p ≡ 1 [MOD 8] ∧
        ∀ i (j : Fin (m i)), quadraticChar (ZMod p) ((t i + j.val : ℕ) : ZMod p) = ε i j := by
  obtain ⟨M⟩ := marker_exists m
  have rpos (i : Idx m) := (M.prime i).pos
  have upos (i : Idx m) : 0 < M.u i := by
    have h := Nat.add_pos_left (M.pos i.1) i.2.val
    rw [M.factor] at h
    exact Nat.pos_of_mul_pos_left h
  have odd (i : Idx m) : M.r i ≠ 2 := by have := M.large i; omega
  have hchoose (i : Idx m) := choose_symbol (M.prime i) (odd i) (hsign i.1 i.2)
  choose c hc he using hchoose
  obtain ⟨b,_,hb⟩ := positive_crt c M.r rpos
    (fun i j hij ↦ (Nat.coprime_primes (M.prime i) (M.prime j)).mpr (M.inj.ne hij))
  let R := ∏ i, M.r i
  let D := 8 * ∏ i, M.u i
  have hR : 0 < R := prod_pos fun i _ ↦ rpos i
  have hD : 0 < D := Nat.mul_pos (by decide) (prod_pos fun i _ ↦ upos i)
  have hpair : R.Coprime D := by
    apply Nat.coprime_fintype_prod_left_iff.mpr
    intro i
    exact Nat.Coprime.mul_right ((M.prime i).coprime_iff_not_dvd.mpr
      (fun hd ↦ (M.large i).not_ge (Nat.le_of_dvd (by decide : 0 < 8) hd)))
      (Nat.coprime_fintype_prod_right_iff.mpr (M.coprime i))
  obtain ⟨a,haR,haD⟩ := Nat.chineseRemainder hpair b 1
  have hri (i : Idx m) : M.r i ∣ R := dvd_prod_of_mem _ (mem_univ i)
  have hu (i : Idx m) : M.u i ∣ D := dvd_mul_of_dvd_right (dvd_prod_of_mem _ (mem_univ i)) 8
  have hac : a.Coprime (R*D) := by
    apply Nat.Coprime.mul_right
    · apply Nat.coprime_fintype_prod_right_iff.mpr
      intro i
      rw [Nat.coprime_iff_gcd_eq_one, ((haR.of_dvd (hri i)).trans (hb i)).gcd_eq]
      exact hc i
    · rw [Nat.coprime_iff_gcd_eq_one, haD.gcd_eq, Nat.gcd_one_left]
  refine ⟨R*D,a,M.t,Nat.mul_pos hR hD,hac,M.pos, ?_⟩
  intro p hp hpa
  have hpD := (hpa.of_dvd (dvd_mul_left D R)).trans haD
  have hpR := (hpa.of_dvd (dvd_mul_right R D)).trans haR
  have h8 := hpD.of_dvd (show 8 ∣ D from dvd_mul_right _ _)
  refine ⟨h8,fun i j ↦ ?_⟩
  let x : Idx m := ⟨i,j⟩
  have hmod := (hpR.of_dvd (hri x)).trans (hb x)
  have : Fact (M.r x).Prime := ⟨M.prime x⟩
  change quadraticChar (ZMod p) (↑(M.t x.1 + x.2.val) : ZMod p) = ε x.1 x.2
  rw [M.factor x, Nat.cast_mul, map_mul, character_one h8 (upos x) (hpD.of_dvd (hu x)),
    mul_one, reciprocal h8 (odd x), (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod]
  exact he x

theorem balanced_progression (m : I → ℕ) (hm : ∀ i, 2 ≤ m i) :
    ∃ q a : ℕ, ∃ t : I → ℕ, ∃ ε : ∀ i, Fin (m i) → ℤ,
      0 < q ∧ a.Coprime q ∧ (∀ i, 0 < t i) ∧
      (∀ i j, ε i j = 1 ∨ ε i j = -1) ∧
      (∀ i h, |((∑ s ∈ indexPairs (m i) h, ε i s.1 * ε i s.2 : ℤ) : ℝ)| ≤
        1 + 4 * √((m i : ℝ)*log (m i))) ∧
      ∀ p : ℕ, ∀ [Fact p.Prime], p ≡ a [MOD q] → p ≡ 1 [MOD 8] ∧
        ∀ i (j : Fin (m i)), quadraticChar (ZMod p) ((t i + j.val : ℕ) : ZMod p) = ε i j := by
  choose ε hε hb using fun i ↦ exists_balanced_signs (hm i)
  obtain ⟨q,a,t,hq,ha,ht,h⟩ := slope_progression m ε hε
  exact ⟨q,a,t,ε,hq,ha,ht,hε,hb,h⟩

end Erdos66
