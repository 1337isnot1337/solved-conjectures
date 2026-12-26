import Conjectures.CillerueloQuasiSidon.StagePlaneLine
import Conjectures.CillerueloQuasiSidon.Options
import Mathlib.Tactic

/-!
# The digits of an inactive line of a plane

`planeSet Q v`: the packed points `x · v`, `x < Q`, of the line of direction `v ≠ 0` of `𝔽_Q^2`,
that is the digits of `Stage.planeDigit`. For a direction with nonzero first coordinate this is the
`lineSet` of its slope; for a vertical direction it is the set of the multiples `2 Q y`, `y < Q`.
In both cases the set lies in `[0, 2 Q^2)` and has at most `4 Q` differences and `16 Q` double
differences (`card_planeSet_diff`, `card_planeSet_diff_diff`), which is what the insertion of a
line position needs.
-/

open Finset

namespace CillerueloQuasiSidon

/-- The packed points of the line of direction `v` of `𝔽_Q^2`. -/
def planeSet (Q : ℕ) [Fact Q.Prime] (v : ZMod Q × ZMod Q) : Finset ℤ :=
  (range Q).image fun x : ℕ => (ptPack Q (smul2 (x : ZMod Q) v) : ℤ)

lemma planeSet_bounds {Q : ℕ} [Fact Q.Prime] {v : ZMod Q × ZMod Q} {u : ℤ} (hu : u ∈ planeSet Q v) :
    0 ≤ u ∧ u < 2 * (Q : ℤ) ^ 2 := by
  have : NeZero Q := ⟨(Fact.out : Q.Prime).ne_zero⟩
  obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hu
  have h := ptPack_double_lt (p := Q) (smul2 (x : ZMod Q) v)
  refine ⟨by positivity, ?_⟩
  have : (2 : ℤ) * (ptPack Q (smul2 (x : ZMod Q) v) : ℤ) < 4 * (Q : ℤ) ^ 2 := by exact_mod_cast h
  omega

lemma planeSet_eq_lineSet {Q : ℕ} [Fact Q.Prime] {v : ZMod Q × ZMod Q} (hv : v.1 ≠ 0) :
    planeSet Q v = lineSet Q (v.2 * v.1⁻¹) := by
  have : NeZero Q := ⟨(Fact.out : Q.Prime).ne_zero⟩
  have key : ∀ x : ℕ, (ptPack Q (smul2 (x : ZMod Q) v) : ℤ) =
      (((x : ZMod Q) * v.1).val : ℤ) +
        2 * Q * (((v.2 * v.1⁻¹) * ((((x : ZMod Q) * v.1).val : ℕ) : ZMod Q)).val : ℤ) := by
    intro x
    have e : (v.2 * v.1⁻¹) * ((((x : ZMod Q) * v.1).val : ℕ) : ZMod Q) = (x : ZMod Q) * v.2 := by
      rw [ZMod.natCast_zmod_val]
      field_simp
    rw [e]
    simp [ptPack, smul2]
  ext u
  simp only [planeSet, lineSet, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨x, -, rfl⟩
    exact ⟨((x : ZMod Q) * v.1).val, ZMod.val_lt _, (key x).symm⟩
  · rintro ⟨y, hy, rfl⟩
    refine ⟨((y : ZMod Q) * v.1⁻¹).val, ZMod.val_lt _, ?_⟩
    have e : ((((y : ZMod Q) * v.1⁻¹).val : ℕ) : ZMod Q) * v.1 = (y : ZMod Q) := by
      rw [ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ hv, mul_one]
    rw [key, e, ZMod.val_natCast_of_lt hy]

/-- A vertical line consists of multiples of `2 Q`. -/
lemma planeSet_vertical {Q : ℕ} [Fact Q.Prime] {v : ZMod Q × ZMod Q} (hv : v.1 = 0) {u : ℤ}
    (hu : u ∈ planeSet Q v) : ∃ y : ℤ, 0 ≤ y ∧ y < Q ∧ u = 2 * Q * y := by
  have : NeZero Q := ⟨(Fact.out : Q.Prime).ne_zero⟩
  obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hu
  refine ⟨(((x : ZMod Q) * v.2).val : ℤ), by positivity, by exact_mod_cast ZMod.val_lt _, ?_⟩
  simp [ptPack, smul2, hv]

/-- A set of multiples `c y` with `|y| < N` has fewer than `2 N` elements. -/
private lemma card_multiples (D : Finset ℤ) (c : ℤ) (N : ℕ)
    (hD : ∀ d ∈ D, ∃ y : ℤ, -(N : ℤ) < y ∧ y < N ∧ d = c * y) : D.card ≤ 2 * N := by
  have hsub : D ⊆ (Finset.Ioo (-(N : ℤ)) N).image fun y => c * y := by
    intro d hd
    obtain ⟨y, h1, h2, rfl⟩ := hD d hd
    exact Finset.mem_image.2 ⟨y, Finset.mem_Ioo.2 ⟨h1, h2⟩, rfl⟩
  refine le_trans (Finset.card_le_card hsub) (le_trans Finset.card_image_le ?_)
  rw [Int.card_Ioo]
  omega

lemma card_planeSet_diff (Q : ℕ) [Fact Q.Prime] (v : ZMod Q × ZMod Q) :
    (diffSet (planeSet Q v)).card ≤ 4 * Q := by
  have : NeZero Q := ⟨(Fact.out : Q.Prime).ne_zero⟩
  by_cases hv : v.1 = 0
  · refine le_trans (card_multiples _ (2 * Q) Q fun d hd => ?_) (by omega)
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_diffSet.1 hd
    obtain ⟨y, y0, y1, rfl⟩ := planeSet_vertical hv ha
    obtain ⟨z, z0, z1, rfl⟩ := planeSet_vertical hv hb
    exact ⟨y - z, by omega, by omega, by ring⟩
  · rw [planeSet_eq_lineSet hv]
    exact card_line_diff Q _

lemma card_planeSet_diff_diff (Q : ℕ) [Fact Q.Prime] (v : ZMod Q × ZMod Q) :
    (diffSet (diffSet (planeSet Q v))).card ≤ 16 * Q := by
  have : NeZero Q := ⟨(Fact.out : Q.Prime).ne_zero⟩
  by_cases hv : v.1 = 0
  · refine le_trans (card_multiples _ (2 * Q) (2 * Q) fun d hd => ?_) (by omega)
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_diffSet.1 hd
    obtain ⟨a1, ha1, a2, ha2, rfl⟩ := mem_diffSet.1 ha
    obtain ⟨b1, hb1, b2, hb2, rfl⟩ := mem_diffSet.1 hb
    obtain ⟨y1, p1, q1, rfl⟩ := planeSet_vertical hv ha1
    obtain ⟨y2, p2, q2, rfl⟩ := planeSet_vertical hv ha2
    obtain ⟨y3, p3, q3, rfl⟩ := planeSet_vertical hv hb1
    obtain ⟨y4, p4, q4, rfl⟩ := planeSet_vertical hv hb2
    refine ⟨y1 - y2 - (y3 - y4), ?_, ?_, by ring⟩ <;> push_cast <;> omega
  · rw [planeSet_eq_lineSet hv]
    exact card_line_diff_diff Q _

lemma planeSet_diff_diff_bound {Q : ℕ} [Fact Q.Prime] {v : ZMod Q × ZMod Q} {d : ℤ}
    (hd : d ∈ diffSet (diffSet (planeSet Q v))) : |d| ≤ (((2 * Q) ^ 2 : ℕ) : ℤ) := by
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_diffSet.1 hd
  obtain ⟨a1, ha1, a2, ha2, rfl⟩ := mem_diffSet.1 ha
  obtain ⟨b1, hb1, b2, hb2, rfl⟩ := mem_diffSet.1 hb
  have q1 := planeSet_bounds ha1
  have q2 := planeSet_bounds ha2
  have q3 := planeSet_bounds hb1
  have q4 := planeSet_bounds hb2
  push_cast
  rw [abs_le]
  constructor <;> nlinarith

end CillerueloQuasiSidon
