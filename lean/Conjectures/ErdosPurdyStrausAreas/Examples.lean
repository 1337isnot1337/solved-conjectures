import Conjectures.ErdosPurdyStrausAreas.Rows
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.LinearCombination

/-!
# The two exceptional sets and the pentagon

The centred affine regular hexagon (seven points, ratio `3`) and the grid `{0,1,2}²` (nine
points, ratio `4`) attain the bound without having `⌊(n-1)/2⌋ + 1` points on a line. Five
points of an affine regular pentagon have ratio the golden ratio `2 cos (π/5) < 2`.
-/

namespace ErdosPurdyStrausAreas

/-- An integer point as a point of the plane. -/
def castPt (z : ℤ × ℤ) : Pt := ((z.1 : ℝ), (z.2 : ℝ))

/-- The integer form of `det2`. -/
def idet (a b c : ℤ × ℤ) : ℤ := (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

lemma det2_castPt (a b c : ℤ × ℤ) :
    det2 (castPt a) (castPt b) (castPt c) = (idet a b c : ℝ) := by
  simp [det2, idet, castPt]

lemma castPt_injective : Function.Injective castPt := by
  intro a b h
  simp only [castPt, Prod.mk.injEq, Int.cast_inj] at h
  exact Prod.ext h.1 h.2

private lemma hasAreaRatio_of_int (Z : Finset (ℤ × ℤ)) (r : ℤ) (hr : 0 < r)
    (hmin : ∃ a ∈ Z, ∃ b ∈ Z, ∃ c ∈ Z, |idet a b c| = 1)
    (hhigh : ∀ a ∈ Z, ∀ b ∈ Z, ∀ c ∈ Z, |idet a b c| ≤ r)
    (hmax : ∃ a ∈ Z, ∃ b ∈ Z, ∃ c ∈ Z, |idet a b c| = r) :
    HasAreaRatio (Z.image castPt) r := by
  have mem : ∀ x ∈ Z, castPt x ∈ Z.image castPt := fun x hx => Finset.mem_image_of_mem _ hx
  obtain ⟨a, ha, b, hb, c, hc, h1⟩ := hmin
  obtain ⟨d, hd, e, he, g, hg, h2⟩ := hmax
  refine hasAreaRatio_of_dets (u := 1) one_pos (by exact_mod_cast hr)
    ⟨_, mem a ha, _, mem b hb, _, mem c hc, by rw [det2_castPt]; exact_mod_cast h1⟩ ?_ ?_
    ⟨_, mem d hd, _, mem e he, _, mem g hg, by
      rw [det2_castPt, mul_one]; exact_mod_cast h2⟩
  · simp only [Finset.forall_mem_image]
    intro x _ y _ z _ hne
    rw [det2_castPt] at hne ⊢
    have : idet x y z ≠ 0 := fun h => hne (by simp [h])
    exact_mod_cast Int.one_le_abs this
  · simp only [Finset.forall_mem_image]
    intro x hx y hy z hz
    rw [det2_castPt, mul_one]
    exact_mod_cast hhigh x hx y hy z hz

/-- The seven integer points of the centred hexagon. -/
def hexagonZ : Finset (ℤ × ℤ) := {(0, 0), (1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (-1, -1)}

/-- The nine points of the grid. -/
def gridZ : Finset (ℤ × ℤ) := {0, 1, 2} ×ˢ {0, 1, 2}

/-- The centred affine regular hexagon. -/
noncomputable def hexagon : Finset Pt := hexagonZ.image castPt

/-- The square grid `{0,1,2}²`. -/
noncomputable def grid : Finset Pt := gridZ.image castPt

lemma card_hexagon : hexagon.card = 7 := by
  rw [hexagon, Finset.card_image_of_injective _ castPt_injective]; decide

lemma card_grid : grid.card = 9 := by
  rw [grid, Finset.card_image_of_injective _ castPt_injective]; decide

theorem hexagon_hasAreaRatio : HasAreaRatio hexagon 3 := by
  have h := hasAreaRatio_of_int hexagonZ 3 (by norm_num) (by decide) (by decide +kernel)
    (by decide +kernel)
  simpa [hexagon] using h

theorem grid_hasAreaRatio : HasAreaRatio grid 4 := by
  have h := hasAreaRatio_of_int gridZ 4 (by norm_num) (by decide) (by decide +kernel)
    (by decide +kernel)
  simpa [grid] using h

/-- A line through two points of a finite integer set, tested on a pair of its points. -/
private lemma line_card_le (Z : Finset (ℤ × ℤ)) (m : ℕ)
    (h : ∀ a ∈ Z, ∀ b ∈ Z, a ≠ b → (Z.filter fun x => idet a b x = 0).card ≤ m)
    (hm : 1 ≤ m) (p q : Pt) (hpq : p ≠ q) :
    ((Z.image castPt).filter fun x => det2 p q x = 0).card ≤ m := by
  rw [Finset.filter_image, Finset.card_image_of_injective _ castPt_injective]
  set F := Z.filter fun x => det2 p q (castPt x) = 0 with hF
  rcases le_or_gt F.card 1 with hc | hc
  · omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 hc
  rw [hF, Finset.mem_filter] at ha hb
  refine le_trans (Finset.card_le_card fun x hx => ?_) (h a ha.1 b hb.1 hab)
  rw [hF, Finset.mem_filter] at hx
  rw [Finset.mem_filter]
  refine ⟨hx.1, ?_⟩
  have hne : q.1 - p.1 ≠ 0 ∨ q.2 - p.2 ≠ 0 := by
    by_contra hn
    push Not at hn
    exact hpq (Prod.ext (by linarith [hn.1]) (by linarith [hn.2]))
  have e1 : (q.1 - p.1) * det2 (castPt a) (castPt b) (castPt x) = 0 := by
    have h1 := ha.2
    have h2 := hb.2
    have h3 := hx.2
    unfold det2 at *
    linear_combination ((castPt x).1 - (castPt b).1) * h1 +
      ((castPt a).1 - (castPt x).1) * h2 + ((castPt b).1 - (castPt a).1) * h3
  have e2 : (q.2 - p.2) * det2 (castPt a) (castPt b) (castPt x) = 0 := by
    have h1 := ha.2
    have h2 := hb.2
    have h3 := hx.2
    unfold det2 at *
    linear_combination ((castPt x).2 - (castPt b).2) * h1 +
      ((castPt a).2 - (castPt x).2) * h2 + ((castPt b).2 - (castPt a).2) * h3
  have : det2 (castPt a) (castPt b) (castPt x) = 0 := by
    rcases hne with h | h
    · exact (mul_eq_zero.1 e1).resolve_left h
    · exact (mul_eq_zero.1 e2).resolve_left h
  rw [det2_castPt] at this
  exact_mod_cast this

/-- No line contains four points of the hexagon. -/
theorem hexagon_line_card_le (p q : Pt) (hpq : p ≠ q) :
    (hexagon.filter fun x => det2 p q x = 0).card ≤ 3 :=
  line_card_le hexagonZ 3 (by decide +kernel) (by norm_num) p q hpq

/-- No line contains four points of the grid. -/
theorem grid_line_card_le (p q : Pt) (hpq : p ≠ q) :
    (grid.filter fun x => det2 p q x = 0).card ≤ 3 :=
  line_card_le gridZ 3 (by decide +kernel) (by norm_num) p q hpq

open Real in
/-- Five points of an affine regular pentagon. -/
noncomputable def pentagon : Finset Pt :=
  {(1, 0), (0, 0), (0, 1), (1, goldenRatio), (goldenRatio, 1)}

private lemma pentagon_dets : ∀ a ∈ pentagon, ∀ b ∈ pentagon, ∀ c ∈ pentagon,
    det2 a b c = 0 ∨ |det2 a b c| = 1 ∨ |det2 a b c| = Real.goldenRatio := by
  intro a ha b hb c hc
  have hs := Real.goldenRatio_sq
  have h0 := Real.goldenRatio_pos
  simp only [pentagon, Finset.mem_insert, Finset.mem_singleton] at ha hb hc
  generalize Real.goldenRatio = φ at *
  have key : ∀ d : ℝ, d = 0 ∨ d = 1 ∨ d = -1 ∨ d = φ ∨ d = -φ →
      d = 0 ∨ |d| = 1 ∨ |d| = φ := by
    rintro d (rfl | rfl | rfl | rfl | h) <;> simp [abs_of_pos h0, *]
  apply key
  rcases ha with rfl | rfl | rfl | rfl | rfl <;>
  rcases hb with rfl | rfl | rfl | rfl | rfl <;>
  rcases hc with rfl | rfl | rfl | rfl | rfl <;>
  simp only [det2] <;> (try ring_nf) <;> (try rw [hs]) <;> (try ring_nf) <;> (try simp)

/-- The pentagon beats `2`: its area ratio is the golden ratio. -/
theorem pentagon_hasAreaRatio :
    pentagon.card = 5 ∧ HasAreaRatio pentagon Real.goldenRatio ∧ Real.goldenRatio < 2 := by
  have h1 := Real.one_lt_goldenRatio
  have h0 := Real.goldenRatio_pos
  refine ⟨?_, ?_, Real.goldenRatio_lt_two⟩
  · have a : Real.goldenRatio ≠ 0 := h0.ne'
    have b : Real.goldenRatio ≠ 1 := h1.ne'
    simp [pentagon, Finset.card_insert_of_notMem, a.symm, b, b.symm]
  refine hasAreaRatio_of_dets (u := 1) one_pos h0
    ⟨(1, 0), by simp [pentagon], (0, 0), by simp [pentagon], (0, 1), by simp [pentagon],
      by simp [det2]⟩ ?_ ?_
    ⟨(0, 0), by simp [pentagon], (1, 0), by simp [pentagon], (1, Real.goldenRatio),
      by simp [pentagon], by simp [det2, abs_of_pos h0]⟩
  · intro a ha b hb c hc hne
    rcases pentagon_dets a ha b hb c hc with h | h | h
    · exact absurd h hne
    · rw [h]
    · rw [h]; exact h1.le
  · intro a ha b hb c hc
    rw [mul_one]
    rcases pentagon_dets a ha b hb c hc with h | h | h
    · rw [h, abs_zero]; exact h0.le
    · rw [h]; exact h1.le
    · rw [h]

end ErdosPurdyStrausAreas
