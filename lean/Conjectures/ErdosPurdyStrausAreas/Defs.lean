import Mathlib.Analysis.Convex.Hull
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Order.Preorder.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push

/-!
# Triangle area ratios of finite planar point sets: definitions

A point of the plane is a pair of reals. `det2 a b c` is the determinant of the two
difference vectors `b - a`, `c - a`, so that `triangleArea a b c = |det2 a b c| / 2`.
`HasAreaRatio S r` says that the positive areas of the triangles with vertices in `S`
have a least element `t` and a greatest element `T`, and that `r = T / t`. It holds for no
`r` when all points of `S` are on one line.
-/

namespace ErdosPurdyStrausAreas

/-- A point of the plane. -/
abbrev Pt := ℝ × ℝ

/-- The determinant of `b - a` and `c - a`, twice the signed area of the triangle `abc`. -/
def det2 (a b c : Pt) : ℝ :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

/-- The unsigned area of the triangle `abc`. -/
noncomputable def triangleArea (a b c : Pt) : ℝ := |det2 a b c| / 2

/-- The positive areas of triangles with vertices in `S`. -/
def positiveAreas (S : Finset Pt) : Set ℝ :=
  {x | 0 < x ∧ ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, triangleArea a b c = x}

/-- `r` is the ratio of the greatest to the least positive triangle area of `S`. -/
def HasAreaRatio (S : Finset Pt) (r : ℝ) : Prop :=
  ∃ t T : ℝ, IsLeast (positiveAreas S) t ∧ IsGreatest (positiveAreas S) T ∧ r = T / t

/-- Some three points of `S` are not on one line. -/
def Noncollinear (S : Finset Pt) : Prop :=
  ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, det2 a b c ≠ 0


lemma finite_positiveAreas (S : Finset Pt) : (positiveAreas S).Finite := by
  apply Set.Finite.subset (Finset.finite_toSet
    ((S ×ˢ S ×ˢ S).image fun p => triangleArea p.1 p.2.1 p.2.2))
  rintro x ⟨_, a, ha, b, hb, c, hc, rfl⟩
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_product]
  exact ⟨(a, b, c), ⟨ha, hb, hc⟩, rfl⟩

lemma triangleArea_pos {a b c : Pt} (h : det2 a b c ≠ 0) : 0 < triangleArea a b c := by
  unfold triangleArea; have := abs_pos.2 h; linarith

lemma mem_positiveAreas {S : Finset Pt} {a b c : Pt} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (h : det2 a b c ≠ 0) : triangleArea a b c ∈ positiveAreas S :=
  ⟨triangleArea_pos h, a, ha, b, hb, c, hc, rfl⟩

/-- A set that is not on a line has a ratio. -/
theorem exists_hasAreaRatio {S : Finset Pt} (h : Noncollinear S) : ∃ r, HasAreaRatio S r := by
  obtain ⟨a, ha, b, hb, c, hc, h⟩ := h
  have hne : (positiveAreas S).Nonempty := ⟨_, mem_positiveAreas ha hb hc h⟩
  obtain ⟨t, ht⟩ := (finite_positiveAreas S).exists_minimal hne
  obtain ⟨T, hT⟩ := (finite_positiveAreas S).exists_maximal hne
  refine ⟨T / t, t, T, ⟨ht.prop, fun x hx => ?_⟩, ⟨hT.prop, fun x hx => ?_⟩, rfl⟩
  · rcases le_total t x with h | h
    · exact h
    · exact ht.le_of_le hx h
  · rcases le_total x T with h | h
    · exact h
    · exact hT.le_of_ge hx h

lemma noncollinear_of_hasAreaRatio {S : Finset Pt} {r : ℝ} (h : HasAreaRatio S r) :
    Noncollinear S := by
  obtain ⟨t, T, ht, _, _⟩ := h
  obtain ⟨h0, a, ha, b, hb, c, hc, habc⟩ := ht.1
  refine ⟨a, ha, b, hb, c, hc, fun hz => ?_⟩
  rw [← habc] at h0; simp [triangleArea, hz] at h0

/-- The ratio in terms of determinants: there is a least nonzero value `u` of `|det2|`, every
`|det2|` is at most `r * u`, and some `|det2|` equals `r * u`. -/
lemma HasAreaRatio.exists_unit {S : Finset Pt} {r : ℝ} (h : HasAreaRatio S r) :
    ∃ u : ℝ, 0 < u ∧ (∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, |det2 a b c| = u) ∧
      (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, det2 a b c ≠ 0 → u ≤ |det2 a b c|) ∧
      (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, |det2 a b c| ≤ r * u) ∧
      (∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, |det2 a b c| = r * u) := by
  obtain ⟨t, T, ht, hT, hr⟩ := h
  obtain ⟨h0, a, ha, b, hb, c, hc, habc⟩ := ht.1
  obtain ⟨_, a', ha', b', hb', c', hc', habc'⟩ := hT.1
  unfold triangleArea at habc habc'
  have e : r * (2 * t) = 2 * T := by rw [hr]; field_simp
  refine ⟨2 * t, by linarith, ⟨a, ha, b, hb, c, hc, by linarith⟩, ?_, ?_,
    ⟨a', ha', b', hb', c', hc', by linarith⟩⟩
  · intro a ha b hb c hc hd
    have := ht.2 (mem_positiveAreas ha hb hc hd)
    unfold triangleArea at this; linarith
  · intro a ha b hb c hc
    by_cases hd : det2 a b c = 0
    · rw [hd, e, abs_zero]; have := hT.2 ht.1; linarith
    · have := hT.2 (mem_positiveAreas ha hb hc hd)
      unfold triangleArea at this; linarith

/-- Build a ratio from a unit and a bound on determinants. -/
lemma hasAreaRatio_of_dets {S : Finset Pt} {r u : ℝ} (hu : 0 < u) (hr : 0 < r)
    (hmin : ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, |det2 a b c| = u)
    (hlow : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, det2 a b c ≠ 0 → u ≤ |det2 a b c|)
    (hhigh : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, |det2 a b c| ≤ r * u)
    (hmax : ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, |det2 a b c| = r * u) : HasAreaRatio S r := by
  refine ⟨u / 2, r * u / 2, ⟨?_, ?_⟩, ⟨?_, ?_⟩, by field_simp⟩
  · obtain ⟨a, ha, b, hb, c, hc, h⟩ := hmin
    exact ⟨by linarith, a, ha, b, hb, c, hc, by rw [triangleArea, h]⟩
  · rintro x ⟨h0, a, ha, b, hb, c, hc, rfl⟩
    have hd : det2 a b c ≠ 0 := fun hz => by simp [triangleArea, hz] at h0
    have := hlow a ha b hb c hc hd
    unfold triangleArea; linarith
  · obtain ⟨a, ha, b, hb, c, hc, h⟩ := hmax
    have := mul_pos hr hu
    exact ⟨by linarith, a, ha, b, hb, c, hc, by rw [triangleArea, h]⟩
  · rintro x ⟨h0, a, ha, b, hb, c, hc, rfl⟩
    have := hhigh a ha b hb c hc
    unfold triangleArea; linarith

/-- Deleting points cannot increase the ratio. -/
theorem HasAreaRatio.mono {S S' : Finset Pt} {r r' : ℝ} (h : HasAreaRatio S r)
    (h' : HasAreaRatio S' r') (hs : S' ⊆ S) : r' ≤ r := by
  obtain ⟨u, hu, _, hlow, hhigh, _⟩ := h.exists_unit
  obtain ⟨u', hu', ⟨a, ha, b, hb, c, hc, hm⟩, _, hhigh', ⟨d, hd, e, he, f, hf, hM⟩⟩ :=
    h'.exists_unit
  have h1 : u ≤ u' := hm ▸ hlow a (hs ha) b (hs hb) c (hs hc)
    (fun hz => by rw [hz, abs_zero] at hm; exact hu'.ne hm)
  have h2 : r' * u' ≤ r * u := hM ▸ hhigh d (hs hd) e (hs he) f (hs hf)
  have hr' : 0 ≤ r' := by
    have := hhigh' a ha b hb c hc
    rw [hm] at this
    by_contra hn
    push Not at hn
    nlinarith
  have h3 : r' * u ≤ r * u := (mul_le_mul_of_nonneg_left h1 hr').trans h2
  exact le_of_mul_le_mul_right h3 hu

end ErdosPurdyStrausAreas
