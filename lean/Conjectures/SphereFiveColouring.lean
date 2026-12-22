import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Five colours for the two-sphere

An open cap and four sectors below it. No colour contains two points of the unit sphere with
inner product at most `-1/2`.
-/

open Set

namespace SphereFive

/-- Three-dimensional space. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The four half-open quarter planes. -/
def sector (k : Fin 4) (x y : ℝ) : Prop :=
  match k with
  | 0 => 0 < x ∧ 0 ≤ y
  | 1 => x ≤ 0 ∧ 0 < y
  | 2 => x < 0 ∧ y ≤ 0
  | 3 => 0 ≤ x ∧ y < 0

theorem exists_sector {x y : ℝ} (h : ¬ (x = 0 ∧ y = 0)) : ∃ k, sector k x y := by
  rcases lt_trichotomy x 0 with hx | hx | hx
  · rcases le_or_gt y 0 with hy | hy
    · exact ⟨2, hx, hy⟩
    · exact ⟨1, hx.le, hy⟩
  · rcases lt_trichotomy y 0 with hy | hy | hy
    · exact ⟨3, hx.ge, hy⟩
    · exact absurd ⟨hx, hy⟩ h
    · exact ⟨1, hx.le, hy⟩
  · rcases le_or_gt 0 y with hy | hy
    · exact ⟨0, hx, hy⟩
    · exact ⟨3, hx.le, hy⟩

theorem sector_dot {k : Fin 4} {x y x' y' : ℝ} (h : sector k x y) (h' : sector k x' y') :
    0 ≤ x*x'+y*y' := by
  fin_cases k
  · exact add_nonneg (mul_nonneg h.1.le h'.1.le) (mul_nonneg h.2 h'.2)
  · exact add_nonneg (mul_nonneg_of_nonpos_of_nonpos h.1 h'.1) (mul_nonneg h.2.le h'.2.le)
  · exact add_nonneg (mul_nonneg_of_nonpos_of_nonpos h.1.le h'.1.le)
      (mul_nonneg_of_nonpos_of_nonpos h.2 h'.2)
  · exact add_nonneg (mul_nonneg h.1 h'.1) (mul_nonneg_of_nonpos_of_nonpos h.2.le h'.2.le)

/-- The colour classes. The last one is the cap and the first one contains the south pole. -/
def cls (i : Fin 5) : Set E3 :=
  match i with
  | 0 => {p | p 2 < 1/2 ∧ (sector 0 (p 0) (p 1) ∨ (p 0 = 0 ∧ p 1 = 0))}
  | 1 => {p | p 2 ≤ 1/2 ∧ sector 1 (p 0) (p 1)}
  | 2 => {p | p 2 ≤ 1/2 ∧ sector 2 (p 0) (p 1)}
  | 3 => {p | p 2 ≤ 1/2 ∧ sector 3 (p 0) (p 1)}
  | 4 => {p | 1/2 < p 2 ∨ (p 2 = 1/2 ∧ sector 0 (p 0) (p 1))}

theorem cls_cover {p : E3} (hp : p 0^2+p 1^2+p 2^2 = 1) : ∃ i, p ∈ cls i := by
  rcases lt_or_ge (1/2) (p 2) with h | h
  · exact ⟨4, Or.inl h⟩
  by_cases h0 : p 0 = 0 ∧ p 1 = 0
  · refine ⟨0, lt_of_le_of_ne h fun h2 => ?_, Or.inr h0⟩
    rw [h0.1, h0.2, h2] at hp; norm_num at hp
  obtain ⟨k, hk⟩ := exists_sector h0
  fin_cases k
  · rcases h.lt_or_eq with h2 | h2
    · exact ⟨0, h2, Or.inl hk⟩
    · exact ⟨4, Or.inr ⟨h2, hk⟩⟩
  · exact ⟨1, h, hk⟩
  · exact ⟨2, h, hk⟩
  · exact ⟨3, h, hk⟩

theorem below {x y z x' y' z' : ℝ} (h : x^2+y^2+z^2 = 1) (h' : x'^2+y'^2+z'^2 = 1)
    (d : 0 ≤ x*x'+y*y') (hz : z ≤ 1/2) (hz' : z' ≤ 1/2) (s : -1 < z ∨ z' < 1/2)
    (s' : -1 < z' ∨ z < 1/2) : -(1/2) < x*x'+y*y'+z*z' := by
  have a : -1 ≤ z := by nlinarith [sq_nonneg x, sq_nonneg y]
  have a' : -1 ≤ z' := by nlinarith [sq_nonneg x', sq_nonneg y']
  suffices -(1/2) < z*z' by linarith
  rcases le_or_gt z 0 with u | u <;> rcases le_or_gt z' 0 with v | v
  · nlinarith [mul_nonneg_of_nonpos_of_nonpos u v]
  · rcases s with s | s
    · nlinarith [mul_pos v (by linarith : 0 < z+1)]
    · nlinarith [mul_nonneg v.le (by linarith : 0 ≤ z+1)]
  · rcases s' with s | s
    · nlinarith [mul_pos u (by linarith : 0 < z'+1)]
    · nlinarith [mul_nonneg u.le (by linarith : 0 ≤ z'+1)]
  · nlinarith [mul_pos u v]

theorem cap {x y z x' y' z' : ℝ} (h : x^2+y^2+z^2 = 1) (h' : x'^2+y'^2+z'^2 = 1)
    (hz : 1/2 ≤ z) (hz' : 1/2 ≤ z') (s : 1/2 < z ∨ 1/2 < z') :
    -(1/2) < x*x'+y*y'+z*z' := by
  by_contra hcon
  push Not at hcon
  have c : (x*x'+y*y')^2 ≤ (1-z^2)*(1-z'^2) := by
    rw [show 1-z^2 = x^2+y^2 by linarith, show 1-z'^2 = x'^2+y'^2 by linarith]
    nlinarith [sq_nonneg (x*y'-y*x')]
  have q : 0 < 1/2+z*z' := by positivity
  have e : (1/2+z*z')^2 ≤ (x*x'+y*y')^2 := by
    rw [← neg_sq (x*x'+y*y')]
    exact pow_le_pow_left₀ q.le (by linarith) 2
  have b : z^2+z'^2+z*z' ≤ 3/4 := by nlinarith
  rcases s with s | s <;> nlinarith

theorem cls_dot {i : Fin 5} {p q : E3} (hp : p 0^2+p 1^2+p 2^2 = 1)
    (hq : q 0^2+q 1^2+q 2^2 = 1) (h : p ∈ cls i) (h' : q ∈ cls i) :
    -(1/2) < p 0*q 0+p 1*q 1+p 2*q 2 := by
  have pole {k : Fin 4} {p : E3} (hp : p 0^2+p 1^2+p 2^2 = 1) (h : sector k (p 0) (p 1)) :
      -1 < p 2 := by
    by_contra hcon
    push Not at hcon
    have h0 : p 0^2+p 1^2 ≤ 0 := by nlinarith
    have hx : p 0 = 0 := by nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
    have hy : p 1 = 0 := by nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
    rw [hx, hy] at h
    fin_cases k
    · exact lt_irrefl _ h.1
    · exact lt_irrefl _ h.2
    · exact lt_irrefl _ h.1
    · exact lt_irrefl _ h.2
  fin_cases i
  · obtain ⟨a, b⟩ := h
    obtain ⟨a', b'⟩ := h'
    refine below hp hq ?_ a.le a'.le (Or.inr a') (Or.inr a)
    rcases b with b | b <;> rcases b' with b' | b'
    · exact sector_dot b b'
    · rw [b'.1, b'.2]; simp
    · rw [b.1, b.2]; simp
    · rw [b.1, b.2]; simp
  · exact below hp hq (sector_dot h.2 h'.2) h.1 h'.1 (Or.inl (pole hp h.2)) (Or.inl (pole hq h'.2))
  · exact below hp hq (sector_dot h.2 h'.2) h.1 h'.1 (Or.inl (pole hp h.2)) (Or.inl (pole hq h'.2))
  · exact below hp hq (sector_dot h.2 h'.2) h.1 h'.1 (Or.inl (pole hp h.2)) (Or.inl (pole hq h'.2))
  · rcases h with a | a <;> rcases h' with a' | a'
    · exact cap hp hq a.le a'.le (Or.inl a)
    · exact cap hp hq a.le a'.1.ge (Or.inl a)
    · exact cap hp hq a.1.ge a'.le (Or.inr a')
    · have := sector_dot a.2 a'.2
      rw [a.1, a'.1]; linarith

theorem cls_meas (i : Fin 5) : MeasurableSet (cls i) := by
  have c (j : Fin 3) : Measurable fun p : E3 => p j := (EuclideanSpace.proj j).continuous.measurable
  have lt0 (j : Fin 3) : MeasurableSet {p : E3 | p j < 0} := measurableSet_lt (c j) measurable_const
  have gt0 (j : Fin 3) : MeasurableSet {p : E3 | 0 < p j} := measurableSet_lt measurable_const (c j)
  have le0 (j : Fin 3) : MeasurableSet {p : E3 | p j ≤ 0} := measurableSet_le (c j) measurable_const
  have ge0 (j : Fin 3) : MeasurableSet {p : E3 | 0 ≤ p j} := measurableSet_le measurable_const (c j)
  have eq0 (j : Fin 3) : MeasurableSet {p : E3 | p j = 0} :=
    measurableSet_eq_fun (c j) measurable_const
  have b1 : MeasurableSet {p : E3 | p 2 < 1/2} := measurableSet_lt (c 2) measurable_const
  have b2 : MeasurableSet {p : E3 | p 2 ≤ 1/2} := measurableSet_le (c 2) measurable_const
  have b3 : MeasurableSet {p : E3 | 1/2 < p 2} := measurableSet_lt measurable_const (c 2)
  have b4 : MeasurableSet {p : E3 | p 2 = 1/2} := measurableSet_eq_fun (c 2) measurable_const
  fin_cases i
  · exact b1.inter (((gt0 0).inter (ge0 1)).union ((eq0 0).inter (eq0 1)))
  · exact b2.inter ((le0 0).inter (gt0 1))
  · exact b2.inter ((lt0 0).inter (le0 1))
  · exact b2.inter ((ge0 0).inter (lt0 1))
  · exact b3.union (b4.inter ((gt0 0).inter (ge0 1)))

end SphereFive
