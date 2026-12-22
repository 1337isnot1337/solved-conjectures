import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
A directed segment functional is additive on every straight line,
including when the subdivision point is outside the segment. The test
at p counts signed crossings of the horizontal ray from p, with a
consistent half-open convention at endpoints and at p itself.
-/

namespace DoubleAngle
noncomputable section
abbrev P := ℝ × ℝ

def det (a b c : P) : ℝ :=
  (b.1-a.1)*(c.2-a.2) - (b.2-a.2)*(c.1-a.1)

theorem cyc (a b c : P) : det a b c = det b c a := by unfold det; ring
theorem swp (a b c : P) : det a b c = -det b a c := by unfold det; ring

structure Edge where
  val : P → P → ℝ
  line : ∀ a b c, det a b c = 0 → val a b + val b c = val a c

theorem Edge.zero (e : Edge) (a : P) : e.val a a = 0 := by
  have := e.line a a a (by simp [det])
  linarith

theorem Edge.flip (e : Edge) (a b : P) : e.val a b = -e.val b a := by
  have h := e.line a b a (by simp [det])
  rw [e.zero] at h
  linarith

def side (p a : P) : ℝ := if p.2 < a.2 then 1 else 0

def cut (p a b : P) : ℝ := det a b p / (b.2-a.2)

def hit (p a b : P) : ℝ :=
  if 0 < cut p a b then side p b - side p a else 0

theorem flat (p a b : P) (h : a.2 = b.2) : hit p a b = 0 := by
  simp [hit,side,h]

theorem hit_flip (p a b : P) : hit p a b = -hit p b a := by
  have h : cut p a b = cut p b a := by
    unfold cut
    rw [swp,← neg_sub a.2 b.2,neg_div_neg_eq]
  unfold hit
  rw [h]
  split <;> ring

theorem cut_same (p a b c : P) (h : det a b c = 0) (h1 : a.2 ≠ b.2) (h2 : b.2 ≠ c.2) :
    cut p a b = cut p b c := by
  apply (div_eq_div_iff (sub_ne_zero.mpr (Ne.symm h1)) (sub_ne_zero.mpr (Ne.symm h2))).mpr
  unfold det at *
  linear_combination (p.2-b.2) * h

theorem hit_split (p a b c : P) (h : det a b c = 0) :
    hit p a b + hit p b c = hit p a c := by
  have h' : det b a c = 0 := by rw [swp,h,neg_zero]
  by_cases h1 : a.2 = b.2
  · rw [flat p a b h1,zero_add]
    by_cases h2 : b.2 = c.2
    · rw [flat p b c h2,flat p a c (h1.trans h2)]
    have h3 := cut_same p a c b (by rw [cyc,cyc]; exact h') (by rwa [h1]) (Ne.symm h2)
    rw [hit_flip p b c]
    unfold hit
    rw [h3,show side p a = side p b by simp [side,h1]]
    split <;> ring
  have h2' : det b c a = 0 := by rwa [← cyc]
  by_cases h2 : b.2 = c.2
  · rw [flat p b c h2,add_zero,hit_flip p a b]
    unfold hit
    rw [cut_same p b a c h' (Ne.symm h1) (by rwa [← h2]),show side p c = side p b by simp [side,h2]]
    split <;> ring
  have hc := cut_same p a b c h h1 h2
  rw [hit_flip p a c]
  by_cases h3 : c.2 = a.2
  · rw [flat p c a h3]
    unfold hit
    rw [hc,show side p c = side p a by simp [side,h3]]
    split <;> ring
  unfold hit
  rw [hc,cut_same p b c a h2' h2 h3]
  split <;> ring

def ray (p : P) : Edge := ⟨hit p,hit_split p⟩

def face (e : Edge) (a b c : P) : ℝ := e.val a b + e.val b c + e.val c a

theorem rotate (e : Edge) (a b c : P) : face e a b c = face e b c a := by
  unfold face; ring

theorem up (p a b : P) (l : a.2 ≤ p.2) (r : p.2 < b.2) :
    (ray p).val a b = if 0 < det a b p then 1 else 0 := by
  have h : 0 < b.2-a.2 := sub_pos.mpr (l.trans_lt r)
  have t : 0 < cut p a b ↔ 0 < det a b p := div_pos_iff_of_pos_right h
  simp [ray,hit,t,side,r,not_lt.mpr l]

theorem down (p a b : P) (l : p.2 < a.2) (r : b.2 ≤ p.2) :
    (ray p).val a b = if det a b p < 0 then -1 else 0 := by
  change hit p a b = _
  rw [hit_flip]
  change -(ray p).val b a = _
  simp only [up p b a r l, swp b a p,neg_pos]
  split <;> ring

theorem same (p a b : P) (h : p.2 < a.2 ↔ p.2 < b.2) : (ray p).val a b = 0 := by
  simp [ray,hit,side,h]

end
end DoubleAngle
