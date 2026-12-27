import GrekosHeightPair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Width after clipping by a complementary interval

The fields of an endpoint are retained separately, with integer errors.
Only the inequalities on the scales used by this comparison are required.
-/

namespace GrekosHeight

/-- Scales for the endpoint comparisons. -/
structure Scale (m C : ℕ) where
  G : ℤ
  H : ℤ
  Δ : ℤ
  order : 3 ≤ m
  cap : C = 100*m
  pos : 0 < H
  coarse : H ≤ Δ
  large : 100*((m : ℤ)+1)*C*Δ < G

/-- An aggregate endpoint with its leading coefficient, weight and error. -/
structure Endpoint where
  lead : ℤ
  weight : ℕ
  err : ℤ

variable {m C p : ℕ} (s : Scale m C)

def Scale.L : ℤ := C * s.G

def Scale.K : ℤ := m * s.L - m * (C : ℤ) * s.Δ

def Scale.margin : ℤ :=
  min (min (10*m*s.G) (2*s.L)) (min ((s.G+1)/2) (3*C*s.Δ-2*m))

def Endpoint.val (e : Endpoint) : ℤ := e.lead*s.G - e.weight*s.Δ + e.err

def Endpoint.Small (e : Endpoint) (m : ℕ) : Prop := -(m : ℤ) ≤ e.err ∧ e.err ≤ m

private theorem scales :
    0 < s.G ∧ 2*(m*(C : ℤ)*s.Δ + 2*m) < s.G ∧ 4*m*s.H ≤ s.margin := by
  have mo : (3 : ℤ) ≤ m := by exact_mod_cast s.order
  have co : (C : ℤ) = 100*m := by exact_mod_cast s.cap
  have cp : (0 : ℤ) ≤ C := by omega
  have dp : 1 ≤ s.Δ := by have := s.pos; have := s.coarse; omega
  have md : (m : ℤ) ≤ m*s.Δ := le_mul_of_one_le_right (by omega) dp
  have mh := mul_le_mul_of_nonneg_left s.coarse (show (0 : ℤ) ≤ m by omega)
  have cd : (C : ℤ)*s.Δ = 100*(m*s.Δ) := by rw [co]; ring
  have mp : 0 ≤ m*(C : ℤ)*s.Δ := mul_nonneg (mul_nonneg (by omega) cp) (by omega)
  have big : 2*(m*(C : ℤ)*s.Δ + 2*m) + 8*(m*s.Δ) < s.G := by
    linarith only [s.large, cd, mo, md, mp]
  have gp : 0 < s.G := by omega
  have mg := le_mul_of_one_le_left gp.le (show (1 : ℤ) ≤ m by omega)
  have cg := le_mul_of_one_le_left gp.le (show (1 : ℤ) ≤ C by omega)
  refine ⟨gp, by omega, le_min (le_min ?_ ?_) (le_min ?_ ?_)⟩
  · linarith only [big, mp, mo, md, mg, mh]
  · unfold Scale.L
    linarith only [big, mp, mo, md, cg, mh]
  · rw [mul_assoc]
    omega
  · linarith only [cd, mh, md, mo]

/-- Crossed endpoints are strictly separated. With equal leading
coefficients the clipped boundary is on the smaller side. -/
theorem crossed (n e : Endpoint) (hn : n.Small m) (he : e.Small m)
    (bound : n.weight + e.weight ≤ (m-3)*C) :
    (n.lead < m*(C : ℤ)-e.lead ∧ n.val s + (s.G+1)/2 ≤ s.K - e.val s) ∨
    (m*(C : ℤ)-e.lead ≤ n.lead ∧ s.K - e.val s + (3*C*s.Δ-2*m) ≤ n.val s ∧
      (m*(C : ℤ)-e.lead < n.lead → s.K - e.val s + (s.G+1)/2 ≤ n.val s)) := by
  obtain ⟨gp,large,_⟩ := scales s
  obtain ⟨hn₁, hn₂⟩ := hn
  obtain ⟨he₁, he₂⟩ := he
  have dp : 0 ≤ s.Δ := by have := s.pos; have := s.coarse; omega
  have mw : (n.weight : ℤ) + e.weight ≤ ((m : ℤ)-3)*C := by
    rw [← (show ((3 : ℕ) : ℤ) = 3 by decide), ← Nat.cast_sub s.order]
    exact_mod_cast bound
  have gap := mul_le_mul_of_nonneg_right mw dp
  have nw : 0 ≤ ((n.weight : ℤ) + e.weight)*s.Δ :=
    mul_nonneg (by omega) dp
  have half : 2*((s.G+1)/2) ≤ s.G+1 := by omega
  unfold Scale.K Scale.L Endpoint.val
  rcases lt_or_ge n.lead (m*(C : ℤ)-e.lead) with lt | ge
  · have shift := mul_le_mul_of_nonneg_right (show n.lead + 1 ≤ m*(C : ℤ)-e.lead by omega) gp.le
    exact .inl ⟨lt, by linarith only [shift, nw, large, half, hn₂, he₂]⟩
  have shift := mul_le_mul_of_nonneg_right ge gp.le
  refine .inr ⟨ge, by linarith only [shift, gap, hn₁, he₁], ?_⟩
  intro lt
  have extra := mul_le_mul_of_nonneg_right (show m*(C : ℤ)-e.lead+1 ≤ n.lead by omega) gp.le
  have cp : 0 ≤ (C : ℤ)*s.Δ := mul_nonneg (by omega) dp
  have mp := mul_nonneg (Int.natCast_nonneg m) cp
  linarith only [extra, cp, gap, mp, large, half, hn₁, he₁]

private theorem sides (n e : Endpoint) (hn : n.Small m) (he : e.Small m)
    (bound : n.weight + e.weight ≤ (m-3)*C) :
    (n.val s ≤ s.K - e.val s →
      n.lead < m*(C : ℤ)-e.lead ∧ n.val s + s.margin ≤ s.K - e.val s) ∧
    (s.K - e.val s ≤ n.val s →
      m*(C : ℤ)-e.lead ≤ n.lead ∧ s.K - e.val s + s.margin ≤ n.val s) := by
  have wide := (scales s).2.2
  have pos : 0 < 4*m*s.H :=
    mul_pos (mul_pos (by decide) (by have := s.order; omega)) s.pos
  unfold Scale.margin at wide ⊢
  rcases crossed s n e hn he bound with ⟨lt,step⟩ | ⟨ge,step,_⟩ <;> omega

/-- The leading coefficient of a displaced anchor is strictly above the
nominal lower one. It can coincide with the nominal upper one. -/
theorem displaced (A Z e : Endpoint) (ha : A.Small m) (hz : Z.Small m) (he : e.Small m)
    (bound : A.weight + Z.weight + e.weight ≤ (m-3)*C)
    (inside : s.K - e.val s ∈ Set.Icc (A.val s) (Z.val s)) :
    A.lead < m*(C : ℤ)-e.lead ∧ m*(C : ℤ)-e.lead ≤ Z.lead :=
  ⟨((sides s A e ha he (by omega)).1 inside.1).1,
   ((sides s Z e hz he (by omega)).2 inside.2).1⟩

/-- The long type and the two component widths force the stronger
width estimate whenever the intersection is nonempty. -/
theorem clipped_width {x y : Tuple p} (rows : Forced m x y) (arity : p + 1 = m)
    (cx : x.Bounded C) (cy : y.Bounded C) (A Z a b : Endpoint)
    (row : x.Inherits (A.weight + Z.weight))
    (lo : y.Inherits a.weight) (hi : y.Inherits b.weight)
    (hA : A.Small m) (hZ : Z.Small m) (ha : a.Small m) (hb : b.Small m)
    (nominal : A.val s + 10*m*s.G ≤ Z.val s)
    (actual : a.val s + 2*s.L ≤ b.val s)
    (meets : max (A.val s) (s.K - b.val s) ≤ min (Z.val s) (s.K - a.val s)) :
    4*m*s.H ≤ s.margin ∧
    max (A.val s) (s.K - b.val s) + s.margin ≤ min (Z.val s) (s.K - a.val s) := by
  have left := joint_bound rows arity cx cy row lo
  have right := joint_bound rows arity cx cy row hi
  have e := ((sides s A a hA ha (by omega)).1 (by omega)).2
  have f := ((sides s Z b hZ hb (by omega)).2 (by omega)).2
  refine ⟨(scales s).2.2, ?_⟩
  have le : s.margin ≤ min (10*m*s.G) (2*s.L) := min_le_left _ _
  omega

end GrekosHeight
