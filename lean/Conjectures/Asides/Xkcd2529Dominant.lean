import Conjectures.Asides.Xkcd2529Compare

/-! # A linear combination with geometric growth for the spacing-four diagonal count

Some coefficients of the combination are negative. Its value stays
between half and twice its leading term because the count increases
by at least a factor of seven at each step.
-/

namespace MarbleWalk.Sweep.D4
noncomputable section

abbrev countD := value rep
def characteristic (x : ℝ) := x^6-10*x^5+16*x^4-2*x^3-11*x^2+8*x-2

theorem grows (k : ℕ) : 7 * countD k ≤ countD (k+1) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    obtain ⟨a,b,c,d,e,f,g⟩ := D4_base
    match k with
    | 0 | 1 | 2 | 3 | 4 | 5 => unfold countD; linarith
    | n+6 =>
      unfold countD at *
      rw [D4_rec]
      linarith only [ih (n+5) (by omega),ih (n+4) (by omega),ih (n+3) (by omega),
        ih (n+2) (by omega),nonneg rep (n+1),nonneg rep (n+2),nonneg rep (n+3),
        nonneg rep (n+4),nonneg rep (n+5)]

def w4 (x : ℝ) := x-10
def w3 (x : ℝ) := x*w4 x+16
def w2 (x : ℝ) := x*w3 x-2
def w1 (x : ℝ) := x*w2 x-11
def w0 (x : ℝ) := x*w1 x+8

def weighted (x : ℝ) (n : ℕ) := countD (n+6) + w4 x*countD (n+5) + w3 x*countD (n+4) +
  w2 x*countD (n+3) + w1 x*countD (n+2) + w0 x*countD (n+1)

variable {x : ℝ}

theorem next_weighted (h : characteristic x = 0) (n : ℕ) :
    weighted x (n+1) = x * weighted x n := by
  unfold weighted countD
  have t : value rep (n+1+6) = value rep (n+7) := rfl
  rw [t,D4_rec]
  unfold w0 w1 w2 w3 w4
  unfold characteristic at h
  linear_combination -(value rep (n+1))*h

theorem geometric (h : characteristic x = 0) (n : ℕ) : weighted x n = weighted x 0 * x^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [next_weighted h,ih,pow_succ];ring

theorem small_weights (hx : 8 ≤ x) (h : characteristic x = 0) :
    |w0 x| ≤ 3 ∧ |w1 x| ≤ 3 ∧ |w2 x| ≤ 3 ∧ |w3 x| ≤ 3 ∧ |w4 x| ≤ 3 := by
  have aux (w : ℝ) (hw : -24 ≤ x*w ∧ x*w ≤ 24) : |w| ≤ 3 := by
    rw [abs_le]
    constructor <;> nlinarith
  have he : x*w0 x = 2 := by
    unfold w0 w1 w2 w3 w4
    unfold characteristic at h
    linarith
  have h0 := aux (w0 x) (by constructor <;> linarith)
  have h1 := aux (w1 x) (by have e := abs_le.mp h0; unfold w0 at e; constructor <;> linarith)
  have h2 := aux (w2 x) (by have e := abs_le.mp h1; unfold w1 at e; constructor <;> linarith)
  have h3 := aux (w3 x) (by have e := abs_le.mp h2; unfold w2 at e; constructor <;> linarith)
  have h4 := aux (w4 x) (by have e := abs_le.mp h3; unfold w3 at e; constructor <;> linarith)
  exact ⟨h0,h1,h2,h3,h4⟩

theorem control (hx : 8 ≤ x) (h : characteristic x = 0) (n : ℕ) :
    countD (n+6) ≤ 2 * weighted x n ∧ weighted x n ≤ 2 * countD (n+6) := by
  obtain ⟨a,b,c,d,e⟩ := small_weights hx h
  have aux (i : ℕ) {w : ℝ} (hw : |w| ≤ 3) :
      -3*countD i ≤ w*countD i ∧ w*countD i ≤ 3*countD i :=
    ⟨mul_le_mul_of_nonneg_right (abs_le.mp hw).1 (nonneg rep i),
      mul_le_mul_of_nonneg_right (abs_le.mp hw).2 (nonneg rep i)⟩
  unfold weighted
  constructor <;> linarith only [aux (n+1) a,aux (n+2) b,aux (n+3) c,aux (n+4) d,
    aux (n+5) e,grows (n+1),grows (n+2),grows (n+3),grows (n+4),grows (n+5),
    show 0 ≤ countD (n+1) from nonneg _ _]

end
end MarbleWalk.Sweep.D4
