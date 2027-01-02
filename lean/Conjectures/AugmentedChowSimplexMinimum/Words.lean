import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Abel
import Mathlib.Tactic.ComputeDegree

/-!
# Words in `c` and `d`, and the toric `g`-polynomial as a module map

Words are built by appending letters on the right.  The file contains the right action of words on
truncated polynomials, the coproduct and the pyramid operation as evaluations of functions on
words, and Lemma 1 (word form), Lemma 2 and Corollary 2 of the written proof.
-/

namespace AugmentedChowSimplexMinimum

open Polynomial

set_option linter.unusedSectionVars false

/-- Words in the letters `c` (degree 1) and `d` (degree 2); `W.c w` is the word `w` followed by
the letter `c`, and `W.d w` is `w` followed by `d`. -/
inductive W : Type
  | one : W
  | c (w : W) : W
  | d (w : W) : W
  deriving DecidableEq

namespace W

/-- The degree of a word. -/
def deg : W → ℕ
  | one => 0
  | c w => w.deg + 1
  | d w => w.deg + 2

@[simp] lemma deg_one : deg one = 0 := rfl
@[simp] lemma deg_c (w : W) : deg (c w) = deg w + 1 := rfl
@[simp] lemma deg_d (w : W) : deg (d w) = deg w + 2 := rfl

end W

open W

/-! ### Truncation -/

/-- All terms of `f` have degree at most `m / 2`. -/
def Lo (m : ℕ) (f : ℝ[X]) : Prop := ∀ i, m < 2 * i → f.coeff i = 0

/-- All terms of `f` have degree greater than `m / 2`. -/
def Hi (m : ℕ) (f : ℝ[X]) : Prop := ∀ i, 2 * i ≤ m → f.coeff i = 0

/-- The truncation `[f]_m`: the sum of the terms of `f` of degree at most `m / 2`. -/
noncomputable def tr (m : ℕ) : ℝ[X] →ₗ[ℝ] ℝ[X] where
  toFun f := ∑ i ∈ Finset.range (m / 2 + 1), C (f.coeff i) * X ^ i
  map_add' f g := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' a f := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [smul_eq_C_mul, mul_assoc]

lemma coeff_tr (m : ℕ) (f : ℝ[X]) (i : ℕ) :
    (tr m f).coeff i = if 2 * i ≤ m then f.coeff i else 0 := by
  simp only [tr, LinearMap.coe_mk, AddHom.coe_mk, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq (Finset.range (m / 2 + 1)) i]
  simp only [Finset.mem_range]
  split_ifs <;> first | rfl | omega

lemma Lo_tr (m : ℕ) (f : ℝ[X]) : Lo m (tr m f) := fun i hi => by
  rw [coeff_tr, ite_eq_right (by omega)]

lemma tr_of_Lo {m : ℕ} {f : ℝ[X]} (h : Lo m f) : tr m f = f := by
  ext i
  rw [coeff_tr]
  split_ifs with hi
  · rfl
  · rw [h i (by omega)]

lemma tr_of_Hi {m : ℕ} {f : ℝ[X]} (h : Hi m f) : tr m f = 0 := by
  ext i
  rw [coeff_tr]
  split_ifs with hi
  · rw [h i hi, coeff_zero]
  · rfl

lemma Lo.mono {m n : ℕ} {f : ℝ[X]} (h : Lo m f) (hmn : m ≤ n) : Lo n f :=
  fun i hi => h i (by omega)

lemma Hi.mono {m n : ℕ} {f : ℝ[X]} (h : Hi m f) (hmn : n ≤ m) : Hi n f :=
  fun i hi => h i (by omega)

lemma Lo.natDegree {m : ℕ} {f : ℝ[X]} (h : Lo m f) : f.natDegree ≤ m := by
  rw [natDegree_le_iff_coeff_eq_zero]
  exact fun i hi => h i (by omega)

lemma Lo.mul {m n : ℕ} {f g : ℝ[X]} (hf : Lo m f) (hg : Lo n g) : Lo (m + n) (f * g) := by
  intro i hi
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  have := Finset.mem_antidiagonal.1 hx
  by_cases h1 : m < 2 * x.1
  · rw [hf _ h1, zero_mul]
  · rw [hg _ (by omega), mul_zero]

lemma Hi.mul {m n : ℕ} {f g : ℝ[X]} (hf : Hi m f) (hg : Hi n g) : Hi (m + n + 1) (f * g) := by
  intro i hi
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  have := Finset.mem_antidiagonal.1 hx
  by_cases h1 : 2 * x.1 ≤ m
  · rw [hf _ h1, zero_mul]
  · rw [hg _ (by omega), mul_zero]

lemma Hi.mul_left {m : ℕ} {f : ℝ[X]} (g : ℝ[X]) (hf : Hi m f) : Hi m (g * f) := by
  intro i hi
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  have := Finset.mem_antidiagonal.1 hx
  rw [hf _ (by omega), mul_zero]

lemma Lo.add {m : ℕ} {f g : ℝ[X]} (hf : Lo m f) (hg : Lo m g) : Lo m (f + g) := fun i hi => by
  rw [coeff_add, hf i hi, hg i hi, add_zero]

lemma coeff_one_sub_X_mul_zero (f : ℝ[X]) : ((1 - X) * f).coeff 0 = f.coeff 0 := by
  simp [sub_mul]

lemma coeff_one_sub_X_mul_succ (f : ℝ[X]) (i : ℕ) :
    ((1 - X) * f).coeff (i + 1) = f.coeff (i + 1) - f.coeff i := by
  simp [sub_mul, coeff_X_mul]

/-! ### Reflection -/

/-- `t ^ (r + 1) * f (1 / t)`. -/
noncomputable def hat (r : ℕ) (f : ℝ[X]) : ℝ[X] := reflect (r + 1) f

lemma coeff_hat {r : ℕ} (f : ℝ[X]) {i : ℕ} (hi : i ≤ r + 1) :
    (hat r f).coeff i = f.coeff (r + 1 - i) := by
  rw [hat, coeff_reflect, revAt_le hi]

lemma Hi_hat {r : ℕ} {f : ℝ[X]} (h : Lo r f) : Hi (r + 1) (hat r f) := fun i hi => by
  rw [coeff_hat f (by omega)]
  exact h _ (by omega)

lemma natDegree_hat {r : ℕ} {f : ℝ[X]} (h : Lo r f) : (hat r f).natDegree ≤ r + 1 := by
  refine natDegree_reflect_le.trans (max_le le_rfl (h.natDegree.trans (Nat.le_succ r)))

lemma reflect_mul_hat {p r : ℕ} {f a : ℝ[X]} (hf : Lo p f) (ha : Lo r a) :
    reflect (p + r + 2) (f * hat r a) = hat p f * a := by
  have h := reflect_mul f (hat r a) (F := p + 1) (G := r + 1)
    (hf.natDegree.trans (Nat.le_succ p)) (natDegree_hat ha)
  rw [show p + r + 2 = p + 1 + (r + 1) by ring, h, hat, hat, reflect_reflect]

/-! ### The right module -/

/-- The letter `c` acting on polynomials of degree at most `q / 2`. -/
noncomputable def actC (q : ℕ) : ℝ[X] →ₗ[ℝ] ℝ[X] :=
  (tr (q + 1)).comp (LinearMap.mulLeft ℝ (1 - X))

/-- The letter `d` acting on polynomials of degree at most `q / 2`. -/
noncomputable def actD (q : ℕ) : ℝ[X] →ₗ[ℝ] ℝ[X] where
  toFun f := if Even q then C (f.coeff (q / 2)) * X ^ (q / 2 + 1) else 0
  map_add' f g := by split_ifs <;> simp [add_mul]
  map_smul' a f := by split_ifs <;> simp [smul_eq_C_mul, mul_assoc]

lemma actC_apply (q : ℕ) (f : ℝ[X]) : actC q f = tr (q + 1) ((1 - X) * f) := rfl

lemma actD_apply (q : ℕ) (f : ℝ[X]) :
    actD q f = if Even q then C (f.coeff (q / 2)) * X ^ (q / 2 + 1) else 0 := rfl

lemma coeff_actD (q : ℕ) (f : ℝ[X]) (i : ℕ) :
    (actD q f).coeff i = if 2 * i = q + 2 then f.coeff (i - 1) else 0 := by
  rw [actD_apply]
  rcases Nat.even_or_odd' q with ⟨k, rfl | rfl⟩
  · rw [ite_eq_left (even_two_mul k), coeff_C_mul_X_pow, show 2 * k / 2 = k by omega]
    by_cases h : i = k + 1
    · subst h; simp; omega
    · rw [ite_eq_right h, ite_eq_right (by omega)]
  · rw [ite_eq_right (by simp), coeff_zero, ite_eq_right (by omega)]

/-- Equation (1.0). -/
lemma actC_eq {q : ℕ} {f : ℝ[X]} (hf : Lo q f) : actC q f = (1 - X) * f + actD q f := by
  ext i
  rw [actC_apply, coeff_tr, coeff_add, coeff_actD]
  cases i with
  | zero => simp
  | succ i =>
    rw [coeff_one_sub_X_mul_succ, Nat.add_sub_cancel]
    split_ifs with h1 h2 h2
    · omega
    · ring
    · rw [hf (i + 1) (by omega)]; ring
    · rw [hf (i + 1) (by omega), hf i (by omega)]; ring

/-- The word `w` acting from the right on `f`, a polynomial of degree at most `p / 2`. -/
noncomputable def act (p : ℕ) (f : ℝ[X]) : W → ℝ[X]
  | one => f
  | c w => actC (p + w.deg) (act p f w)
  | d w => actD (p + w.deg) (act p f w)

@[simp] lemma act_one (p : ℕ) (f : ℝ[X]) : act p f one = f := rfl
lemma act_c (p : ℕ) (f : ℝ[X]) (w : W) : act p f (c w) = actC (p + w.deg) (act p f w) := rfl
lemma act_d (p : ℕ) (f : ℝ[X]) (w : W) : act p f (d w) = actD (p + w.deg) (act p f w) := rfl

lemma Lo_actD (q : ℕ) (f : ℝ[X]) : Lo (q + 2) (actD q f) := fun i hi => by
  rw [coeff_actD, ite_eq_right (by omega)]

lemma Lo_act {p : ℕ} {f : ℝ[X]} (hf : Lo p f) : ∀ w, Lo (p + w.deg) (act p f w)
  | one => hf
  | c _ => Lo_tr _ _
  | d _ => Lo_actD _ _

/-- The linear map `γ` on words: the word acting on `1`. -/
noncomputable def gam (w : W) : ℝ[X] := act 0 1 w

lemma Lo_one : Lo 0 (1 : ℝ[X]) := fun i hi => by
  rw [coeff_one, ite_eq_right (by omega)]

lemma Lo_gam (w : W) : Lo w.deg (gam w) := by
  simpa [gam] using Lo_act Lo_one w

@[simp] lemma gam_one : gam one = 1 := rfl
lemma gam_c' (w : W) : gam (c w) = actC w.deg (gam w) := by simp [gam, act_c]
lemma gam_d (w : W) : gam (d w) = actD w.deg (gam w) := by simp [gam, act_d]

/-- `γ` of a word, reflected. -/
noncomputable def hgam (w : W) : ℝ[X] := hat w.deg (gam w)

lemma Hi_hgam (w : W) : Hi (w.deg + 1) (hgam w) := Hi_hat (Lo_gam w)

/-- Equation (1.3), first part. -/
lemma gam_c (w : W) : gam (c w) = (1 - X) * gam w + gam (d w) := by
  rw [gam_c', gam_d, actC_eq (Lo_gam w)]

lemma reflect_actD (q : ℕ) (f : ℝ[X]) : reflect (q + 2) (actD q f) = actD q f := by
  rw [actD_apply]
  split_ifs with h
  · obtain ⟨k, rfl⟩ := h
    rw [reflect_C_mul_X_pow, revAt_le (by omega)]
    congr 2; omega
  · exact reflect_zero

/-- Equation (1.3), third part. -/
lemma hgam_d (w : W) : hgam (d w) = X * gam (d w) := by
  rw [hgam, gam_d, hat, actD_apply, deg_d]
  split_ifs with h
  · obtain ⟨k, hk⟩ := h
    rw [reflect_C_mul_X_pow, revAt_le (by omega), ← mul_assoc, mul_comm X (C _), mul_assoc,
      ← pow_succ']
    congr 2; omega
  · rw [reflect_zero, mul_zero]

/-- Equation (1.3), second part. -/
lemma hgam_c (w : W) : hgam (c w) = gam (d w) - (1 - X) * hgam w := by
  have h1 : reflect (w.deg + 2) ((1 - X) * gam w) = -(1 - X) * hgam w := by
    have := reflect_mul (1 - X : ℝ[X]) (gam w) (F := 1) (G := w.deg + 1)
      (by compute_degree) ((Lo_gam w).natDegree.trans (Nat.le_succ _))
    rw [show w.deg + 2 = 1 + (w.deg + 1) by ring, this, hgam, hat]
    congr 1
    rw [reflect_sub, reflect_one_X, reflect_one]; ring
  rw [hgam, hat, gam_c, deg_c, reflect_add, h1, gam_d, reflect_actD]; ring

/-! ### The coproduct -/

variable {N : Type*} [AddCommGroup N] [Module ℝ N]

/-- The coproduct, evaluated: for `Δ w = ∑ w₁ ⊗ w₂` this is `∑ B w₁ w₂`.  It is given by
`Δ c = 2 (1 ⊗ 1)`, `Δ d = c ⊗ 1 + 1 ⊗ c` and the Leibniz rule. -/
def cop (B : W → W → N) : W → N
  | one => 0
  | c u => (2 : ℝ) • B u one + cop (fun x y => B x (c y)) u
  | d u => B (c u) one + B u (c one) + cop (fun x y => B x (d y)) u

@[simp] lemma cop_one (B : W → W → N) : cop B one = 0 := rfl
lemma cop_c (B : W → W → N) (u : W) :
    cop B (c u) = (2 : ℝ) • B u one + cop (fun x y => B x (c y)) u := rfl
lemma cop_d (B : W → W → N) (u : W) :
    cop B (d u) = B (c u) one + B u (c one) + cop (fun x y => B x (d y)) u := rfl

lemma cop_congr {B B' : W → W → N} (w : W)
    (h : ∀ x y, x.deg + y.deg + 1 = w.deg → B x y = B' x y) : cop B w = cop B' w := by
  induction w generalizing B B' with
  | one => rfl
  | c u ih =>
    rw [cop_c, cop_c, h u one (by simp), ih]
    intro x y hxy
    exact h _ _ (by simp; omega)
  | d u ih =>
    rw [cop_d, cop_d, h (c u) one (by simp), h u (c one) (by simp), ih]
    intro x y hxy
    exact h _ _ (by simp; omega)

lemma cop_add (B B' : W → W → N) (w : W) :
    cop (fun x y => B x y + B' x y) w = cop B w + cop B' w := by
  induction w generalizing B B' with
  | one => simp
  | c u ih => simp only [cop_c, ih, smul_add]; abel
  | d u ih => simp only [cop_d, ih]; abel

lemma cop_map {N' : Type*} [AddCommGroup N'] [Module ℝ N'] (L : N →ₗ[ℝ] N')
    (B : W → W → N) (w : W) : cop (fun x y => L (B x y)) w = L (cop B w) := by
  induction w generalizing B with
  | one => simp
  | c u ih => simp only [cop_c, ih, map_add, map_smul]
  | d u ih => simp only [cop_d, ih, map_add]

lemma cop_zero (w : W) : cop (fun _ _ => (0 : N)) w = 0 := by
  induction w with
  | one => rfl
  | c u ih => simp [cop_c, ih]
  | d u ih => simp [cop_d, ih]

/-! ### The pyramid operation -/

/-- The pyramid operation, evaluated: for `Pyr w = w c + G w` with the derivation `G c = d`,
`G d = c d` this is the sum of `B` over the words of `Pyr w`. -/
def pyr (B : W → N) : W → N
  | one => B (c one)
  | c u => pyr (fun v => B (c v)) u + B (d u)
  | d u => pyr (fun v => B (d v)) u + B (c (d u))

@[simp] lemma pyr_one (B : W → N) : pyr B one = B (c one) := rfl
lemma pyr_c (B : W → N) (u : W) : pyr B (c u) = pyr (fun v => B (c v)) u + B (d u) := rfl
lemma pyr_d (B : W → N) (u : W) : pyr B (d u) = pyr (fun v => B (d v)) u + B (c (d u)) := rfl

lemma pyr_congr {B B' : W → N} (w : W) (h : ∀ x, x.deg = w.deg + 1 → B x = B' x) :
    pyr B w = pyr B' w := by
  induction w generalizing B B' with
  | one => exact h _ rfl
  | c u ih =>
    rw [pyr_c, pyr_c, h (d u) (by simp), ih]
    exact fun x hx => h _ (by simp [hx])
  | d u ih =>
    rw [pyr_d, pyr_d, h (c (d u)) (by simp), ih]
    exact fun x hx => h _ (by simp [hx])

lemma pyr_add (B B' : W → N) (w : W) : pyr (fun x => B x + B' x) w = pyr B w + pyr B' w := by
  induction w generalizing B B' with
  | one => rfl
  | c u ih => simp only [pyr_c, ih]; abel
  | d u ih => simp only [pyr_d, ih]; abel

lemma pyr_map {N' : Type*} [AddCommGroup N'] [Module ℝ N'] (L : N →ₗ[ℝ] N')
    (B : W → N) (w : W) : pyr (fun x => L (B x)) w = L (pyr B w) := by
  induction w generalizing B with
  | one => rfl
  | c u ih => simp only [pyr_c, ih, map_add]
  | d u ih => simp only [pyr_d, ih, map_add]

end AugmentedChowSimplexMinimum
