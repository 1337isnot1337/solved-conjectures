import Conjectures.AugmentedChowSimplexMinimum.Identities
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Module

/-!
# The `cd`-index of an Eulerian poset

The `cd`-index of the intervals of a finite Eulerian poset, by Stanley's recursion.  The file
proves the coproduct formula and the pyramid formula of Ehrenborg and Readdy, the behaviour under
duality, and the relation with the toric `g`-polynomial (Lemma 1 of the written proof).
-/

namespace AugmentedChowSimplexMinimum

open Polynomial W Finset

set_option linter.unusedSectionVars false

/-! ### The algebra of `cd`-polynomials -/

namespace W

/-- Concatenation of words. -/
def append (u : W) : W → W
  | one => u
  | c v => c (append u v)
  | d v => d (append u v)

instance : Monoid W where
  mul := append
  one := one
  mul_one _ := rfl
  one_mul u := by
    change append one u = u
    induction u with
    | one => rfl
    | c u ih => exact congrArg c ih
    | d u ih => exact congrArg d ih
  mul_assoc u v w := by
    change append (append u v) w = append u (append v w)
    induction w with
    | one => rfl
    | c w ih => exact congrArg c ih
    | d w ih => exact congrArg d ih

@[simp] lemma mul_one' (u : W) : u * one = u := rfl
@[simp] lemma one_mul' (u : W) : one * u = u := one_mul u
@[simp] lemma mul_c (u v : W) : u * c v = c (u * v) := rfl
@[simp] lemma mul_d (u v : W) : u * d v = d (u * v) := rfl

@[simp] lemma deg_mul (u v : W) : deg (u * v) = deg u + deg v := by
  induction v with
  | one => rfl
  | c v ih => simp [ih, add_assoc]
  | d v ih => simp [ih, add_assoc]

/-- The reversed word. -/
def rev : W → W
  | one => one
  | c w => c one * rev w
  | d w => d one * rev w

@[simp] lemma rev_mul (u v : W) : rev (u * v) = rev v * rev u := by
  induction v with
  | one => simp [rev]
  | c v ih => simp only [mul_c, rev, ih, mul_assoc]
  | d v ih => simp only [mul_d, rev, ih, mul_assoc]

@[simp] lemma rev_rev (u : W) : rev (rev u) = u := by
  induction u with
  | one => rfl
  | c v ih => simp [rev, ih]
  | d v ih => simp [rev, ih]

@[simp] lemma deg_rev (u : W) : deg (rev u) = deg u := by
  induction u with
  | one => rfl
  | c v ih => simp [rev, ih, add_comm]
  | d v ih => simp [rev, ih, add_comm]

end W

/-- Real polynomials in the noncommuting variables `c` and `d`. -/
abbrev CD := MonoidAlgebra ℝ W

/-- A word as a `cd`-polynomial. -/
noncomputable def mon (w : W) : CD := MonoidAlgebra.single w 1

lemma mon_mul (u v : W) : mon u * mon v = mon (u * v) := by
  simp [mon, MonoidAlgebra.single_mul_single]

lemma mon_one : mon one = 1 := rfl

section ev

variable {N : Type*} [AddCommGroup N] [Module ℝ N]

/-- The linear extension of a function on words. -/
noncomputable def ev (B : W → N) : CD →ₗ[ℝ] N where
  toFun φ := φ.coeff.sum fun w a => a • B w
  map_add' φ ψ := by
    rw [MonoidAlgebra.coeff_add]
    exact Finsupp.sum_add_index' (by simp) fun w a b => add_smul a b _
  map_smul' a φ := by
    rw [MonoidAlgebra.coeff_smul, Finsupp.sum_smul_index (by simp), RingHom.id_apply, Finsupp.smul_sum]
    exact Finsupp.sum_congr fun w _ => mul_smul _ _ _

lemma ev_apply (B : W → N) (φ : CD) : ev B φ = φ.coeff.sum fun w a => a • B w := rfl

@[simp] lemma ev_mon (B : W → N) (w : W) : ev B (mon w) = B w := by
  simp [ev_apply, mon]

@[simp] lemma ev_one (B : W → N) : ev B 1 = B one := ev_mon B one

lemma CD.induction {P : CD → Prop} (φ : CD) (h1 : ∀ w, P (mon w))
    (h2 : ∀ φ ψ, P φ → P ψ → P (φ + ψ)) (h3 : ∀ (a : ℝ) φ, P φ → P (a • φ)) : P φ := by
  refine MonoidAlgebra.induction_linear φ ?_ h2 fun w a => ?_
  · simpa using h3 0 _ (h1 one)
  · have : MonoidAlgebra.single w a = a • mon w := by simp [mon]
    rw [this]; exact h3 _ _ (h1 w)

lemma ev_ext {L L' : CD →ₗ[ℝ] N} (h : ∀ w, L (mon w) = L' (mon w)) : L = L' := by
  refine LinearMap.ext fun φ => ?_
  refine CD.induction (P := fun φ => L φ = L' φ) φ h ?_ ?_
  · intro φ ψ h1 h2; rw [map_add, map_add, h1, h2]
  · intro a φ h1; rw [map_smul, map_smul, h1]

lemma ev_map {N' : Type*} [AddCommGroup N'] [Module ℝ N'] (L : N →ₗ[ℝ] N') (B : W → N) (φ : CD) :
    L (ev B φ) = ev (fun w => L (B w)) φ := by
  have : L.comp (ev B) = ev (fun w => L (B w)) := ev_ext fun w => by simp
  exact congrArg (fun M => M φ) this

lemma ev_add_fun (B B' : W → N) (φ : CD) : ev (fun w => B w + B' w) φ = ev B φ + ev B' φ := by
  have : ev (fun w => B w + B' w) = ev B + ev B' := ev_ext fun w => by simp
  rw [this]; rfl

lemma ev_smul_fun (a : ℝ) (B : W → N) (φ : CD) : ev (fun w => a • B w) φ = a • ev B φ := by
  have : ev (fun w => a • B w) = a • ev B := ev_ext fun w => by simp
  rw [this]; rfl

lemma ev_zero_fun (φ : CD) : ev (fun _ => (0 : N)) φ = 0 := by
  have : ev (fun _ => (0 : N)) = 0 := ev_ext fun w => by simp
  rw [this]; rfl

lemma ev_sum_fun {ι : Type*} (s : Finset ι) (B : ι → W → N) (φ : CD) :
    ev (fun w => ∑ i ∈ s, B i w) φ = ∑ i ∈ s, ev (B i) φ := by
  have : ev (fun w => ∑ i ∈ s, B i w) = ∑ i ∈ s, ev (B i) := ev_ext fun w => by simp
  rw [this]; simp

lemma ev_mul (B : W → N) (φ ψ : CD) :
    ev B (φ * ψ) = ev (fun u => ev (fun v => B (u * v)) ψ) φ := by
  refine CD.induction (P := fun φ => ev B (φ * ψ) = ev (fun u => ev (fun v => B (u * v)) ψ) φ) φ
    (fun u => ?_) ?_ ?_
  · rw [ev_mon]
    refine CD.induction (P := fun ψ => ev B (mon u * ψ) = ev (fun v => B (u * v)) ψ) ψ
      (fun v => ?_) ?_ ?_
    · rw [mon_mul, ev_mon, ev_mon]
    · intro φ ψ h1 h2; rw [mul_add, map_add, map_add, h1, h2]
    · intro a φ h1; rw [mul_smul_comm, map_smul, map_smul, h1]
  · intro φ ψ h1 h2; rw [add_mul, map_add, map_add, h1, h2]
  · intro a φ h1; rw [smul_mul_assoc, map_smul, map_smul, h1]

lemma ev_mon_eq (φ : CD) : ev mon φ = φ := by
  have : ev mon = LinearMap.id := ev_ext fun w => by simp
  rw [this]; rfl

/-- The Leibniz rule for the coproduct. -/
lemma cop_mul (B : W → W → N) (u v : W) :
    cop B (u * v) = cop (fun x y => B x (y * v)) u + cop (fun x y => B (u * x) y) v := by
  induction v generalizing B with
  | one => simp
  | c v ih => simp only [mul_c, cop_c, ih]; abel
  | d v ih => simp only [mul_d, cop_d, ih, mul_c]; abel

lemma cop_ev {N' : Type*} [AddCommGroup N'] [Module ℝ N'] (B : W → W → W → N') (w : W) (κ : CD) :
    cop (fun x y => ev (B x y) κ) w = ev (fun v => cop (fun x y => B x y v) w) κ := by
  refine CD.induction (P := fun κ => cop (fun x y => ev (B x y) κ) w =
    ev (fun v => cop (fun x y => B x y v) w) κ) κ (fun v => by simp only [ev_mon]) ?_ ?_
  · intro φ ψ h1 h2; simp only [map_add, cop_add, h1, h2]
  · intro a φ h1
    simp only [map_smul, ← h1]
    exact cop_map (a • (LinearMap.id : N' →ₗ[ℝ] N')) (fun x y => ev (B x y) φ) w

lemma ev_cop_mul (B : W → W → N) (φ κ : CD) : ev (cop B) (φ * κ) =
    ev (cop fun x y => ev (fun v => B x (y * v)) κ) φ +
      ev (fun u => ev (cop fun x y => B (u * x) y) κ) φ := by
  rw [ev_mul]
  simp only [cop_mul, ev_add_fun]
  congr 1
  exact congrArg (fun F => ev F φ) (funext fun u => (cop_ev (fun x y v => B x (y * v)) u κ).symm)

end ev

/-! ### The polynomials in Stanley's recursion -/

/-- The letters. -/
noncomputable def lc : CD := mon (c one)
/-- The letter `d` as a `cd`-polynomial. -/
noncomputable def ld : CD := mon (d one)

/-- `c ^ 2 - 2 d`, which is `(a - b) ^ 2`. -/
noncomputable def qq : CD := lc * lc - (2 : ℝ) • ld

/-- `(c ^ 2 - 2 d) ^ (n / 2)` for even `n` and `0` for odd `n`. -/
noncomputable def ee (n : ℕ) : CD := if Even n then qq ^ (n / 2) else 0

/-- `- (c ^ 2 - 2 d) ^ (m / 2)` for even `m` and `c (c ^ 2 - 2 d) ^ ((m - 1) / 2)` for odd `m`. -/
noncomputable def kap (m : ℕ) : CD := if Even m then -qq ^ (m / 2) else lc * qq ^ (m / 2)

/-- The reverse of `kap`. -/
noncomputable def kapL (m : ℕ) : CD := if Even m then -qq ^ (m / 2) else qq ^ (m / 2) * lc

lemma ee_even (k : ℕ) : ee (2 * k) = qq ^ k := by simp [ee]
lemma ee_odd (k : ℕ) : ee (2 * k + 1) = 0 := by simp [ee]
lemma kap_even (k : ℕ) : kap (2 * k) = -qq ^ k := by simp [kap]
lemma kap_odd (k : ℕ) : kap (2 * k + 1) = lc * qq ^ k := by
  rw [kap, ite_eq_right (by simp), show (2 * k + 1) / 2 = k by omega]
lemma kapL_even (k : ℕ) : kapL (2 * k) = -qq ^ k := by simp [kapL]
lemma kapL_odd (k : ℕ) : kapL (2 * k + 1) = qq ^ k * lc := by
  rw [kapL, ite_eq_right (by simp), show (2 * k + 1) / 2 = k by omega]

/-! ### Eulerian posets and the recursion -/

variable {α : Type*} [PartialOrder α] [LocallyFiniteOrder α]

/-- The function `r` is a rank function on the poset (it is strictly monotone and increases by one
along covering relations) and every nontrivial interval has as many elements of even as of odd
rank. -/
structure IsEulerian (r : α → ℕ) : Prop where
  mono : StrictMono r
  cov : ∀ x y, x ⋖ y → r y = r x + 1
  alt : ∀ x y, x < y → ∑ z ∈ Icc x y, (-1 : ℝ) ^ r z = 0

/-- The `cd`-index of the interval `[x, z]`, by Stanley's recursion over the elements strictly
between. -/
noncomputable def cdx (r : α → ℕ) (x z : α) : CD :=
  ee (r z - r x - 1) + (1 / 2 : ℝ) • ∑ y ∈ (Ioo x z).attach, cdx r x y.1 * kap (r z - r y.1)
termination_by #(Ioo x z)
decreasing_by
  have hy := mem_Ioo.1 y.2
  refine card_lt_card ⟨fun w hw => ?_, fun h => ?_⟩
  · have := mem_Ioo.1 hw; exact mem_Ioo.2 ⟨this.1, this.2.trans hy.2⟩
  · exact lt_irrefl _ (mem_Ioo.1 (h y.2)).2

lemma cdx_eq (r : α → ℕ) (x z : α) : cdx r x z =
    ee (r z - r x - 1) + (1 / 2 : ℝ) • ∑ y ∈ Ioo x z, cdx r x y * kap (r z - r y) := by
  rw [cdx, sum_attach (Ioo x z) fun y => cdx r x y * kap (r z - r y)]

/-- Induction on the right end of an interval. -/
lemma Ioo_right_induction {P : α → α → Prop}
    (h : ∀ x z, (∀ y ∈ Ioo x z, P x y) → P x z) (x z : α) : P x z := by
  induction hn : #(Ioo x z) using Nat.strong_induction_on generalizing z with
  | _ n ih =>
    subst hn
    refine h x z fun y hy => ih _ ?_ y rfl
    have hy' := mem_Ioo.1 hy
    refine card_lt_card ⟨fun w hw => ?_, fun h => ?_⟩
    · have := mem_Ioo.1 hw; exact mem_Ioo.2 ⟨this.1, this.2.trans hy'.2⟩
    · exact lt_irrefl _ (mem_Ioo.1 (h hy)).2

/-- Induction on the left end of an interval. -/
lemma Ioo_left_induction {P : α → α → Prop}
    (h : ∀ x z, (∀ y ∈ Ioo x z, P y z) → P x z) (x z : α) : P x z := by
  induction hn : #(Ioo x z) using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    subst hn
    refine h x z fun y hy => ih _ ?_ y rfl
    have hy' := mem_Ioo.1 hy
    refine card_lt_card ⟨fun w hw => ?_, fun h => ?_⟩
    · have := mem_Ioo.1 hw; exact mem_Ioo.2 ⟨hy'.1.trans this.1, this.2⟩
    · exact lt_irrefl _ (mem_Ioo.1 (h hy)).1

lemma sum_Ioo_comm {N : Type*} [AddCommMonoid N] (x z : α) (F : α → α → N) :
    ∑ y ∈ Ioo x z, ∑ w ∈ Ioo x y, F w y = ∑ w ∈ Ioo x z, ∑ y ∈ Ioo w z, F w y := by
  refine sum_comm' fun y w => ?_
  simp only [mem_Ioo]
  exact ⟨fun h => ⟨⟨h.2.2, h.1.2⟩, h.2.1, h.2.2.trans h.1.2⟩,
    fun h => ⟨⟨h.2.1.trans h.1.1, h.1.2⟩, h.2.1, h.1.1⟩⟩

lemma sum_Ioc_eq {N : Type*} [AddCommMonoid N] {x z : α} (h : x < z) (F : α → N) :
    ∑ y ∈ Ioc x z, F y = F z + ∑ y ∈ Ioo x z, F y := by
  classical
  rw [← Ioo_insert_right h, sum_insert (by simp)]

lemma sum_Ico_eq {N : Type*} [AddCommMonoid N] {x z : α} (h : x < z) (F : α → N) :
    ∑ y ∈ Ico x z, F y = F x + ∑ y ∈ Ioo x z, F y := by
  classical
  rw [← Ioo_insert_left h, sum_insert (by simp)]

lemma sum_Icc_eq {N : Type*} [AddCommMonoid N] {x z : α} (h : x < z) (F : α → N) :
    ∑ y ∈ Icc x z, F y = F x + F z + ∑ y ∈ Ioo x z, F y := by
  classical
  rw [← Ioc_insert_left h.le, sum_insert (by simp), sum_Ioc_eq h, add_assoc]

namespace IsEulerian

variable {r : α → ℕ} (hr : IsEulerian r)
include hr

lemma alt_Ioo {x z : α} (h : x < z) :
    ∑ y ∈ Ioo x z, (-1 : ℝ) ^ (r y - r x) = -1 - (-1) ^ (r z - r x) := by
  have h1 := hr.alt x z h
  have key : ∀ y, x ≤ y → (-1 : ℝ) ^ r y = (-1) ^ r x * (-1) ^ (r y - r x) := fun y hy => by
    rw [← pow_add, Nat.add_sub_cancel' (hr.mono.monotone hy)]
  rw [sum_congr rfl fun y hy => key y (mem_Icc.1 hy).1, ← mul_sum, mul_eq_zero] at h1
  have h2 := h1.resolve_left (pow_ne_zero _ (by norm_num))
  rw [sum_Icc_eq h, Nat.sub_self, pow_zero] at h2
  linarith

end IsEulerian

/-- The `cd`-index of an interval of rank `n + 1` is homogeneous of degree `n`: functions that
agree on words of degree `n` have the same value. -/
lemma ev_cdx_congr {N : Type*} [AddCommGroup N] [Module ℝ N] {r : α → ℕ} (hr : StrictMono r)
    (x z : α) (hxz : x < z) (B B' : W → N)
    (h : ∀ w, w.deg + r x + 1 = r z → B w = B' w) : ev B (cdx r x z) = ev B' (cdx r x z) := by
  have hq : ∀ (k : ℕ) (B B' : W → N), (∀ w, w.deg = 2 * k → B w = B' w) →
      ev B (qq ^ k) = ev B' (qq ^ k) := by
    intro k
    induction k with
    | zero => intro B B' h; simpa using h one rfl
    | succ k ih =>
      intro B B' h
      rw [pow_succ, ev_mul, ev_mul]
      refine ih _ _ fun w hw => ?_
      simp only [qq, lc, ld, mon_mul, map_sub, map_smul, ev_mon]
      rw [h _ (by simp [hw]; omega), h _ (by simp [hw]; omega)]
  have hk : ∀ (m : ℕ) (B B' : W → N), (∀ w, w.deg = m → B w = B' w) →
      ev B (kap m) = ev B' (kap m) := by
    intro m B B' h
    rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
    · rw [kap_even, map_neg, map_neg, hq k _ _ h]
    · rw [kap_odd, ev_mul, ev_mul, lc, ev_mon, ev_mon]
      exact hq k _ _ fun w hw => h _ (by simp [hw]; omega)
  revert hxz B B' h
  refine Ioo_right_induction (P := fun x z => x < z → ∀ B B' : W → N,
    (∀ w, w.deg + r x + 1 = r z → B w = B' w) → ev B (cdx r x z) = ev B' (cdx r x z)) ?_ x z
  intro x z ih hxz B B' h
  have h0 := hr hxz
  rw [cdx_eq, map_add, map_add, map_smul, map_smul, map_sum, map_sum]
  congr 1
  · rw [ee]
    split_ifs with h1
    · exact hq _ _ _ fun w hw => h w (by obtain ⟨k, hk⟩ := h1; omega)
    · simp
  · congr 1
    refine sum_congr rfl fun y hy => ?_
    obtain ⟨h1, h2⟩ := mem_Ioo.1 hy
    have h3 := hr h1
    have h4 := hr h2
    rw [ev_mul, ev_mul]
    refine ih y hy h1 _ _ fun w hw => hk _ _ _ fun v hv => h _ ?_
    rw [deg_mul]; omega

/-! ### Stanley's recursion from the left, and the Euler relation -/

lemma neg_one_pow_even (k : ℕ) : (-1 : ℝ) ^ (2 * k) = 1 := by simp
lemma neg_one_pow_odd (k : ℕ) : (-1 : ℝ) ^ (2 * k + 1) = -1 := by simp [pow_succ]

lemma ee_kap (i j : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j) :
    ee (i - 1) * kap j - kapL i * ee (j - 1) =
      ((if Even (i + j) then 0 else (-1) ^ i) : ℝ) • qq ^ ((i + j - 1) / 2) := by
  rcases Nat.even_or_odd' i with ⟨a, rfl | rfl⟩ <;> rcases Nat.even_or_odd' j with ⟨b, rfl | rfl⟩
  · obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    rw [show 2 * (a + 1) - 1 = 2 * a + 1 by omega, show 2 * (b + 1) - 1 = 2 * b + 1 by omega,
      ee_odd, ee_odd, ite_eq_left ⟨a + 1 + (b + 1), by ring⟩]
    simp
  · obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    rw [show 2 * (a + 1) - 1 = 2 * a + 1 by omega, Nat.add_sub_cancel, ee_odd, ee_even, kapL_even,
      ite_eq_right (by simp [parity_simps]), neg_one_pow_even, show (2 * (a + 1) + (2 * b + 1) - 1) / 2 = a + 1 + b by omega,
      pow_add]
    simp [pow_succ, mul_assoc, pow_add]
  · obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    rw [show 2 * (b + 1) - 1 = 2 * b + 1 by omega, Nat.add_sub_cancel, ee_odd, ee_even, kap_even,
      ite_eq_right (by simp [parity_simps]), neg_one_pow_odd, show (2 * a + 1 + 2 * (b + 1) - 1) / 2 = a + (b + 1) by omega,
      pow_add]
    simp [pow_succ, pow_add]
  · rw [Nat.add_sub_cancel, Nat.add_sub_cancel, ee_even, ee_even, kap_odd, kapL_odd,
      ite_eq_left ⟨a + b + 1, by ring⟩, mul_assoc]
    simp

lemma ee_kap' (i j : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j) :
    ee (i - 1) * kap (j + 1) - kapL i * ee j =
      ((if Even (i + j) then (-1) ^ i else 0) : ℝ) • qq ^ ((i + j) / 2) := by
  rcases Nat.even_or_odd' i with ⟨a, rfl | rfl⟩ <;> rcases Nat.even_or_odd' j with ⟨b, rfl | rfl⟩
  · obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    rw [show 2 * (a + 1) - 1 = 2 * a + 1 by omega, ee_odd, ee_even, kapL_even,
      ite_eq_left ⟨a + 1 + b, by ring⟩, neg_one_pow_even,
      show (2 * (a + 1) + 2 * b) / 2 = a + 1 + b by omega, pow_add]
    simp [pow_succ, mul_assoc, pow_add]
  · obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    rw [show 2 * (a + 1) - 1 = 2 * a + 1 by omega, ee_odd, ee_odd,
      ite_eq_right (by simp [parity_simps])]
    simp
  · rw [Nat.add_sub_cancel, ee_even, ee_even, kap_odd, kapL_odd,
      ite_eq_right (by simp [parity_simps]), mul_assoc]
    simp
  · rw [Nat.add_sub_cancel, ee_even, ee_odd, show 2 * b + 1 + 1 = 2 * (b + 1) by ring, kap_even,
      ite_eq_left ⟨a + b + 1, by ring⟩, neg_one_pow_odd,
      show (2 * a + 1 + (2 * b + 1)) / 2 = a + (b + 1) by omega, pow_add]
    simp [pow_succ, pow_add]

namespace IsEulerian

variable {r : α → ℕ} (hr : IsEulerian r)
include hr

lemma sub_add {x y z : α} (h1 : x < y) (h2 : y < z) :
    r y - r x + (r z - r y) = r z - r x ∧ 1 ≤ r y - r x ∧ 1 ≤ r z - r y := by
  have := hr.mono h1; have := hr.mono h2; omega

lemma cdx_left (x z : α) (hxz : x < z) : cdx r x z =
    ee (r z - r x - 1) + (1 / 2 : ℝ) • ∑ y ∈ Ioo x z, kapL (r y - r x) * cdx r y z := by
  revert hxz
  refine Ioo_right_induction (P := fun x z => x < z → cdx r x z =
    ee (r z - r x - 1) + (1 / 2 : ℝ) • ∑ y ∈ Ioo x z, kapL (r y - r x) * cdx r y z) ?_ x z
  intro x z ih hxz
  have h1 : ∑ y ∈ Ioo x z, cdx r x y * kap (r z - r y) =
      ∑ y ∈ Ioo x z, ee (r y - r x - 1) * kap (r z - r y) +
      (1 / 2 : ℝ) • ∑ w ∈ Ioo x z, ∑ y ∈ Ioo w z,
        kapL (r w - r x) * cdx r w y * kap (r z - r y) := by
    rw [← sum_Ioo_comm x z (fun w y => kapL (r w - r x) * cdx r w y * kap (r z - r y)), smul_sum,
      ← sum_add_distrib]
    refine sum_congr rfl fun y hy => ?_
    rw [ih y hy (mem_Ioo.1 hy).1, add_mul, smul_mul_assoc, sum_mul]
  have h2 : ∑ w ∈ Ioo x z, kapL (r w - r x) * cdx r w z =
      ∑ y ∈ Ioo x z, kapL (r y - r x) * ee (r z - r y - 1) +
      (1 / 2 : ℝ) • ∑ w ∈ Ioo x z, ∑ y ∈ Ioo w z,
        kapL (r w - r x) * cdx r w y * kap (r z - r y) := by
    rw [smul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun w hw => ?_
    rw [cdx_eq r w z, mul_add, mul_smul_comm, mul_sum]
    simp only [mul_assoc]
  have h3 : ∑ y ∈ Ioo x z, ee (r y - r x - 1) * kap (r z - r y) =
      ∑ y ∈ Ioo x z, kapL (r y - r x) * ee (r z - r y - 1) := by
    rw [← sub_eq_zero, ← sum_sub_distrib]
    have h4 : ∀ y ∈ Ioo x z, ee (r y - r x - 1) * kap (r z - r y) -
        kapL (r y - r x) * ee (r z - r y - 1) =
        ((if Even (r z - r x) then 0 else (-1) ^ (r y - r x)) : ℝ) • qq ^ ((r z - r x - 1) / 2) := by
      intro y hy
      obtain ⟨e1, e2, e3⟩ := hr.sub_add (mem_Ioo.1 hy).1 (mem_Ioo.1 hy).2
      rw [ee_kap _ _ e2 e3, e1]
    rw [sum_congr rfl h4, ← sum_smul]
    split_ifs with h
    · simp
    · rw [hr.alt_Ioo hxz, (Nat.not_even_iff_odd.1 h).neg_one_pow]; simp
  rw [cdx_eq, h1, h2, h3]

/-- The Euler relation in terms of the `cd`-indices of lower intervals. -/
lemma euler_cdx (x z : α) (hxz : x < z) :
    ∑ y ∈ Ioo x z, cdx r x y * kap (r z - r y + 1) = -(2 : ℝ) • ee (r z - r x) := by
  revert hxz
  refine Ioo_left_induction (P := fun x z => x < z →
    ∑ y ∈ Ioo x z, cdx r x y * kap (r z - r y + 1) = -(2 : ℝ) • ee (r z - r x)) ?_ x z
  intro x z ih hxz
  have h1 : ∑ y ∈ Ioo x z, cdx r x y * kap (r z - r y + 1) =
      ∑ y ∈ Ioo x z, ee (r y - r x - 1) * kap (r z - r y + 1) +
      (1 / 2 : ℝ) • ∑ w ∈ Ioo x z, ∑ y ∈ Ioo w z,
        kapL (r w - r x) * (cdx r w y * kap (r z - r y + 1)) := by
    rw [← sum_Ioo_comm x z (fun w y => kapL (r w - r x) * (cdx r w y * kap (r z - r y + 1))),
      smul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun y hy => ?_
    rw [hr.cdx_left x y (mem_Ioo.1 hy).1, add_mul, smul_mul_assoc, sum_mul]
    simp only [mul_assoc]
  have h2 : ∑ w ∈ Ioo x z, ∑ y ∈ Ioo w z, kapL (r w - r x) * (cdx r w y * kap (r z - r y + 1)) =
      -(2 : ℝ) • ∑ w ∈ Ioo x z, kapL (r w - r x) * ee (r z - r w) := by
    rw [smul_sum]
    refine sum_congr rfl fun w hw => ?_
    rw [← mul_sum, ih w hw (mem_Ioo.1 hw).2, mul_smul_comm]
  have h4 : ∀ y ∈ Ioo x z, ee (r y - r x - 1) * kap (r z - r y + 1) -
      kapL (r y - r x) * ee (r z - r y) =
      ((if Even (r z - r x) then (-1) ^ (r y - r x) else 0) : ℝ) • qq ^ ((r z - r x) / 2) := by
    intro y hy
    obtain ⟨e1, e2, e3⟩ := hr.sub_add (mem_Ioo.1 hy).1 (mem_Ioo.1 hy).2
    rw [ee_kap' _ _ e2 e3, e1]
  have h5 : ∑ y ∈ Ioo x z, cdx r x y * kap (r z - r y + 1) =
      ∑ y ∈ Ioo x z, (ee (r y - r x - 1) * kap (r z - r y + 1) -
        kapL (r y - r x) * ee (r z - r y)) := by
    rw [h1, h2, sum_sub_distrib]; module
  rw [h5, sum_congr rfl h4, ← sum_smul, ee]
  split_ifs with h
  · rw [hr.alt_Ioo hxz, h.neg_one_pow]; norm_num
  · simp

/-! ### The coproduct formula -/

variable {N : Type*} [AddCommGroup N] [Module ℝ N]

omit hr [PartialOrder α] [LocallyFiniteOrder α] in
lemma ev_cop_qq_pow (k : ℕ) (B : W → W → N) : ev (cop B) (qq ^ k) = 0 := by
  induction k generalizing B with
  | zero => simp
  | succ k ih =>
    have h1 : ∀ B : W → W → N, ev (cop B) qq = 0 := fun B => by
      simp only [qq, lc, ld, mon_mul, map_sub, map_smul, ev_mon, mul_c, mul_one', cop_c, cop_d,
        cop_one, add_zero, smul_add]
      abel
    rw [pow_succ, ev_cop_mul, ih]
    simp only [h1, ev_zero_fun, add_zero]

omit hr [PartialOrder α] [LocallyFiniteOrder α] in
lemma ev_cop_ee (n : ℕ) (B : W → W → N) : ev (cop B) (ee n) = 0 := by
  rw [ee]; split_ifs
  · exact ev_cop_qq_pow _ _
  · simp

omit hr [PartialOrder α] [LocallyFiniteOrder α] in
lemma ev_cop_kap (m : ℕ) (hm : 1 ≤ m) (B : W → W → N) :
    ev (cop B) (kap m) = (2 : ℝ) • ev (B one) (ee (m - 1)) := by
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · obtain ⟨k, rfl⟩ : ∃ a', k = a' + 1 := ⟨k - 1, by omega⟩
    rw [kap_even, map_neg, ev_cop_qq_pow, show 2 * (k + 1) - 1 = 2 * k + 1 by omega, ee_odd]; simp
  · rw [kap_odd, Nat.add_sub_cancel, ee_even, ev_cop_mul, lc, ev_mon, ev_mon, ev_cop_qq_pow,
      cop_c, cop_one, add_zero, add_zero]
    simp

/-- The **coproduct formula** of Ehrenborg and Readdy: `Δ Φ[x, z] = ∑ Φ[x, y] ⊗ Φ[y, z]` over
`x < y < z`, evaluated on a function of two words. -/
theorem coproduct (x z : α) (B : W → W → N) :
    ∑ y ∈ Ioo x z, ev (fun u => ev (B u) (cdx r y z)) (cdx r x y) = ev (cop B) (cdx r x z) := by
  revert B
  refine Ioo_right_induction (P := fun x z => ∀ B : W → W → N,
    ∑ y ∈ Ioo x z, ev (fun u => ev (B u) (cdx r y z)) (cdx r x y) = ev (cop B) (cdx r x z)) ?_ x z
  intro x z ih B
  have h1 : ∀ y ∈ Ioo x z, ev (fun u => ev (B u) (cdx r y z)) (cdx r x y) =
      ev (fun u => ev (B u) (ee (r z - r y - 1))) (cdx r x y) +
      (1 / 2 : ℝ) • ∑ w ∈ Ioo y z, ev (fun u => ev (B u) (cdx r y w * kap (r z - r w))) (cdx r x y) := by
    intro y _
    rw [cdx_eq r y z]
    simp only [map_add, map_smul, map_sum, ev_add_fun, ev_smul_fun, ev_sum_fun]
  have h2 : ∀ w ∈ Ioo x z, ev (cop B) (cdx r x w * kap (r z - r w)) =
      ∑ y ∈ Ioo x w, ev (fun u => ev (B u) (cdx r y w * kap (r z - r w))) (cdx r x y) +
      (2 : ℝ) • ev (fun u => ev (B u) (ee (r z - r w - 1))) (cdx r x w) := by
    intro w hw
    rw [ev_cop_mul, ← ih w hw]
    simp only [ev_mul]
    congr 1
    simp only [ev_cop_kap _ (hr.sub_add (mem_Ioo.1 hw).1 (mem_Ioo.1 hw).2).2.2, ev_smul_fun, mul_one']
  rw [cdx_eq r x z, map_add, ev_cop_ee, zero_add, map_smul, map_sum, sum_congr rfl h1,
    sum_congr rfl h2, sum_add_distrib, sum_add_distrib, ← smul_sum, ← smul_sum,
    sum_Ioo_comm x z fun y w => ev (fun u => ev (B u) (cdx r y w * kap (r z - r w))) (cdx r x y)]
  module

/-- The coefficient of `c ^ n` in the `cd`-index is `1`. -/
theorem eps_cdx (x z : α) (hxz : x < z) : ev eps (cdx r x z) = 1 := by
  have hm : ∀ u v, eps (u * v) = eps u * eps v := fun u v => by
    induction v with
    | one => simp
    | c v ih => simpa using ih
    | d v ih => simp
  have hmul : ∀ φ ψ : CD, ev eps (φ * ψ) = ev eps φ * ev eps ψ := fun φ ψ => by
    rw [ev_mul]
    have : (fun u => ev (fun v => eps (u * v)) ψ) = fun u => ev eps ψ • eps u := by
      funext u
      have h := ev_smul_fun (eps u) eps ψ
      simp only [smul_eq_mul] at h ⊢
      simp only [hm, h, mul_comm]
    rw [this, ev_smul_fun, smul_eq_mul, mul_comm]
  have hq : ∀ k, ev eps (qq ^ k) = 1 := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, hmul, ih, one_mul]
      simp [qq, lc, ld, mon_mul]
  have hk : ∀ m, ev eps (kap m) = -(-1) ^ m := fun m => by
    rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
    · rw [kap_even, map_neg, hq, neg_one_pow_even]
    · rw [kap_odd, hmul, hq, neg_one_pow_odd]; simp [lc]
  revert hxz
  refine Ioo_right_induction (P := fun x z => x < z → ev eps (cdx r x z) = 1) ?_ x z
  intro x z ih hxz
  rw [cdx_eq, map_add, map_smul, map_sum]
  have h1 : ∀ y ∈ Ioo x z, ev eps (cdx r x y * kap (r z - r y)) =
      -(-1) ^ (r z - r x) * (-1) ^ (r y - r x) := by
    intro y hy
    obtain ⟨e1, -, -⟩ := hr.sub_add (mem_Ioo.1 hy).1 (mem_Ioo.1 hy).2
    rw [hmul, ih y hy (mem_Ioo.1 hy).1, hk, one_mul, ← e1, pow_add]
    have : ((-1 : ℝ) ^ (r y - r x)) * (-1) ^ (r y - r x) = 1 := by rw [← mul_pow]; simp
    linear_combination (-1 : ℝ) ^ (r z - r y) * this
  rw [sum_congr rfl h1, ← mul_sum, hr.alt_Ioo hxz]
  have h0 := hr.mono hxz
  rcases Nat.even_or_odd' (r z - r x) with ⟨k, hk | hk⟩
  · obtain ⟨k, rfl⟩ : ∃ a', k = a' + 1 := ⟨k - 1, by omega⟩
    rw [hk, neg_one_pow_even, show 2 * (k + 1) - 1 = 2 * k + 1 by omega, ee_odd]; norm_num
  · rw [hk, neg_one_pow_odd, Nat.add_sub_cancel, ee_even, hq]; norm_num

end IsEulerian

end AugmentedChowSimplexMinimum
