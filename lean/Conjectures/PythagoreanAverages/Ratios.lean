import Conjectures.PythagoreanAverages.Model
import Mathlib.Algebra.Order.Positive.Field
import Mathlib.Topology.Algebra.PontryaginDual
import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# Pythagorean averages: the group of positive rationals

Positive rationals with the discrete topology, factorization of ratios of positive integers
over ranges of primes, and elementary estimates for the scales `N^θ`.
-/

namespace PythagoreanAverages

open Finset

/-- The multiplicative group of positive rationals, with the discrete topology. -/
def PosRat : Type := {r : ℚ // 0 < r}

noncomputable instance : CommGroup PosRat := inferInstanceAs (CommGroup {r : ℚ // 0 < r})
instance : TopologicalSpace PosRat := ⊥
instance : DiscreteTopology PosRat := ⟨rfl⟩

/-- A positive rational as a group element. -/
def PosRat.mk (r : ℚ) (h : 0 < r) : PosRat := ⟨r, h⟩

/-- The positive rational given by a positive integer (and `1` at `0`). -/
noncomputable def pr (n : ℕ) : PosRat :=
  if h : 0 < n then PosRat.mk n (by exact_mod_cast h) else 1

/-- The underlying rational number. -/
def PosRat.val (r : PosRat) : ℚ := Subtype.val r

theorem PosRat.val_pos (r : PosRat) : 0 < r.val := r.2

theorem PosRat.ext {r s : PosRat} (h : r.val = s.val) : r = s := Subtype.ext h

theorem PosRat.val_mul (r s : PosRat) : (r * s).val = r.val * s.val := rfl

theorem PosRat.val_one : (1 : PosRat).val = 1 := rfl

theorem val_pr {n : ℕ} (h : 0 < n) : (pr n).val = n := by
  unfold pr; rw [dite_eq_left h]; rfl

theorem pr_one : pr 1 = 1 := PosRat.ext (by rw [val_pr one_pos, PosRat.val_one, Nat.cast_one])

theorem pr_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : pr (a * b) = pr a * pr b :=
  PosRat.ext (by rw [val_pr (Nat.mul_pos ha hb), PosRat.val_mul, val_pr ha, val_pr hb, Nat.cast_mul])

theorem pr_pow {a : ℕ} (ha : 0 < a) (k : ℕ) : pr (a ^ k) = pr a ^ k := by
  induction k with
  | zero => simp [pr_one]
  | succ k ih => rw [pow_succ, pr_mul (pow_pos ha k) ha, ih, pow_succ]

theorem pr_prod {ι : Type*} (T : Finset ι) (f : ι → ℕ) (h : ∀ i ∈ T, 0 < f i) :
    pr (∏ i ∈ T, f i) = ∏ i ∈ T, pr (f i) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [pr_one]
  | insert i T hi ih =>
    have h' : ∀ j ∈ T, 0 < f j := fun j hj => h j (mem_insert_of_mem hj)
    rw [prod_insert hi, prod_insert hi, pr_mul (h i (mem_insert_self _ _)) (prod_pos h'), ih h']

/-- The ratio of the first and the third form at a point. -/
noncomputable def ratA (q : Fin 3 → Quad) (x : ℕ × ℕ) : PosRat :=
  pr ((q 0).val x.1 x.2) / pr ((q 2).val x.1 x.2)

/-- The ratio of the second and the third form at a point. -/
noncomputable def ratB (q : Fin 3 → Quad) (x : ℕ × ℕ) : PosRat :=
  pr ((q 1).val x.1 x.2) / pr ((q 2).val x.1 x.2)

/-- The part of `a / b` composed of the primes in `T`. -/
noncomputable def ratPart (a b : ℕ) (T : Finset ℕ) : PosRat :=
  ∏ p ∈ T, pr p ^ ((a.factorization p : ℤ) - b.factorization p)

theorem pr_eq_prod {a X : ℕ} (ha : 0 < a) (haX : a ≤ X) :
    pr a = ∏ p ∈ Nat.primesLE X, pr p ^ a.factorization p := by
  have h1 : a.factorization.support ⊆ Nat.primesLE X := by
    intro p hp
    rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
    exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd ha hp.2.1).trans haX, hp.1⟩
  have h2 : a = ∏ p ∈ Nat.primesLE X, p ^ a.factorization p := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self ha.ne']
    exact Finsupp.prod_of_support_subset _ h1 _ fun p _ => pow_zero p
  conv_lhs => rw [h2]
  rw [pr_prod _ _ fun p hp => pow_pos (Nat.mem_primesLE.mp hp).2.pos _]
  exact prod_congr rfl fun p hp => pr_pow (Nat.mem_primesLE.mp hp).2.pos _

theorem div_eq_ratPart {a b X : ℕ} (ha : 0 < a) (haX : a ≤ X) (hb : 0 < b) (hbX : b ≤ X) :
    pr a / pr b = ratPart a b (Nat.primesLE X) := by
  rw [pr_eq_prod ha haX, pr_eq_prod hb hbX, ← prod_div_distrib]
  exact prod_congr rfl fun p _ => by rw [zpow_sub, zpow_natCast, zpow_natCast, div_eq_mul_inv]

theorem ratPart_union (a b : ℕ) {T T' : Finset ℕ} (h : Disjoint T T') :
    ratPart a b (T ∪ T') = ratPart a b T * ratPart a b T' := prod_union h

theorem primesLE_split {M X : ℕ} (h : M ≤ X) :
    Nat.primesLE X = Nat.primesLE M ∪ primesIn M X := by
  ext p
  simp only [mem_union, mem_primesIn, Nat.mem_primesLE]
  constructor
  · rintro ⟨h1, h2⟩
    by_cases h3 : p ≤ M
    · exact Or.inl ⟨h3, h2⟩
    · exact Or.inr ⟨h2, by omega, h1⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2, h3⟩)
    · exact ⟨by omega, h2⟩
    · exact ⟨h3, h1⟩

theorem primesLE_disjoint (M X : ℕ) : Disjoint (Nat.primesLE M) (primesIn M X) :=
  disjoint_left.mpr fun p h1 h2 => by
    have := (Nat.mem_primesLE.mp h1).1
    have := (mem_primesIn.mp h2).2.1
    omega

theorem primesIn_split {M Y X : ℕ} (h1 : M ≤ Y) (h2 : Y ≤ X) :
    primesIn M X = primesIn M Y ∪ primesIn Y X := by
  ext p
  simp only [mem_union, mem_primesIn]
  constructor
  · rintro ⟨h3, h4, h5⟩
    by_cases h6 : p ≤ Y
    · exact Or.inl ⟨h3, h4, h6⟩
    · exact Or.inr ⟨h3, by omega, h5⟩
  · rintro (⟨h3, h4, h5⟩ | ⟨h3, h4, h5⟩)
    · exact ⟨h3, h4, by omega⟩
    · exact ⟨h3, by omega, h5⟩

theorem primesIn_disjoint (M Y X : ℕ) : Disjoint (primesIn M Y) (primesIn Y X) :=
  disjoint_left.mpr fun p h1 h2 => by
    have := (mem_primesIn.mp h1).2.2
    have := (mem_primesIn.mp h2).2.1
    omega

/-- The number of large prime factors, counted with multiplicity. -/
theorem sum_factorization_le {a : ℕ} (ha : 0 < a) (Y X : ℕ) {l : ℝ}
    (hl : ∀ p ∈ primesIn Y X, l ≤ Real.log p) :
    (∑ p ∈ primesIn Y X, (a.factorization p : ℝ)) * l ≤ Real.log a := by
  have h1 : Real.log a = ∑ p ∈ a.primeFactors, (a.factorization p : ℝ) * Real.log p := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self ha.ne', Nat.prod_factorization_eq_prod_primeFactors]
    rw [Nat.cast_prod, Real.log_prod fun p hp => by
      have := (Nat.prime_of_mem_primeFactors hp).pos
      positivity]
    exact sum_congr rfl fun p _ => by rw [Nat.cast_pow, Real.log_pow]
  rw [h1, sum_mul]
  have h2 : ∑ p ∈ primesIn Y X, (a.factorization p : ℝ) * l ≤
      ∑ p ∈ primesIn Y X, (a.factorization p : ℝ) * Real.log p :=
    sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (hl p hp) (Nat.cast_nonneg _)
  refine h2.trans ?_
  have h3 : ∑ p ∈ primesIn Y X, (a.factorization p : ℝ) * Real.log p =
      ∑ p ∈ (primesIn Y X).filter (· ∈ a.primeFactors), (a.factorization p : ℝ) * Real.log p := by
    rw [sum_filter]
    refine sum_congr rfl fun p _ => ?_
    split_ifs with h
    · rfl
    · rw [← Nat.support_factorization, Finsupp.notMem_support_iff] at h
      rw [h]; simp
  rw [h3]
  exact sum_le_sum_of_subset_of_nonneg (fun p hp => (mem_filter.mp hp).2) fun p _ _ =>
    mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg p)

/-- Completely multiplicative phases, extended to the positive rationals. -/
abbrev Phase := PontryaginDual PosRat

end PythagoreanAverages
