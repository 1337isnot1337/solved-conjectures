import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ENat.Basic
import Mathlib.RingTheory.Multiplicity

/-!
# Pythagorean averages: the quadratic forms and elementary counting

The four binary quadratic forms `mn`, `m² - n²`, `m² + n²`, `m² - 4n²`, the integer triangles
`1 ≤ c n < m ≤ N`, and upper bounds for the number of points at which a form is divisible by
a prime or a prime power.
-/

namespace PythagoreanAverages

open Finset

/-- The binary quadratic forms that occur in the two triples. -/
inductive Quad
  | mul | sub | add | sub4
  deriving DecidableEq

namespace Quad

/-- The integer value of a form. -/
def eval : Quad → ℤ → ℤ → ℤ
  | mul, m, n => m * n
  | sub, m, n => m ^ 2 - n ^ 2
  | add, m, n => m ^ 2 + n ^ 2
  | sub4, m, n => m ^ 2 - 4 * n ^ 2

/-- The natural value of a form.  Subtraction is truncated, which has no effect on the
triangles where the forms are used. -/
def val : Quad → ℕ → ℕ → ℕ
  | mul, m, n => m * n
  | sub, m, n => m ^ 2 - n ^ 2
  | add, m, n => m ^ 2 + n ^ 2
  | sub4, m, n => m ^ 2 - 4 * n ^ 2

/-- The least admissible slope of the triangle: `m > 2 n` is needed for `m² - 4n²`. -/
def slope : Quad → ℕ
  | sub4 => 2
  | _ => 1

theorem slope_pos (a : Quad) : 1 ≤ a.slope := by cases a <;> simp [slope]

theorem cast_val (a : Quad) {c m n : ℕ} (hc : a.slope ≤ c) (h : c * n < m) :
    ((a.val m n : ℕ) : ℤ) = a.eval m n := by
  have h1 : a.slope * n < m := lt_of_le_of_lt (Nat.mul_le_mul_right _ hc) h
  cases a <;> simp only [val, eval, slope, one_mul] at h1 ⊢
  · push_cast; ring
  · rw [Nat.cast_sub (Nat.pow_le_pow_left h1.le 2)]; push_cast; ring
  · push_cast; ring
  · rw [Nat.cast_sub (by nlinarith)]; push_cast; ring

theorem val_pos (a : Quad) {c m n : ℕ} (hc : a.slope ≤ c) (h : c * n < m) (hn : 1 ≤ n) :
    0 < a.val m n := by
  have h1 : a.slope * n < m := lt_of_le_of_lt (Nat.mul_le_mul_right _ hc) h
  cases a <;> simp only [val, slope, one_mul] at h1 ⊢
  · exact Nat.mul_pos (by omega) hn
  · exact Nat.sub_pos_of_lt (Nat.pow_lt_pow_left h1 (by norm_num))
  · positivity
  · exact Nat.sub_pos_of_lt (by nlinarith)

theorem val_le (a : Quad) {m n N : ℕ} (hm : m ≤ N) (hn : n ≤ N) :
    a.val m n ≤ 2 * N ^ 2 := by
  have h1 : m ^ 2 ≤ N ^ 2 := Nat.pow_le_pow_left hm 2
  have h2 : n ^ 2 ≤ N ^ 2 := Nat.pow_le_pow_left hn 2
  have h3 : m * n ≤ N * N := Nat.mul_le_mul hm hn
  cases a <;> simp only [val] <;> first | nlinarith | omega

end Quad

/-- The square `[1, N]²`. -/
def box (N : ℕ) : Finset (ℕ × ℕ) := Icc 1 N ×ˢ Icc 1 N

/-- The integer triangle `1 ≤ n`, `c n < m ≤ N`. -/
def tri (c N : ℕ) : Finset (ℕ × ℕ) := (box N).filter fun x => c * x.2 < x.1

theorem mem_box {N : ℕ} {x : ℕ × ℕ} :
    x ∈ box N ↔ (1 ≤ x.1 ∧ x.1 ≤ N) ∧ (1 ≤ x.2 ∧ x.2 ≤ N) := by
  simp [box, and_assoc]

theorem mem_tri {c N : ℕ} {x : ℕ × ℕ} :
    x ∈ tri c N ↔ ((1 ≤ x.1 ∧ x.1 ≤ N) ∧ (1 ≤ x.2 ∧ x.2 ≤ N)) ∧ c * x.2 < x.1 := by
  simp [tri, mem_box]

theorem tri_subset_box (c N : ℕ) : tri c N ⊆ box N := filter_subset _ _

theorem card_box (N : ℕ) : (box N).card = N ^ 2 := by simp [box, sq]

theorem card_tri_ge {c N : ℕ} (hc : c ≤ 2) (hN : 6 ≤ N) :
    N ^ 2 ≤ 16 * (tri c N).card := by
  have hsub : (Ioc (N / 2) N ×ˢ Icc 1 (N / 4)) ⊆ tri c N := by
    intro x hx
    simp only [mem_product, mem_Ioc, mem_Icc] at hx
    rw [mem_tri]
    refine ⟨⟨⟨by omega, hx.1.2⟩, ⟨hx.2.1, by omega⟩⟩, ?_⟩
    calc c * x.2 ≤ 2 * x.2 := Nat.mul_le_mul_right _ hc
      _ < x.1 := by omega
  have h := card_le_card hsub
  rw [card_product, Nat.card_Ioc, Nat.card_Icc] at h
  have h1 : N ≤ 2 * (N - N / 2) := by omega
  have h2 : N ≤ 8 * (N / 4 + 1 - 1) := by omega
  have h3 := Nat.mul_le_mul h1 h2
  nlinarith

theorem tri_nonempty {c N : ℕ} (hc : c ≤ 2) (hN : 6 ≤ N) : 0 < (tri c N).card := by
  have := card_tri_ge hc hN
  by_contra h
  have h0 : (tri c N).card = 0 := by omega
  rw [h0] at this
  have : 0 < N ^ 2 := by positivity
  omega

/-! ## Residue classes in an interval -/

theorem card_le_of_congr {N d : ℕ} (S : Finset ℕ) (hS : S ⊆ Icc 1 N)
    (h : ∀ x ∈ S, ∀ y ∈ S, (d : ℤ) ∣ (x : ℤ) - y) : S.card ≤ N / d + 1 := by
  have hmap : ∀ x ∈ S, x / d ∈ range (N / d + 1) := by
    intro x hx
    have := (mem_Icc.mp (hS hx)).2
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right this))
  have hinj : Set.InjOn (fun x : ℕ => x / d) S := by
    intro x hx y hy hxy
    have h1 : x % d = y % d := by
      have := (Nat.modEq_iff_dvd (n := d) (a := y) (b := x)).mpr (h x hx y hy)
      exact this.symm
    have h2 := Nat.div_add_mod x d
    have h3 := Nat.div_add_mod y d
    simp only at hxy
    rw [hxy, h1] at h2
    omega
  simpa using card_le_card_of_injOn _ hmap hinj

theorem card_le_of_congr_or {N d : ℕ} (S : Finset ℕ) (hS : S ⊆ Icc 1 N)
    (h : ∀ x ∈ S, ∀ y ∈ S, (d : ℤ) ∣ (x : ℤ) - y ∨ (d : ℤ) ∣ (x : ℤ) + y) :
    S.card ≤ 2 * (N / d + 1) := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨z, hz⟩
  · simp
  have hU : S ⊆ S.filter (fun x => (d : ℤ) ∣ (x : ℤ) - z) ∪
      S.filter (fun x => (d : ℤ) ∣ (x : ℤ) + z) := by
    intro x hx
    rcases h x hx z hz with h1 | h1
    · exact mem_union_left _ (mem_filter.mpr ⟨hx, h1⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hx, h1⟩)
  have h1 := card_le_of_congr (N := N) (d := d) (S.filter (fun x => (d : ℤ) ∣ (x : ℤ) - z))
    ((filter_subset _ _).trans hS) (by
      intro x hx y hy
      have := dvd_sub (mem_filter.mp hx).2 (mem_filter.mp hy).2
      simpa using this)
  have h2 := card_le_of_congr (N := N) (d := d) (S.filter (fun x => (d : ℤ) ∣ (x : ℤ) + z))
    ((filter_subset _ _).trans hS) (by
      intro x hx y hy
      have := dvd_sub (mem_filter.mp hx).2 (mem_filter.mp hy).2
      simpa using this)
  have h3 := (card_le_card hU).trans (card_union_le _ _)
  omega

/-- Counting points in the square fibre by fibre over the second coordinate. -/
theorem card_box_filter_le (N K : ℕ) (P : ℕ × ℕ → Prop) [DecidablePred P]
    (h : ∀ n ∈ Icc 1 N, ((Icc 1 N).filter fun m => P (m, n)).card ≤ K) :
    ((box N).filter P).card ≤ N * K := by
  have h1 : ((box N).filter P).card =
      ∑ n ∈ Icc 1 N, ((Icc 1 N).filter fun m => P (m, n)).card := by
    rw [card_eq_sum_card_fiberwise (f := fun x : ℕ × ℕ => x.2) (t := Icc 1 N)]
    · refine sum_congr rfl fun n hn => ?_
      refine card_bij (fun x _ => x.1) ?_ ?_ ?_
      · rintro ⟨a, b⟩ hx
        simp only [mem_filter, mem_box] at hx
        obtain ⟨⟨hb, hP⟩, rfl⟩ := hx
        simp only [mem_filter, mem_Icc]
        exact ⟨hb.1, hP⟩
      · rintro ⟨a, b⟩ hx ⟨a', b'⟩ hy hxy
        simp only [mem_filter] at hx hy hxy
        rw [hxy, hx.2, hy.2]
      · intro m hm
        simp only [mem_filter, mem_Icc] at hm hn
        exact ⟨(m, n), by simp [mem_box, hm, hn], rfl⟩
    · intro x hx
      have := mem_box.mp (mem_filter.mp hx).1
      simpa using this.2
  rw [h1]
  refine (sum_le_sum h).trans ?_
  simp

/-- Counting points in the square fibre by fibre over the first coordinate. -/
theorem card_box_filter_le' (N K : ℕ) (P : ℕ × ℕ → Prop) [DecidablePred P]
    (h : ∀ m ∈ Icc 1 N, ((Icc 1 N).filter fun n => P (m, n)).card ≤ K) :
    ((box N).filter P).card ≤ N * K := by
  have h1 := card_box_filter_le N K (fun x => P (x.2, x.1)) h
  refine le_trans (le_of_eq ?_) h1
  refine card_bij (fun x _ => (x.2, x.1)) ?_ ?_ ?_
  · rintro ⟨a, b⟩ hx
    simp only [mem_filter, mem_box] at hx ⊢
    exact ⟨hx.1.symm, hx.2⟩
  · rintro ⟨a, b⟩ _ ⟨c, d⟩ _ h
    simp only [Prod.mk.injEq] at h ⊢
    exact h.symm
  · rintro ⟨a, b⟩ hx
    simp only [mem_filter, mem_box] at hx
    exact ⟨(b, a), by simp [mem_box, hx.1, hx.2], rfl⟩

theorem card_dvd_fst (N d : ℕ) :
    ((box N).filter fun x => d ∣ x.1).card ≤ N * (N / d) := by
  refine card_box_filter_le N _ _ fun n _ => ?_
  have h : (Icc 1 N).filter (fun m => d ∣ (m, n).1) = (Ioc 0 N).filter (d ∣ ·) := by
    ext m; simp [Nat.succ_le_iff]
  rw [h, Nat.Ioc_filter_dvd_card_eq_div]

theorem card_dvd_snd (N d : ℕ) :
    ((box N).filter fun x => d ∣ x.2).card ≤ N * (N / d) := by
  refine card_box_filter_le' N _ _ fun n _ => ?_
  have h : (Icc 1 N).filter (fun m => d ∣ (n, m).2) = (Ioc 0 N).filter (d ∣ ·) := by
    ext m; simp [Nat.succ_le_iff]
  rw [h, Nat.Ioc_filter_dvd_card_eq_div]

/-- The coefficient `c` in `m² - c n²` for the three forms other than `mn`. -/
def Quad.coef : Quad → ℤ
  | .mul => 0
  | .sub => 1
  | .add => -1
  | .sub4 => 4

theorem Quad.eval_eq {a : Quad} (ha : a ≠ .mul) (m n : ℤ) :
    a.eval m n = m ^ 2 - a.coef * n ^ 2 := by
  cases a <;> simp [eval, coef] at ha ⊢

/-- For a fixed second coordinate, the solutions of `p | m² - c n²` lie in two classes. -/
theorem card_prime_dvd_le {a : Quad} (ha : a ≠ .mul) {p : ℕ} (hp : p.Prime) (N : ℕ) :
    ((box N).filter fun x => (p : ℤ) ∣ a.eval x.1 x.2).card ≤ N * (2 * (N / p + 1)) := by
  refine card_box_filter_le N _ _ fun n _ => ?_
  refine card_le_of_congr_or _ (filter_subset _ _) ?_
  intro x hx y hy
  have h1 := (mem_filter.mp hx).2
  have h2 := (mem_filter.mp hy).2
  simp only [Quad.eval_eq ha] at h1 h2
  have h3 : (p : ℤ) ∣ ((x : ℤ) - y) * (x + y) := by
    have := dvd_sub h1 h2
    convert this using 1; ring
  exact (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd h3

theorem pow_dvd_or_pow_dvd {q a b : ℤ} (hq : Prime q) {k : ℕ} (h : q ^ (2 * k) ∣ a * b) :
    q ^ k ∣ a ∨ q ^ k ∣ b := by
  by_contra! hc
  rw [pow_dvd_iff_le_emultiplicity, emultiplicity_mul hq] at h
  have h1 := emultiplicity_lt_iff_not_dvd.mpr hc.1
  have h2 := emultiplicity_lt_iff_not_dvd.mpr hc.2
  have h3 := h.trans_lt (ENat.add_lt_add h1 h2)
  have h4 : ((k : ℕ∞) + k) = ((2 * k : ℕ) : ℕ∞) := by push_cast; ring
  rw [h4] at h3
  exact lt_irrefl _ h3

/-- For a fixed second coordinate, the solutions of `p^(2k) | m² - c n²` lie in two classes
modulo `p^k`. -/
theorem card_primePow_dvd_le {a : Quad} (ha : a ≠ .mul) {p : ℕ} (hp : p.Prime) (N k : ℕ) :
    ((box N).filter fun x => ((p : ℤ) ^ (2 * k)) ∣ a.eval x.1 x.2).card ≤
      N * (2 * (N / p ^ k + 1)) := by
  refine card_box_filter_le N _ _ fun n _ => ?_
  refine card_le_of_congr_or _ (filter_subset _ _) ?_
  intro x hx y hy
  have h1 := (mem_filter.mp hx).2
  have h2 := (mem_filter.mp hy).2
  simp only [Quad.eval_eq ha] at h1 h2
  have h3 : (p : ℤ) ^ (2 * k) ∣ ((x : ℤ) - y) * (x + y) := by
    have := dvd_sub h1 h2
    convert this using 1; ring
  exact_mod_cast pow_dvd_or_pow_dvd (Nat.prime_iff_prime_int.mp hp) h3

/-- The packing bound for `m² + n²`, valid up to the largest possible prime divisor. -/
theorem card_prime_dvd_add_le {p : ℕ} (hp : p.Prime) {N : ℕ} (hpN : p ≤ 2 * N ^ 2) :
    p * ((box N).filter fun x => (p : ℤ) ∣ Quad.add.eval x.1 x.2).card ≤ 80 * N ^ 2 := by
  classical
  set s := Nat.sqrt (p / 2) with hs
  have hp2 := hp.two_le
  have hs1 : 1 ≤ s := by
    rw [hs, Nat.le_sqrt]; omega
  have hsq : s * s ≤ p / 2 := Nat.sqrt_le _
  have hsl : p / 2 < (s + 1) * (s + 1) := Nat.lt_succ_sqrt _
  have hsN : s ≤ N := by
    by_contra h
    have : N + 1 ≤ s := by omega
    have := Nat.mul_le_mul this this
    have : p / 2 ≤ N ^ 2 := by omega
    nlinarith
  have := Fact.mk hp
  obtain ⟨z, hz⟩ : ∃ z : ZMod p, ∀ x y : ZMod p, x ^ 2 + y ^ 2 = 0 → x = z * y ∨ x = -(z * y) := by
    by_cases h : ∃ z : ZMod p, z ^ 2 = -1
    · obtain ⟨z, hz⟩ := h
      refine ⟨z, fun x y hxy => ?_⟩
      have : (x - z * y) * (x + z * y) = 0 := by linear_combination hxy - y ^ 2 * hz
      rcases mul_eq_zero.mp this with h | h
      · left; linear_combination h
      · right; linear_combination h
    · refine ⟨0, fun x y hxy => ?_⟩
      have hy : y = 0 := by
        by_contra hy
        exact h ⟨x / y, by field_simp; linear_combination hxy⟩
      left; rw [hy] at hxy ⊢
      simpa using hxy
  let F : ℕ × ℕ → (ℕ × ℕ) × Bool := fun x =>
    ((x.1 / s, x.2 / s), decide ((x.1 : ZMod p) = z * x.2))
  have hmaps : ∀ x ∈ (box N).filter (fun x => (p : ℤ) ∣ Quad.add.eval x.1 x.2),
      F x ∈ (range (N / s + 1) ×ˢ range (N / s + 1)) ×ˢ (univ : Finset Bool) := by
    intro x hx
    have := mem_box.mp (mem_filter.mp hx).1
    simp only [F, mem_product, mem_range, mem_univ, and_true]
    exact ⟨Nat.lt_succ_of_le (Nat.div_le_div_right this.1.2),
      Nat.lt_succ_of_le (Nat.div_le_div_right this.2.2)⟩
  have hclose : ∀ u v : ℕ, u / s = v / s → ((u : ℤ) - v) ^ 2 ≤ ((s : ℤ) - 1) ^ 2 := by
    intro u v huv
    have h1 := Nat.div_add_mod u s
    have h2 := Nat.div_add_mod v s
    have h3 := Nat.mod_lt u hs1
    have h4 := Nat.mod_lt v hs1
    rw [huv] at h1
    have h5 : |(u : ℤ) - v| ≤ (s : ℤ) - 1 := by
      rw [abs_le]; constructor <;> omega
    exact sq_le_sq' (by linarith [(abs_le.mp h5).1]) (abs_le.mp h5).2
  have hinj : Set.InjOn F ((box N).filter fun x => (p : ℤ) ∣ Quad.add.eval x.1 x.2) := by
    rintro ⟨a, b⟩ hx ⟨a', b'⟩ hy hxy
    simp only [F, Prod.mk.injEq] at hxy
    obtain ⟨⟨h1, h2⟩, h3⟩ := hxy
    have hx' := (mem_filter.mp (mem_coe.mp hx)).2
    have hy' := (mem_filter.mp (mem_coe.mp hy)).2
    simp only [Quad.eval] at hx' hy'
    have hx2 : (a : ZMod p) ^ 2 + (b : ZMod p) ^ 2 = 0 := by
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hx'
      push_cast at this; exact this
    have hy2 : (a' : ZMod p) ^ 2 + (b' : ZMod p) ^ 2 = 0 := by
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hy'
      push_cast at this; exact this
    have h4 : ((a : ZMod p) - a') ^ 2 + ((b : ZMod p) - b') ^ 2 = 0 := by
      by_cases hc : (a : ZMod p) = z * b
      · have hc' : (a' : ZMod p) = z * b' := by simpa [hc] using h3
        have hzb : z ^ 2 * b ^ 2 + b ^ 2 = 0 := by rw [hc] at hx2; linear_combination hx2
        rcases eq_or_ne (b : ZMod p) 0 with hb | hb
        · rw [hc'] at hy2
          rw [hc, hc', hb]
          linear_combination hy2
        · have hz1 : z ^ 2 + 1 = 0 := by
            have : (z ^ 2 + 1) * (b : ZMod p) ^ 2 = 0 := by linear_combination hzb
            exact (mul_eq_zero.mp this).resolve_right (pow_ne_zero 2 hb)
          rw [hc, hc']; linear_combination ((b : ZMod p) - b') ^ 2 * hz1
      · have hc' : ¬ (a' : ZMod p) = z * b' := by simpa [hc] using h3
        have e1 := (hz _ _ hx2).resolve_left hc
        have e2 := (hz _ _ hy2).resolve_left hc'
        rcases eq_or_ne (b : ZMod p) 0 with hb | hb
        · rw [hb] at e1 hc; simp at e1 hc; exact absurd e1 hc
        · have hz1 : z ^ 2 + 1 = 0 := by
            have : (z ^ 2 + 1) * (b : ZMod p) ^ 2 = 0 := by
              rw [e1] at hx2; linear_combination hx2
            exact (mul_eq_zero.mp this).resolve_right (pow_ne_zero 2 hb)
          rw [e1, e2]; linear_combination ((b : ZMod p) - b') ^ 2 * hz1
    have h5 : (p : ℤ) ∣ ((a : ℤ) - a') ^ 2 + ((b : ℤ) - b') ^ 2 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; exact h4
    have h6 := hclose a a' h1
    have h7 := hclose b b' h2
    have h8 : ((a : ℤ) - a') ^ 2 + ((b : ℤ) - b') ^ 2 < p := by
      have e1 : 2 * (s : ℤ) * s ≤ p := by
        have : 2 * (s * s) ≤ p := by omega
        have : ((2 * (s * s) : ℕ) : ℤ) ≤ p := by exact_mod_cast this
        push_cast at this; linarith
      have e2 : (1 : ℤ) ≤ s := by exact_mod_cast hs1
      nlinarith
    have h9 := Int.eq_zero_of_dvd_of_nonneg_of_lt (by positivity) h8 h5
    have h10 : ((a : ℤ) - a') = 0 := by
      have := sq_nonneg ((a : ℤ) - a'); have := sq_nonneg ((b : ℤ) - b')
      exact pow_eq_zero_iff (two_ne_zero) |>.mp (by linarith)
    have h11 : ((b : ℤ) - b') = 0 := by
      have := sq_nonneg ((a : ℤ) - a'); have := sq_nonneg ((b : ℤ) - b')
      exact pow_eq_zero_iff (two_ne_zero) |>.mp (by linarith)
    simp only [Prod.mk.injEq]
    omega
  have hcard := card_le_card_of_injOn F hmaps hinj
  simp only [card_product, card_range, card_univ, Fintype.card_bool] at hcard
  have hq : s * (N / s + 1) ≤ 2 * N := by
    have := Nat.mul_div_le N s
    rw [mul_add, mul_one]; omega
  have hq2 := Nat.mul_le_mul hq hq
  have hp10 : p ≤ 10 * (s * s) := by
    have : (s + 1) * (s + 1) ≤ 4 * (s * s) := by nlinarith
    have h2 : 1 ≤ s * s := Nat.mul_pos hs1 hs1
    omega
  calc p * _ ≤ (10 * (s * s)) * ((N / s + 1) * (N / s + 1) * 2) := Nat.mul_le_mul hp10 hcard
    _ = 20 * ((s * (N / s + 1)) * (s * (N / s + 1))) := by ring
    _ ≤ 20 * ((2 * N) * (2 * N)) := Nat.mul_le_mul_left _ hq2
    _ = 80 * N ^ 2 := by ring

end PythagoreanAverages
