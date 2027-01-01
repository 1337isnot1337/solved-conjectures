import Conjectures.PythagoreanAverages.Counting
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic

/-!
# Pythagorean averages: periodic functions and the residue law

Averages over the square `[1, N]²` of a product of functions that are periodic modulo
distinct primes are compared with the product of their residue averages.
-/

namespace PythagoreanAverages

open Finset

/-- A function of pairs that depends only on the residues modulo `d`. -/
def Per (d : ℕ) (φ : ℕ × ℕ → ℝ) : Prop :=
  ∀ x y : ℕ × ℕ, x.1 ≡ y.1 [MOD d] → x.2 ≡ y.2 [MOD d] → φ x = φ y

/-- The average over all residue pairs modulo `d`. -/
noncomputable def resAvg (d : ℕ) (φ : ℕ × ℕ → ℝ) : ℝ :=
  (∑ x ∈ range d ×ˢ range d, φ x) / (d : ℝ) ^ 2

theorem Per.mul {a b : ℕ} {φ ψ : ℕ × ℕ → ℝ} (h : Per a φ) (k : Per b ψ) :
    Per (a * b) fun x => φ x * ψ x := by
  intro x y h1 h2
  simp only
  rw [h x y (h1.of_mul_right b) (h2.of_mul_right b), k x y (h1.of_mul_left a) (h2.of_mul_left a)]

theorem Per.abs {a : ℕ} {φ : ℕ × ℕ → ℝ} (h : Per a φ) : Per a fun x => |φ x| :=
  fun x y h1 h2 => by simp only [h x y h1 h2]

theorem per_prod (T : Finset ℕ) (φ : ℕ → ℕ × ℕ → ℝ) (h : ∀ p ∈ T, Per p (φ p)) :
    Per (∏ p ∈ T, p) fun x => ∏ p ∈ T, φ p x := by
  intro x y h1 h2
  refine prod_congr rfl fun p hp => h p hp x y ?_ ?_
  · exact h1.of_dvd (dvd_prod_of_mem _ hp)
  · exact h2.of_dvd (dvd_prod_of_mem _ hp)

/-- The Chinese remainder theorem for sums over residue pairs. -/
theorem sum_residue_mul {a b : ℕ} (hab : a.Coprime b) (ha : 0 < a) (hb : 0 < b)
    {φ ψ : ℕ × ℕ → ℝ} (h : Per a φ) (k : Per b ψ) :
    ∑ x ∈ range (a * b) ×ˢ range (a * b), φ x * ψ x =
      (∑ x ∈ range a ×ˢ range a, φ x) * ∑ x ∈ range b ×ˢ range b, ψ x := by
  classical
  let F : ℕ × ℕ → (ℕ × ℕ) × (ℕ × ℕ) := fun x => ((x.1 % a, x.2 % a), (x.1 % b, x.2 % b))
  have hinj : Set.InjOn F (range (a * b) ×ˢ range (a * b) : Finset (ℕ × ℕ)) := by
    rintro ⟨x, y⟩ hx ⟨x', y'⟩ hy hxy
    simp only [coe_product, Set.mem_prod, mem_coe, mem_range] at hx hy
    simp only [F, Prod.mk.injEq] at hxy
    have h1 : x ≡ x' [MOD a * b] := (Nat.modEq_and_modEq_iff_modEq_mul hab).mp ⟨hxy.1.1, hxy.2.1⟩
    have h2 : y ≡ y' [MOD a * b] := (Nat.modEq_and_modEq_iff_modEq_mul hab).mp ⟨hxy.1.2, hxy.2.2⟩
    rw [Nat.ModEq, Nat.mod_eq_of_lt hx.1, Nat.mod_eq_of_lt hy.1] at h1
    rw [Nat.ModEq, Nat.mod_eq_of_lt hx.2, Nat.mod_eq_of_lt hy.2] at h2
    rw [h1, h2]
  have himg : (range (a * b) ×ˢ range (a * b)).image F =
      (range a ×ˢ range a) ×ˢ (range b ×ˢ range b) := by
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨x, _, rfl⟩ := mem_image.mp hz
      simp [F, Nat.mod_lt _ ha, Nat.mod_lt _ hb]
    · rw [card_image_of_injOn hinj]
      simp only [card_product, card_range]
      exact le_of_eq (by ring)
  rw [sum_mul_sum, ← sum_product', ← himg, sum_image hinj]
  refine sum_congr rfl fun x _ => ?_
  simp only [F]
  rw [h x (x.1 % a, x.2 % a) (Nat.mod_modEq _ _).symm (Nat.mod_modEq _ _).symm,
    k x (x.1 % b, x.2 % b) (Nat.mod_modEq _ _).symm (Nat.mod_modEq _ _).symm]

theorem resAvg_prod (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) (φ : ℕ → ℕ × ℕ → ℝ)
    (h : ∀ p ∈ T, Per p (φ p)) :
    resAvg (∏ p ∈ T, p) (fun x => ∏ p ∈ T, φ p x) = ∏ p ∈ T, resAvg p (φ p) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [resAvg]
  | insert p T hp ih =>
    have hp' := hT p (mem_insert_self _ _)
    have hT' : ∀ q ∈ T, q.Prime := fun q hq => hT q (mem_insert_of_mem hq)
    have h' : ∀ q ∈ T, Per q (φ q) := fun q hq => h q (mem_insert_of_mem hq)
    have hcop : p.Coprime (∏ q ∈ T, q) :=
      Nat.Coprime.prod_right fun q hq =>
        (Nat.coprime_primes hp' (hT' q hq)).mpr (fun e => hp (e ▸ hq))
    simp only [prod_insert hp]
    rw [← ih hT' h']
    unfold resAvg
    rw [sum_residue_mul hcop hp'.pos (prod_pos fun q hq => (hT' q hq).pos)
      (h p (mem_insert_self _ _)) (per_prod T φ h')]
    push_cast
    rw [mul_pow, mul_div_mul_comm]

theorem count_bounds (N d r : ℕ) (hd : 0 < d) :
    |(((Icc 1 N).filter fun m => m % d = r % d).card : ℝ) - (N : ℝ) / d| ≤ 1 := by
  have h := Nat.Ioc_filter_modEq_card 0 N hd r
  have he : (Ioc 0 N).filter (fun m => m ≡ r [MOD d]) = (Icc 1 N).filter fun m => m % d = r % d := by
    ext m; rw [mem_filter, mem_filter, mem_Ioc, mem_Icc]; rfl
  rw [he] at h
  have hd' : (0 : ℚ) < d := by exact_mod_cast hd
  set u : ℚ := ((N : ℚ) - r) / d
  set v : ℚ := (((0 : ℕ) : ℚ) - r) / d
  have huv : u - v = (N : ℚ) / d := by simp only [u, v]; push_cast; ring
  have h1 := Int.floor_le u
  have h2 := Int.lt_floor_add_one u
  have h3 := Int.floor_le v
  have h4 := Int.lt_floor_add_one v
  have hmono : ⌊v⌋ ≤ ⌊u⌋ := Int.floor_le_floor (by
    have : (0 : ℚ) ≤ (N : ℚ) / d := by positivity
    linarith)
  rw [max_eq_left (by omega)] at h
  have hq : (((Icc 1 N).filter fun m => m % d = r % d).card : ℚ) = (⌊u⌋ : ℚ) - ⌊v⌋ := by
    exact_mod_cast h
  have h5 : |(((Icc 1 N).filter fun m => m % d = r % d).card : ℚ) - (N : ℚ) / d| ≤ 1 := by
    rw [hq, ← huv, abs_le]; constructor <;> linarith
  have h6 := (Rat.cast_le (K := ℝ)).mpr h5
  push_cast at h6
  exact h6

theorem box_sum_fiber (N d : ℕ) (hd : 0 < d) {φ : ℕ × ℕ → ℝ} (h : Per d φ) :
    ∑ x ∈ box N, φ x = ∑ r ∈ range d ×ˢ range d,
      φ r * ((((Icc 1 N).filter fun m => m % d = r.1 % d).card : ℝ) *
        ((Icc 1 N).filter fun m => m % d = r.2 % d).card) := by
  classical
  rw [← sum_fiberwise_of_maps_to (s := box N) (t := range d ×ˢ range d)
    (g := fun x => (x.1 % d, x.2 % d))
    (fun x _ => by simp [Nat.mod_lt _ hd])]
  refine sum_congr rfl fun r hr => ?_
  have hr' : r.1 < d ∧ r.2 < d := by simpa using hr
  have hS : (box N).filter (fun x => (x.1 % d, x.2 % d) = r) =
      ((Icc 1 N).filter fun m => m % d = r.1 % d) ×ˢ
        ((Icc 1 N).filter fun m => m % d = r.2 % d) := by
    ext x
    simp only [box, mem_filter, mem_product, Prod.ext_iff, Nat.mod_eq_of_lt hr'.1,
      Nat.mod_eq_of_lt hr'.2]
    tauto
  rw [hS, sum_congr rfl (g := fun _ => φ r), sum_const, card_product, nsmul_eq_mul, mul_comm]
  · push_cast; ring
  · intro x hx
    simp only [mem_product, mem_filter] at hx
    exact h x r hx.1.2 hx.2.2

/-- Comparison of the square average of a periodic function with its residue average. -/
theorem box_sum_approx (N d : ℕ) (hd : 0 < d) (hdN : d ≤ N) {φ : ℕ × ℕ → ℝ} (h : Per d φ) :
    |∑ x ∈ box N, φ x - (N : ℝ) ^ 2 * resAvg d φ| ≤ 3 * d * N * resAvg d fun x => |φ x| := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hN' : (d : ℝ) ≤ N := by exact_mod_cast hdN
  have hq : 1 ≤ (N : ℝ) / d := (one_le_div hd').mpr hN'
  have key : ∀ r : ℕ × ℕ, |(((Icc 1 N).filter fun m => m % d = r.1 % d).card : ℝ) *
        ((Icc 1 N).filter fun m => m % d = r.2 % d).card - ((N : ℝ) / d) ^ 2| ≤ 3 * (N / d) := by
    intro r
    have h1 := abs_le.mp (count_bounds N d r.1 hd)
    have h2 := abs_le.mp (count_bounds N d r.2 hd)
    set u : ℝ := (((Icc 1 N).filter fun m => m % d = r.1 % d).card : ℝ)
    set v : ℝ := (((Icc 1 N).filter fun m => m % d = r.2 % d).card : ℝ)
    set w : ℝ := (N : ℝ) / d
    have e : u * v - w ^ 2 = (u - w) * (v - w) + w * (u - w) + w * (v - w) := by ring
    have e1 : |(u - w) * (v - w)| ≤ 1 := by
      rw [abs_mul, ← one_mul (1 : ℝ)]
      exact mul_le_mul (abs_le.mpr h1) (abs_le.mpr h2) (abs_nonneg _) zero_le_one
    have e2 : |w * (u - w)| ≤ w := by
      rw [abs_mul, abs_of_nonneg (by linarith)]
      exact mul_le_of_le_one_right (by linarith) (abs_le.mpr h1)
    have e3 : |w * (v - w)| ≤ w := by
      rw [abs_mul, abs_of_nonneg (by linarith)]
      exact mul_le_of_le_one_right (by linarith) (abs_le.mpr h2)
    rw [e]
    calc _ ≤ |(u - w) * (v - w) + w * (u - w)| + |w * (v - w)| := abs_add_le _ _
      _ ≤ |(u - w) * (v - w)| + |w * (u - w)| + |w * (v - w)| := by gcongr; exact abs_add_le _ _
      _ ≤ 3 * w := by linarith
  have e1 : ∑ x ∈ box N, φ x - (N : ℝ) ^ 2 * resAvg d φ = ∑ r ∈ range d ×ˢ range d,
      φ r * ((((Icc 1 N).filter fun m => m % d = r.1 % d).card : ℝ) *
        ((Icc 1 N).filter fun m => m % d = r.2 % d).card - ((N : ℝ) / d) ^ 2) := by
    rw [box_sum_fiber N d hd h]
    simp only [mul_sub, sum_sub_distrib]
    rw [← sum_mul, resAvg]
    congr 1
    field_simp
  rw [e1]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ r ∈ range d ×ˢ range d, |φ r| * (3 * (N / d)) := by
        refine sum_le_sum fun r _ => ?_
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (key r) (abs_nonneg _)
    _ = 3 * d * N * resAvg d fun x => |φ x| := by
        rw [← sum_mul, resAvg]; field_simp

theorem resAvg_nonneg (d : ℕ) {φ : ℕ × ℕ → ℝ} (h : ∀ x, 0 ≤ φ x) : 0 ≤ resAvg d φ :=
  div_nonneg (sum_nonneg fun x _ => h x) (by positivity)

/-- The comparison for a product over distinct primes. -/
theorem box_prod_approx (N : ℕ) (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) (hN : ∏ p ∈ T, p ≤ N)
    (φ : ℕ → ℕ × ℕ → ℝ) (h : ∀ p ∈ T, Per p (φ p)) :
    |∑ x ∈ box N, ∏ p ∈ T, φ p x - (N : ℝ) ^ 2 * ∏ p ∈ T, resAvg p (φ p)| ≤
      3 * ((∏ p ∈ T, p : ℕ) : ℝ) * N * ∏ p ∈ T, resAvg p fun x => |φ p x| := by
  have h1 := box_sum_approx N (∏ p ∈ T, p) (prod_pos fun p hp => (hT p hp).pos) hN
    (per_prod T φ h)
  rw [resAvg_prod T hT φ h] at h1
  simp only [abs_prod] at h1
  rwa [resAvg_prod T hT (fun p x => |φ p x|) fun p hp => (h p hp).abs] at h1

theorem sum_Icc_eq_range {p : ℕ} (hp : 0 < p) (f : ℕ → ℝ) (h : f p = f 0) :
    ∑ m ∈ Icc 1 p, f m = ∑ m ∈ range p, f m := by
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
  have e : Icc 1 (k + 1) = (range (k + 1)).image (· + 1) := by
    ext m; simp only [mem_Icc, mem_image, mem_range]
    constructor
    · intro hm; exact ⟨m - 1, by omega, by omega⟩
    · rintro ⟨a, ha, rfl⟩; omega
  rw [e, sum_image (fun a _ b _ hab => by simpa using hab), sum_range_succ, h, sum_range_succ' f]

/-- The residue average may be computed on the square `[1, d]²`. -/
theorem resAvg_eq_box {d : ℕ} (hd : 0 < d) {φ : ℕ × ℕ → ℝ} (h : Per d φ) :
    resAvg d φ = (∑ x ∈ box d, φ x) / (d : ℝ) ^ 2 := by
  unfold resAvg box
  congr 1
  rw [sum_product, sum_product]
  have e : ∀ m, ∑ n ∈ Icc 1 d, φ (m, n) = ∑ n ∈ range d, φ (m, n) := fun m =>
    sum_Icc_eq_range hd _ (h _ _ rfl (by simp [Nat.ModEq]))
  simp only [e]
  refine (sum_Icc_eq_range hd _ ?_).symm
  exact sum_congr rfl fun n _ => h _ _ (by simp [Nat.ModEq]) rfl

end PythagoreanAverages
