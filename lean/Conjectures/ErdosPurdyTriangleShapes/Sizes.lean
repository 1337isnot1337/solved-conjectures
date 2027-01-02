import Mathlib.Logic.Equiv.Fintype
import Conjectures.ErdosPurdyTriangleShapes.Equilateral

/-!
# Optimal circle sizes

Six times either equilateral score is a cube plus a sum of a one-variable function over the circle
sizes.  Moving a few points between two circles determines the optimal sizes for at least four
circles and bounds their spread for three.
-/

namespace ErdosPurdyTriangleShapes

open Finset
open scoped Classical

variable {r : ℕ}

/-- The size defect modulo four. -/
def eps (m : ℕ) : ℤ := if 4 ∣ m then 0 else 1

lemma eps_bounds (m : ℕ) : 0 ≤ eps m ∧ eps m ≤ 1 := by unfold eps; split_ifs <;> omega

lemma orthogonalPairs_cast (m : ℕ) : (orthogonalPairs m : ℤ) = m - eps m := by
  unfold orthogonalPairs eps
  split_ifs with h
  · simp
  · have : 1 ≤ m := Nat.one_le_iff_ne_zero.2 fun h0 => h (by rw [h0]; exact dvd_zero 4)
    rw [Nat.cast_sub this]; rfl

/-- The balanced sizes: `n = 2 r b + 2 c + e` with `c < r` and `e ≤ 1` gives `c` sizes `2 b + 2`,
`e` sizes `2 b + 1` and the other sizes `2 b`. -/
def balanced (r n : ℕ) (i : Fin r) : ℕ :=
  2 * (n / (2 * r)) + if (i : ℕ) < n / 2 % r then 2 else if (i : ℕ) < n / 2 % r + n % 2 then 1 else 0

/-- Six times the contribution of one circle, where `t` switches the internal triangles on. -/
def gz (t n : ℤ) (x : ℕ) : ℤ :=
  -3 * n * x ^ 2 + 2 * x ^ 3 + 6 * (x - eps x) * (n - x) + 6 * t * internalEquilaterals x

lemma sum_off (f : Fin r → ℤ) (i : Fin r) : ∑ j, (if i ≠ j then f j else 0) = (∑ j, f j) - f i := by
  have h : ∀ j, (if i ≠ j then f j else 0) = f j - if i = j then f j else 0 := by
    intro j; by_cases h : i = j <;> simp [h]
  simp only [h, sum_sub_distrib, sum_ite_eq, mem_univ, ite_true]

lemma e3_power (u : Fin r → ℕ) : (e3 u : ℤ) = (∑ i, (u i : ℤ)) ^ 3 -
    3 * (∑ i, (u i : ℤ)) * ∑ i, (u i : ℤ) ^ 2 + 2 * ∑ i, (u i : ℤ) ^ 3 := by
  set f : Fin r → ℤ := fun i => (u i : ℤ) with hf
  set s := ∑ i, f i with hs
  have h1 : ∀ i j : Fin r, i ≠ j →
      ∑ k, (if i ≠ j ∧ i ≠ k ∧ j ≠ k then f i * (f j * f k) else 0) =
        f i * (f j * (s - f i - f j)) := by
    intro i j hij
    have h2 : ∀ k, (if i ≠ j ∧ i ≠ k ∧ j ≠ k then f i * (f j * f k) else 0) =
        f i * (f j * ((if i ≠ k then f k else 0) - if j = k then f k else 0)) := by
      intro k
      by_cases a : i = k
      · subst a; simp [hij.symm]
      · by_cases b : j = k <;> simp [a, b, hij]
    simp only [h2, ← mul_sum, sum_sub_distrib, sum_off, sum_ite_eq, mem_univ, ite_true]
    rw [← hs]
  have h3 : ∀ i : Fin r, ∑ j, ∑ k, (if i ≠ j ∧ i ≠ k ∧ j ≠ k then f i * (f j * f k) else 0) =
      f i * (s ^ 2 - f i * s - ∑ j, f j ^ 2) - f i * (f i * (s - 2 * f i)) := by
    intro i
    have h4 : ∀ j, ∑ k, (if i ≠ j ∧ i ≠ k ∧ j ≠ k then f i * (f j * f k) else 0) =
        if i ≠ j then f i * (f j * (s - f i - f j)) else 0 := by
      intro j
      by_cases h : i = j
      · subst h; simp
      · rw [ite_eq_left h, ← h1 i j h]
    simp only [h4]
    rw [sum_off (fun j => f i * (f j * (s - f i - f j))) i]
    have h5 : ∑ j, f i * (f j * (s - f i - f j)) = f i * (s ^ 2 - f i * s - ∑ j, f j ^ 2) := by
      rw [← mul_sum]
      congr 1
      have : ∀ j, f j * (s - f i - f j) = f j * (s - f i) - f j ^ 2 := fun j => by ring
      simp only [this, sum_sub_distrib, ← sum_mul, ← hs]
      ring
    rw [h5]; ring
  have h6 : (e3 u : ℤ) = ∑ i, ∑ j, ∑ k,
      (if i ≠ j ∧ i ≠ k ∧ j ≠ k then f i * (f j * f k) else 0) := by
    unfold e3; push_cast; rfl
  rw [h6]
  simp only [h3]
  have h7 : ∀ i, f i * (s ^ 2 - f i * s - ∑ j, f j ^ 2) - f i * (f i * (s - 2 * f i)) =
      f i * (s ^ 2 - ∑ j, f j ^ 2) - 2 * s * f i ^ 2 + 2 * f i ^ 3 := fun i => by ring
  simp only [h7, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, ← hs]
  ring

lemma six_regular {n : ℕ} {u : Fin r → ℕ} (hu : ∑ i, u i = n) :
    (6 * regularScore n u : ℤ) = (n : ℤ) ^ 3 + ∑ i, gz 1 n (u i) := by
  have hn : ∀ i, u i ≤ n := fun i => hu ▸ single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
  have h1 := e3_power u
  have h2 : (∑ i, (u i : ℤ)) = n := by rw [← hu]; push_cast; rfl
  rw [h2, e3_eq] at h1
  unfold regularScore rigidScore gz
  push_cast at h1 ⊢
  have h3 : ∀ i, (orthogonalPairs (u i) : ℤ) * ((n - u i : ℕ) : ℤ) =
      (u i - eps (u i)) * (n - u i) := fun i => by
    rw [orthogonalPairs_cast, Nat.cast_sub (hn i)]
  simp only [h3]
  simp only [sum_add_distrib, mul_assoc, ← mul_sum]
  linear_combination h1

lemma six_rigid {n : ℕ} {u : Fin r → ℕ} (hu : ∑ i, u i = n) :
    (6 * rigidScore n u : ℤ) = (n : ℤ) ^ 3 + ∑ i, gz 0 n (u i) := by
  have h1 := six_regular hu
  unfold regularScore at h1
  unfold gz at h1 ⊢
  push_cast at h1
  simp only [sum_add_distrib, ← mul_sum] at h1 ⊢
  linarith

/-- `u` maximizes the equilateral score among the partitions of `n`. -/
def Best (t : ℤ) (n : ℕ) (u : Fin r → ℕ) : Prop := ∑ i, u i = n ∧
  ∀ v : Fin r → ℕ, ∑ i, v i = n → ∑ i, gz t n (v i) ≤ ∑ i, gz t n (u i)

lemma exists_best (hr : 0 < r) (t : ℤ) (n : ℕ) : ∃ u : Fin r → ℕ, Best t n u := by
  have hfin : Set.Finite {u : Fin r → ℕ | ∑ i, u i = n} := by
    refine (Set.Finite.pi' (t := fun _ : Fin r => Set.Iic n) fun _ => Set.finite_Iic n).subset ?_
    intro u hu i
    have hu : ∑ i, u i = n := hu
    exact hu ▸ single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
  have hne : {u : Fin r → ℕ | ∑ i, u i = n}.Nonempty :=
    ⟨fun i => if i = ⟨0, hr⟩ then n else 0, by
      change ∑ i : Fin r, (if i = ⟨0, hr⟩ then n else 0) = n
      rw [sum_ite_eq', ite_eq_left (mem_univ _)]⟩
  obtain ⟨u, hu, hmax⟩ := hfin.exists_maximalFor (fun u => ∑ i, gz t n (u i)) _ hne
  refine ⟨u, hu, fun v hv => ?_⟩
  rcases le_total (∑ i, gz t n (v i)) (∑ i, gz t n (u i)) with h | h
  · exact h
  · exact hmax hv h

/-- Moving `h` points from one circle to another does not improve a best partition. -/
lemma Best.move {t : ℤ} {n : ℕ} {u : Fin r → ℕ} (hu : Best t n u) {i j : Fin r} (hij : i ≠ j)
    {h : ℕ} (hh : h ≤ u j) :
    gz t n (u i + h) + gz t n (u j - h) ≤ gz t n (u i) + gz t n (u j) := by
  set v : Fin r → ℕ := Function.update (Function.update u i (u i + h)) j (u j - h) with hv
  have hvj : v j = u j - h := Function.update_self _ _ _
  have hvi : v i = u i + h := by
    rw [hv, Function.update_of_ne hij, Function.update_self]
  have hvk : ∀ k, k ≠ i → k ≠ j → v k = u k := fun k h1 h2 => by
    rw [hv, Function.update_of_ne h2, Function.update_of_ne h1]
  have split : ∀ {M : Type} [AddCommMonoid M] (f : Fin r → M),
      ∑ k, f k = f i + f j + ∑ k ∈ (univ.erase i).erase j, f k := by
    intro M _ f
    rw [← add_sum_erase univ f (mem_univ i),
      ← add_sum_erase (univ.erase i) f (mem_erase.2 ⟨hij.symm, mem_univ j⟩), add_assoc]
  have hrest : ∀ k ∈ (univ.erase i).erase j, v k = u k := fun k hk => by
    obtain ⟨h1, h2⟩ := mem_erase.1 hk
    exact hvk k (mem_erase.1 h2).1 h1
  have h1 : ∑ k, v k = n := by
    have h0 := hu.1
    rw [split u] at h0
    have h1 : ∑ k ∈ (univ.erase i).erase j, v k = ∑ k ∈ (univ.erase i).erase j, u k :=
      sum_congr rfl hrest
    rw [split v, hvi, hvj, h1]
    omega
  have h2 := hu.2 v h1
  rw [split fun k => gz t n (v k), split fun k => gz t n (u k)] at h2
  have h3 : ∑ k ∈ (univ.erase i).erase j, gz t n (v k) =
      ∑ k ∈ (univ.erase i).erase j, gz t n (u k) :=
    sum_congr rfl fun k hk => by rw [hrest k hk]
  rw [h3, hvi, hvj] at h2
  linarith

/-- The exact effect of a move. -/
lemma gz_move (t n : ℤ) {x y h : ℕ} (hh : h ≤ y) :
    gz t n (x + h) + gz t n (y - h) - gz t n x - gz t n y =
      6 * (h * (y - x - h) * (n - x - y + 2) - eps (x + h) * (n - x - h) -
        eps (y - h) * (n - y + h) + eps x * (n - x) + eps y * (n - y) +
        t * ((internalEquilaterals (x + h) : ℤ) + internalEquilaterals (y - h) -
          internalEquilaterals x - internalEquilaterals y)) := by
  unfold gz
  rw [Nat.cast_sub hh]
  push_cast
  ring

lemma eps_add_four (x : ℕ) : eps (x + 4) = eps x := by
  unfold eps; split_ifs <;> omega

lemma internal_step (x h : ℕ) : internalEquilaterals x ≤ internalEquilaterals (x + h) ∧
    internalEquilaterals (x + h) ≤ internalEquilaterals x + h := by
  unfold internalEquilaterals; omega

lemma internal_move {t : ℤ} (ht : 0 ≤ t ∧ t ≤ 1) {x y h : ℕ} (hh : h ≤ y) :
    -(h : ℤ) ≤ t * ((internalEquilaterals (x + h) : ℤ) + internalEquilaterals (y - h) -
          internalEquilaterals x - internalEquilaterals y) := by
  have h1 := internal_step x h
  have h2 := internal_step (y - h) h
  rw [Nat.sub_add_cancel hh] at h2
  have ht' : t = 0 ∨ t = 1 := by omega
  rcases ht' with rfl | rfl <;> omega

section

variable {t : ℤ} (ht : 0 ≤ t ∧ t ≤ 1) {n : ℕ} {u : Fin r → ℕ} (hu : Best t n u)
include ht hu

omit ht in
lemma Best.two_le {i j : Fin r} (hij : i ≠ j) : u i + u j ≤ n := by
  rw [← hu.1, ← sum_pair hij]
  exact sum_le_sum_of_subset (subset_univ _)

lemma Best.move_le {i j : Fin r} (hij : i ≠ j) {h : ℕ} (hh : h ≤ u j) :
    (h * (u j - u i - h) * (n - u i - u j + 2) - eps (u i + h) * (n - u i - h) -
        eps (u j - h) * (n - u j + h) + eps (u i) * (n - u i) + eps (u j) * (n - u j) : ℤ) ≤ h := by
  have h1 := hu.move hij hh
  have h2 := gz_move t n (x := u i) hh
  have h3 := internal_move ht (x := u i) hh
  linarith

/-- The sizes differ by at most four. -/
theorem Best.spread (hr : 3 ≤ r) (hn : 6 ≤ n) (i j : Fin r) : u j ≤ u i + 4 := by
  have : Nonempty (Fin r) := ⟨i⟩
  obtain ⟨a, -, ha⟩ := exists_min_image univ u univ_nonempty
  obtain ⟨b, -, hb⟩ := exists_max_image univ u univ_nonempty
  refine (hb j (mem_univ _)).trans (le_trans ?_ (Nat.add_le_add_right (ha i (mem_univ _)) 4))
  by_contra hlt
  push Not at hlt
  have hab : a ≠ b := by rintro rfl; omega
  have h1 := hu.move_le ht hab (h := 4) (by omega)
  obtain ⟨c, hc⟩ : ∃ c : Fin r, c ≠ a ∧ c ≠ b := by
    have : #({a, b} : Finset (Fin r)) < #(univ : Finset (Fin r)) := by
      rw [card_univ, Fintype.card_fin]; exact (card_le_two).trans_lt hr
    obtain ⟨c, -, hc⟩ := exists_mem_notMem_of_card_lt_card this
    simp only [mem_insert, mem_singleton, not_or] at hc
    exact ⟨c, hc⟩
  have h2 : u a + u b + u c ≤ n := by
    rw [← hu.1]
    have : u a + u b + u c = ∑ k ∈ {a, b, c}, u k := by
      rw [sum_insert, sum_pair hc.2.symm]
      · ring
      · simp only [mem_insert, mem_singleton, not_or]; exact ⟨hab, hc.1.symm⟩
    rw [this]
    exact sum_le_sum_of_subset (subset_univ _)
  have h3 := ha c (mem_univ _)
  have e1 : eps (u b - 4) = eps (u b) := by
    conv_rhs => rw [show u b = u b - 4 + 4 by omega, eps_add_four]
  rw [eps_add_four, e1] at h1
  have b1 := eps_bounds (u a)
  have b2 := eps_bounds (u b)
  push_cast at h1
  set g : ℤ := u b - u a - 4 with hg
  have hg1 : 1 ≤ g := by omega
  have hs : (0 : ℤ) ≤ n - u a - u b := by omega
  have h4 : 4 * g * (n - u a - u b + 2) ≤ 8 := by linarith
  have h5 : (1 : ℤ) * (n - u a - u b + 2) ≤ g * (n - u a - u b + 2) :=
    mul_le_mul_of_nonneg_right hg1 (by omega)
  have h6 : g * 2 ≤ g * (n - u a - u b + 2) := mul_le_mul_of_nonneg_left (by omega) (by omega)
  have h7 : g = 1 := by linarith
  rw [h7] at h4
  omega

/-- With at least four circles and many points the sizes differ by at most two. -/
lemma Best.close_two (hr : 4 ≤ r) (hn : 100 * r ≤ n) {i j : Fin r} (hij : i ≠ j) :
    u j ≤ u i + 2 ∧ 20 ≤ u i := by
  have hsp := hu.spread ht (by omega) (by omega)
  have hrZ : (4 : ℤ) ≤ r := by exact_mod_cast hr
  have hnZ : (100 * r : ℤ) ≤ n := by exact_mod_cast hn
  have low : ∀ k, (n : ℤ) ≤ r * (u k + 4) := by
    intro k
    have h1 : ∑ l, u l ≤ ∑ _l : Fin r, (u k + 4) := sum_le_sum fun l _ => hsp k l
    rw [hu.1, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h1
    exact_mod_cast h1
  have high : ∀ k, (r * u k : ℤ) ≤ n + 4 * r := by
    intro k
    have h1 : ∑ _l : Fin r, u k ≤ ∑ l, (u l + 4) := sum_le_sum fun l _ => hsp l k
    rw [sum_add_distrib, hu.1, sum_const, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
      smul_eq_mul] at h1
    have : (r * u k : ℤ) ≤ n + r * 4 := by exact_mod_cast h1
    linarith
  -- comparison of the two scales
  have big : (r : ℤ) * (n - u i - u j) ≥ (r - 2) * n - 8 * r := by
    have := high i
    have := high j
    linarith
  have small : ∀ k, (r : ℤ) * (n - u k) ≤ (r - 1) * n + 4 * r := fun k => by
    have := low k
    linarith
  have hi20 : ∀ k, 20 ≤ u k := by
    intro k
    by_contra hk
    have h1 : (u k : ℤ) + 4 ≤ 23 := by omega
    have h2 := low k
    have h3 : (r : ℤ) * (u k + 4) ≤ r * 23 := mul_le_mul_of_nonneg_left h1 (by omega)
    linarith
  have hrn : 4 * (n : ℤ) ≤ r * n := mul_le_mul_of_nonneg_right hrZ (Nat.cast_nonneg _)
  have h4 : u j ≠ u i + 4 := by
    intro h
    have h1 := hu.move_le ht hij (h := 2) (by omega)
    have b0 := eps_bounds (u i + 2)
    have b1 := eps_bounds (u i)
    have b2 := eps_bounds (u j)
    have e : u j - 2 = u i + 2 := by omega
    have hjZ : (u j : ℤ) = u i + 4 := by exact_mod_cast h
    rw [e, hjZ] at h1
    have two : (u i : ℤ) + 4 ≤ n := by rw [← hjZ]; have := hu.two_le hij; omega
    have p1 : 0 ≤ eps (u i) * ((n : ℤ) - u i) := mul_nonneg b1.1 (by omega)
    have p2 : 0 ≤ eps (u j) * ((n : ℤ) - (u i + 4)) := mul_nonneg b2.1 (by omega)
    have p3 : eps (u i + 2) * ((n : ℤ) - u i - 2) ≤ 1 * (n - u i - 2) :=
      mul_le_mul_of_nonneg_right b0.2 (by omega)
    push_cast at h1
    have h2 : 4 * ((n : ℤ) - u i - u j) ≤ 2 * (n - u i) := by rw [hjZ]; linarith
    have h3 := mul_le_mul_of_nonneg_left h2 (show (0 : ℤ) ≤ r by omega)
    have := small i
    linarith
  have h3 : u j ≠ u i + 3 := by
    intro h
    have h1 := hu.move_le ht hij (h := 1) (by omega)
    have b0 := eps_bounds (u i + 1)
    have b1 := eps_bounds (u i)
    have b2 := eps_bounds (u j)
    have b3 := eps_bounds (u j - 1)
    have hjZ : (u j : ℤ) = u i + 3 := by exact_mod_cast h
    have two := hu.two_le hij
    have hd : 1 ≤ eps (u i) + eps (u j) := by unfold eps; split_ifs <;> omega
    have p1 : eps (u i) * ((n : ℤ) - u j) ≤ eps (u i) * (n - u i) :=
      mul_le_mul_of_nonneg_left (by omega) b1.1
    have p2 : 1 * ((n : ℤ) - u j) ≤ (eps (u i) + eps (u j)) * (n - u j) :=
      mul_le_mul_of_nonneg_right hd (by omega)
    have p3 : eps (u i + 1) * ((n : ℤ) - u i - 1) ≤ 1 * (n - u i - 1) :=
      mul_le_mul_of_nonneg_right b0.2 (by omega)
    have p4 : eps (u j - 1) * ((n : ℤ) - u j + 1) ≤ 1 * (n - u j + 1) :=
      mul_le_mul_of_nonneg_right b3.2 (by omega)
    push_cast at h1
    have e : (1 : ℤ) * (u j - u i - 1) = 2 := by omega
    rw [e] at h1
    have h2 : 2 * ((n : ℤ) - u i - u j) ≤ n - u i := by linarith
    have h3 := mul_le_mul_of_nonneg_left h2 (show (0 : ℤ) ≤ r by omega)
    have := small i
    linarith
  have h5 := hsp i j
  exact ⟨by omega, hi20 i⟩

/-- At most one size is odd. -/
theorem Best.close (hr : 4 ≤ r) (hn : 100 * r ≤ n) {i j : Fin r} (hij : i ≠ j) :
    u j ≤ u i + 2 ∧ (u i % 2 = 0 ∨ u j % 2 = 0) := by
  have h1 := hu.close_two ht hr hn hij
  have h2 := hu.close_two ht hr hn hij.symm
  refine ⟨h1.1, ?_⟩
  by_contra hodd
  push Not at hodd
  -- two odd sizes are replaced by two even ones
  have red : ∀ {i j : Fin r}, i ≠ j → u i % 2 ≠ 0 → u j % 2 ≠ 0 → u i ≤ u j →
      u j ≤ u i + 2 → 20 ≤ u i → False := by
    intro i j hij o1 o2 hle h4 hi
    have two := hu.two_le hij
    have e1 : eps (u i) = 1 := by unfold eps; rw [ite_eq_right]; omega
    have e2 : eps (u j) = 1 := by unfold eps; rw [ite_eq_right]; omega
    have hc : u j = u i ∨ u j = u i + 2 := by omega
    have h1 := hu.move_le ht hij (h := 1) (by omega)
    rw [e1, e2] at h1
    have b0 := eps_bounds (u i + 1)
    have b3 := eps_bounds (u j - 1)
    rcases hc with hc | hc
    · have hjZ : (u j : ℤ) = u i := by exact_mod_cast hc
      have hd : eps (u i + 1) + eps (u j - 1) ≤ 1 := by rw [hc]; unfold eps; split_ifs <;> omega
      have p1 : (eps (u i + 1) + eps (u j - 1)) * ((n : ℤ) - u i + 1) ≤ 1 * (n - u i + 1) :=
        mul_le_mul_of_nonneg_right hd (by omega)
      rw [hjZ] at h1
      push_cast at h1
      have : (1 : ℤ) * (u i - u i - 1) = -1 := by ring
      rw [this] at h1
      linarith
    · have hjZ : (u j : ℤ) = u i + 2 := by exact_mod_cast hc
      have p3 : eps (u i + 1) * ((n : ℤ) - u i - 1) ≤ 1 * (n - u i - 1) :=
        mul_le_mul_of_nonneg_right b0.2 (by omega)
      have p4 : eps (u j - 1) * ((n : ℤ) - u j + 1) ≤ 1 * (n - u j + 1) :=
        mul_le_mul_of_nonneg_right b3.2 (by omega)
      push_cast at h1
      have : (1 : ℤ) * (u j - u i - 1) = 1 := by omega
      rw [this] at h1
      omega
  rcases le_total (u i) (u j) with hle | hle
  · exact red hij hodd.1 hodd.2 hle h1.1 h1.2
  · exact red hij.symm hodd.2 hodd.1 hle h2.1 h2.2

end

/-! ### The balanced sizes -/

lemma card_fin_lt {m : ℕ} (hm : m ≤ r) : #{i : Fin r | (i : ℕ) < m} = m := by
  rw [Fin.card_filter_val_lt, min_eq_right hm]

/-- Vectors with equally many entries of each value differ by a permutation. -/
lemma exists_perm_of_card {u v : Fin r → ℕ} (h : ∀ a, #{i | u i = a} = #{i | v i = a}) :
    ∃ e : Equiv.Perm (Fin r), u = v ∘ e := by
  have h1 : ∀ a, Nonempty ({i // u i = a} ≃ {i // v i = a}) := fun a => by
    rw [← Fintype.card_eq, Fintype.card_subtype, Fintype.card_subtype]; exact h a
  refine ⟨Equiv.ofFiberEquiv fun a => (h1 a).some, ?_⟩
  funext i
  exact (Equiv.ofFiberEquiv_map _ i).symm

/-- A vector of sizes `2 a`, `2 a + 1`, `2 a + 2` with at most one odd entry is balanced. -/
lemma perm_balanced (hr : 0 < r) {n : ℕ} {u : Fin r → ℕ} (hu : ∑ i, u i = n) {a : ℕ}
    (h : ∀ i, u i = 2 * a ∨ u i = 2 * a + 1 ∨ u i = 2 * a + 2)
    (hodd : ∀ i j, i ≠ j → u i % 2 = 0 ∨ u j % 2 = 0) :
    ∃ e : Equiv.Perm (Fin r), u = balanced r n ∘ e := by
  set A := #{i | u i = 2 * a + 2} with hA
  set B := #{i | u i = 2 * a + 1} with hB
  set C := #{i | u i = 2 * a} with hC
  have hB1 : B ≤ 1 := by
    refine card_le_one.2 fun i hi j hj => ?_
    by_contra hij
    have h1 := (mem_filter.1 hi).2
    have h2 := (mem_filter.1 hj).2
    rcases hodd i j hij with h3 | h3 <;> omega
  have hABC : A + B + C = r := by
    have e1 : (univ : Finset (Fin r)) =
        (univ.filter (fun i => u i = 2 * a + 2) ∪ univ.filter fun i => u i = 2 * a + 1) ∪
          univ.filter fun i => u i = 2 * a := by
      refine (eq_univ_of_forall fun i => ?_).symm
      simp only [mem_univ, mem_union, mem_filter, true_and]
      rcases h i with h | h | h <;> tauto
    have e2 := congrArg card e1
    rw [card_univ, Fintype.card_fin, card_union_of_disjoint, card_union_of_disjoint] at e2
    · exact e2.symm
    · rw [Finset.disjoint_left]; intro i hi hj
      have h1 := (mem_filter.1 hi).2
      have h2 := (mem_filter.1 hj).2
      omega
    · rw [Finset.disjoint_left]; intro i hi hj
      have h2 := (mem_filter.1 hj).2
      rcases mem_union.1 hi with hi | hi <;> have h1 := (mem_filter.1 hi).2 <;> omega
  have hsum : n = 2 * a * r + 2 * A + B := by
    have e1 : ∀ i, u i = 2 * a + (2 * (if u i = 2 * a + 2 then 1 else 0) +
        if u i = 2 * a + 1 then 1 else 0) := by
      intro i; rcases h i with h | h | h <;> rw [h] <;> simp
    rw [← hu, sum_congr rfl fun i _ => e1 i, sum_add_distrib, sum_add_distrib, sum_const,
      ← mul_sum, sum_boole, sum_boole, card_univ, Fintype.card_fin, smul_eq_mul]
    simp only [Nat.cast_id]
    ring
  have hn2 : n / 2 = a * r + A := by rw [hsum, show 2 * a * r = 2 * (a * r) by ring]; omega
  have hne : n % 2 = B := by rw [hsum, show 2 * a * r = 2 * (a * r) by ring]; omega
  have hdiv : n / (2 * r) = (a * r + A) / r := by rw [← Nat.div_div_eq_div_mul, hn2]
  -- entries of the balanced vector
  have hbal : ∀ i : Fin r, balanced r n i = 2 * a + if (i : ℕ) < A then 2 else
      if (i : ℕ) < A + B then 1 else 0 := by
    intro i
    unfold balanced
    rw [hdiv, hn2, hne]
    rcases (show A ≤ r by omega).eq_or_lt with hAr | hAr
    · have hB0 : B = 0 := by omega
      rw [hAr, hB0, show a * r + r = (a + 1) * r by ring, Nat.mul_div_cancel _ hr, Nat.mul_mod_left]
      simp only [not_lt_zero, ite_false, add_zero, i.2, ite_true]; ring
    · rw [show a * r + A = A + r * a by ring, Nat.add_mul_div_left _ _ hr, Nat.div_eq_of_lt hAr,
        zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hAr]
  refine exists_perm_of_card fun w => ?_
  have key : ∀ w', #{i : Fin r | balanced r n i = w'} =
      if w' = 2 * a + 2 then A else if w' = 2 * a + 1 then B else if w' = 2 * a then C else 0 := by
    intro w'
    split_ifs with h1 h2 h3
    · rw [← card_fin_lt (show A ≤ r by omega)]
      congr 1; ext i
      simp only [mem_filter, mem_univ, true_and, hbal, h1]
      split_ifs <;> omega
    · have : ({i : Fin r | balanced r n i = w'} : Finset (Fin r)) =
          univ.filter (fun i : Fin r => (i : ℕ) < A + B) \
            univ.filter fun i : Fin r => (i : ℕ) < A := by
        ext i
        simp only [mem_filter, mem_univ, true_and, mem_sdiff, hbal, h2]
        split_ifs <;> omega
      rw [this, card_sdiff_of_subset, card_fin_lt (by omega), card_fin_lt (by omega)]
      · omega
      · intro i; simp only [mem_filter, mem_univ, true_and]; omega
    · have : ({i : Fin r | balanced r n i = w'} : Finset (Fin r)) =
          univ \ univ.filter fun i : Fin r => (i : ℕ) < A + B := by
        ext i
        simp only [mem_filter, mem_univ, true_and, mem_sdiff, hbal, h3]
        split_ifs <;> omega
      rw [this, card_sdiff_of_subset (subset_univ _), card_fin_lt (by omega), card_univ,
        Fintype.card_fin]
      omega
    · refine card_eq_zero.2 (filter_eq_empty_iff.2 fun i _ => ?_)
      rw [hbal]; split_ifs <;> omega
  rw [key]
  split_ifs with h1 h2 h3
  · rw [h1]
  · rw [h2]
  · rw [h3]
  · refine card_eq_zero.2 (filter_eq_empty_iff.2 fun i _ => ?_)
    rcases h i with h | h | h <;> omega

/-- The best sizes for at least four circles. -/
theorem Best.balanced_of_four {t : ℤ} (ht : 0 ≤ t ∧ t ≤ 1) {n : ℕ} {u : Fin r → ℕ}
    (hu : Best t n u) (hr : 4 ≤ r) (hn : 100 * r ≤ n) :
    ∃ e : Equiv.Perm (Fin r), u = balanced r n ∘ e := by
  have h := fun {i j : Fin r} (hij : i ≠ j) => hu.close ht hr hn hij
  have : Nonempty (Fin r) := ⟨⟨0, by omega⟩⟩
  have hodd : ∀ i j, i ≠ j → u i % 2 = 0 ∨ u j % 2 = 0 := fun i j hij => (h hij).2
  obtain ⟨a, -, ha⟩ := exists_min_image univ u univ_nonempty
  have hup : ∀ j, u j ≤ u a + 2 := fun j => by
    by_cases haj : a = j
    · rw [haj]; omega
    · exact (h haj).1
  rcases Nat.mod_two_eq_zero_or_one (u a) with he | he
  · refine perm_balanced (by omega) hu.1 (a := u a / 2) (fun j => ?_) hodd
    have := ha j (mem_univ _); have := hup j; omega
  · refine perm_balanced (by omega) hu.1 (a := u a / 2) (fun j => ?_) hodd
    have h1 := ha j (mem_univ _); have h2 := hup j
    by_cases haj : a = j
    · subst haj; omega
    · have := hodd a j haj; omega

end ErdosPurdyTriangleShapes
