import Conjectures.AbelianPlanarDifferenceSets.OffAxis
import Conjectures.AbelianPlanarDifferenceSets.Cases
import Mathlib.Algebra.IsPrimePow
import Mathlib.Data.Nat.Prime.Pow

/-!
# Descent for orders not congruent to one modulo three

An order of least size among those with noncyclic Sylow 3-subgroup of numerical multipliers has an
axis whose order is not a prime power. Hence a smallest counterexample to the prime-power
conjecture which is not one modulo three has cyclic Sylow 3-subgroup of numerical multipliers.
-/

namespace AbelianPlanarDifferenceSets

open Finset
open scoped Classical

/-- The necessary conditions from the number `w` of points off the axes. -/
theorem nine_dvd_factor {n g a b c fa fb fc s w : ℕ} (h : AxisData n g a b c fa fb fc)
    (ho : Oriented n g a b c) (hs : s = (n + 1) % 3)
    (hw : (w : ℤ) = n - a - b - c - 2 + 2 * s) (h9 : 9 ∣ w) :
    (g = 1 ∧ s = 1 ∧ (w : ℤ) = c * ((c + 1) * (a + b + 1) - 2) ∧ 9 ∣ c) ∨
    (g = 1 ∧ s = 0 ∧ (w : ℤ) = (c + 1) * (c * (a + b + 1) - 2) ∧ 9 ∣ c + 1) ∨
    (g = 3 ∧ s = 2 ∧ (3 : ℤ) * w = (c - 1) * ((c + 2) * (a + b + 1) - 6) ∧ c % 9 = 1) := by
  obtain ⟨-, h2⟩ := ho
  have ham := h.am
  have hbm := h.bm
  have hcm := h.cm
  have cancel : ∀ x y : ℤ, (9 : ℤ) ∣ x * y → y % 3 = 1 ∨ y % 3 = 2 → (9 : ℤ) ∣ x := by
    intro x y hxy hy
    have h3 : IsCoprime (9 : ℤ) y := by
      have h4 : IsCoprime (3 : ℤ) y := by
        rcases hy with hy | hy
        · exact ⟨-(y / 3), 1, by omega⟩
        · exact ⟨y / 3 + 1, -1, by omega⟩
      have := h4.pow_left (m := 2)
      norm_num at this
      exact this
    exact h3.dvd_of_dvd_mul_right hxy
  have h9' : (9 : ℤ) ∣ w := by exact_mod_cast h9
  unfold v at h2
  push_cast at h2
  rcases h.hmod with ⟨rfl, hn⟩ | ⟨rfl, hn⟩
  · rcases (by omega : n % 3 = 0 ∨ n % 3 = 2) with h0 | h0
    · left
      have hs1 : s = 1 := by omega
      subst hs1
      have e : (w : ℤ) = c * ((c + 1) * (a + b + 1) - 2) := by push_cast at hw h2; linarith
      refine ⟨rfl, rfl, e, ?_⟩
      rw [e] at h9'
      obtain ⟨x, hx⟩ : ∃ x : ℤ, (c : ℤ) = 3 * x := ⟨c / 3, by omega⟩
      obtain ⟨y, hy⟩ : ∃ y : ℤ, (a : ℤ) + b = 3 * y := ⟨(a + b) / 3, by omega⟩
      have h5 := cancel _ _ h9' (by
        right
        rw [hx, hy, show (3 * x + 1) * (3 * y + 1) - 2 = 3 * (3 * (x * y) + x + y - 1) + 2 by ring]
        omega)
      exact_mod_cast h5
    · right; left
      have hs0 : s = 0 := by omega
      subst hs0
      have e : (w : ℤ) = (c + 1) * (c * (a + b + 1) - 2) := by push_cast at hw h2; linarith
      refine ⟨rfl, rfl, e, ?_⟩
      rw [e] at h9'
      obtain ⟨x, hx⟩ : ∃ x : ℤ, (c : ℤ) = 3 * x + 2 := ⟨c / 3, by omega⟩
      obtain ⟨y, hy⟩ : ∃ y : ℤ, (a : ℤ) + b = 3 * y + 1 := ⟨(a + b) / 3, by omega⟩
      have h5 := cancel _ _ h9' (by
        right
        rw [hx, hy, show (3 * x + 2) * (3 * y + 1 + 1) - 2 = 3 * (3 * (x * y) + 2 * x + 2 * y) + 2
          by ring]
        omega)
      exact_mod_cast h5
  · right; right
    have hs2 : s = 2 := by omega
    subst hs2
    have e : (3 : ℤ) * w = (c - 1) * ((c + 2) * (a + b + 1) - 6) := by
      push_cast at hw h2; linarith
    refine ⟨rfl, rfl, e, ?_⟩
    obtain ⟨x, hx⟩ : ∃ x : ℤ, (c : ℤ) = 3 * x + 1 := ⟨c / 3, by omega⟩
    obtain ⟨y, hy⟩ : ∃ y : ℤ, (a : ℤ) + b = 3 * y + 2 := ⟨(a + b) / 3, by omega⟩
    have e2 : (w : ℤ) = (3 * x) * (3 * (x * y + x + y) + 1) := by
      rw [hx, hy] at e
      have : (3 : ℤ) * w = 3 * ((3 * x) * (3 * (x * y + x + y) + 1)) := by rw [e]; ring
      linarith
    rw [e2] at h9'
    have h5 := cancel _ _ h9' (by left; omega)
    omega

/-- Reducing the exponent: `p ^ i - 1 ∣ p ^ k + 1` forces `p ^ i - 1 ≤ p ^ (i - 1) + 1`. -/
theorem pow_sub_one_le {p i : ℕ} (hp : 2 ≤ p) (hi : 1 ≤ i) : ∀ k : ℕ,
    ((p : ℤ) ^ i - 1) ∣ (p : ℤ) ^ k + 1 → (p : ℤ) ^ i - 1 ≤ (p : ℤ) ^ (i - 1) + 1 := by
  have hp1 : (1 : ℤ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro h
    by_cases hk : k < i
    · have h1 := Int.le_of_dvd (by positivity) h
      have h2 : (p : ℤ) ^ k ≤ (p : ℤ) ^ (i - 1) := pow_le_pow_right₀ hp1 (by omega)
      linarith
    · apply ih (k - i) (by omega)
      have h1 : (p : ℤ) ^ k + 1 = (p ^ i - 1) * p ^ (k - i) + (p ^ (k - i) + 1) := by
        rw [sub_mul, ← pow_add, show i + (k - i) = k by omega]; ring
      rw [h1] at h
      exact (dvd_add_right (Dvd.intro _ rfl)).1 h

/-- Not all three axis orders are prime powers, if the smallest one is a multiple of three or minus
one modulo nine. -/
theorem prime_pow_false {n a b c fa fb fc : ℕ} (h : AxisData n 1 a b c fa fb fc)
    (ho : Oriented n 1 a b c) (h9 : 9 ∣ c ∨ 9 ∣ c + 1) (pa : IsPrimePow a) (pb : IsPrimePow b)
    (pc : IsPrimePow c) : False := by
  have h1 : (a : ℤ) * b = c * (a + b + 1) := by have := ho.1; push_cast at this; linarith
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff _).1 pc
  have hpab : p ∣ a * b := by
    have h2 : a * b = p ^ k * (a + b + 1) := by exact_mod_cast h1
    rw [h2]; exact (dvd_pow_self p hk.ne').mul_right _
  wlog hpa : p ∣ a generalizing a b fa fb with H
  · refine H pb pa h.swap ⟨?_, ?_⟩ ?_ (by rwa [mul_comm]) ((hp.dvd_mul.1 hpab).resolve_left hpa)
    · have := ho.1; rw [mul_comm, this]; ring
    · have := ho.2; rw [this]; ring
    · rw [mul_comm, h1]; ring
  obtain ⟨q, j, hq, hj, rfl⟩ := (isPrimePow_nat_iff _).1 pa
  obtain rfl : p = q := (Nat.prime_dvd_prime_iff_eq hp hq).1 (hp.dvd_of_dvd_pow hpa)
  have hp2 := hp.two_le
  have hb0 : (0 : ℤ) < b := by exact_mod_cast (by have := h.b2; omega : 0 < b)
  have hkj : k < j := by
    have h2 : (p : ℤ) ^ k < (p : ℤ) ^ j := by
      have h3 : ((p : ℤ) ^ j - p ^ k) * b = p ^ k * (p ^ j + 1) := by
        push_cast at h1; linarith
      have h4 : (0 : ℤ) < p ^ k * (p ^ j + 1) := by
        have : (0 : ℤ) < p := by exact_mod_cast hp.pos
        positivity
      rw [← h3] at h4
      have := pos_of_mul_pos_left h4 hb0.le
      linarith
    exact (Nat.pow_lt_pow_iff_right hp2).1 (by exact_mod_cast h2)
  obtain ⟨i, rfl⟩ : ∃ i, j = i + k := ⟨j - k, by omega⟩
  have hi : 1 ≤ i := by omega
  have hc0 : (p : ℤ) ^ k ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
  have h5 : ((p : ℤ) ^ i - 1) * b = p ^ i * p ^ k + 1 := by
    apply mul_left_cancel₀ hc0
    push_cast at h1
    rw [pow_add] at h1
    linear_combination h1
  have h6 : ((p : ℤ) ^ i - 1) ∣ (p : ℤ) ^ k + 1 := by
    have h7 : (p : ℤ) ^ k + 1 = (p ^ i - 1) * (b - p ^ k) := by linear_combination -h5
    exact ⟨_, h7⟩
  have h7 := pow_sub_one_le hp2 hi k h6
  have ham := h.am
  have hbm := h.bm
  have hcm := h.cm
  have hn1 : n % 3 ≠ 1 := by rcases h.hmod with h | h <;> omega
  have h8 : p ^ i = (p ^ (i - 1)) * p := by rw [← pow_succ, Nat.sub_add_cancel hi]
  have h8' : (p : ℤ) ^ i = p ^ (i - 1) * p := by exact_mod_cast h8
  have hpos : 1 ≤ p ^ (i - 1) := Nat.one_le_pow _ _ hp.pos
  have h10 : p ^ (i - 1) * p ≤ p ^ (i - 1) + 2 := by
    rw [h8'] at h7
    have : ((p ^ (i - 1) * p : ℕ) : ℤ) ≤ ((p ^ (i - 1) + 2 : ℕ) : ℤ) := by push_cast; linarith
    exact_mod_cast this
  have h11 : p ≤ 3 := by nlinarith
  rcases h9 with h9 | h9
  · -- all orders are multiples of three
    have h12 : 3 ∣ p := Nat.prime_three.dvd_of_dvd_pow ((by norm_num : 3 ∣ 9).trans h9)
    have h13 : p = 3 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 h12).symm
    have h14 : (3 : ℤ) ∣ b := by
      have : 3 ∣ b := by omega
      exact_mod_cast this
    have h15 : (3 : ℤ) ∣ p ^ i * p ^ k := by
      rw [h13]
      exact (dvd_pow_self (3 : ℤ) (by omega : i ≠ 0)).mul_right _
    have h16 := (dvd_add_right h15).1 (h5 ▸ h14.mul_left _)
    omega
  · have h12 : p = 2 := by
      have : p ≠ 3 := by
        rintro rfl
        have := dvd_pow_self 3 hk.ne'
        omega
      omega
    subst h12
    have h13 : 2 ^ (i - 1) ≤ 2 := by omega
    have h14 : i - 1 ≤ 1 := by
      by_contra hcon
      have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show 2 ≤ i - 1 by omega)
      omega
    have h15 : i = 1 ∨ i = 2 := by omega
    rcases h15 with rfl | rfl
    · rw [pow_add] at ham; omega
    · have h16 : 2 ^ k % 63 = 8 := by
        have h17 : 2 ^ k % 63 = 2 ^ (k % 6) % 63 := by
          conv_lhs => rw [← Nat.div_add_mod k 6, pow_add, pow_mul]
          rw [Nat.mul_mod, Nat.pow_mod]
          norm_num
        have h18 : k % 6 < 6 := Nat.mod_lt _ (by norm_num)
        interval_cases h19 : k % 6 <;> norm_num at h17 <;> omega
      have h17 : 3 * b = 4 * 2 ^ k + 1 := by
        have : (3 : ℤ) * b = 4 * 2 ^ k + 1 := by push_cast at h5; linarith
        exact_mod_cast this
      have key : ∀ x, x % 7 = 4 → 7 ∣ v x := by
        intro x hx
        have h1 : (v x) % 7 = (v (x % 7)) % 7 := by
          unfold v; simp [Nat.pow_mod, Nat.add_mod]
        rw [Nat.dvd_iff_mod_eq_zero, h1, hx]; rfl
      have d1 := key (2 ^ (2 + k)) (by rw [pow_add]; omega)
      have d2 := key b (by omega)
      have ha := h.ha
      have hb := h.hb
      rw [one_mul] at ha hb
      rw [ha] at d1
      rw [hb] at d2
      have := Nat.dvd_gcd d1 d2
      rw [h.hab] at this
      omega

theorem univ_of_distinct : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
    (univ : Finset (Fin 3)) = {i, j, k} := by decide

theorem eq_of_distinct : ∀ i j k l : Fin 3, i ≠ j → i ≠ k → j ≠ k → l = i ∨ l = j ∨ l = k := by
  decide

section Geometry
variable {G : Type} [AddCommGroup G] {D : Finset G} {n t : ℕ}

/-- The axis data attached to a labelling of the three axes. -/
theorem axes_data [Finite G] (hD : IsPlanarDifferenceSet D n) (h : Pair 3 D n t) :
    ∃ f m : Fin 3 → ℕ, (∀ i, Nat.card (axis G n t i) = v (m i)) ∧
      (∀ i j k, i ≠ j → i ≠ k → j ≠ k →
        AxisData n (Nat.gcd 3 (v n)) (m i) (m j) (m k) (f i) (f j) (f k)) ∧
      ∀ i, m i ∈ ordersNoncyclicThree ∨ Orient n (m i) := by
  obtain ⟨f, m, h1, h2, h3, h4, h5, h6⟩ := axes_orders hD h
  refine ⟨f, m, h1, fun i j k hij hik hjk => ?_, fun i => ?_⟩
  · refine ⟨gcd_three n, ?_, h2 i, h2 j, h2 k, ?_, h4 i j hij, h4 i k hik, h4 j k hjk, h5 i, h5 j,
      h5 k, (h6 i).1, (h6 j).1, (h6 k).1, (h6 i).2.1, (h6 j).2.1, (h6 k).2.1, (h6 i).2.2,
      (h6 j).2.2, (h6 k).2.2⟩
    · by_cases h3 : 3 ∣ v n
      · exact Or.inr ⟨Nat.gcd_eq_left h3, three_dvd_v.1 h3⟩
      · exact Or.inl ⟨(Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 h3,
          fun h => h3 (three_dvd_v.2 h)⟩
    · have e : f 0 * f 1 * f 2 = f i * f j * f k := by
        rw [← Fin.prod_univ_three f, univ_of_distinct i j k hij hik hjk,
          prod_insert (by simp [hij, hik]), prod_pair hjk, mul_assoc]
      rw [← e]; exact h3
  · rcases rank2_or_orient hD h.inv_s (closed_axis hD.diff h i) (h6 i).1 (h1 i) with h8 | h8
    · left
      exact mem_ordersNoncyclicThree.2 ⟨(h6 i).1, axis G n t i, inferInstance, inferInstance, _,
        res_planar hD.diff (closed_axis hD.diff h i) (by have := (h6 i).1; omega) (h1 i), h8⟩
    · exact Or.inr h8

/-- In the least-order case all axes are oriented, for a suitable labelling. -/
theorem oriented_of_least [Finite G] (hD : IsPlanarDifferenceSet D n) (h : Pair 3 D n t)
    (hmin : ∀ m < n, (m % 3 = 1 ↔ n % 3 = 1) → m ∉ ordersNoncyclicThree) :
    ∃ f m : Fin 3 → ℕ, (∀ i, Nat.card (axis G n t i) = v (m i)) ∧
      ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
        AxisData n (Nat.gcd 3 (v n)) (m i) (m j) (m k) (f i) (f j) (f k) ∧
        Oriented n (Nat.gcd 3 (v n)) (m i) (m j) (m k) := by
  obtain ⟨f, m, h1, h2, h3⟩ := axes_data hD h
  have hor : ∀ i, Orient n (m i) := by
    intro i
    refine (h3 i).resolve_left (hmin _ ?_ ?_)
    · obtain ⟨j, k, hij, hik, hjk⟩ : ∃ j k, i ≠ j ∧ i ≠ k ∧ j ≠ k := by revert i; decide
      have h4 := h2 i j k hij hik hjk
      have := h4.a2
      have := h4.an
      nlinarith
    · obtain ⟨j, k, hij, hik, hjk⟩ : ∃ j k, i ≠ j ∧ i ≠ k ∧ j ≠ k := by revert i; decide
      rw [(h2 i j k hij hik hjk).am]
  refine ⟨f, m, h1, ?_⟩
  have h4 := h2 0 1 2 (by decide) (by decide) (by decide)
  rcases h4.oriented (hor 0) (hor 1) (hor 2) with h5 | h5 | h5
  · exact ⟨0, 1, 2, by decide, by decide, by decide, h4, h5⟩
  · exact ⟨0, 2, 1, by decide, by decide, by decide,
      h2 0 2 1 (by decide) (by decide) (by decide), h5⟩
  · exact ⟨1, 2, 0, by decide, by decide, by decide,
      h2 1 2 0 (by decide) (by decide) (by decide), h5⟩

/-- The number of points off the axes in terms of the orders. -/
theorem card_offAxes_eq [Finite G] (hD : IsPlanarDifferenceSet D n) (h : Pair 3 D n t)
    {m : Fin 3 → ℕ} (hm1 : ∀ i, 1 ≤ m i) (hm : ∀ i, Nat.card (axis G n t i) = v (m i))
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ((#(offAxes D n t) : ℕ) : ℤ) =
      n - m i - m j - m k - 2 + 2 * ((#(common D n) : ℕ) : ℤ) := by
  have h1 := card_partition hD h
  have h2 : ∑ l, #(onAxis D n t l) =
      #(onAxis D n t i) + #(onAxis D n t j) + #(onAxis D n t k) := by
    rw [univ_of_distinct i j k hij hik hjk, sum_insert (by simp [hij, hik]), sum_pair hjk,
      add_assoc]
  have hi := card_axis hD h i (hm1 i) (hm i)
  have hj := card_axis hD h j (hm1 j) (hm j)
  have hk := card_axis hD h k (hm1 k) (hm k)
  omega

end Geometry

/-- Descent: an order of least size among those not one modulo three with noncyclic Sylow
3-subgroup of numerical multipliers has a proper subgroup carrying a planar difference set whose
order is not a prime power. -/
theorem exists_subgroup_not_isPrimePow {G : Type} [AddCommGroup G] [Finite G] {D : Finset G}
    {n : ℕ} (hn2 : 2 ≤ n) (hD : IsPlanarDifferenceSet D n) (hn : n % 3 ≠ 1)
    (P : Sylow 3 (multiplierGroup D)) (hP : ¬ IsCyclic P)
    (hmin : ∀ m ∈ ordersNoncyclicThree, m % 3 ≠ 1 → n ≤ m) :
    ∃ F : AddSubgroup G, F ≠ ⊤ ∧ ∃ m, 2 ≤ m ∧ m < n ∧ ¬ IsPrimePow m ∧
      ∃ E : Finset F, IsPlanarDifferenceSet E m := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hR := (not_isCyclic_sylow_iff P).1 hP
  obtain ⟨g, hD', hinv, hall⟩ := exists_normal hD (by omega)
  obtain ⟨s, t, hp⟩ := hR.pair hall
  obtain ⟨t, hp⟩ := hp.with_order hD' hn2 hinv
  obtain ⟨f, m, h1, i, j, k, hij, hik, hjk, h2, h3⟩ := oriented_of_least hD' hp
    (fun m hm hmod hmem => absurd (hmin m hmem (fun e => hn (hmod.1 e))) (not_le.2 hm))
  have hg : Nat.gcd 3 (v n) = 1 := by rcases h2.hmod with h | h <;> omega
  have hm2 : ∀ l, 2 ≤ m l ∧ m l ^ 2 ≤ n := by
    intro l
    rcases eq_of_distinct i j k l hij hik hjk with rfl | rfl | rfl
    · exact ⟨h2.a2, h2.an⟩
    · exact ⟨h2.b2, h2.bn⟩
    · exact ⟨h2.c2, h2.cn⟩
  have h4 := card_offAxes_eq hD' hp (fun l => by have := (hm2 l).1; omega) h1 hij hik hjk
  have h5 := nine_dvd_factor h2 h3 (card_common hD' hp) h4 (nine_dvd_offAxes hD' hp)
  rw [hg] at h2 h3 h5
  have h6 : ∃ l, ¬ IsPrimePow (m l) := by
    by_contra hcon
    push Not at hcon
    refine prime_pow_false h2 h3 ?_ (hcon i) (hcon j) (hcon k)
    rcases h5 with h | h | h
    · exact Or.inl h.2.2.2
    · exact Or.inr h.2.2.2
    · exact absurd h.1 (by norm_num)
  obtain ⟨l, hl⟩ := h6
  have hln : m l < n := by have := hm2 l; nlinarith
  refine ⟨axis G n t l, fun e => ?_, m l, (hm2 l).1, hln, hl, _,
    res_planar hD'.diff (closed_axis hD'.diff hp l) (by have := (hm2 l).1; omega) (h1 l)⟩
  have h7 := h1 l
  rw [e, AddSubgroup.card_top, hD.card_group] at h7
  exact hln.ne (v_strictMono.injective h7).symm

/-- The orders `n ≥ 2` of planar difference sets in finite abelian groups which are not prime
powers. The prime-power conjecture says that there are none. -/
def counterexampleOrders : Set ℕ :=
  {n | 2 ≤ n ∧ ¬ IsPrimePow n ∧ ∃ (G : Type) (_ : AddCommGroup G) (_ : Finite G) (D : Finset G),
    IsPlanarDifferenceSet D n}

/-- A smallest counterexample to the prime-power conjecture which is not one modulo three has
cyclic Sylow 3-subgroup of numerical multipliers. -/
theorem isCyclic_sylow_of_least_counterexample {n : ℕ} (hleast : IsLeast counterexampleOrders n)
    (hn : n % 3 ≠ 1) {G : Type} [AddCommGroup G] [Finite G] {D : Finset G}
    (hD : IsPlanarDifferenceSet D n) (P : Sylow 3 (multiplierGroup D)) : IsCyclic P := by
  have hn2 := hleast.1.1
  by_contra hP
  have hmem : n ∈ ordersNoncyclicThree := ⟨hn2, G, inferInstance, inferInstance, D, hD, P, hP⟩
  have hex : ∃ m, m ∈ ordersNoncyclicThree ∧ m % 3 ≠ 1 := ⟨n, hmem, hn⟩
  obtain ⟨⟨h2, K, i1, i2, E, hE, Q, hQ⟩, h3⟩ := Nat.find_spec hex
  obtain ⟨F, -, m, hm2, hmn, hmp, E', hE'⟩ := exists_subgroup_not_isPrimePow h2 hE h3 Q hQ
    fun m h4 h5 => Nat.find_min' hex ⟨h4, h5⟩
  have h6 := hleast.2 ⟨hm2, hmp, F, inferInstance, inferInstance, E', hE'⟩
  have h7 := Nat.find_min' hex ⟨hmem, hn⟩
  omega

end AbelianPlanarDifferenceSets
