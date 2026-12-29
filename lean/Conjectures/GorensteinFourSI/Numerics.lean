import Conjectures.GorensteinHilbertMinima.Growth
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Interval
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Multiset
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Numerical lemmas

The integer estimates used in the proof of the SI property in codimension four.
-/

namespace GorensteinFourSI

open GorensteinHilbertMinima (growth growth_step growth_mc)

local notation "mc" => Nat.multichoose

/-- The triangular number `q (q + 1) / 2`. -/
def tri (q : ℕ) : ℕ := (q + 1).choose 2

/-- The number `(q + 1) q (q - 1) / 6`. -/
def tet (q : ℕ) : ℕ := (q + 1).choose 3

theorem tri_zero : tri 0 = 0 := rfl

theorem tri_succ (q : ℕ) : tri (q + 1) = tri q + (q + 1) := by
  rw [tri, tri, Nat.choose_succ_succ' (q + 1) 1, Nat.choose_one_right, add_comm]

theorem two_mul_tri (q : ℕ) : 2 * tri q = q * (q + 1) := by
  induction q with
  | zero => rfl
  | succ q ih => rw [tri_succ, mul_add, ih]; ring

theorem tet_succ (q : ℕ) : tet (q + 1) = tet q + tri q := by
  rw [tet, tet, tri, Nat.choose_succ_succ' (q + 1) 2, add_comm]

theorem six_mul_tet (q : ℕ) : 6 * tet q + q = q ^ 3 := by
  induction q with
  | zero => rfl
  | succ q ih =>
    have := two_mul_tri q
    rw [tet_succ]
    nlinarith

theorem tri_mono {a b : ℕ} (h : a ≤ b) : tri a ≤ tri b := Nat.choose_le_choose 2 (by omega)

theorem mc_two_eq (i : ℕ) : mc 2 i = i + 1 := Nat.multichoose_two i

theorem mc_three_eq (i : ℕ) : mc 3 i = tri (i + 1) := by
  rw [Nat.multichoose_eq, tri]
  have : (3 + i - 1).choose i = (i + 2).choose 2 := by
    rw [show 3 + i - 1 = i + 2 by omega, ← Nat.choose_symm (show 2 ≤ i + 2 by omega)]
    congr 1
  rw [this]

theorem self_le_growth {i a : ℕ} (hi : 1 ≤ i) : a ≤ growth i a := by
  induction i generalizing a with
  | zero => omega
  | succ i ih =>
    obtain ⟨v, a', rfl, h⟩ := GorensteinHilbertMinima.exists_step i a
    rw [growth_step h]
    have h1 : mc v (i + 1) ≤ mc v (i + 2) := by
      cases v with
      | zero => simp
      | succ v => rw [GorensteinHilbertMinima.mc_succ₂]; omega
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · have : a' = 0 := by simpa using h
      omega
    · have := ih (a := a') hi
      omega

/-- Above the threshold `tri (i + 1) - tri (i + 1 - c)`, Macaulay growth permits an increase by
`c`. -/
theorem add_le_growth (c : ℕ) : ∀ i D : ℕ, 1 ≤ i → D ≤ tri (i + 1) → c ≤ i + 2 →
    tri (i + 1) ≤ D + tri (i + 1 - c) → D + c ≤ growth i D := by
  induction c with
  | zero => exact fun i D hi _ _ _ => self_le_growth hi
  | succ c ih =>
    intro i D hi hD hc h
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hi
    rcases hD.eq_or_lt with rfl | hD
    · rw [← mc_three_eq, growth_mc, mc_three_eq, mc_three_eq, tri_succ (i + 1 + 1)]
      omega
    · have h1 : tri (i + 1 + 1 - (c + 1)) ≤ tri (i + 1) := tri_mono (by omega)
      have h2 := tri_succ (i + 1)
      obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le (show i + 2 ≤ D by omega)
      have h3 : a < mc 3 i := by rw [mc_three_eq]; omega
      have h4 := growth_step h3
      rw [mc_two_eq, mc_two_eq] at h4
      rw [show i + 2 + a = i + 1 + 1 + a by ring, h4]
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · have h5 : tri 1 = 1 := rfl
        have h6 : tri 2 = 3 := rfl
        rw [mc_three_eq] at h3
        simp only [Nat.zero_add] at h h3 h6 h2 ⊢
        have h7 : c = 0 := by
          by_contra h0
          rw [show 1 + 1 - (c + 1) = 0 by omega, tri_zero] at h
          change tri 2 ≤ _ at h
          omega
        rw [show growth 0 a = 0 from rfl]
        omega
      · have := ih i a hi0 (by omega) (by omega) (by
          rw [show i + 1 + 1 - (c + 1) = i + 1 - c by omega] at h
          omega)
        omega

section Sums

theorem sum_Ico_sub_le (q u M : ℕ) : ∑ v ∈ Finset.Ico u M, (q - v) ≤ tri (q - u) := by
  induction hk : M - u generalizing u with
  | zero => rw [Finset.Ico_eq_empty (by omega)]; exact Nat.zero_le _
  | succ k ih =>
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega)]
    have h1 := ih (u + 1) (by omega)
    rcases Nat.lt_or_ge u q with h | h
    · have h2 := tri_succ (q - (u + 1))
      rw [show q - (u + 1) + 1 = q - u by omega] at h2
      omega
    · rw [show q - (u + 1) = 0 by omega, tri_zero] at h1
      omega

theorem sum_Ico_tri_le (q u M : ℕ) : ∑ v ∈ Finset.Ico u M, tri (q - v) ≤ tet (q + 1 - u) := by
  induction hk : M - u generalizing u with
  | zero => rw [Finset.Ico_eq_empty (by omega)]; exact Nat.zero_le _
  | succ k ih =>
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega)]
    have h1 := ih (u + 1) (by omega)
    rcases Nat.lt_or_ge u q with h | h
    · have h2 := tet_succ (q - u)
      rw [show q - u + 1 = q + 1 - u by omega] at h2
      rw [show q + 1 - (u + 1) = q - u by omega] at h1
      omega
    · rw [show q + 1 - (u + 1) = 0 by omega, show tet 0 = 0 from rfl] at h1
      rw [show q - u = 0 by omega, tri_zero]
      omega

theorem finset_sum_multiset_sum (s : Multiset ℕ) (t : Finset ℕ) (f : ℕ → ℕ → ℕ) :
    ∑ v ∈ t, (s.map fun q => f q v).sum = (s.map fun q => ∑ v ∈ t, f q v).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [Finset.sum_add_distrib, ih]

theorem multiset_sum_mono (s : Multiset ℕ) {f g : ℕ → ℕ} (h : ∀ q ∈ s, f q ≤ g q) :
    (s.map f).sum ≤ (s.map g).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons]
    exact add_le_add (h a (Multiset.mem_cons_self a s))
      (ih fun q hq => h q (Multiset.mem_cons_of_mem hq))

theorem tri_add (a b : ℕ) : tri (a + b) = tri a + tri b + a * b := by
  have h1 := two_mul_tri a
  have h2 := two_mul_tri b
  have h3 := two_mul_tri (a + b)
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 by omega)
  nlinarith

theorem tet_add_le (a b : ℕ) : tet a + tet b ≤ tet (a + b) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [← add_assoc, tet_succ, tet_succ]
    have := tri_mono (show b ≤ a + b by omega)
    omega

theorem tet_mono {a b : ℕ} (h : a ≤ b) : tet a ≤ tet b := Nat.choose_le_choose 3 (by omega)

theorem sum_tri_le (s : Multiset ℕ) : (s.map tri).sum ≤ tri s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons, tri_add]
    omega

theorem sum_tet_le (s : Multiset ℕ) : (s.map tet).sum ≤ tet s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons]
    exact (Nat.add_le_add_left ih _).trans (tet_add_le _ _)

end Sums

/-- **The long row.** The two estimates for `s` force one part `q` of the profile to exceed twice
the difference `b = p - 2 - q`. -/
theorem exists_long_row {S : Multiset ℕ} {p r s k : ℕ} (hpos : ∀ q ∈ S, 1 ≤ q)
    (hw : 2 ≤ Multiset.card S) (hp : S.sum + Multiset.card S + r ≤ p) (hk : p + 2 ≤ k)
    (hs : tri (p - 1) < s + (S.map tri).sum) (h : (k + 3) * s ≤ 3 * (S.map tet).sum) :
    ∃ (q b : ℕ) (R : Multiset ℕ), S = q ::ₘ R ∧ q + b + 2 = p ∧ 2 * b < q ∧ R.sum + r ≤ b ∧
      1 ≤ R.sum := by
  have hcard : Multiset.card S ≤ S.sum := by
    have h1 := multiset_sum_mono S (f := fun _ => 1) (g := id) hpos
    simpa using h1
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 2 := ⟨p - 2, by omega⟩
  rw [show n + 2 - 1 = n + 1 by omega] at hs
  have htri := two_mul_tri (n + 1)
  obtain ⟨q, hq, hqn⟩ : ∃ q ∈ S, n < 2 * q := by
    by_contra! hsmall
    have h1 : 4 * (S.map tri).sum ≤ (n + 2) * S.sum := by
      have h2 := multiset_sum_mono S (f := fun q => 4 * tri q) (g := fun q => (n + 2) * q)
        fun q hq => by
          have h3 := two_mul_tri q
          have h4 := hsmall q hq
          nlinarith
      rwa [Multiset.sum_map_mul_left, Multiset.sum_map_mul_left, Multiset.map_id'] at h2
    have h2 : 24 * (S.map tet).sum ≤ n ^ 2 * S.sum := by
      have h2 := multiset_sum_mono S (f := fun q => 24 * tet q) (g := fun q => n ^ 2 * q)
        fun q hq => by
          have h3 := six_mul_tet q
          have h4 := hsmall q hq
          have h5 : (2 * q) ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left h4 2
          nlinarith
      rwa [Multiset.sum_map_mul_left, Multiset.sum_map_mul_left, Multiset.map_id'] at h2
    have h3 : S.sum ≤ n := by omega
    have h4 : (n + 2) * S.sum ≤ (n + 2) * n := Nat.mul_le_mul_left _ h3
    have h5 : n ^ 2 * S.sum ≤ n ^ 2 * n := Nat.mul_le_mul_left _ h3
    have h6 : (n + 7) * s ≤ (k + 3) * s := Nat.mul_le_mul_right _ (by omega)
    have h7 : n ^ 2 < 4 * s := by nlinarith
    nlinarith
  obtain ⟨R, rfl⟩ := Multiset.exists_cons_of_mem hq
  rw [Multiset.sum_cons, Multiset.card_cons] at hp
  rw [Multiset.card_cons] at hw
  rw [Multiset.map_cons, Multiset.sum_cons] at hs h
  have hR : Multiset.card R ≤ R.sum := by
    have h1 := multiset_sum_mono R (f := fun _ => 1) (g := id)
      fun q hq => hpos q (Multiset.mem_cons_of_mem hq)
    simpa using h1
  obtain ⟨b, rfl⟩ : ∃ b, n = q + b := ⟨n - q, by omega⟩
  refine ⟨q, b, R, rfl, rfl, ?_, by omega, by omega⟩
  by_contra! hqb
  have h1 := (sum_tri_le R).trans (tri_mono (show R.sum ≤ b by omega))
  have h2 := (sum_tet_le R).trans (tet_mono (show R.sum ≤ b by omega))
  have h3 := two_mul_tri q
  have h4 := two_mul_tri b
  have h5 := six_mul_tet q
  have h6 := six_mul_tet b
  have h7 : (q + b + 7) * s ≤ (k + 3) * s := Nat.mul_le_mul_right _ (by omega)
  have h8 : q * b + q + b + 1 < s := by nlinarith
  have h9 : 2 * (q + b + 7) * (q * b) ≤ 2 * ((q + b + 7) * s) := by
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
  have h10 : 2 * (q + b) * (q * b) < q ^ 3 + b ^ 3 := by nlinarith
  have h11 : b < q := by omega
  zify at h10 hqb h11
  have h12 : (0 : ℤ) ≤ (q + b) * ((2 * b - q) * (q - b) + b * b) := by
    have : (0 : ℤ) ≤ (2 * b - q) * (q - b) := mul_nonneg (by linarith) (by linarith)
    positivity
  nlinarith

/-- The upper bound for `s` in terms of the profile. -/
theorem s_le {q β s k : ℕ} {R : Multiset ℕ} (hβ : R.sum = β)
    (h : (k + 3) * s ≤ 3 * ((q ::ₘ R).map tet).sum) : 2 * ((k + 3) * s) ≤ q ^ 3 + β ^ 3 := by
  subst hβ
  rw [Multiset.map_cons, Multiset.sum_cons] at h
  have h2 := sum_tet_le R
  have h5 := six_mul_tet q
  have h6 := six_mul_tet R.sum
  omega

section Contraction

variable {δ : ℕ → ℕ} {k : ℕ}

/-- The sequence `δ` decreases as soon as it leaves its maximal values `l + 1`. -/
theorem min_le_of_step (h : ∀ l < k, min (l + 1) (δ (l + 1)) ≤ δ l) {v l : ℕ} (hvl : v ≤ l)
    (hl : l ≤ k) : min (v + 1) (δ l) ≤ δ v := by
  induction hvl with
  | refl => omega
  | step hm ih =>
    rename_i m
    have h1 := ih (by omega)
    have h2 := h m (by omega)
    have : v ≤ m := hm
    rw [Nat.succ_eq_add_one]
    omega

theorem sum_min_eq (l d : ℕ) (hd : d ≤ l + 2) :
    (l + 1) * d ≤ 2 * ∑ v ∈ Finset.range (l + 1), min (v + 1) d := by
  induction l with
  | zero =>
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    omega
  | succ l ih =>
    rw [Finset.sum_range_succ]
    rcases Nat.lt_or_ge (l + 2) d with h | h
    · obtain rfl : d = l + 3 := by omega
      have h1 := ih
      have h2 : ∀ n, 2 * ∑ v ∈ Finset.range n, (v + 1) = n * (n + 1) := by
        intro n
        induction n with
        | zero => rfl
        | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
      have h3 : ∑ v ∈ Finset.range (l + 1), min (v + 1) (l + 3) =
          ∑ v ∈ Finset.range (l + 1), (v + 1) :=
        Finset.sum_congr rfl fun v hv => by have := Finset.mem_range.1 hv; omega
      rw [h3, min_eq_left (by omega), Nat.mul_add 2, h2]
      nlinarith
    · have := ih h
      rw [min_eq_right (by omega)]
      nlinarith

/-- The normalized partial sums of `δ` do not increase. -/
theorem partial_sum_step (h : ∀ l < k, min (l + 1) (δ (l + 1)) ≤ δ l)
    (hle : ∀ l ≤ k, δ l ≤ l + 1) {l : ℕ} (hl : l < k) :
    (l + 1) * ∑ v ∈ Finset.range (l + 2), δ v ≤ (l + 3) * ∑ v ∈ Finset.range (l + 1), δ v := by
  rw [Finset.sum_range_succ]
  have h1 := sum_min_eq l (δ (l + 1)) (hle _ hl)
  have h2 : ∑ v ∈ Finset.range (l + 1), min (v + 1) (δ (l + 1)) ≤
      ∑ v ∈ Finset.range (l + 1), δ v :=
    Finset.sum_le_sum fun v hv => min_le_of_step h (by have := Finset.mem_range.1 hv; omega) hl
  nlinarith

/-- The partial sums dominate the proportional part of the last one. -/
theorem partial_sum_le {x : ℕ → ℕ} (h : ∀ l < k, (l + 1) * x (l + 1) ≤ (l + 3) * x l) {l m : ℕ}
    (hlm : l ≤ m) (hm : m ≤ k) : tri (l + 1) * x m ≤ tri (m + 1) * x l := by
  induction hlm with
  | refl => rfl
  | step hm' ih =>
    rename_i m
    have h1 := ih (by omega)
    have h2 := h m (by omega)
    have h3 := two_mul_tri (m + 1)
    have h4 := two_mul_tri (m + 1 + 1)
    have h5 : (m + 1) * tri (m + 1 + 1) = (m + 3) * tri (m + 1) := by nlinarith
    apply Nat.le_of_mul_le_mul_left (c := m + 1) _ (by omega)
    calc (m + 1) * (tri (l + 1) * x (m + 1)) = tri (l + 1) * ((m + 1) * x (m + 1)) := by ring
      _ ≤ tri (l + 1) * ((m + 3) * x m) := Nat.mul_le_mul_left _ h2
      _ = (m + 3) * (tri (l + 1) * x m) := by ring
      _ ≤ (m + 3) * (tri (m + 1) * x l) := Nat.mul_le_mul_left _ h1
      _ = (m + 1) * (tri (m + 1 + 1) * x l) := by rw [← mul_assoc, ← h5, mul_assoc]

theorem sum_partial_le {x : ℕ → ℕ} (h : ∀ l < k, (l + 1) * x (l + 1) ≤ (l + 3) * x l) :
    (k + 3) * x k ≤ 3 * ∑ l ∈ Finset.range (k + 1), x l := by
  have h1 : ∀ n, 3 * ∑ l ∈ Finset.range n, tri (l + 1) = (n + 2) * tri n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      have h3 := two_mul_tri n
      have h4 := two_mul_tri (n + 1)
      nlinarith
  have h2 : (∑ l ∈ Finset.range (k + 1), tri (l + 1)) * x k ≤
      tri (k + 1) * ∑ l ∈ Finset.range (k + 1), x l := by
    rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_le_sum fun l hl =>
      partial_sum_le h (by have := Finset.mem_range.1 hl; omega) le_rfl
  have h3 : 0 < tri (k + 1) := by rw [tri_succ]; omega
  apply Nat.le_of_mul_le_mul_left (c := tri (k + 1)) _ h3
  calc tri (k + 1) * ((k + 3) * x k) = ((k + 1 + 2) * tri (k + 1)) * x k := by ring
    _ = 3 * ((∑ l ∈ Finset.range (k + 1), tri (l + 1)) * x k) := by rw [← h1]; ring
    _ ≤ 3 * (tri (k + 1) * ∑ l ∈ Finset.range (k + 1), x l) := Nat.mul_le_mul_left _ h2
    _ = _ := by ring

/-- A lower bound for the sum of all partial sums, when the last one contains `b` full rows. -/
theorem sum_rows_le {b D : ℕ} (h : ∀ l < k, min (l + 1) (δ (l + 1)) ≤ δ l) (hD : D ≤ k)
    (hb : ∑ v ∈ Finset.range (D + 1), min (v + 1) b ≤ ∑ v ∈ Finset.range (k + 1), δ v) :
    ∑ l ∈ Finset.range (D + 1), ∑ v ∈ Finset.range (l + 1), min (v + 1) b ≤
      ∑ l ∈ Finset.range (k + 1), ∑ v ∈ Finset.range (l + 1), δ v := by
  have key : ∀ j ≤ D, ∑ v ∈ Finset.range (D - j + 1), min (v + 1) b ≤
      ∑ v ∈ Finset.range (k - j + 1), δ v := by
    intro j
    induction j with
    | zero => exact fun _ => hb
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      by_contra! h2
      rw [show D - j + 1 = D - (j + 1) + 1 + 1 by omega,
        show k - j + 1 = k - (j + 1) + 1 + 1 by omega, Finset.sum_range_succ,
        Finset.sum_range_succ (n := k - (j + 1) + 1)] at h1
      have h3 : min (D - (j + 1) + 1 + 1) b < δ (k - (j + 1) + 1) := by omega
      have h4 : ∑ v ∈ Finset.range (D - (j + 1) + 1), min (v + 1) b ≤
          ∑ v ∈ Finset.range (D - (j + 1) + 1), δ v := Finset.sum_le_sum fun v hv => by
        have h5 := Finset.mem_range.1 hv
        have h6 := min_le_of_step h (show v ≤ k - (j + 1) + 1 by omega) (by omega)
        omega
      have h5 : ∑ v ∈ Finset.range (D - (j + 1) + 1), δ v ≤
          ∑ v ∈ Finset.range (k - (j + 1) + 1), δ v :=
        Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
      omega
  rw [← Finset.sum_range_reflect, ← Finset.sum_range_reflect (n := k + 1)]
  refine le_trans (Finset.sum_le_sum fun j hj => ?_)
    (Finset.sum_le_sum_of_subset (Finset.range_mono (show D + 1 ≤ k + 1 by omega)))
  have h1 := Finset.mem_range.1 hj
  have h2 := key j (by omega)
  rwa [show D + 1 - 1 - j = D - j by omega, show k + 1 - 1 - j = k - j by omega]

end Contraction

end GorensteinFourSI
