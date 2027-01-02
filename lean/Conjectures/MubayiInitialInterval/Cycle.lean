import Conjectures.Erdos1075UniformityFour
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Gu's estimates on a cycle with small mass

The two cubics have a completed-square deficit. If the deficit is small compared with the cube of
the mass `D` of the component vertices, every weight of the two cyclic lists is at least a fixed
multiple of `D`.
-/

open Finset

namespace MubayiInitialInterval

/-! ## A potential on a periodic list -/

noncomputable def pot (x : ℝ) : ℝ := (1 - (max (1 - x) 0) ^ 2) / 2

theorem pot_step {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : pot x - pot y ≤ x * (1 - y) ^ 2 := by
  unfold pot
  rcases le_total 1 y with h1 | h1
  · rw [max_eq_right (by linarith : 1 - y ≤ 0)]
    have : 0 ≤ x * (1 - y) ^ 2 := by positivity
    nlinarith [sq_nonneg (max (1 - x) 0)]
  · rw [max_eq_left (by linarith : 0 ≤ 1 - y)]
    rcases le_total 1 x with h2 | h2
    · rw [max_eq_right (by linarith : 1 - x ≤ 0)]
      nlinarith [sq_nonneg (1 - y)]
    · rw [max_eq_left (by linarith : 0 ≤ 1 - x)]
      have h3 : 0 ≤ (1 - x) * (1 - y) * y := by
        have : 0 ≤ 1 - x := by linarith
        have : 0 ≤ 1 - y := by linarith
        positivity
      nlinarith [sq_nonneg (x - y)]

theorem cyc_bound {z : ℕ → ℝ} {N : ℕ} (hN : 0 < N) (hz : ∀ m, 0 ≤ z m)
    (hper : ∀ m, z (m + N) = z m) (hsum : 1 / 2 ≤ ∑ m ∈ range N, z m)
    (hsmall : ∃ k, z k ≤ 1 / 100) : 2 / 9 ≤ ∑ m ∈ range N, z m * (1 - z (m + 1)) ^ 2 := by
  by_cases hbig : ∃ j, 1 / 3 ≤ z j
  · obtain ⟨j, hj⟩ := hbig
    obtain ⟨k, hk⟩ := hsmall
    have hmul : ∀ q m, z (m + N * q) = z m := by
      intro q; induction q with
      | zero => intro m; simp
      | succ q ih => intro m; rw [mul_add, mul_one, ← add_assoc, hper, ih]
    have hmod : ∀ m, z (m % N) = z m := by
      intro m; conv_rhs => rw [← Nat.mod_add_div m N]
      exact (hmul _ _).symm
    obtain ⟨l, hl, hlk⟩ : ∃ l ≤ N, z (j + l) ≤ 1 / 100 := by
      have h1 := Nat.mod_lt k hN
      have h2 := Nat.mod_lt j hN
      rcases le_total (j % N) (k % N) with h | h
      · refine ⟨k % N - j % N, by omega, ?_⟩
        have e : z (j + (k % N - j % N)) = z k := by
          rw [← hmod k, ← hmul (j / N) (k % N)]
          congr 1
          have := Nat.mod_add_div j N
          omega
        rw [e]; exact hk
      · refine ⟨k % N + N - j % N, by omega, ?_⟩
        have e : z (j + (k % N + N - j % N)) = z k := by
          rw [← hmod k, ← hper (k % N), ← hmul (j / N) (k % N + N)]
          congr 1
          have := Nat.mod_add_div j N
          omega
        rw [e]; exact hk
    let t : ℕ → ℝ := fun m => z m * (1 - z (m + 1)) ^ 2
    have ht : ∀ m, 0 ≤ t m := fun m => mul_nonneg (hz m) (sq_nonneg _)
    have tel : ∀ m, pot (z j) - pot (z (j + m)) ≤ ∑ i ∈ range m, t (j + i) := by
      intro m; induction m with
      | zero => simp
      | succ m ih =>
        rw [sum_range_succ]
        have := pot_step (hz (j + m)) (hz (j + m + 1))
        change _ ≤ _ + z (j + m) * (1 - z (j + m + 1)) ^ 2
        rw [← add_assoc]; linarith
    have shift : ∀ j, ∑ i ∈ range N, t (j + i) = ∑ i ∈ range N, t i := by
      intro j; induction j with
      | zero => simp
      | succ j ih =>
        rw [← ih]
        have h1 := sum_range_succ (fun i => t (j + i)) N
        have h2 := sum_range_succ' (fun i => t (j + i)) N
        have h3 : t (j + N) = t j := by
          change z (j + N) * (1 - z (j + N + 1)) ^ 2 = z j * (1 - z (j + 1)) ^ 2
          rw [hper, show j + N + 1 = j + 1 + N by ring, hper]
        have h4 : ∑ i ∈ range N, t (j + 1 + i) = ∑ i ∈ range N, t (j + (i + 1)) :=
          sum_congr rfl fun i _ => by rw [show j + 1 + i = j + (i + 1) by ring]
        rw [h4]
        rw [add_zero] at h2
        linarith
    have h5 : ∑ i ∈ range l, t (j + i) ≤ ∑ i ∈ range N, t (j + i) :=
      sum_le_sum_of_subset_of_nonneg (range_mono hl) fun i _ _ => ht _
    have h6 : 5 / 18 ≤ pot (z j) := by
      unfold pot
      have h7 : max (1 - z j) 0 ≤ 2 / 3 := max_le (by linarith) (by norm_num)
      have h8 : 0 ≤ max (1 - z j) 0 := le_max_right _ _
      nlinarith
    have h7 : pot (z (j + l)) ≤ 1 / 100 := by
      unfold pot
      have h8 : 99 / 100 ≤ max (1 - z (j + l)) 0 := le_max_of_le_left (by linarith)
      nlinarith
    have h8 := tel l
    have h9 := shift j
    change 2 / 9 ≤ ∑ i ∈ range N, t i
    linarith
  · push Not at hbig
    have : ∑ m ∈ range N, 4 / 9 * z m ≤ ∑ m ∈ range N, z m * (1 - z (m + 1)) ^ 2 := by
      refine sum_le_sum fun m _ => ?_
      rw [mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ (hz m)
      nlinarith [hbig (m + 1)]
    rw [← mul_sum] at this
    linarith

/-! ## The two lists -/

/-- The cyclic successor. -/
def cyc {n : ℕ} (i : Fin n) : Fin n := ⟨(i.val + 1) % n, Nat.mod_lt _ i.pos⟩

theorem cyc_ne {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : cyc i ≠ i := by
  intro h
  have h1 := congrArg Fin.val h
  have h2 := i.isLt
  simp only [cyc] at h1
  rcases Nat.lt_or_ge (i.val + 1) n with h3 | h3
  · rw [Nat.mod_eq_of_lt h3] at h1; omega
  · rw [show i.val + 1 = n by omega, Nat.mod_self] at h1; omega

theorem cyc_cyc_ne {n : ℕ} (hn : 3 ≤ n) (i : Fin n) : cyc (cyc i) ≠ i := by
  intro h
  have h1 := congrArg Fin.val h
  have h2 := i.isLt
  simp only [cyc, Nat.mod_add_mod] at h1
  rcases Nat.lt_or_ge (i.val + 1 + 1) n with h3 | h3
  · rw [Nat.mod_eq_of_lt h3] at h1; omega
  · rw [Nat.mod_eq_sub_mod h3, Nat.mod_eq_of_lt (by omega)] at h1; omega

theorem cyc_inj {n : ℕ} : Function.Injective (cyc (n := n)) := by
  intro i j h
  have h1 := congrArg Fin.val h
  simp only [cyc] at h1
  have h2 : i.val ≡ j.val [MOD n] := Nat.ModEq.add_right_cancel' 1 h1
  exact Fin.ext (Nat.ModEq.eq_of_lt_of_lt h2 i.isLt j.isLt)

theorem sum_cyc {n : ℕ} (f : Fin n → ℝ) : ∑ i, f (cyc i) = ∑ i, f i :=
  (Finite.injective_iff_bijective.1 cyc_inj).sum_comp f

/-- The energy of the two lists. -/
def Eng {n : ℕ} (a b : Fin n → ℝ) (hA hB : ℝ) : ℝ :=
  ∑ i, a i * (b i - hB) ^ 2 + ∑ i, b i * (a (cyc i) - hA) ^ 2

theorem sum_double (f : ℕ → ℝ) (n : ℕ) :
    ∑ m ∈ range (2 * n), f m = ∑ i ∈ range n, (f (2 * i) + f (2 * i + 1)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [mul_add, mul_one, sum_range_succ, sum_range_succ, ih, sum_range_succ]; ring

/-- The energy bound for a list with a small relative minimum. -/
theorem eng_ge {n : ℕ} (hn : 0 < n) {a b : Fin n → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    {hA hB r : ℝ} (hr : 0 < r) (hrA : r ≤ hA) (hrB : r ≤ hB) (hA2 : hA ≤ 3 / 2)
    (hB2 : hB ≤ 3 / 2) (hs : 3 / 4 ≤ (∑ i, a i) + ∑ i, b i)
    (hsmall : ∃ i, a i ≤ hA / 100 ∨ b i ≤ hB / 100) : 2 / 9 * r ^ 3 ≤ Eng a b hA hB := by
  have hA0 : 0 < hA := hr.trans_le hrA
  have hB0 : 0 < hB := hr.trans_le hrB
  let ix : ℕ → Fin n := fun m => ⟨m % n, Nat.mod_lt _ hn⟩
  let z : ℕ → ℝ := fun m => if m % 2 = 0 then a (ix (m / 2)) / hA else b (ix (m / 2)) / hB
  have z0 : ∀ i, z (2 * i) = a (ix i) / hA := fun i => by simp [z]
  have z1 : ∀ i, z (2 * i + 1) = b (ix i) / hB := fun i => by
    have h1 : (2 * i + 1) % 2 = 1 := by omega
    have h2 : (2 * i + 1) / 2 = i := by omega
    simp [z, h1, h2]
  have ixs : ∀ i, ix (i + 1) = cyc (ix i) := fun i => by simp [ix, cyc]
  have hz : ∀ m, 0 ≤ z m := fun m => by
    simp only [z]; split_ifs
    · exact div_nonneg (ha _) hA0.le
    · exact div_nonneg (hb _) hB0.le
  have hper : ∀ m, z (m + 2 * n) = z m := fun m => by
    have h1 : (m + 2 * n) % 2 = m % 2 := by omega
    have h2 : (m + 2 * n) / 2 = m / 2 + n := by omega
    simp [z, h1, h2, ix]
  have sf : ∀ f : Fin n → ℝ, ∑ i ∈ range n, f (ix i) = ∑ i, f i := fun f => by
    rw [← Fin.sum_univ_eq_sum_range fun i => f (ix i)]
    refine sum_congr rfl fun i _ => ?_
    congr 1; exact Fin.ext (Nat.mod_eq_of_lt i.isLt)
  have hsum : 1 / 2 ≤ ∑ m ∈ range (2 * n), z m := by
    rw [sum_double]
    simp only [z0, z1, sum_add_distrib]
    rw [sf fun i => a i / hA, sf fun i => b i / hB, ← sum_div, ← sum_div]
    have g1 : (∑ i, a i) * (2 / 3) ≤ (∑ i, a i) / hA := by
      rw [div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_left ?_ (sum_nonneg fun i _ => ha i)
      rw [le_inv_comm₀ (by norm_num) hA0]; linarith
    have g2 : (∑ i, b i) * (2 / 3) ≤ (∑ i, b i) / hB := by
      rw [div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_left ?_ (sum_nonneg fun i _ => hb i)
      rw [le_inv_comm₀ (by norm_num) hB0]; linarith
    linarith
  have hsm : ∃ k, z k ≤ 1 / 100 := by
    obtain ⟨i, hi | hi⟩ := hsmall
    · refine ⟨2 * i.val, ?_⟩
      rw [z0, show ix i.val = i from Fin.ext (Nat.mod_eq_of_lt i.isLt), div_le_iff₀ hA0]; linarith
    · refine ⟨2 * i.val + 1, ?_⟩
      rw [z1, show ix i.val = i from Fin.ext (Nat.mod_eq_of_lt i.isLt), div_le_iff₀ hB0]; linarith
  have key := cyc_bound (by omega) hz hper hsum hsm
  rw [sum_double] at key
  have e1 : ∑ i ∈ range n, (z (2 * i) * (1 - z (2 * i + 1)) ^ 2
      + z (2 * i + 1) * (1 - z (2 * i + 1 + 1)) ^ 2)
      = ∑ i, (a i / hA * (1 - b i / hB) ^ 2 + b i / hB * (1 - a (cyc i) / hA) ^ 2) := by
    rw [← sf fun i => a i / hA * (1 - b i / hB) ^ 2 + b i / hB * (1 - a (cyc i) / hA) ^ 2]
    refine sum_congr rfl fun i _ => ?_
    rw [z0, z1, show 2 * i + 1 + 1 = 2 * (i + 1) by ring, z0, ixs]
  rw [e1] at key
  have h3 : ∀ x y : ℝ, r ≤ x → r ≤ y → r ^ 3 ≤ x * y ^ 2 := by
    intro x y hx hy
    calc r ^ 3 = r * r ^ 2 := by ring
      _ ≤ x * y ^ 2 := mul_le_mul hx (pow_le_pow_left₀ hr.le hy 2) (by positivity) (by linarith)
  have h4 : r ^ 3 * ∑ i, (a i / hA * (1 - b i / hB) ^ 2 + b i / hB * (1 - a (cyc i) / hA) ^ 2)
      ≤ Eng a b hA hB := by
    unfold Eng
    rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    have g1 : a i * (b i - hB) ^ 2 = (hA * hB ^ 2) * (a i / hA * (1 - b i / hB) ^ 2) := by
      field_simp; ring
    have g2 : b i * (a (cyc i) - hA) ^ 2
        = (hB * hA ^ 2) * (b i / hB * (1 - a (cyc i) / hA) ^ 2) := by
      field_simp; ring
    rw [g1, g2, mul_add]
    exact add_le_add
      (mul_le_mul_of_nonneg_right (h3 _ _ hrA hrB)
        (mul_nonneg (div_nonneg (ha i) hA0.le) (sq_nonneg _)))
      (mul_le_mul_of_nonneg_right (h3 _ _ hrB hrA)
        (mul_nonneg (div_nonneg (hb i) hB0.le) (sq_nonneg _)))
  have := mul_le_mul_of_nonneg_left key (by positivity : 0 ≤ r ^ 3)
  linarith

/-- **Every cyclic weight is comparable to `D`.** -/
theorem weights_lower {n : ℕ} (hn : 0 < n) {a b : Fin n → ℝ} (ha : ∀ i, 0 ≤ a i)
    (hb : ∀ i, 0 ≤ b i) {c D : ℝ} (hc : 0 ≤ c) (hD : 0 < D)
    (hsum : (∑ i, a i) + (∑ i, b i) + c + D = 3)
    (hE : D / 3 * (|∑ i, a i - 1| + |∑ i, b i - 1|) ^ 2
      + Eng a b (D + (∑ i, a i - 1) + (∑ i, b i - 1) / 2)
          (D + (∑ i, b i - 1) + (∑ i, a i - 1) / 2) < D ^ 3 / 10) :
    |∑ i, a i - 1| + |∑ i, b i - 1| < 11 / 20 * D ∧
      ∀ i, 9 * D / 2000 < a i ∧ 9 * D / 2000 < b i := by
  set A := ∑ i, a i
  set B := ∑ i, b i
  set S := |A - 1| + |B - 1| with hS
  set hA := D + (A - 1) + (B - 1) / 2 with hhA
  set hB := D + (B - 1) + (A - 1) / 2 with hhB
  have hS0 : 0 ≤ S := by positivity
  have a1 := abs_le.1 (le_refl |A - 1|)
  have b1 := abs_le.1 (le_refl |B - 1|)
  have hE0 : 0 ≤ Eng a b hA hB := add_nonneg
    (sum_nonneg fun i _ => mul_nonneg (ha i) (sq_nonneg _))
    (sum_nonneg fun i _ => mul_nonneg (hb i) (sq_nonneg _))
  have hSD : S < 11 / 20 * D := by
    by_contra h
    push Not at h
    have h1 : (11 / 20 * D) ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ (by positivity) h 2
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ D / 3)
    have h3 : 0 < D ^ 3 := by positivity
    nlinarith
  refine ⟨hSD, ?_⟩
  have ha0 := abs_nonneg (A - 1)
  have hb0 := abs_nonneg (B - 1)
  have hD2 : D ≤ 20 / 9 := by linarith
  have hAB : 3 / 4 ≤ A + B := by linarith
  have rA : D - S ≤ hA := by linarith
  have rB : D - S ≤ hB := by linarith
  have hA0 : 0 ≤ A := sum_nonneg fun i _ => ha i
  have hB0 : 0 ≤ B := sum_nonneg fun i _ => hb i
  have hA2 : hA ≤ 3 / 2 := by linarith
  have hB2 : hB ≤ 3 / 2 := by linarith
  have hr : 0 < D - S := by linarith
  by_contra hcon
  have hsmall : ∃ i, a i ≤ hA / 100 ∨ b i ≤ hB / 100 := by
    push Not at hcon
    obtain ⟨i, hi⟩ := hcon
    by_cases h : 9 * D / 2000 < a i
    · exact ⟨i, Or.inr (by have := hi h; linarith)⟩
    · push Not at h; exact ⟨i, Or.inl (by linarith)⟩
  have h1 := eng_ge hn ha hb hr rA rB hA2 hB2 hAB hsmall
  -- compare `ρ² / 3 + 2 (1 - ρ)³ / 9` with `1 / 10`
  obtain ⟨ρ, hρ⟩ : ∃ ρ, S = ρ * D := ⟨S / D, by field_simp⟩
  have hρ0 : 0 ≤ ρ := by
    by_contra h; push Not at h
    have := mul_neg_of_neg_of_pos h hD; linarith
  have hρ1 : ρ < 11 / 20 := by
    rw [hρ] at hSD; exact lt_of_mul_lt_mul_right hSD hD.le
  have h2 : 1 / 10 < ρ ^ 2 / 3 + 2 / 9 * (1 - ρ) ^ 3 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hρ1.le) (sq_nonneg (ρ - 38 / 100)),
      sq_nonneg (ρ - 38 / 100)]
  have h3 := mul_lt_mul_of_pos_right h2 (by positivity : 0 < D ^ 3)
  rw [hρ] at h1 hE
  nlinarith

end MubayiInitialInterval
