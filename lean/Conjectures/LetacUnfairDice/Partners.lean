import Conjectures.LetacUnfairDice.Basic

/-!
# Differences, weight classes and collisions
-/

namespace LetacUnfairDice

open Finset

lemma triple_alg (s1 s2 s3 t1 t2 t3 : ℝ) (h12 : s1 * t2 + s2 * t1 = 1)
    (h13 : s1 * t3 + s3 * t1 = 1) (h23 : s2 * t3 + s3 * t2 = 1) :
    (2 * s1 * t1) * (2 * s2 * t2) * (2 * s3 * t3) + 2 - 2 * s1 * t1 - 2 * s2 * t2
      - 2 * s3 * t3 = 0 := by
  linear_combination
    (-2 * (s1 * t3 + s3 * t1) * (s2 * t3 + s3 * t2) + 2 * s3 * t3 * (s1 * t2 + s2 * t1 + 1)) * h12
    + (-2 * (s2 * t3 + s3 * t2) + 2 * s2 * t2 * (s1 * t3 + s3 * t1 + 1)) * h13
    + (-2 + 2 * s1 * t1 * (s2 * t3 + s3 * t2 + 1)) * h23

lemma inv_rel (u1 u2 u3 : ℝ) (h1 : u1 ≠ 0) (h2 : u2 ≠ 0) (h3 : u3 ≠ 0)
    (h : (u1 + 1) * (u2 + 1) * (u3 + 1) + 2 - (u1 + 1) - (u2 + 1) - (u3 + 1) = 0) :
    u1⁻¹ + u2⁻¹ + u3⁻¹ + 1 = 0 := by
  field_simp
  linear_combination h

namespace Setup

variable (W : Setup)

/-- At most three pairs share a difference. -/
lemma four_diff {i1 i2 i3 i4 j1 j2 j3 j4 : ℤ} (hi1 : i1 ∈ W.S) (hi2 : i2 ∈ W.S) (hi3 : i3 ∈ W.S)
    (hi4 : i4 ∈ W.S) (hj1 : j1 ∈ W.T) (hj2 : j2 ∈ W.T) (hj3 : j3 ∈ W.T) (hj4 : j4 ∈ W.T)
    (h12 : i1 ≠ i2) (h13 : i1 ≠ i3) (h14 : i1 ≠ i4) (h23 : i2 ≠ i3) (h24 : i2 ≠ i4)
    (h34 : i3 ≠ i4) (d2 : i2 - j2 = i1 - j1) (d3 : i3 - j3 = i1 - j1) (d4 : i4 - j4 = i1 - j1) :
    False := by
  have cross : ∀ {i i' j j' : ℤ}, i ∈ W.S → i' ∈ W.S → j ∈ W.T → j' ∈ W.T → i ≠ i' →
      i - j = i' - j' → W.a i * W.b j' + W.a i' * W.b j = 1 := by
    intro i i' j j' hi hi' hj hj' hne hd
    exact W.exhaust hi hj' hi' hj (by simp [hne]) (by linarith)
  have c12 := cross hi1 hi2 hj1 hj2 h12 (by linarith)
  have c13 := cross hi1 hi3 hj1 hj3 h13 (by linarith)
  have c14 := cross hi1 hi4 hj1 hj4 h14 (by linarith)
  have c23 := cross hi2 hi3 hj2 hj3 h23 (by linarith)
  have c24 := cross hi2 hi4 hj2 hj4 h24 (by linarith)
  have c34 := cross hi3 hi4 hj3 hj4 h34 (by linarith)
  have nh : ∀ {i j : ℤ}, i ∈ W.S → j ∈ W.T → 2 * W.a i * W.b j - 1 ≠ 0 := by
    intro i j hi hj h
    exact ne_half_of_integral ((W.int_a hi).mul (W.int_b hj)) (by linarith)
  have pos : ∀ {i j : ℤ}, i ∈ W.S → j ∈ W.T → -1 < 2 * W.a i * W.b j - 1 := by
    intro i j hi hj; have := W.prod_pos hi hj; linarith
  set u1 := 2 * W.a i1 * W.b j1 - 1
  set u2 := 2 * W.a i2 * W.b j2 - 1
  set u3 := 2 * W.a i3 * W.b j3 - 1
  set u4 := 2 * W.a i4 * W.b j4 - 1
  have t123 := triple_alg _ _ _ _ _ _ c12 c13 c23
  have t124 := triple_alg _ _ _ _ _ _ c12 c14 c24
  have t134 := triple_alg _ _ _ _ _ _ c13 c14 c34
  have t234 := triple_alg _ _ _ _ _ _ c23 c24 c34
  have e123 := inv_rel u1 u2 u3 (nh hi1 hj1) (nh hi2 hj2) (nh hi3 hj3) (by
    simp only [u1, u2, u3]; linear_combination t123)
  have e124 := inv_rel u1 u2 u4 (nh hi1 hj1) (nh hi2 hj2) (nh hi4 hj4) (by
    simp only [u1, u2, u4]; linear_combination t124)
  have e134 := inv_rel u1 u3 u4 (nh hi1 hj1) (nh hi3 hj3) (nh hi4 hj4) (by
    simp only [u1, u3, u4]; linear_combination t134)
  have e234 := inv_rel u2 u3 u4 (nh hi2 hj2) (nh hi3 hj3) (nh hi4 hj4) (by
    simp only [u2, u3, u4]; linear_combination t234)
  have hinv : u1⁻¹ = -1 / 3 := by linarith
  have : u1 = -3 := by
    have := congrArg (·⁻¹) hinv
    simp only [inv_inv] at this
    rw [this]; norm_num
  have := pos hi1 hj1
  linarith

/-- Weight classes. -/
noncomputable def A (s : ℝ) : Finset ℤ := W.S.filter (fun i => W.a i = s)
noncomputable def B (t : ℝ) : Finset ℤ := W.T.filter (fun j => W.b j = t)

lemma mem_A {s : ℝ} {i : ℤ} : i ∈ W.A s ↔ i ∈ W.S ∧ W.a i = s := by simp [A]
lemma mem_B {t : ℝ} {j : ℤ} : j ∈ W.B t ↔ j ∈ W.T ∧ W.b j = t := by simp [B]

/-- Sums are unique between two weight classes. -/
lemma class_sum {i j i' j' : ℤ} (hi : i ∈ W.S) (hj : j ∈ W.T) (hi' : i' ∈ W.S) (hj' : j' ∈ W.T)
    (ha : W.a i = W.a i') (hb : W.b j = W.b j') (hs : i + j = i' + j') : i = i' ∧ j = j' := by
  by_contra hne
  have hne' : (i, j) ≠ (i', j') := by
    intro h; apply hne; exact ⟨(Prod.mk.inj h).1, (Prod.mk.inj h).2⟩
  have := W.exhaust hi hj hi' hj' hne' hs
  rw [← ha, ← hb] at this
  exact ne_half_of_integral ((W.int_a hi).mul (W.int_b hj)) (by linarith)

/-- Differences are unique between two weight classes. -/
lemma class_diff {i j i' j' : ℤ} (hi : i ∈ W.S) (hj : j ∈ W.T) (hi' : i' ∈ W.S) (hj' : j' ∈ W.T)
    (ha : W.a i = W.a i') (hb : W.b j = W.b j') (hd : i - j = i' - j') : i = i' ∧ j = j' := by
  have := W.class_sum hi hj' hi' hj ha hb.symm (by linarith)
  exact ⟨this.1, this.2.symm⟩

lemma lt_one_of_ne {i j : ℤ} (hi : i ∈ W.S) (hj : j ∈ W.T) (h : W.a i < 1) :
    W.a i * W.b j < 1 := by
  have := W.hb1 j hj; have := W.hb0 j hj; have := W.ha0 i hi; nlinarith

lemma lt_one_of_ne' {i j : ℤ} (hi : i ∈ W.S) (hj : j ∈ W.T) (h : W.b j < 1) :
    W.a i * W.b j < 1 := by
  have := W.ha1 i hi; have := W.hb0 j hj; have := W.ha0 i hi; nlinarith

/-- Two inputs in a fractional row with the same image. -/
lemma collision {i j k p q h : ℤ} (hi : i ∈ W.S) (hai : W.a i < 1) (hj : j ∈ W.T) (hk : k ∈ W.T)
    (hjk : j ≠ k) (h1 : W.pt (i, j) = (p, h)) (h2 : W.pt (i, k) = (q, h)) :
    p ≠ q ∧ W.pt (p, k) = (q, j) ∧ W.a p * W.b k + W.a q * W.b j = 1 ∧
    W.b h = W.b j + W.b k - 2 * W.a i * W.b j * W.b k ∧ W.b j ≠ W.b k ∧ W.a p ≠ W.a q := by
  obtain ⟨hp, hh, hs1, hw1, -, -⟩ := W.pt_row hi hj (W.lt_one_of_ne hi hj hai) h1
  obtain ⟨hq, -, hs2, hw2, -, -⟩ := W.pt_row hi hk (W.lt_one_of_ne hi hk hai) h2
  have hpq : p ≠ q := by rintro rfl; apply hjk; linarith
  have hcross : W.a p * W.b k + W.a q * W.b j = 1 :=
    W.exhaust hp hk hq hj (by simp [hpq]) (by linarith)
  have hpt : W.pt (p, k) = (q, j) := W.pt_eq hp hk hq hj (by simp [hpq]) (by linarith)
  have hbh0 := W.hb0 h hh
  have hform : W.b h = W.b j + W.b k - 2 * W.a i * W.b j * W.b k := by
    have : W.b h * (W.a p * W.b k + W.a q * W.b j) = W.b h := by rw [hcross, mul_one]
    linear_combination (-1) * this + W.b k * hw1 + W.b j * hw2
  have hbjk : W.b j ≠ W.b k := by
    intro he
    have hapq : W.a p = W.a q := by
      have : W.a p * W.b h = W.a q * W.b h := by rw [hw1, hw2, he]
      exact mul_right_cancel₀ hbh0.ne' this
    rw [hapq, he] at hcross
    exact ne_half_of_integral ((W.int_a hq).mul (W.int_b hk)) (by linarith)
  have hapq : W.a p ≠ W.a q := by
    intro he
    apply hbjk
    have : W.a i * W.b j = W.a i * W.b k := by
      have : W.a p * W.b h = W.a q * W.b h := by rw [he]
      linarith
    exact mul_left_cancel₀ (W.ha0 i hi).ne' this
  exact ⟨hpq, hpt, hcross, hform, hbjk, hapq⟩

/-- No image of a fractional row has three inputs. -/
lemma no_three {i j k l p q r h : ℤ} (hi : i ∈ W.S) (hai : W.a i < 1) (hj : j ∈ W.T)
    (hk : k ∈ W.T) (hl : l ∈ W.T) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    (h1 : W.pt (i, j) = (p, h)) (h2 : W.pt (i, k) = (q, h)) (h3 : W.pt (i, l) = (r, h)) :
    False := by
  obtain ⟨hp, hh, hs1, -, hpi, -⟩ := W.pt_row hi hj (W.lt_one_of_ne hi hj hai) h1
  obtain ⟨hq, -, hs2, -, hqi, -⟩ := W.pt_row hi hk (W.lt_one_of_ne hi hk hai) h2
  obtain ⟨hr, -, hs3, -, hri, -⟩ := W.pt_row hi hl (W.lt_one_of_ne hi hl hai) h3
  have hpq := (W.collision hi hai hj hk hjk h1 h2).1
  have hpr := (W.collision hi hai hj hl hjl h1 h3).1
  have hqr := (W.collision hi hai hk hl hkl h2 h3).1
  exact W.four_diff hi hp hq hr hh hj hk hl (Ne.symm hpi) (Ne.symm hqi) (Ne.symm hri) hpq hpr hqr
    (by linarith) (by linarith) (by linarith)

/-- Two inputs in a fractional column with the same image. -/
lemma collision_col {c i1 i2 p h1 h2 : ℤ} (hc : c ∈ W.T) (hbc : W.b c < 1) (hi1 : i1 ∈ W.S)
    (hi2 : i2 ∈ W.S) (hne : i1 ≠ i2) (e1 : W.pt (i1, c) = (p, h1)) (e2 : W.pt (i2, c) = (p, h2)) :
    h1 ≠ h2 ∧ W.pt (i1, h2) = (i2, h1) ∧ W.a i1 * W.b h2 + W.a i2 * W.b h1 = 1 ∧
    W.a p = W.a i1 + W.a i2 - 2 * W.b c * W.a i1 * W.a i2 ∧ W.a i1 ≠ W.a i2 ∧
    W.b h1 ≠ W.b h2 := by
  obtain ⟨hp, hh1, hs1, hw1, -, -⟩ := W.pt_row hi1 hc (W.lt_one_of_ne' hi1 hc hbc) e1
  obtain ⟨-, hh2, hs2, hw2, -, -⟩ := W.pt_row hi2 hc (W.lt_one_of_ne' hi2 hc hbc) e2
  have hh : h1 ≠ h2 := by rintro rfl; apply hne; linarith
  have hcross : W.a i1 * W.b h2 + W.a i2 * W.b h1 = 1 :=
    W.exhaust hi1 hh2 hi2 hh1 (by simp [hne]) (by linarith)
  have hpt : W.pt (i1, h2) = (i2, h1) := W.pt_eq hi1 hh2 hi2 hh1 (by simp [hne]) (by linarith)
  have hap0 := W.ha0 p hp
  have hform : W.a p = W.a i1 + W.a i2 - 2 * W.b c * W.a i1 * W.a i2 := by
    have : W.a p * (W.a i1 * W.b h2 + W.a i2 * W.b h1) = W.a p := by rw [hcross, mul_one]
    linear_combination (-1) * this + W.a i1 * hw2 + W.a i2 * hw1
  have ha12 : W.a i1 ≠ W.a i2 := by
    intro he
    have hb : W.b h1 = W.b h2 := by
      have : W.a p * W.b h1 = W.a p * W.b h2 := by rw [hw1, hw2, he]
      exact mul_left_cancel₀ hap0.ne' this
    rw [he, hb] at hcross
    exact ne_half_of_integral ((W.int_a hi2).mul (W.int_b hh2)) (by linarith)
  have hb12 : W.b h1 ≠ W.b h2 := by
    intro he
    apply ha12
    have : W.a i1 * W.b c = W.a i2 * W.b c := by
      have : W.a p * W.b h1 = W.a p * W.b h2 := by rw [he]
      linarith
    exact mul_right_cancel₀ (W.hb0 c hc).ne' this
  exact ⟨hh, hpt, hcross, hform, ha12, hb12⟩

/-- Equality of representation counts from a partner correspondence. -/
lemma rr_eq_of_pt (Z1 Z2 : Finset (ℤ × ℤ))
    (h1 : ∀ x ∈ Z1, x.1 ∈ W.S ∧ x.2 ∈ W.T ∧ W.a x.1 * W.b x.2 < 1 ∧ W.pt x ∈ Z2)
    (h2 : ∀ y ∈ Z2, y.1 ∈ W.S ∧ y.2 ∈ W.T ∧ W.a y.1 * W.b y.2 < 1 ∧ W.pt y ∈ Z1) (m : ℤ) :
    rr Z1 m = rr Z2 m := by
  unfold rr
  apply card_nbij' W.pt W.pt
  · intro x hx
    rw [mem_coe, mem_filter] at hx ⊢
    obtain ⟨a1, a2, a3, a4⟩ := h1 x hx.1
    obtain ⟨-, -, -, hs, -⟩ := W.pt_spec a1 a2 a3
    exact ⟨a4, by rw [← hx.2]; simpa using hs⟩
  · intro y hy
    rw [mem_coe, mem_filter] at hy ⊢
    obtain ⟨a1, a2, a3, a4⟩ := h2 y hy.1
    obtain ⟨-, -, -, hs, -⟩ := W.pt_spec a1 a2 a3
    exact ⟨a4, by rw [← hy.2]; simpa using hs⟩
  · intro x hx
    rw [mem_coe, mem_filter] at hx
    obtain ⟨a1, a2, a3, -⟩ := h1 x hx.1
    simpa using W.pt_pt a1 a2 a3
  · intro y hy
    rw [mem_coe, mem_filter] at hy
    obtain ⟨a1, a2, a3, -⟩ := h2 y hy.1
    simpa using W.pt_pt a1 a2 a3

end Setup

end LetacUnfairDice
