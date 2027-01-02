import Conjectures.Erdos132RareDistances.Rotation

/-!
# Separated chains with a common incident length

An exposed set has a strict supporting line at each of its points.  A chain is an exposed set whose
supporting lines, after one rotation, all have slope at most `1 / √3` in absolute value.
-/

namespace Erdos132RareDistances

open Finset

noncomputable section
open Classical

/-- Every point of `Q` is the unique maximizer on `Q` of some linear functional. -/
def Exposed (Q : Finset ℂ) : Prop := ∀ x ∈ Q, ∃ ν : ℂ, ∀ z ∈ Q, z ≠ x →
  ν.re * (z.re - x.re) + ν.im * (z.im - x.im) < 0

/-- A convex chain of bounded slope in a rotated frame. -/
def Chain (Q : Finset ℂ) : Prop := ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ x ∈ Q, ∃ t : ℝ, 3 * t ^ 2 ≤ 1 ∧
  ∀ z ∈ Q, z ≠ x → (u * (z - x)).im < t * (u * (z - x)).re

theorem Exposed.subset {Q Q' : Finset ℂ} (h : Exposed Q) (hs : Q' ⊆ Q) : Exposed Q' := fun x hx => by
  obtain ⟨ν, hν⟩ := h x (hs hx); exact ⟨ν, fun z hz => hν z (hs hz)⟩

theorem Chain.subset {Q Q' : Finset ℂ} (h : Chain Q) (hs : Q' ⊆ Q) : Chain Q' := by
  obtain ⟨u, hu, h⟩ := h
  refine ⟨u, hu, fun x hx => ?_⟩
  obtain ⟨t, ht, h⟩ := h x (hs hx); exact ⟨t, ht, fun z hz => h z (hs hz)⟩

theorem Chain.exposed {Q : Finset ℂ} (h : Chain Q) : Exposed Q := by
  obtain ⟨u, -, h⟩ := h
  intro x hx
  obtain ⟨t, -, h⟩ := h x hx
  refine ⟨⟨u.im - t * u.re, u.re + t * u.im⟩, fun z hz hzx => ?_⟩
  have := h z hz hzx
  simp only [Complex.mul_im, Complex.mul_re, Complex.sub_re, Complex.sub_im] at this ⊢
  linarith

/-- The six rotations by multiples of sixty degrees. -/
def six : Fin 6 → ℂ := ![⟨1, 0⟩, ⟨1 / 2, √3 / 2⟩, ⟨-1 / 2, √3 / 2⟩, ⟨-1, 0⟩, ⟨-1 / 2, -(√3 / 2)⟩,
  ⟨1 / 2, -(√3 / 2)⟩]

theorem norm_six (k : Fin 6) : ‖six k‖ = 1 := by
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have : Complex.normSq (six k) = 1 := by
    fin_cases k <;> simp [six, Complex.normSq_apply] <;> nlinarith
  rw [Complex.norm_def, this, Real.sqrt_one]

theorem exists_six (a b : ℝ) (h : 0 < a ^ 2 + b ^ 2) :
    ∃ k : Fin 6, 0 < (six k * ⟨a, b⟩).im ∧ 3 * (six k * ⟨a, b⟩).re ^ 2 ≤ (six k * ⟨a, b⟩).im ^ 2 := by
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hs : 0 < √3 := by positivity
  have key : ∀ x y : ℝ, 0 < x ^ 2 + y ^ 2 → 3 * x ^ 2 ≤ y ^ 2 → y ≠ 0 := by
    intro x y h1 h2 h0; rw [h0] at h1 h2; nlinarith
  rcases le_or_gt (b ^ 2) (√3 * (a * b)) with h1 | h1
  · have c : 3 * ((1 / 2) * a - √3 / 2 * b) ^ 2 ≤ ((1 / 2) * b + √3 / 2 * a) ^ 2 := by
      nlinarith [mul_pos hs hs]
    have d := key _ _ (by nlinarith) c
    rcases lt_or_gt_of_ne d with d | d
    · exact ⟨4, by simp [six, Complex.mul_im]; linarith, by
        simp [six, Complex.mul_im, Complex.mul_re]; nlinarith⟩
    · exact ⟨1, by simp [six, Complex.mul_im]; linarith, by
        simp [six, Complex.mul_im, Complex.mul_re]; nlinarith⟩
  rcases le_or_gt (b ^ 2) (-(√3 * (a * b))) with h2 | h2
  · have c : 3 * ((-1 / 2) * a - √3 / 2 * b) ^ 2 ≤ ((-1 / 2) * b + √3 / 2 * a) ^ 2 := by
      nlinarith [mul_pos hs hs]
    have d := key _ _ (by nlinarith) c
    rcases lt_or_gt_of_ne d with d | d
    · exact ⟨5, by simp [six, Complex.mul_im]; linarith, by
        simp [six, Complex.mul_im, Complex.mul_re]; nlinarith⟩
    · exact ⟨2, by simp [six, Complex.mul_im]; linarith, by
        simp [six, Complex.mul_im, Complex.mul_re]; nlinarith⟩
  have c : 3 * a ^ 2 ≤ b ^ 2 := by
    have h4 : (√3 * (a * b)) ^ 2 ≤ (b ^ 2) ^ 2 := sq_le_sq' (by linarith) h1.le
    have h5 : 3 * a ^ 2 * b ^ 2 ≤ b ^ 2 * b ^ 2 := by nlinarith
    have h6 : 0 < b ^ 2 := by
      rcases eq_or_ne b 0 with h0 | h0
      · rw [h0] at h1; simp at h1
      · positivity
    exact le_of_mul_le_mul_right h5 h6
  have d := key _ _ h c
  rcases lt_or_gt_of_ne d with d | d
  · exact ⟨3, by simpa [six, Complex.mul_im] using d, by simpa [six, Complex.mul_im, Complex.mul_re] using c⟩
  · exact ⟨0, by simpa [six, Complex.mul_im] using d, by simpa [six, Complex.mul_im, Complex.mul_re] using c⟩

/-- One sixth of an exposed set is a chain. -/
theorem Exposed.exists_chain {Q : Finset ℂ} (h : Exposed Q) :
    ∃ C ⊆ Q, Chain C ∧ Q.card ≤ 6 * C.card := by
  have h1 : ∀ x ∈ Q, ∃ k : Fin 6, ∃ t : ℝ, 3 * t ^ 2 ≤ 1 ∧
      ∀ z ∈ Q, z ≠ x → (six k * (z - x)).im < t * (six k * (z - x)).re := by
    intro x hx
    obtain ⟨ν, hν⟩ := h x hx
    by_cases h0 : ν = 0
    · refine ⟨0, 0, by norm_num, fun z hz hzx => ?_⟩
      have := hν z hz hzx; rw [h0] at this; simp at this
    obtain ⟨k, hk1, hk2⟩ := exists_six ν.re ν.im (by
      have := Complex.normSq_pos.2 h0; rw [Complex.normSq_apply] at this; nlinarith)
    have hn : (six k).re ^ 2 + (six k).im ^ 2 = 1 := by
      have := norm_six k
      have h2 := Complex.sq_norm (six k)
      rw [this, Complex.normSq_apply] at h2; linarith
    set p := (six k * ⟨ν.re, ν.im⟩).re with hp
    set q := (six k * ⟨ν.re, ν.im⟩).im with hq
    refine ⟨k, -(p / q), ?_, fun z hz hzx => ?_⟩
    · rw [neg_sq, div_pow, mul_div_assoc', div_le_one (by positivity)]; exact hk2
    · have h3 := hν z hz hzx
      have h4 : p * (six k * (z - x)).re + q * (six k * (z - x)).im < 0 := by
        have : p * (six k * (z - x)).re + q * (six k * (z - x)).im = ((six k).re ^ 2 + (six k).im ^ 2)
            * (ν.re * (z.re - x.re) + ν.im * (z.im - x.im)) := by
          rw [hp, hq]; simp only [Complex.mul_im, Complex.mul_re, Complex.sub_re, Complex.sub_im]; ring
        rw [this, hn, one_mul]; exact h3
      have h5 : (six k * (z - x)).im < -(p * (six k * (z - x)).re) / q := by
        rw [lt_div_iff₀ hk1]; linarith
      calc _ < _ := h5
        _ = _ := by ring
  choose! k hk using h1
  rcases Q.eq_empty_or_nonempty with rfl | hne
  · exact ⟨∅, Subset.rfl, ⟨1, by simp, by simp⟩, by simp⟩
  obtain ⟨j, -, hj⟩ := exists_mul_le_of_sum (univ : Finset (Fin 6)) (fun j => (Q.filter fun x => k x = j).card)
    6 Q.card (le_of_eq (card_eq_sum_card_fiberwise fun x _ => mem_coe.2 (mem_univ _))) (by simp) hne.card_pos
  refine ⟨_, filter_subset _ _, ⟨six j, norm_six j, fun x hx => ?_⟩, hj⟩
  obtain ⟨hxQ, hxj⟩ := mem_filter.1 hx
  obtain ⟨t, ht, h⟩ := hk x hxQ
  rw [hxj] at h
  exact ⟨t, ht, fun z hz => h z (mem_filter.1 hz).1⟩

/-- The translation lemma for three points listed in transverse order. -/
private theorem translate_aux {Q : Finset ℂ} (h : Exposed Q) {τ x₁ x₂ x₃ : ℂ} (hτ : τ ≠ 0)
    (m₁ : x₁ ∈ Q) (m₂ : x₂ ∈ Q) (m₃ : x₃ ∈ Q) (n₁ : x₁ + τ ∈ Q) (n₂ : x₂ + τ ∈ Q) (n₃ : x₃ + τ ∈ Q)
    (d₁ : x₁ ≠ x₂) (d₃ : x₃ ≠ x₂)
    (o₁ : τ.re * (x₁.im - x₂.im) - τ.im * (x₁.re - x₂.re) ≤ 0)
    (o₃ : 0 ≤ τ.re * (x₃.im - x₂.im) - τ.im * (x₃.re - x₂.re)) : False := by
  have hτ2 : 0 < τ.re ^ 2 + τ.im ^ 2 := by
    have := Complex.normSq_pos.2 hτ; rw [Complex.normSq_apply] at this; nlinarith
  obtain ⟨ν, hν⟩ := h x₂ m₂
  obtain ⟨μ, hμ⟩ := h (x₂ + τ) n₂
  have a1 := hν x₁ m₁ d₁
  have a3 := hν x₃ m₃ d₃
  have aτ := hν (x₂ + τ) n₂ (by simpa using hτ)
  have b1 := hμ (x₁ + τ) n₁ (by simpa using d₁)
  have b3 := hμ (x₃ + τ) n₃ (by simpa using d₃)
  have bτ := hμ x₂ m₂ (by simpa using hτ)
  simp only [Complex.add_re, Complex.add_im, add_sub_add_right_eq_sub, add_sub_cancel_left,
    sub_add_cancel_left] at aτ b1 b3 bτ
  set p1 := x₁.re - x₂.re; set q1 := x₁.im - x₂.im
  set p3 := x₃.re - x₂.re; set q3 := x₃.im - x₂.im
  -- a nonnegative combination parallel to the translation
  have main : ∀ α β : ℝ, 0 ≤ α → 0 ≤ β → 0 < α + β →
      τ.re * (α * q1 + β * q3) - τ.im * (α * p1 + β * p3) = 0 → False := by
    intro α β hα hβ hαβ hpar
    set X := α * p1 + β * p3
    set Y := α * q1 + β * q3
    have neg : ∀ κ : ℂ, κ.re * p1 + κ.im * q1 < 0 → κ.re * p3 + κ.im * q3 < 0 →
        κ.re * X + κ.im * Y < 0 := by
      intro κ h1 h3
      have : κ.re * X + κ.im * Y = α * (κ.re * p1 + κ.im * q1) + β * (κ.re * p3 + κ.im * q3) := by
        simp only [X, Y]; ring
      rw [this]
      rcases hα.lt_or_eq with h | h
      · nlinarith [mul_pos_of_neg_of_neg h1 (neg_lt_zero.2 h)]
      · rw [← h] at hαβ ⊢; nlinarith
    have proj : ∀ κ : ℂ, (τ.re ^ 2 + τ.im ^ 2) * (κ.re * X + κ.im * Y)
        = (X * τ.re + Y * τ.im) * (κ.re * τ.re + κ.im * τ.im) := by
      intro κ; linear_combination (κ.im * τ.re - κ.re * τ.im) * hpar
    have e1 := proj ν; have e2 := proj μ
    have f1 := mul_neg_of_pos_of_neg hτ2 (neg ν a1 a3)
    have f2 := mul_neg_of_pos_of_neg hτ2 (neg μ b1 b3)
    rw [e1] at f1; rw [e2] at f2
    have g1 : 0 < X * τ.re + Y * τ.im := by
      by_contra hc; nlinarith
    have g2 : 0 < μ.re * τ.re + μ.im * τ.im := by linarith
    nlinarith [mul_pos g1 g2]
  by_cases h0 : τ.re * q3 - τ.im * p3 = 0
  · exact main 0 1 le_rfl zero_le_one (by norm_num) (by linarith)
  · refine main (τ.re * q3 - τ.im * p3) (-(τ.re * q1 - τ.im * p1)) o₃ (by linarith)
      (by have := lt_of_le_of_ne o₃ (Ne.symm h0); linarith) (by ring)

theorem Exposed.noThree {Q : Finset ℂ} (h : Exposed Q) : NoThreeTranslates Q := by
  intro τ hτ
  by_contra hc
  push Not at hc
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := two_lt_card_iff.1 hc
  obtain ⟨a1, a2⟩ := mem_filter.1 ha
  obtain ⟨b1, b2⟩ := mem_filter.1 hb
  obtain ⟨c1, c2⟩ := mem_filter.1 hc
  have key := fun x₁ x₂ x₃ m₁ m₂ m₃ n₁ n₂ n₃ d₁ d₃ =>
    @translate_aux Q h τ x₁ x₂ x₃ hτ m₁ m₂ m₃ n₁ n₂ n₃ d₁ d₃
  let f : ℂ → ℝ := fun x => τ.re * x.im - τ.im * x.re
  have fin : ∀ x₁ x₂ x₃ : ℂ, x₁ ∈ Q → x₂ ∈ Q → x₃ ∈ Q → x₁ + τ ∈ Q → x₂ + τ ∈ Q → x₃ + τ ∈ Q →
      x₁ ≠ x₂ → x₃ ≠ x₂ → f x₁ ≤ f x₂ → f x₂ ≤ f x₃ → False := by
    intro x₁ x₂ x₃ m₁ m₂ m₃ n₁ n₂ n₃ d₁ d₃ o1 o3
    refine key x₁ x₂ x₃ m₁ m₂ m₃ n₁ n₂ n₃ d₁ d₃ ?_ ?_ <;> simp only [f] at o1 o3 <;> linarith
  rcases le_total (f a) (f b) with h1 | h1 <;> rcases le_total (f b) (f c) with h2 | h2 <;>
    rcases le_total (f a) (f c) with h3 | h3
  · exact fin a b c a1 b1 c1 a2 b2 c2 hab hbc.symm h1 h2
  · exact fin a b c a1 b1 c1 a2 b2 c2 hab hbc.symm h1 h2
  · exact fin a c b a1 c1 b1 a2 c2 b2 hac hbc h3 h2
  · exact fin c a b c1 a1 b1 c2 a2 b2 hac.symm hab.symm h3 h1
  · exact fin b a c b1 a1 c1 b2 a2 c2 hab.symm hac.symm h1 h3
  · exact fin b c a b1 c1 a1 b2 c2 a2 hbc hac h2 h3
  · exact fin c b a c1 b1 a1 c2 b2 a2 hbc.symm hab h2 h1
  · exact fin c b a c1 b1 a1 c2 b2 a2 hbc.symm hab h2 h1

/-- A set of reals with a minimum gap in a short interval is small. -/
theorem spaced_card {α : Type*} (S : Finset α) (f : α → ℝ) {η L c : ℝ} (hη : 0 < η) (hL : 0 ≤ L)
    (hf : ∀ i ∈ S, c ≤ f i ∧ f i ≤ c + L) (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → η ≤ |f i - f j|) :
    (S.card : ℝ) ≤ L / η + 1 := by
  have h : S.card ≤ (range (⌊L / η⌋₊ + 1)).card := by
    refine card_le_card_of_injOn (fun i => ⌊(f i - c) / η⌋₊) ?_ ?_
    · intro i hi
      refine mem_coe.2 (mem_range.2 (Nat.lt_succ_of_le (Nat.floor_le_floor ?_)))
      have := hf i hi
      gcongr; linarith
    · intro i hi j hj he
      by_contra hij
      have h1 := hsep i hi j hj hij
      have h2 := hf i hi; have h3 := hf j hj
      have he : ⌊(f i - c) / η⌋₊ = ⌊(f j - c) / η⌋₊ := he
      have a1 := Nat.floor_le (div_nonneg (show 0 ≤ f i - c by linarith) hη.le)
      have a2 := Nat.floor_le (div_nonneg (show 0 ≤ f j - c by linarith) hη.le)
      have a3 := Nat.lt_floor_add_one ((f i - c) / η)
      have a4 := Nat.lt_floor_add_one ((f j - c) / η)
      rw [he] at a1 a3
      have : |(f i - c) / η - (f j - c) / η| < 1 := abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩
      rw [← sub_div, abs_div, abs_of_pos hη, div_lt_one hη] at this
      rw [show f i - c - (f j - c) = f i - f j by ring] at this
      linarith
  rw [card_range] at h
  have h2 : (S.card : ℝ) ≤ ⌊L / η⌋₊ + 1 := by exact_mod_cast h
  linarith [Nat.floor_le (div_nonneg hL hη.le)]

private theorem cone_growth {x₁ y₁ x₂ y₂ A B C : ℝ} (h1 : 3 * y₁ ^ 2 ≤ x₁ ^ 2) (h2 : 3 * y₂ ^ 2 ≤ x₂ ^ 2)
    (h : 0 ≤ x₁ * x₂) (hC : 0 ≤ C) (eA : A ^ 2 = x₁ ^ 2 + y₁ ^ 2)
    (eB : B ^ 2 = x₂ ^ 2 + y₂ ^ 2) (eC : C ^ 2 = (x₁ + x₂) ^ 2 + (y₁ + y₂) ^ 2) : A + B / 2 ≤ C := by
  have h3 : (3 * (y₁ * y₂)) ^ 2 ≤ (x₁ * x₂) ^ 2 := by
    have := mul_le_mul h1 h2 (by positivity) (by positivity)
    nlinarith
  have h4 := abs_le_of_sq_le_sq' h3 h
  have h5 : A * B ≤ 2 * (x₁ * x₂ + y₁ * y₂) := by
    refine abs_le_of_sq_le_sq' ?_ (by linarith) |>.2
    have e1 : (A * B) ^ 2 ≤ 16 / 9 * (x₁ * x₂) ^ 2 := by
      have : (A * B) ^ 2 = (x₁ ^ 2 + y₁ ^ 2) * (x₂ ^ 2 + y₂ ^ 2) := by rw [mul_pow, eA, eB]
      have l := mul_le_mul (show x₁ ^ 2 + y₁ ^ 2 ≤ 4 / 3 * x₁ ^ 2 by linarith)
        (show x₂ ^ 2 + y₂ ^ 2 ≤ 4 / 3 * x₂ ^ 2 by linarith) (by positivity) (by positivity)
      rw [this]; linarith
    have e2 : 4 / 3 * (x₁ * x₂) ≤ 2 * (x₁ * x₂ + y₁ * y₂) := by linarith
    have := pow_le_pow_left₀ (by linarith) e2 2
    linarith [show (4 / 3 * (x₁ * x₂)) ^ 2 = 16 / 9 * (x₁ * x₂) ^ 2 by ring]
  refine abs_le_of_sq_le_sq' ?_ hC |>.2
  nlinarith

/-- Few points of a separated chain are at comparable distance from one of them. -/
theorem Chain.card_annulus {Q : Finset ℂ} (h : Chain Q) {s : ℝ} (hs : 0 < s)
    (hsep : ∀ x ∈ Q, ∀ z ∈ Q, x ≠ z → s / 10 ^ 6 ≤ dist x z) {x : ℂ} (hx : x ∈ Q) (c : ℝ) :
    (Q.filter fun z => c ≤ dist x z ∧ dist x z ≤ c + s).card ≤ 5000000 := by
  obtain ⟨u, hu, hch⟩ := h
  set X : ℂ → ℝ := fun z => (u * z).re with hX
  set Y : ℂ → ℝ := fun z => (u * z).im with hY
  have hd : ∀ z w : ℂ, dist z w ^ 2 = (X w - X z) ^ 2 + (Y w - Y z) ^ 2 := by
    intro z w
    have hn : u.re ^ 2 + u.im ^ 2 = 1 := by
      have h2 := Complex.sq_norm u
      rw [hu, Complex.normSq_apply] at h2; linarith
    rw [dist_sq]; simp only [hX, hY, Complex.mul_re, Complex.mul_im]
    linear_combination (-((z.re - w.re) ^ 2 + (z.im - w.im) ^ 2)) * hn
  have cone : ∀ z ∈ Q, ∀ w ∈ Q, z ≠ w → 3 * (Y w - Y z) ^ 2 ≤ (X w - X z) ^ 2 := by
    intro z hz w hw hne
    obtain ⟨t, ht, h1⟩ := hch z hz
    obtain ⟨t', ht', h2⟩ := hch w hw
    have h1 := h1 w hw hne.symm; have h2 := h2 z hz hne
    have e1 : (u * (w - z)).im = Y w - Y z := by rw [hY, mul_sub, Complex.sub_im]
    have e2 : (u * (w - z)).re = X w - X z := by rw [hX, mul_sub, Complex.sub_re]
    have e3 : (u * (z - w)).im = -(Y w - Y z) := by rw [hY, mul_sub, Complex.sub_im]; ring
    have e4 : (u * (z - w)).re = -(X w - X z) := by rw [hX, mul_sub, Complex.sub_re]; ring
    rw [e1, e2] at h1; rw [e3, e4] at h2
    set a := X w - X z; set b := Y w - Y z
    have f1 : 3 * (t * a) ^ 2 ≤ a ^ 2 := by nlinarith [mul_le_mul_of_nonneg_right ht (sq_nonneg a)]
    have f2 : 3 * (t' * a) ^ 2 ≤ a ^ 2 := by nlinarith [mul_le_mul_of_nonneg_right ht' (sq_nonneg a)]
    rcases le_total 0 b with hb | hb
    · nlinarith
    · nlinarith
  have side : ∀ e : ℝ, ((Q.filter fun z => c ≤ dist x z ∧ dist x z ≤ c + s).filter
      fun z => 0 < e * (X z - X x)).card ≤ 2000001 := by
    intro e
    have := spaced_card ((Q.filter fun z => c ≤ dist x z ∧ dist x z ≤ c + s).filter
      fun z => 0 < e * (X z - X x)) (fun z => dist x z) (η := s / 10 ^ 6 / 2) (L := s) (c := c)
      (by positivity) hs.le (fun z hz => (mem_filter.1 (mem_filter.1 hz).1).2) ?_
    · have e1 : s / (s / 10 ^ 6 / 2) = 2000000 := by field_simp; norm_num
      rw [e1] at this
      exact_mod_cast (by linarith : ((_ : ℕ) : ℝ) ≤ 2000001)
    · have key : ∀ z ∈ Q, ∀ w ∈ Q, z ≠ w → 0 < e * (X z - X x) → 0 ≤ e * (X w - X z) →
          s / 10 ^ 6 / 2 ≤ dist x w - dist x z := by
        intro z hz w hw hne h1 h2
        have hxz : x ≠ z := by rintro rfl; simp at h1
        have he : e ≠ 0 := by rintro rfl; simp at h1
        have h3 : 0 ≤ (X z - X x) * (X w - X z) := by
          have : 0 ≤ e ^ 2 * ((X z - X x) * (X w - X z)) := by
            have := mul_nonneg h1.le h2; nlinarith
          exact nonneg_of_mul_nonneg_right this (by positivity)
        have := cone_growth (cone x hx z hz hxz) (cone z hz w hw hne) h3 dist_nonneg (hd x z) (hd z w) (by rw [hd x w]; ring)
        have := hsep z hz w hw hne
        linarith
      intro z hz w hw hne
      obtain ⟨hz, hz2⟩ := mem_filter.1 hz; obtain ⟨hw, hw2⟩ := mem_filter.1 hw
      have hz := (mem_filter.1 hz).1; have hw := (mem_filter.1 hw).1
      rcases le_total (e * (X z - X x)) (e * (X w - X x)) with h | h
      · have := key z hz w hw hne hz2 (by nlinarith)
        rw [abs_sub_comm]; exact this.trans (le_abs_self _)
      · have := key w hw z hz hne.symm hw2 (by nlinarith)
        exact this.trans (le_abs_self _)
  have sub : (Q.filter fun z => c ≤ dist x z ∧ dist x z ≤ c + s) ⊆
      insert x (((Q.filter fun z => c ≤ dist x z ∧ dist x z ≤ c + s).filter
      fun z => 0 < (1 : ℝ) * (X z - X x)) ∪ ((Q.filter fun z => c ≤ dist x z ∧ dist x z ≤ c + s).filter
      fun z => 0 < (-1 : ℝ) * (X z - X x))) := by
    intro z hz
    by_cases hzx : z = x
    · rw [hzx]; exact mem_insert_self _ _
    refine mem_insert_of_mem (mem_union.2 ?_)
    have hzQ := (mem_filter.1 hz).1
    have hne : X z - X x ≠ 0 := by
      intro h0
      have := cone x hx z hzQ (Ne.symm hzx)
      have h2 := hd x z
      rw [h0] at this h2
      have h3 : 0 < dist x z := dist_pos.2 (Ne.symm hzx)
      nlinarith [pow_pos h3 2]
    rcases lt_or_gt_of_ne hne with h | h
    · right; exact mem_filter.2 ⟨hz, by linarith⟩
    · left; exact mem_filter.2 ⟨hz, by linarith⟩
  have := (card_le_card sub).trans ((card_insert_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) 1))
  have h1 := side 1; have h2 := side (-1)
  omega

end

end Erdos132RareDistances
