import Conjectures.Erdos84CycleSets.Entropy
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Finsupp.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.LinearCombination

/-!
# One step of the Katz–Tao iteration

An entropy form of the corner argument in Section 4 of Katz and Tao, *New bounds for Kakeya
problems*. A finite set of pairs on which the difference is injective is given by a map `X` and a
second map `f` that `X` determines. The proper slopes become the maps `f + t X`, `t ∈ ℚ`.
-/

set_option linter.style.header false

open Finset

open scoped Classical

namespace Erdos84CycleSets

variable {Ω : Type} [Fintype Ω]

/-- The projection `f + t X`. -/
def proj (X f : Ω → ℚ) (t : ℚ) (ω : Ω) : ℚ := f ω + t * X ω

/-- The finitely supported weight `w` gives a valid linear sum-difference inequality. -/
def Good (w : ℚ →₀ ℝ) : Prop :=
  ∀ (Ω : Type) [Fintype Ω] (p : Ω → ℝ), (∀ ω, 0 ≤ p ω) → ∀ X f : Ω → ℚ, Det p X f →
    entropy p X ≤ ∑ t ∈ w.support, w t * entropy p (proj X f t)

/-- The inequality for conditional entropies. -/
lemma Good.cond {w : ℚ →₀ ℝ} (hw : Good w) {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) {X f : Ω → ℚ}
    (h : Det p X f) {γ : Type*} (Z : Ω → γ) :
    ent p (fun ω => (X ω, Z ω)) - ent p Z ≤
      ∑ t ∈ w.support, w t * (ent p (fun ω => (proj X f t ω, Z ω)) - ent p Z) := by
  simp only [← sum_entropy_class, mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun z _ => hw Ω _ (fun ω => ?_) X f fun ω ω' h1 h2 h3 => h _ _ ?_ ?_ h3
  · split_ifs <;> simp [hp]
  · exact fun h0 => h1 (by simp [h0])
  · exact fun h0 => h2 (by simp [h0])

/-- Two points with the same value of `A`, conditionally independent given that value. -/
noncomputable def pairWeight (p : Ω → ℝ) (A : Ω → ℚ) (v : Ω × Ω) : ℝ :=
  if A v.1 = A v.2 then p v.1 * p v.2 / mass p A v.2 else 0

/-- Corners: the first two points agree under `A` and the last two agree under `B`. -/
noncomputable def cornerWeight (p : Ω → ℝ) (A B : Ω → ℚ) (v : Ω × Ω × Ω) : ℝ :=
  if A v.1 = A v.2.1 ∧ B v.2.1 = B v.2.2 then
    p v.1 * p v.2.1 * p v.2.2 / (mass p A v.2.1 * mass p B v.2.1) else 0

section

variable {p : Ω → ℝ} {A B : Ω → ℚ}

lemma sum_fiber (hp : ∀ ω, 0 ≤ p ω) (b : Ω) :
    ∑ a, (if A a = A b then p a * p b / mass p A b else 0) = p b := by
  rcases (hp b).eq_or_lt with h | h
  · simp [← h]
  · have h1 := mass_pos (X := A) hp h
    calc _ = (∑ a, if A a = A b then p a else 0) * (p b / mass p A b) := by
          rw [sum_mul]
          refine sum_congr rfl fun a _ => ?_
          split_ifs <;> ring
      _ = mass p A b * (p b / mass p A b) := by
          congr 1; unfold mass; congr!
      _ = p b := by field_simp

lemma pairWeight_comm (v : Ω × Ω) : pairWeight p A v = pairWeight p A (v.2, v.1) := by
  unfold pairWeight
  by_cases h : A v.1 = A v.2
  · rw [ite_eq_left h, ite_eq_left h.symm, mass_congr h]; ring
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

lemma sum_pair_left (hp : ∀ ω, 0 ≤ p ω) (b : Ω) : ∑ a, pairWeight p A (a, b) = p b :=
  sum_fiber hp b

lemma sum_pair_right (hp : ∀ ω, 0 ≤ p ω) (a : Ω) : ∑ b, pairWeight p A (a, b) = p a := by
  simp only [pairWeight_comm (a, _)]
  exact sum_fiber hp a

lemma corner_eq (a b c : Ω) : cornerWeight p A B (a, b, c) =
    (if B b = B c then p c / mass p B b else 0) * pairWeight p A (a, b) := by
  unfold cornerWeight pairWeight
  by_cases h1 : A a = A b <;> by_cases h2 : B b = B c <;> simp [h1, h2]
  ring

lemma sum_corner_right (hp : ∀ ω, 0 ≤ p ω) (a b : Ω) :
    ∑ c, cornerWeight p A B (a, b, c) = pairWeight p A (a, b) := by
  simp only [corner_eq, ← sum_mul]
  rcases (hp b).eq_or_lt with h | h
  · simp [pairWeight, ← h]
  · have h1 := mass_pos (X := B) hp h
    have : ∑ c, (if B b = B c then p c / mass p B b else 0) = 1 := by
      have h2 : ∑ c, (if B b = B c then p c / mass p B b else 0) = mass p B b / mass p B b := by
        nth_rw 2 [mass]
        rw [sum_div]
        refine sum_congr rfl fun c _ => ?_
        by_cases h3 : B b = B c
        · simp [h3]
        · simp [h3, Ne.symm h3]
      rw [h2, div_self h1.ne']
    rw [this, one_mul]

lemma sum_corner_left (hp : ∀ ω, 0 ≤ p ω) (b c : Ω) :
    ∑ a, cornerWeight p A B (a, b, c) = pairWeight p B (b, c) := by
  simp only [corner_eq, ← mul_sum, sum_pair_left hp]
  unfold pairWeight
  by_cases h : B b = B c
  · simp only [h, ite_true, mass_congr h]; ring
  · simp [h]

lemma cornerWeight_nonneg (hp : ∀ ω, 0 ≤ p ω) (v : Ω × Ω × Ω) : 0 ≤ cornerWeight p A B v := by
  unfold cornerWeight
  split_ifs
  · exact div_nonneg (mul_nonneg (mul_nonneg (hp _) (hp _)) (hp _))
      (mul_nonneg (mass_nonneg hp _) (mass_nonneg hp _))
  · exact le_rfl

lemma pairWeight_nonneg (hp : ∀ ω, 0 ≤ p ω) (v : Ω × Ω) : 0 ≤ pairWeight p A v := by
  unfold pairWeight
  split_ifs
  · exact div_nonneg (mul_nonneg (hp _) (hp _)) (mass_nonneg hp _)
  · exact le_rfl

lemma corner_support {v : Ω × Ω × Ω} (h : cornerWeight p A B v ≠ 0) :
    A v.1 = A v.2.1 ∧ B v.2.1 = B v.2.2 ∧ p v.1 ≠ 0 ∧ p v.2.1 ≠ 0 ∧ p v.2.2 ≠ 0 := by
  unfold cornerWeight at h
  by_cases h1 : A v.1 = A v.2.1 ∧ B v.2.1 = B v.2.2
  · refine ⟨h1.1, h1.2, ?_, ?_, ?_⟩ <;> · intro h2; simp [h2] at h
  · simp [h1] at h

lemma corner_12 {α : Type*} (hp : ∀ ω, 0 ≤ p ω) (Y : Ω × Ω → α) :
    entropy (cornerWeight p A B) (fun v => Y (v.1, v.2.1)) = entropy (pairWeight p A) Y := by
  refine entropy_comp (fun v : Ω × Ω × Ω => (v.1, v.2.1)) (fun u => ?_) Y
  rw [show pairWeight p A u = pairWeight p A (u.1, u.2) from rfl, ← sum_corner_right (B := B) hp]
  simp only [Fintype.sum_prod_type, Prod.ext_iff, ite_and]
  conv_rhs => enter [2, a]; rw [sum_comm]
  simp

lemma corner_23 {α : Type*} (hp : ∀ ω, 0 ≤ p ω) (Y : Ω × Ω → α) :
    entropy (cornerWeight p A B) (fun v => Y (v.2.1, v.2.2)) = entropy (pairWeight p B) Y := by
  refine entropy_comp (fun v : Ω × Ω × Ω => (v.2.1, v.2.2)) (fun u => ?_) Y
  rw [show pairWeight p B u = pairWeight p B (u.1, u.2) from rfl, ← sum_corner_left (A := A) hp]
  simp only [Fintype.sum_prod_type, Prod.ext_iff, ite_and]
  simp

lemma pair_1 {α : Type*} (hp : ∀ ω, 0 ≤ p ω) (Y : Ω → α) :
    entropy (pairWeight p A) (fun v => Y v.1) = entropy p Y := by
  refine entropy_comp (fun v : Ω × Ω => v.1) (fun u => ?_) Y
  rw [← sum_pair_right (A := A) hp]
  simp only [Fintype.sum_prod_type]
  rw [sum_comm]
  simp

lemma pair_2 {α : Type*} (hp : ∀ ω, 0 ≤ p ω) (Y : Ω → α) :
    entropy (pairWeight p A) (fun v => Y v.2) = entropy p Y := by
  refine entropy_comp (fun v : Ω × Ω => v.2) (fun u => ?_) Y
  rw [← sum_pair_left (A := A) hp]
  simp [Fintype.sum_prod_type]

lemma corner_1 {α : Type*} (hp : ∀ ω, 0 ≤ p ω) (Y : Ω → α) :
    entropy (cornerWeight p A B) (fun v => Y v.1) = entropy p Y :=
  (corner_12 hp fun u => Y u.1).trans (pair_1 hp Y)

lemma corner_2 {α : Type*} (hp : ∀ ω, 0 ≤ p ω) (Y : Ω → α) :
    entropy (cornerWeight p A B) (fun v => Y v.2.1) = entropy p Y :=
  (corner_12 hp fun u => Y u.2).trans (pair_2 hp Y)

lemma corner_3 {α : Type*} (hp : ∀ ω, 0 ≤ p ω) (Y : Ω → α) :
    entropy (cornerWeight p A B) (fun v => Y v.2.2) = entropy p Y :=
  (corner_23 hp fun u => Y u.2).trans (pair_2 hp Y)

lemma sum_corner_mul (hp : ∀ ω, 0 ≤ p ω) (g₁ g₂ g₃ : Ω → ℝ) :
    ∑ v, cornerWeight p A B v * (g₁ v.1 + g₂ v.2.1 + g₃ v.2.2) =
      ∑ ω, p ω * g₁ ω + ∑ ω, p ω * g₂ ω + ∑ ω, p ω * g₃ ω := by
  simp only [mul_add, sum_add_distrib]
  congr 1
  · congr 1
    · simp only [Fintype.sum_prod_type, ← sum_mul, sum_corner_right hp, sum_pair_right hp]
    · simp only [Fintype.sum_prod_type, ← sum_mul, sum_corner_right hp]
      rw [sum_comm]
      simp only [← sum_mul, sum_pair_left hp]
  · simp only [Fintype.sum_prod_type]
    rw [sum_comm]
    simp only [sum_comm (s := (univ : Finset Ω)) (t := (univ : Finset Ω))
      (f := fun a c => cornerWeight p A B (a, _, c) * g₃ c), ← sum_mul, sum_corner_left hp]
    rw [sum_comm]
    simp only [← sum_mul, sum_pair_left hp]

private lemma sum_triple (F G K : Ω → ℝ) (D : ℝ) :
    (∑ a, F a) * (∑ b, G b) * (∑ c, K c) / D = ∑ a, ∑ b, ∑ c, F a * G b * K c / D := by
  simp only [← sum_div, ← mul_sum, ← sum_mul]

/-- The exact entropy of a corner. -/
lemma corner_entropy (hp : ∀ ω, 0 ≤ p ω) {X : Ω → ℚ} (hA : Det p X A) (hB : Det p X B) :
    entropy (cornerWeight p A B) (fun v => (X v.1, X v.2.1, X v.2.2)) =
      3 * entropy p X - entropy p A - entropy p B := by
  have h1 : ∀ v, cornerWeight p A B v ≠ 0 →
      mass (cornerWeight p A B) (fun v => (X v.1, X v.2.1, X v.2.2)) v =
      mass p X v.1 * mass p X v.2.1 * mass p X v.2.2 / (mass p A v.2.1 * mass p B v.2.1) := by
    rintro ⟨a, b, c⟩ h
    obtain ⟨h1, h2, ha, hb, hc⟩ := corner_support h
    simp only at h1 h2 ha hb hc ⊢
    have h3 := sum_triple (fun a' => if X a' = X a then p a' else 0)
      (fun b' => if X b' = X b then p b' else 0) (fun c' => if X c' = X c then p c' else 0)
      (mass p A b * mass p B b)
    refine Eq.trans ?_ (h3.symm.trans (by congr 1; unfold mass; congr!))
    rw [mass, Fintype.sum_prod_type]
    refine sum_congr rfl fun a' _ => ?_
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun b' _ => ?_
    refine sum_congr rfl fun c' _ => ?_
    by_cases e1 : X a' = X a <;> by_cases e2 : X b' = X b <;> by_cases e3 : X c' = X c <;>
      simp only [Prod.mk.injEq, e1, e2, e3, false_and, and_false, ite_true, ite_false,
        zero_mul, mul_zero, zero_div]
    rcases eq_or_ne (p a') 0 with pa | pa
    · simp [pa, cornerWeight]
    rcases eq_or_ne (p b') 0 with pb | pb
    · simp [pb, cornerWeight]
    rcases eq_or_ne (p c') 0 with pc | pc
    · simp [pc, cornerWeight]
    have k1 := hA _ _ pa ha e1
    have k2 := hA _ _ pb hb e2
    have k3 := hB _ _ pb hb e2
    have k4 := hB _ _ pc hc e3
    unfold cornerWeight
    rw [ite_eq_left ⟨by simp only [k1, k2, h1], by simp only [k3, k4, h2]⟩]
    simp only [mass, k2, k3]
    congr!
  have hu : ent (cornerWeight p A B) (fun _ => ()) = ent p fun _ => () := by
    have h2 : ∑ v, cornerWeight p A B v = ∑ ω, p ω := by
      simp only [Fintype.sum_prod_type, sum_corner_right hp, sum_pair_right hp]
    simp only [ent, mass, ite_true, h2, ← sum_mul]
  have h3 : ent (cornerWeight p A B) (fun v => (X v.1, X v.2.1, X v.2.2)) =
      3 * ent p X - ent p A - ent p B := by
    have := sum_corner_mul (p := p) (A := A) (B := B) hp (fun ω => Real.log (mass p X ω))
      (fun ω => Real.log (mass p X ω) - Real.log (mass p A ω) - Real.log (mass p B ω))
      (fun ω => Real.log (mass p X ω))
    have h4 : ent (cornerWeight p A B) (fun v => (X v.1, X v.2.1, X v.2.2)) = -∑ v,
        cornerWeight p A B v * (Real.log (mass p X v.1) + (Real.log (mass p X v.2.1) -
          Real.log (mass p A v.2.1) - Real.log (mass p B v.2.1)) + Real.log (mass p X v.2.2)) := by
      unfold ent
      congr 1
      refine sum_congr rfl fun v _ => ?_
      by_cases h : cornerWeight p A B v = 0
      · simp [h]
      obtain ⟨-, -, ha, hb, hc⟩ := corner_support h
      have p1 := (mass_pos (X := X) hp ((hp _).lt_of_ne' ha)).ne'
      have p2 := (mass_pos (X := X) hp ((hp _).lt_of_ne' hb)).ne'
      have p3 := (mass_pos (X := X) hp ((hp _).lt_of_ne' hc)).ne'
      have p4 := (mass_pos (X := A) hp ((hp _).lt_of_ne' hb)).ne'
      have p5 := (mass_pos (X := B) hp ((hp _).lt_of_ne' hb)).ne'
      rw [h1 v h, Real.log_div (mul_ne_zero (mul_ne_zero p1 p2) p3) (mul_ne_zero p4 p5),
        Real.log_mul (mul_ne_zero p1 p2) p3, Real.log_mul p1 p2, Real.log_mul p4 p5]
      ring
    rw [h4, this]
    simp only [ent, mul_sub, sum_sub_distrib]
    ring
  rw [entropy, h3, hu]
  simp only [entropy]; ring

end

/-- The loss from independence in the joint law of two projections of a pair that agrees under the
slope `r₁`. -/
noncomputable def loss (p : Ω → ℝ) (X f : Ω → ℚ) (r₁ r₂ r₃ : ℚ) : ℝ :=
  entropy p (proj X f r₃) + entropy p (proj X f r₂) -
    entropy (pairWeight p (proj X f r₁)) fun v => (proj X f r₃ v.1, proj X f r₂ v.2)

/-- The slope dual to `r` for the corner with slopes `r₁, r₂, r₃` and the projection `r₄`. -/
def dual (r₁ r₂ r₃ r₄ r : ℚ) : ℚ := r₂ + (r - r₂) * (r₄ - r₁) / ((r₄ - r₃) * (r - r₁))

section

variable {p : Ω → ℝ} {X f : Ω → ℚ}

omit [Fintype Ω] in
lemma det_proj (h : Det p X f) (t : ℚ) : Det p X (proj X f t) := fun ω ω' h1 h2 h3 => by
  simp only [proj, h _ _ h1 h2 h3, h3]

lemma loss_nonneg (hp : ∀ ω, 0 ≤ p ω) (r₁ r₂ r₃ : ℚ) : 0 ≤ loss p X f r₁ r₂ r₃ := by
  have h := entropy_pair_le (X := fun v : Ω × Ω => proj X f r₃ v.1)
    (Y := fun v : Ω × Ω => proj X f r₂ v.2) (pairWeight_nonneg (A := proj X f r₁) hp)
  rw [pair_1 hp, pair_2 hp] at h
  unfold loss; linarith

lemma loss_le (hp : ∀ ω, 0 ≤ p ω) (r₁ r₂ r₃ : ℚ) :
    loss p X f r₁ r₂ r₃ ≤ entropy p (proj X f r₃) + entropy p (proj X f r₂) :=
  sub_le_self _ (entropy_nonneg (pairWeight_nonneg hp))

/-- One step of the iteration, as a linear inequality between entropies. -/
theorem corner_step {w : ℚ →₀ ℝ} (hw0 : ∀ t, 0 ≤ w t) (hw : Good w) {β : ℝ}
    (hβ : ∑ t ∈ w.support, w t = β) (hβ1 : 1 ≤ β) {r₁ r₂ r₃ : ℚ} (h21 : r₂ ≠ r₁)
    (hs : ∀ t ∈ w.support, t ≠ r₁ ∧ t ≠ r₂ ∧ t ≠ r₃) (hp : ∀ ω, 0 ≤ p ω) (hX : Det p X f) :
    (β ^ 2 + 3 * β - 2) * entropy p X ≤
      (β - 1) * entropy p (proj X f r₁) + (2 * β - 1) * entropy p (proj X f r₂) +
      (β - 1) * ∑ t ∈ w.support, w t * entropy p (proj X f t) +
      ∑ u ∈ w.support, w u * ∑ t ∈ w.support, w t * (entropy p (proj X f t) +
        entropy p (proj X f (dual r₁ r₂ r₃ u t))) +
      (β - 1) ^ 2 * loss p X f r₁ r₂ r₃ -
      ∑ u ∈ w.support, w u * ∑ t ∈ w.support, w t * loss p X f r₂ (dual r₁ r₂ r₃ u t) t := by
  set A := proj X f r₁ with hA
  set B := proj X f r₂ with hB
  set q := cornerWeight p A B with hq
  set H := entropy p X with hH
  have hq0 : ∀ v, 0 ≤ q v := cornerWeight_nonneg hp
  have hsup : ∀ v, q v ≠ 0 → f v.1 + r₁ * X v.1 = f v.2.1 + r₁ * X v.2.1 ∧
      f v.2.1 + r₂ * X v.2.1 = f v.2.2 + r₂ * X v.2.2 ∧ p v.1 ≠ 0 ∧ p v.2.1 ≠ 0 ∧ p v.2.2 ≠ 0 :=
    fun v h => corner_support h
  let W : Ω × Ω × Ω → ℚ × ℚ × ℚ := fun v => (X v.1, X v.2.1, X v.2.2)
  let μ : Ω × Ω × Ω → ℚ := fun v => proj X f r₃ v.1 + X v.2.2
  have hW : entropy q W = 3 * H - entropy p A - entropy p B :=
    corner_entropy hp (det_proj hX _) (det_proj hX _)
  -- the first two points
  have h12 : entropy q (fun v => (X v.1, X v.2.1)) + entropy p A ≤ 2 * H := by
    have := entropy_submod (V := fun v => (X v.1, X v.2.1)) (X := fun v => X v.1)
      (Y := fun v => X v.2.1) (Z := fun v => A v.1) hq0
      (fun v v' h1 h2 h3 => by
        obtain ⟨-, -, k1, -, -⟩ := hsup v h1
        obtain ⟨-, -, k2, -, -⟩ := hsup v' h2
        exact det_proj hX _ _ _ k1 k2 h3)
      (fun v v' h1 h2 h3 => by
        obtain ⟨e1, -, -, k1, -⟩ := hsup v h1
        obtain ⟨e2, -, -, k2, -⟩ := hsup v' h2
        have := det_proj hX r₁ _ _ k1 k2 h3
        simp only [hA, proj] at this ⊢
        rw [e1, e2, this])
      (fun _ _ _ _ h => h)
    rw [hq, corner_1 hp, corner_1 hp, corner_2 hp] at this
    linarith
  have h23 : entropy q (fun v => (X v.2.1, X v.2.2)) + entropy p B ≤ 2 * H := by
    have := entropy_submod (V := fun v => (X v.2.1, X v.2.2)) (X := fun v => X v.2.1)
      (Y := fun v => X v.2.2) (Z := fun v => B v.2.1) hq0
      (fun v v' h1 h2 h3 => by
        obtain ⟨-, -, -, k1, -⟩ := hsup v h1
        obtain ⟨-, -, -, k2, -⟩ := hsup v' h2
        exact det_proj hX _ _ _ k1 k2 h3)
      (fun v v' h1 h2 h3 => by
        obtain ⟨-, e1, -, -, k1⟩ := hsup v h1
        obtain ⟨-, e2, -, -, k2⟩ := hsup v' h2
        have := det_proj hX r₂ _ _ k1 k2 h3
        simp only [hB, proj] at this ⊢
        rw [e1, e2, this])
      (fun _ _ _ _ h => h)
    rw [hq, corner_2 hp, corner_2 hp, corner_3 hp] at this
    linarith
  have h23' : 2 * H ≤ entropy q (fun v => (X v.2.1, X v.2.2)) + entropy p B := by
    have := entropy_submod (V := W) (X := fun v => X v.1)
      (Y := fun v => (X v.2.1, X v.2.2)) (Z := fun v => A v.1) hq0
      (fun v v' h1 h2 h3 => by
        obtain ⟨-, -, k1, -, -⟩ := hsup v h1
        obtain ⟨-, -, k2, -, -⟩ := hsup v' h2
        exact det_proj hX _ _ _ k1 k2 h3)
      (fun v v' h1 h2 h3 => by
        obtain ⟨e1, -, -, k1, -⟩ := hsup v h1
        obtain ⟨e2, -, -, k2, -⟩ := hsup v' h2
        have := det_proj hX r₁ _ _ k1 k2 (Prod.ext_iff.1 h3).1
        simp only [hA, proj] at this ⊢
        rw [e1, e2, this])
      (fun _ _ _ _ h => h)
    rw [hW] at this
    rw [hq, corner_1 hp, corner_1 hp] at this
    linarith
  -- the upper bound for the entropy relative to `μ`
  have hup : entropy q W - entropy q μ ≤
      2 * H - entropy p A - entropy p B + loss p X f r₁ r₂ r₃ := by
    have h1 := entropy_submod (V := W) (X := fun v => (proj X f r₃ v.1, X v.2.2))
      (Y := fun v => (X v.1, X v.2.1)) (Z := fun v => (proj X f r₃ v.1, proj X f r₂ v.2.1)) hq0
      (fun v v' h1 h2 h3 => by
        obtain ⟨-, e1, -, -, k1⟩ := hsup v h1
        obtain ⟨-, e2, -, -, k2⟩ := hsup v' h2
        simp only [Prod.mk.injEq] at h3 ⊢
        refine ⟨h3.1, ?_⟩
        have := det_proj hX r₂ _ _ k1 k2 h3.2
        simp only [proj] at this ⊢
        rw [e1, e2, this])
      (fun v v' h1 h2 h3 => by
        obtain ⟨-, -, j1, k1, -⟩ := hsup v h1
        obtain ⟨-, -, j2, k2, -⟩ := hsup v' h2
        simp only [Prod.mk.injEq] at h3 ⊢
        exact ⟨det_proj hX _ _ _ j1 j2 h3.1, det_proj hX _ _ _ k1 k2 h3.2⟩)
      (fun v v' _ _ h => by
        simp only [W, Prod.mk.injEq] at h ⊢
        exact ⟨h.2.1, h.2.2, h.1.2⟩)
    have h2 : entropy q (fun v => (proj X f r₃ v.1, X v.2.2)) ≤
        entropy q (fun v => (proj X f r₃ v.1, μ v)) := by
      refine entropy_mono hq0 fun v v' _ _ h => ?_
      simp only [μ, Prod.mk.injEq] at h ⊢
      exact ⟨h.1, by linarith [h.1, h.2]⟩
    have h3 := entropy_pair_le (X := fun v : Ω × Ω × Ω => proj X f r₃ v.1) (Y := μ) hq0
    have h4 : entropy q (fun v => (proj X f r₃ v.1, proj X f r₂ v.2.1)) =
        entropy (pairWeight p A) fun v => (proj X f r₃ v.1, proj X f r₂ v.2) :=
      corner_12 hp fun u => (proj X f r₃ u.1, proj X f r₂ u.2)
    have h5 : entropy q (fun v => proj X f r₃ v.1) = entropy p (proj X f r₃) := corner_1 hp _
    unfold loss
    rw [← hA, ← h4]
    linarith
  -- the lower bounds from the hypothesis
  have hdet1 : Det q (fun v => X v.1) fun v => f v.1 := fun v v' h1 h2 h3 =>
    hX _ _ (hsup v h1).2.2.1 (hsup v' h2).2.2.1 h3
  have hdet2 : Det q (fun v => X v.2.1) fun v => f v.2.1 := fun v v' h1 h2 h3 =>
    hX _ _ (hsup v h1).2.2.2.1 (hsup v' h2).2.2.2.1 h3
  let ν : ℚ → Ω × Ω × Ω → ℚ := fun u v =>
    (u - r₃) / (u - r₁) * (f v.2.1 + r₁ * X v.2.1) + X v.2.2
  have hlow : entropy q W - entropy q μ ≤ ∑ u ∈ w.support, w u * (entropy p (proj X f u) +
      entropy q (ν u) - entropy q μ) := by
    have h1 := hw.cond hq0 hdet1 μ
    have h2 : entropy q W ≤ entropy q fun v => (X v.1, μ v) := by
      refine entropy_mono hq0 fun v v' h1 h2 h => ?_
      obtain ⟨e1, e2, j1, k1, l1⟩ := hsup v h1
      obtain ⟨e1', e2', j2, k2, l2⟩ := hsup v' h2
      simp only [μ, Prod.mk.injEq] at h
      have f1 := hX _ _ j1 j2 h.1
      have x3 : X v.2.2 = X v'.2.2 := by
        have := h.2
        simp only [proj, f1, h.1] at this
        linarith
      have f3 := hX _ _ l1 l2 x3
      have x2 : X v.2.1 = X v'.2.1 := by
        have h4 : (r₂ - r₁) * (X v.2.1 - X v'.2.1) = 0 := by
          rw [f1, h.1] at e1
          rw [f3, x3] at e2
          linear_combination e1 - e1' + e2 - e2'
        rcases mul_eq_zero.1 h4 with h5 | h5
        · exact absurd (sub_eq_zero.1 h5) h21
        · exact sub_eq_zero.1 h5
      simp only [W, h.1, x2, x3]
    calc entropy q W - entropy q μ ≤ ent q (fun v => (X v.1, μ v)) - ent q μ := by
          simp only [entropy] at h2 ⊢; linarith
      _ ≤ _ := h1
      _ ≤ _ := by
          refine sum_le_sum fun u hu => mul_le_mul_of_nonneg_left ?_ (hw0 u)
          have hu1 : u - r₁ ≠ 0 := sub_ne_zero.2 (hs u hu).1
          have h3 : entropy q (fun v => (proj X f u v.1, μ v)) ≤
              entropy q (fun v => (proj X f u v.1, ν u v)) := by
            refine entropy_mono hq0 fun v v' h1 h2 h => ?_
            obtain ⟨e1, -⟩ := hsup v h1
            obtain ⟨e1', -⟩ := hsup v' h2
            have key : ∀ v, f v.1 + r₁ * X v.1 = f v.2.1 + r₁ * X v.2.1 →
                μ v = ν u v + (r₃ - r₁) / (u - r₁) * proj X f u v.1 := by
              intro v e
              simp only [μ, ν, proj, ← e]
              field_simp
              ring
            simp only [Prod.mk.injEq] at h ⊢
            exact ⟨h.1, by rw [key v e1, key v' e1', h.1, h.2]⟩
          have h4 := entropy_pair_le (X := fun v : Ω × Ω × Ω => proj X f u v.1) (Y := ν u) hq0
          have h5 : entropy q (fun v => proj X f u v.1) = entropy p (proj X f u) := corner_1 hp _
          have h6 : ent q (fun v => (proj X f u v.1, μ v)) - ent q μ =
            entropy q (fun v => (proj X f u v.1, μ v)) - entropy q μ := by
            simp only [entropy]; ring
          change ent q (fun v => (proj X f u v.1, μ v)) - ent q μ ≤ _
          rw [h6]; linarith
  have hlow2 : ∀ u ∈ w.support, entropy q (fun v => (X v.2.1, X v.2.2)) - entropy q (ν u) ≤
      ∑ t ∈ w.support, w t * (entropy p (proj X f t) +
        entropy p (proj X f (dual r₁ r₂ r₃ u t)) - loss p X f r₂ (dual r₁ r₂ r₃ u t) t -
          entropy q (ν u)) := by
    intro u hu
    obtain ⟨hu1, -, hu3⟩ := hs u hu
    have hu1 := sub_ne_zero.2 hu1
    have hu3 := sub_ne_zero.2 hu3
    have h1 := hw.cond hq0 hdet2 (ν u)
    have h2 : entropy q (fun v => (X v.2.1, X v.2.2)) ≤ entropy q fun v => (X v.2.1, ν u v) := by
      refine entropy_mono hq0 fun v v' h1 h2 h => ?_
      simp only [ν, Prod.mk.injEq] at h ⊢
      have := hdet2 _ _ h1 h2 h.1
      simp only at this
      refine ⟨h.1, ?_⟩
      have h3 := h.2
      rw [h.1, this] at h3
      linarith
    calc _ ≤ ent q (fun v => (X v.2.1, ν u v)) - ent q (ν u) := by
          simp only [entropy] at h2 ⊢; linarith
      _ ≤ _ := h1
      _ ≤ _ := by
          refine sum_le_sum fun t ht => mul_le_mul_of_nonneg_left ?_ (hw0 t)
          obtain ⟨ht1, ht2, -⟩ := hs t ht
          have ht1 := sub_ne_zero.2 ht1
          have ht2 := sub_ne_zero.2 ht2
          set t' := dual r₁ r₂ r₃ u t with ht'
          have h3 : entropy q (fun v => (proj X f t v.2.1, ν u v)) ≤
              entropy q (fun v => (proj X f t v.2.1, proj X f t' v.2.2)) := by
            refine entropy_mono hq0 fun v v' h1 h2 h => ?_
            obtain ⟨-, e1, -⟩ := hsup v h1
            obtain ⟨-, e1', -⟩ := hsup v' h2
            have key : ∀ v, f v.2.1 + r₂ * X v.2.1 = f v.2.2 + r₂ * X v.2.2 →
                ν u v = (u - r₃) / (u - r₁) * ((r₁ - r₂) / (t - r₂)) * proj X f t v.2.1 +
                  (u - r₃) / (u - r₁) * ((t - r₁) / (t - r₂)) * proj X f t' v.2.2 := by
              intro v e
              have e' : f v.2.1 = f v.2.2 + r₂ * X v.2.2 - r₂ * X v.2.1 := by linarith
              simp only [ν, proj, e', ht', dual]
              field_simp
              ring
            simp only [Prod.mk.injEq] at h ⊢
            exact ⟨h.1, by rw [key v e1, key v' e1', h.1, h.2]⟩
          have h4 : entropy q (fun v => (proj X f t v.2.1, proj X f t' v.2.2)) =
              entropy (pairWeight p B) fun v => (proj X f t v.1, proj X f t' v.2) :=
            corner_23 hp fun u => (proj X f t u.1, proj X f t' u.2)
          change ent q (fun v => (proj X f t v.2.1, ν u v)) - ent q (ν u) ≤ _
          have h6 : ent q (fun v => (proj X f t v.2.1, ν u v)) - ent q (ν u) =
            entropy q (fun v => (proj X f t v.2.1, ν u v)) - entropy q (ν u) := by
            simp only [entropy]; ring
          rw [h6]
          unfold loss
          rw [← hB, ← h4]
          linarith
  -- combine
  set Y := entropy q (fun v => (X v.2.1, X v.2.2)) with hY
  set M := entropy q μ
  set E : ℚ → ℝ := fun t => entropy p (proj X f t) with hE
  set D := ∑ u ∈ w.support, w u * ∑ t ∈ w.support, w t * loss p X f r₂ (dual r₁ r₂ r₃ u t) t with hD
  set G := ∑ u ∈ w.support, w u * ∑ t ∈ w.support, w t * (E t + E (dual r₁ r₂ r₃ u t)) with hG
  have k1 : ∀ u ∈ w.support, (β - 1) * entropy q (ν u) ≤
      ∑ t ∈ w.support, w t * (E t + E (dual r₁ r₂ r₃ u t)) -
        ∑ t ∈ w.support, w t * loss p X f r₂ (dual r₁ r₂ r₃ u t) t - Y := by
    intro u hu
    have := hlow2 u hu
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hβ] at this
    linarith
  have k2 : (β - 1) * ∑ u ∈ w.support, w u * entropy q (ν u) ≤ G - D - β * Y := by
    have := sum_le_sum fun u hu => mul_le_mul_of_nonneg_left (k1 u hu) (hw0 u)
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hβ] at this
    rw [mul_sum]
    calc _ = ∑ u ∈ w.support, w u * ((β - 1) * entropy q (ν u)) :=
          sum_congr rfl fun u _ => by ring
      _ ≤ _ := by
          simp only [hG, hD]
          refine le_trans (le_of_eq ?_) this
          refine sum_congr rfl fun u _ => by ring
  have k3 : entropy q W - M ≤ ∑ u ∈ w.support, w u * E u +
      ∑ u ∈ w.support, w u * entropy q (ν u) - β * M := by
    simpa only [mul_sub, mul_add, sum_sub_distrib, sum_add_distrib, ← sum_mul, hβ] using hlow
  have hb : 0 ≤ β - 1 := by linarith
  have k4 := mul_le_mul_of_nonneg_left k3 hb
  have k5 := mul_le_mul_of_nonneg_left hup (sq_nonneg (β - 1))
  have k6 : Y = 2 * H - entropy p B := by linarith
  rw [hW] at k4 k5
  rw [k6] at k2
  nlinarith [k2, k4, k5]

end

end Erdos84CycleSets
