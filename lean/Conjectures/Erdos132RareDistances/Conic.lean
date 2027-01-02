import Conjectures.Erdos132RareDistances.Triples
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FunProp

/-!
# Three pins and five contacts

The fifteen distances between three noncollinear pins and five contacts, no three collinear, leave at
most three possibilities for the shape of the pins.  The possible shapes are singular members of an
affine line of conics whose direction is a nonsingular conic.
-/

namespace Erdos132RareDistances

open Finset

noncomputable section
open Classical

/-- Coefficients of a conic `a x² + 2 b x y + c y² + 2 d x + 2 e y + f`. -/
@[ext] structure Conic where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  e : ℝ
  f : ℝ

namespace Conic

/-- The polar form of a conic. -/
def pol (G : Conic) (z w : ℂ) : ℝ :=
  z.re * aff (G.d, G.a, G.b) w + z.im * aff (G.e, G.b, G.c) w + aff (G.f, G.d, G.e) w

/-- The value of a conic at a point. -/
def val (G : Conic) (z : ℂ) : ℝ := G.pol z z

def det (G : Conic) : ℝ :=
  G.a * (G.c * G.f - G.e ^ 2) - G.b * (G.b * G.f - G.e * G.d) + G.d * (G.b * G.e - G.c * G.d)

/-- `G + t H`. -/
def line (G H : Conic) (t : ℝ) : Conic :=
  ⟨G.a + t * H.a, G.b + t * H.b, G.c + t * H.c, G.d + t * H.d, G.e + t * H.e, G.f + t * H.f⟩

def zero : Conic := ⟨0, 0, 0, 0, 0, 0⟩

theorem pol_comm (G : Conic) (z w : ℂ) : G.pol z w = G.pol w z := by unfold pol aff; ring

theorem gram (G : Conic) (z w v : ℂ) (h1 : G.val z = 0) (h2 : G.val w = 0) (h3 : G.val v = 0) :
    2 * (G.pol z w * G.pol z v * G.pol w v) = cr z w v ^ 2 * G.det := by
  have : G.val z * (G.val w * G.val v - G.pol w v ^ 2) - G.pol z w * (G.pol z w * G.val v - G.pol w v * G.pol z v)
      + G.pol z v * (G.pol z w * G.pol w v - G.val w * G.pol z v) = cr z w v ^ 2 * G.det := by
    unfold val pol aff cr det; ring
  rw [h1, h2, h3] at this; linarith

theorem polar_zero (G : Conic) {x z w v : ℂ} (h : cr z w v ≠ 0) (h1 : G.pol x z = 0)
    (h2 : G.pol x w = 0) (h3 : G.pol x v = 0) (y : ℂ) : G.pol x y = 0 := by
  have e : ∀ y, G.pol x y = aff (x.re * G.d + x.im * G.e + G.f, x.re * G.a + x.im * G.b + G.d,
      x.re * G.b + x.im * G.c + G.e) y := by intro y; unfold pol aff; ring
  have z0 : ∀ y, aff (0, 0, 0) y = 0 := by intro y; unfold aff; ring
  rw [e] at h1 h2 h3 ⊢
  rw [aff_unique (l' := (0, 0, 0)) h (h1.trans (z0 _).symm) (h2.trans (z0 _).symm) (h3.trans (z0 _).symm), z0]

theorem eq_zero (G : Conic) {z w v : ℂ} (h : cr z w v ≠ 0) (h1 : ∀ y, G.pol z y = 0)
    (h2 : ∀ y, G.pol w y = 0) (h3 : ∀ y, G.pol v y = 0) : G = zero := by
  have all : ∀ x y, G.pol x y = 0 := fun x y =>
    G.polar_zero h (by rw [pol_comm]; exact h1 x) (by rw [pol_comm]; exact h2 x)
      (by rw [pol_comm]; exact h3 x) y
  have a00 := all 0 0; have a01 := all 0 1; have a0i := all 0 Complex.I
  have a11 := all 1 1; have a1i := all 1 Complex.I; have aii := all Complex.I Complex.I
  simp [pol, aff] at a00 a01 a0i a11 a1i aii
  ext <;> simp only [zero] <;> linarith

/-- A singular conic through five points, no three collinear, vanishes. -/
theorem singular_zero (G : Conic) (z : Fin 5 → ℂ) (hz : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → cr (z i) (z j) (z k) ≠ 0)
    (hv : ∀ i, G.val (z i) = 0) (hdet : G.det = 0) : G = zero := by
  by_contra hG
  have tri : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      G.pol (z i) (z j) = 0 ∨ G.pol (z i) (z k) = 0 ∨ G.pol (z j) (z k) = 0 := by
    intro i j k _ _ _
    have := G.gram (z i) (z j) (z k) (hv i) (hv j) (hv k)
    rw [hdet, mul_zero] at this
    rcases mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_left two_ne_zero) with h | h
    · rcases mul_eq_zero.1 h with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have full : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → G.pol (z i) (z j) = 0 → G.pol (z i) (z k) = 0 →
      G.pol (z j) (z k) = 0 → False := by
    intro i j k hij hik hjk h1 h2 h3
    have hc := hz i j k hij hik hjk
    refine hG (G.eq_zero hc (G.polar_zero hc (hv i) h1 h2)
      (G.polar_zero hc (by rw [pol_comm]; exact h1) (hv j) h3)
      (G.polar_zero hc (by rw [pol_comm]; exact h2) (by rw [pol_comm]; exact h3) (hv k)))
  have share : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l → G.pol (z i) (z j) = 0 →
      G.pol (z i) (z k) = 0 → False := by
    intro i j k l hij hik hil hjk hjl hkl h1 h2
    have h3 := G.polar_zero (hz i j k hij hik hjk) (hv i) h1 h2 (z l)
    rcases tri j k l hjk hjl hkl with h | h | h
    · exact full i j k hij hik hjk h1 h2 h
    · exact full i j l hij hil hjl h1 h3 h
    · exact full i k l hik hil hkl h2 h3 h
  have main : ∀ i j k l m, i ≠ j → i ≠ k → i ≠ l → i ≠ m → j ≠ k → j ≠ l → j ≠ m → k ≠ l → k ≠ m →
      l ≠ m → G.pol (z i) (z j) = 0 → G.pol (z k) (z l) = 0 → False := by
    intro i j k l m hij hik hil him hjk hjl hjm hkl hkm hlm h1 h2
    rcases tri i k m hik him hkm with h | h | h
    · exact share i j k l hij hik hil hjk hjl hkl h1 h
    · exact share i j m l hij him hil hjm hjl hlm.symm h1 h
    · exact share k l m i hkl hkm hik.symm hlm hil.symm him.symm h2 h
  rcases tri 0 1 2 (by decide) (by decide) (by decide) with h | h | h
  · rcases tri 2 3 4 (by decide) (by decide) (by decide) with h' | h' | h'
    · exact main 0 1 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) h h'
    · exact main 0 1 2 4 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) h h'
    · exact main 0 1 3 4 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) h h'
  · rcases tri 1 3 4 (by decide) (by decide) (by decide) with h' | h' | h'
    · exact main 0 2 1 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) h h'
    · exact main 0 2 1 4 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) h h'
    · exact main 0 2 3 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) h h'
  · rcases tri 0 3 4 (by decide) (by decide) (by decide) with h' | h' | h'
    · exact main 1 2 0 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) h h'
    · exact main 1 2 0 4 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) h h'
    · exact main 1 2 3 4 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) h h'

theorem det_line (G H : Conic) : ∃ B C : ℝ, ∀ t, (G.line H t).det = H.det * t ^ 3 + B * t ^ 2 + C * t + G.det := by
  refine ⟨G.a * (H.c * H.f - H.e ^ 2) + H.a * (G.c * H.f + H.c * G.f - 2 * G.e * H.e)
      - G.b * (H.b * H.f - H.e * H.d) - H.b * (G.b * H.f + H.b * G.f - G.e * H.d - H.e * G.d)
      + G.d * (H.b * H.e - H.c * H.d) + H.d * (G.b * H.e + H.b * G.e - G.c * H.d - H.c * G.d),
    H.a * (G.c * G.f - G.e ^ 2) + G.a * (G.c * H.f + H.c * G.f - 2 * G.e * H.e)
      - H.b * (G.b * G.f - G.e * G.d) - G.b * (G.b * H.f + H.b * G.f - G.e * H.d - H.e * G.d)
      + H.d * (G.b * G.e - G.c * G.d) + G.d * (G.b * H.e + H.b * G.e - G.c * H.d - H.c * G.d), fun t => ?_⟩
  unfold det line; ring

end Conic

/-- A real cubic has a root. -/
theorem cubic_root {A B C E : ℝ} (hA : A ≠ 0) : ∃ t : ℝ, A * t ^ 3 + B * t ^ 2 + C * t + E = 0 := by
  have pos : ∀ A B C E : ℝ, 0 < A → ∃ t : ℝ, A * t ^ 3 + B * t ^ 2 + C * t + E = 0 := by
    intro A B C E hA
    set N := 1 + (|B| + |C| + |E|) / A with hN
    have hS : 0 ≤ |B| + |C| + |E| := by positivity
    have hN1 : 1 ≤ N := by have := div_nonneg hS hA.le; linarith
    have hAN : A * N = A + (|B| + |C| + |E|) := by rw [hN]; field_simp
    have hN2 : 1 ≤ N ^ 2 := one_le_pow₀ hN1
    have hN3 : N ≤ N ^ 2 := by nlinarith
    have b1 := abs_le.1 (le_refl |B|); have b2 := abs_le.1 (le_refl |C|); have b3 := abs_le.1 (le_refl |E|)
    have key : (|B| + |C| + |E|) * N ^ 2 < A * N ^ 3 := by
      rw [show A * N ^ 3 = (A * N) * N ^ 2 by ring, hAN]; nlinarith
    have t1 : |B * N ^ 2| ≤ |B| * N ^ 2 := by rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ N ^ 2)]
    have t2 : |C * N| ≤ |C| * N ^ 2 := by
      rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ N)]
      exact mul_le_mul_of_nonneg_left hN3 (abs_nonneg _)
    have t3 : |E| ≤ |E| * N ^ 2 := le_mul_of_one_le_right (abs_nonneg _) hN2
    have t1 := abs_le.1 t1; have t2 := abs_le.1 t2
    have hc : ContinuousOn (fun t : ℝ => A * t ^ 3 + B * t ^ 2 + C * t + E) (Set.Icc (-N) N) := by fun_prop
    obtain ⟨t, -, ht⟩ := intermediate_value_Icc (by linarith : -N ≤ N) hc
      (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨by
        rw [show (-N) ^ 3 = -N ^ 3 by ring, neg_sq]; linarith [t1.2, t2.1, b3.2],
        by linarith [t1.1, t2.1, b3.1]⟩)
    exact ⟨t, ht⟩
  rcases lt_or_gt_of_ne hA with h | h
  · obtain ⟨t, ht⟩ := pos (-A) (-B) (-C) (-E) (by linarith)
    exact ⟨t, by linarith⟩
  · exact pos A B C E h

/-- A cubic with four roots has zero leading coefficient. -/
theorem cubic_four {A B C E : ℝ} (t : Fin 4 → ℝ) (ht : Function.Injective t)
    (h : ∀ i, A * t i ^ 3 + B * t i ^ 2 + C * t i + E = 0) : A = 0 := by
  have ne : ∀ i j, i ≠ j → t i - t j ≠ 0 := fun i j hij => sub_ne_zero.2 (ht.ne hij)
  have d1 : ∀ i j, i ≠ j → A * (t i ^ 2 + t i * t j + t j ^ 2) + B * (t i + t j) + C = 0 := by
    intro i j hij
    refine (mul_eq_zero.1 ?_).resolve_left (ne i j hij)
    linear_combination h i - h j
  have d2 : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → A * (t i + t j + t k) + B = 0 := by
    intro i j k hij hik hjk
    refine (mul_eq_zero.1 ?_).resolve_left (ne j k hjk)
    linear_combination d1 i j hij - d1 i k hik
  refine (mul_eq_zero.1 ?_).resolve_left (ne 2 3 (by decide))
  linear_combination d2 0 1 2 (by decide) (by decide) (by decide) - d2 0 1 3 (by decide) (by decide) (by decide)

namespace Conic

theorem val_line (G H : Conic) (t : ℝ) (z : ℂ) : (G.line H t).val z = G.val z + t * H.val z := by
  unfold val pol aff line; ring

/-- At most three singular conics take prescribed values at five points, no three collinear. -/
theorem no_four (z : Fin 5 → ℂ) (hz : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → cr (z i) (z j) (z k) ≠ 0)
    (c : Fin 5 → ℝ) (F : Fin 4 → Conic) (hF : Function.Injective F)
    (hv : ∀ i j, (F i).val (z j) = c j) (hd : ∀ i, (F i).det = 0) : False := by
  let D : Fin 4 → Conic := fun i => (F i).line (F 0) (-1)
  have hDv : ∀ i j, (D i).val (z j) = 0 := by
    intro i j; simp only [D]; rw [val_line, hv, hv]; ring
  have hD0 : ∀ i, i ≠ 0 → D i ≠ zero := by
    intro i hi h
    refine hi (hF ?_)
    simp only [D, line, zero, Conic.mk.injEq] at h
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    ext <;> linarith
  have hDd : (D 1).det ≠ 0 := fun h => hD0 1 (by decide) (singular_zero _ z hz (hDv 1) h)
  have prop : ∀ i, ∃ t : ℝ, F i = (F 0).line (D 1) t := by
    intro i
    obtain ⟨B, C, hBC⟩ := (D i).det_line (D 1)
    obtain ⟨t, ht⟩ := cubic_root (B := B) (C := C) (E := (D i).det) hDd
    have h0 : (D i).line (D 1) t = zero := singular_zero _ z hz
      (fun j => by rw [val_line, hDv, hDv]; ring) (by rw [hBC, ht])
    refine ⟨-t, ?_⟩
    simp only [D, line, zero, Conic.mk.injEq] at h0 ⊢
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h0
    ext <;> simp only <;> linarith
  choose t ht using prop
  obtain ⟨B, C, hBC⟩ := (F 0).det_line (D 1)
  refine hDd (cubic_four (B := B) (C := C) (E := (F 0).det) t (fun i j h => hF ?_) fun i => ?_)
  · rw [ht i, ht j, h]
  · rw [← hBC, ← ht]; exact hd i

end Conic

/-- The plane of differences of squared distances to three pins. -/
def diffs (p a b q : ℂ) : ℂ := ⟨dist q p ^ 2 - dist q a ^ 2, dist q p ^ 2 - dist q b ^ 2⟩

theorem cr_diffs (p a b q q' q'' : ℂ) :
    cr (diffs p a b q) (diffs p a b q') (diffs p a b q'') = 4 * cr p a b * cr q q' q'' := by
  unfold cr diffs; simp only [dist_sq]; ring

/-- Three noncollinear pins define a singular conic. -/
theorem exists_pin_conic {p a b : ℂ} (h : cr p a b ≠ 0) : ∃ F : Conic, F.det = 0 ∧
    (∀ q, F.val (diffs p a b q) = dist q p ^ 2) ∧ dist p a ^ 2 = F.c / (4 * (F.a * F.c - F.b ^ 2)) := by
  set δ := cr p a b with hδ
  set a1 := a.re - p.re with ha1; set a2 := a.im - p.im with ha2
  set b1 := b.re - p.re with hb1; set b2 := b.im - p.im with hb2
  have hδ' : δ = a1 * b2 - a2 * b1 := rfl
  set A := a1 ^ 2 + a2 ^ 2 with hA
  set B := b1 ^ 2 + b2 ^ 2 with hB
  set E := a1 * b1 + a2 * b2 with hE
  have hlag : A * B - E ^ 2 = δ ^ 2 := by rw [hA, hB, hE, hδ']; ring
  let F : Conic := ⟨B / (4 * δ ^ 2), -E / (4 * δ ^ 2), A / (4 * δ ^ 2), (B * A - E * B) / (4 * δ ^ 2),
    (-E * A + A * B) / (4 * δ ^ 2), (B * A ^ 2 - 2 * E * A * B + A * B ^ 2) / (4 * δ ^ 2)⟩
  refine ⟨F, ?_, fun q => ?_, ?_⟩
  · simp only [Conic.det, F]; field_simp; ring
  · set x := q.re - p.re with hx
    set y := q.im - p.im with hy
    have e0 : dist q p ^ 2 = x ^ 2 + y ^ 2 := by rw [dist_sq]
    have e1 : dist q p ^ 2 - dist q a ^ 2 = 2 * (x * a1 + y * a2) - A := by
      rw [dist_sq, dist_sq, hA, hx, hy, ha1, ha2]; ring
    have e2 : dist q p ^ 2 - dist q b ^ 2 = 2 * (x * b1 + y * b2) - B := by
      rw [dist_sq, dist_sq, hB, hx, hy, hb1, hb2]; ring
    unfold diffs; rw [e1, e2, e0]
    simp only [Conic.val, Conic.pol, aff, F]
    have key : B * (x * a1 + y * a2) ^ 2 - 2 * E * (x * a1 + y * a2) * (x * b1 + y * b2)
        + A * (x * b1 + y * b2) ^ 2 = δ ^ 2 * (x ^ 2 + y ^ 2) := by
      rw [hA, hB, hE, hδ']; ring
    field_simp
    linear_combination 4 * key
  · have e0 : dist p a ^ 2 = A := by rw [dist_sq, hA, ha1, ha2]; ring
    rw [e0]
    simp only [F]
    have : 4 * (B / (4 * δ ^ 2) * (A / (4 * δ ^ 2)) - (-E / (4 * δ ^ 2)) ^ 2) = 1 / (4 * δ ^ 2) := by
      field_simp; linear_combination hlag
    rw [this]; field_simp

end

end Erdos132RareDistances
