import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Push
import Conjectures.DensityFolkmanSymplectic

/-!
# Explicit Symplectic Generalized Quadrangle `W(p)` over `ZMod p` (`lines.md` §2–3)

Constructs the symplectic generalized quadrangle `W(p)` in `PG(3, F_p)` for any
prime `p` (`[Fact p.Prime]`) using canonical normalized points (4 affine cells)
and canonical RREF totally isotropic lines (5 pivot cells), proving unconditionally:

- `Fintype.card (SympPt p) = (p + 1) * (p ^ 2 + 1)`
- `Fintype.card (SympLn p) = (p + 1) * (p ^ 2 + 1)`
- Every line has `p + 1` points; every point lies on `p + 1` lines.
- Distinct points lie on a line iff orthogonal under `sympForm`, and that line is unique.
- Orthogonality counts: `|P^⊥| = p^2 + p + 1`, and `|P^⊥ ∩ Q^⊥| = p + 1` for `P ≠ Q`.
- The generalized quadrangle (no-triangles) property holds.
- Packages everything into `sympSpectralGQ p : SpectralGQ (SympPt p) (SympLn p) p`.
-/

namespace DensityFolkman

open Finset

section SymplecticGQ

variable {p : ℕ} [Fact p.Prime]

private lemma p_pos : 0 < p := (Fact.out : p.Prime).pos
private lemma p_gt_one : 1 < p := (Fact.out : p.Prime).one_lt

/-! ## 1. Canonical normalized points in `PG(3, F_p)` -/

/-- Points of `PG(3, F_p)` represented as canonical normalized vectors
(first nonzero coordinate equal to `1`). -/
inductive SympPt (p : ℕ) : Type
  | c0 (a b c : ZMod p)
  | c1 (a b : ZMod p)
  | c2 (a : ZMod p)
  | c3
  deriving DecidableEq

/-- Equivalence with the disjoint union of the four affine cells. -/
def sympPtEquiv (p : ℕ) :
    SympPt p ≃ ((ZMod p × ZMod p × ZMod p) ⊕ (ZMod p × ZMod p)) ⊕ (ZMod p ⊕ Unit) where
  toFun
    | .c0 a b c => Sum.inl (Sum.inl (a, b, c))
    | .c1 a b   => Sum.inl (Sum.inr (a, b))
    | .c2 a     => Sum.inr (Sum.inl a)
    | .c3       => Sum.inr (Sum.inr ())
  invFun
    | Sum.inl (Sum.inl (a, b, c)) => .c0 a b c
    | Sum.inl (Sum.inr (a, b))    => .c1 a b
    | Sum.inr (Sum.inl a)         => .c2 a
    | Sum.inr (Sum.inr ())        => .c3
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with (⟨a, b, c⟩ | ⟨a, b⟩) | (a | ⟨⟩) <;> rfl

instance instFintypeSympPt (p : ℕ) [NeZero p] : Fintype (SympPt p) :=
  Fintype.ofEquiv _ (sympPtEquiv p).symm

lemma card_sympPt (p : ℕ) [NeZero p] :
    Fintype.card (SympPt p) = (p + 1) * (p ^ 2 + 1) := by
  rw [Fintype.card_congr (sympPtEquiv p)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_unit, ZMod.card]
  ring

/-- Underlying normalized coordinate vector in `Fin 4 → ZMod p`. -/
def SympPt.vec {p : ℕ} : SympPt p → Fin 4 → ZMod p
  | .c0 a b c => ![1, a, b, c]
  | .c1 a b   => ![0, 1, a, b]
  | .c2 a     => ![0, 0, 1, a]
  | .c3       => ![0, 0, 0, 1]

lemma SympPt.vec_ne_zero (P : SympPt p) : P.vec ≠ 0 := by
  cases P <;> intro h
  · have := congrFun h 0; simp [SympPt.vec] at this
  · have := congrFun h 1; simp [SympPt.vec] at this
  · have := congrFun h 2; simp [SympPt.vec] at this
  · have := congrFun h 3; simp [SympPt.vec] at this

private lemma vec4_0 {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 0 = a := rfl
private lemma vec4_1 {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 1 = b := rfl
private lemma vec4_2 {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 2 = c := rfl
private lemma vec4_3 {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 3 = d := rfl

lemma SympPt.vec_smul_eq_iff {P Q : SympPt p} {c : ZMod p}
    (h : P.vec = c • Q.vec) : P = Q ∧ c = 1 := by
  have h0 : P.vec 0 = c * Q.vec 0 := congrFun h 0
  have h1 : P.vec 1 = c * Q.vec 1 := congrFun h 1
  have h2 : P.vec 2 = c * Q.vec 2 := congrFun h 2
  have h3 : P.vec 3 = c * Q.vec 3 := congrFun h 3
  cases P <;> cases Q
  · rw [SympPt.vec, SympPt.vec, vec4_0, vec4_0] at h0
    rw [SympPt.vec, SympPt.vec, vec4_1, vec4_1] at h1
    rw [SympPt.vec, SympPt.vec, vec4_2, vec4_2] at h2
    rw [SympPt.vec, SympPt.vec, vec4_3, vec4_3] at h3
    have hc : c = 1 := by simpa using h0.symm
    subst hc; simp only [one_mul] at h1 h2 h3; subst_vars; exact ⟨rfl, rfl⟩
  · rw [SympPt.vec, SympPt.vec, vec4_0, vec4_0, mul_zero] at h0; exact absurd h0 one_ne_zero
  · rw [SympPt.vec, SympPt.vec, vec4_0, vec4_0, mul_zero] at h0; exact absurd h0 one_ne_zero
  · rw [SympPt.vec, SympPt.vec, vec4_0, vec4_0, mul_zero] at h0; exact absurd h0 one_ne_zero
  · rw [SympPt.vec, SympPt.vec, vec4_0, vec4_0, mul_one] at h0
    rw [SympPt.vec, SympPt.vec, vec4_1, vec4_1] at h1
    rw [← h0, zero_mul] at h1; exact absurd h1 one_ne_zero
  · rw [SympPt.vec, SympPt.vec, vec4_1, vec4_1] at h1
    rw [SympPt.vec, SympPt.vec, vec4_2, vec4_2] at h2
    rw [SympPt.vec, SympPt.vec, vec4_3, vec4_3] at h3
    have hc : c = 1 := by simpa using h1.symm
    subst hc; simp only [one_mul] at h2 h3; subst_vars; exact ⟨rfl, rfl⟩
  · rw [SympPt.vec, SympPt.vec, vec4_1, vec4_1, mul_zero] at h1; exact absurd h1 one_ne_zero
  · rw [SympPt.vec, SympPt.vec, vec4_1, vec4_1, mul_zero] at h1; exact absurd h1 one_ne_zero
  · rw [SympPt.vec, SympPt.vec, vec4_0, vec4_0, mul_one] at h0
    rw [SympPt.vec, SympPt.vec, vec4_2, vec4_2] at h2
    rw [← h0, zero_mul] at h2; exact absurd h2 one_ne_zero
  · rw [SympPt.vec, SympPt.vec, vec4_1, vec4_1, mul_one] at h1
    rw [SympPt.vec, SympPt.vec, vec4_2, vec4_2] at h2
    rw [← h1, zero_mul] at h2; exact absurd h2 one_ne_zero
  · rw [SympPt.vec, SympPt.vec, vec4_2, vec4_2] at h2
    rw [SympPt.vec, SympPt.vec, vec4_3, vec4_3] at h3
    have hc : c = 1 := by simpa using h2.symm
    subst hc; simp only [one_mul] at h3; subst_vars; exact ⟨rfl, rfl⟩
  · rw [SympPt.vec, SympPt.vec, vec4_2, vec4_2, mul_zero] at h2; exact absurd h2 one_ne_zero
  · rw [SympPt.vec, SympPt.vec, vec4_0, vec4_0, mul_one] at h0
    rw [SympPt.vec, SympPt.vec, vec4_3, vec4_3] at h3
    rw [← h0, zero_mul] at h3; exact absurd h3 one_ne_zero
  · rw [SympPt.vec, SympPt.vec, vec4_1, vec4_1, mul_one] at h1
    rw [SympPt.vec, SympPt.vec, vec4_3, vec4_3] at h3
    rw [← h1, zero_mul] at h3; exact absurd h3 one_ne_zero
  · rw [SympPt.vec, SympPt.vec, vec4_2, vec4_2, mul_one] at h2
    rw [SympPt.vec, SympPt.vec, vec4_3, vec4_3] at h3
    rw [← h2, zero_mul] at h3; exact absurd h3 one_ne_zero
  · rw [SympPt.vec, vec4_3, mul_one] at h3
    exact ⟨rfl, h3.symm⟩

lemma SympPt.vec_injective : Function.Injective (@SympPt.vec p) := by
  intro P Q h
  exact (SympPt.vec_smul_eq_iff (c := 1) (by simpa using h)).1

/-- Normalize any nonzero vector `x : Fin 4 → ZMod p` into its canonical `SympPt p`. -/
def normalizeVec (x : Fin 4 → ZMod p) : SympPt p :=
  if x 0 ≠ 0 then .c0 ((x 0)⁻¹ * x 1) ((x 0)⁻¹ * x 2) ((x 0)⁻¹ * x 3)
  else if x 1 ≠ 0 then .c1 ((x 1)⁻¹ * x 2) ((x 1)⁻¹ * x 3)
  else if x 2 ≠ 0 then .c2 ((x 2)⁻¹ * x 3)
  else .c3

/-- The leading nonzero entry of `x`. -/
def leadCoeff (x : Fin 4 → ZMod p) : ZMod p :=
  if x 0 ≠ 0 then x 0
  else if x 1 ≠ 0 then x 1
  else if x 2 ≠ 0 then x 2
  else x 3

lemma leadCoeff_ne_zero {x : Fin 4 → ZMod p} (hx : x ≠ 0) : leadCoeff x ≠ 0 := by
  unfold leadCoeff
  split_ifs with h0 h1 h2
  · exact h0
  · exact h1
  · exact h2
  · intro h3
    apply hx
    ext i; fin_cases i <;> simp_all

lemma eq_leadCoeff_smul_normalizeVec {x : Fin 4 → ZMod p} (_hx : x ≠ 0) :
    x = leadCoeff x • (normalizeVec x).vec := by
  unfold leadCoeff normalizeVec
  split_ifs with h0 h1 h2
  · ext i; fin_cases i <;> simp [SympPt.vec, mul_inv_cancel_left₀ h0]
  · push Not at h0
    ext i; fin_cases i <;> simp [SympPt.vec, h0, mul_inv_cancel_left₀ h1]
  · push Not at h0 h1
    ext i; fin_cases i <;> simp [SympPt.vec, h0, h1, mul_inv_cancel_left₀ h2]
  · push Not at h0 h1 h2
    ext i; fin_cases i <;> simp [SympPt.vec, h0, h1, h2]

/-- Projective counting lemma: for any cone `S ⊆ Fin 4 → ZMod p` closed under
nonzero scalar multiplication and containing `0`,
`S.card - 1 = (p - 1) * #{P : SympPt p | P.vec ∈ S}`. -/
lemma card_cone_eq_mul_card_pts (S : Finset (Fin 4 → ZMod p))
    (h0 : (0 : Fin 4 → ZMod p) ∈ S)
    (hscale : ∀ (c : ZMod p), c ≠ 0 → ∀ x ∈ S, c • x ∈ S) :
    S.card - 1 = (p - 1) * (Finset.univ.filter (fun P : SympPt p => P.vec ∈ S)).card := by
  let S_nz := S.erase 0
  let Pts := Finset.univ.filter (fun P : SympPt p => P.vec ∈ S)
  let Nz := Finset.univ.filter (fun c : ZMod p => c ≠ 0)
  have hS_nz : S_nz.card = S.card - 1 := Finset.card_erase_of_mem h0
  have hNz : Nz.card = p - 1 := by
    have h0_mem : (0 : ZMod p) ∈ (Finset.univ : Finset (ZMod p)) := Finset.mem_univ 0
    have heq : Nz = (Finset.univ : Finset (ZMod p)).erase 0 := by
      ext c; simp [Nz]
    rw [heq, Finset.card_erase_of_mem h0_mem, Finset.card_univ, ZMod.card]
  have hbij : S_nz.card = (Nz ×ˢ Pts).card := by
    refine Finset.card_bij (fun x _ => (leadCoeff x, normalizeVec x)) ?_ ?_ ?_
    · intro x hx
      rcases Finset.mem_erase.mp hx with ⟨hx0, hxS⟩
      have hlc : leadCoeff x ≠ 0 := leadCoeff_ne_zero hx0
      refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlc⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      have heq := eq_leadCoeff_smul_normalizeVec hx0
      have hinv : (leadCoeff x)⁻¹ • x = (normalizeVec x).vec := by
        calc (leadCoeff x)⁻¹ • x
            = (leadCoeff x)⁻¹ • (leadCoeff x • (normalizeVec x).vec) := congrArg ((leadCoeff x)⁻¹ • ·) heq
          _ = (normalizeVec x).vec := by rw [smul_smul, inv_mul_cancel₀ hlc, one_smul]
      rw [← hinv]
      exact hscale (leadCoeff x)⁻¹ (inv_ne_zero hlc) x hxS
    · intro x hx y hy heq
      have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
      have hy0 : y ≠ 0 := (Finset.mem_erase.mp hy).1
      have h1 : leadCoeff x = leadCoeff y := congrArg Prod.fst heq
      have h2 : normalizeVec x = normalizeVec y := congrArg Prod.snd heq
      rw [eq_leadCoeff_smul_normalizeVec hx0, eq_leadCoeff_smul_normalizeVec hy0, h1, h2]
    · intro ⟨c, P⟩ hmem
      rcases Finset.mem_product.mp hmem with ⟨hc, hP⟩
      have hc0 : c ≠ 0 := (Finset.mem_filter.mp hc).2
      have hPS : P.vec ∈ S := (Finset.mem_filter.mp hP).2
      refine ⟨c • P.vec, ?_, ?_⟩
      · refine Finset.mem_erase.mpr ⟨?_, hscale c hc0 P.vec hPS⟩
        intro hzero
        exact P.vec_ne_zero ((smul_eq_zero.mp hzero).resolve_left hc0)
      · have hx0 : c • P.vec ≠ 0 := fun hzero =>
          P.vec_ne_zero ((smul_eq_zero.mp hzero).resolve_left hc0)
        have hrel : (normalizeVec (c • P.vec)).vec =
            ((leadCoeff (c • P.vec))⁻¹ * c) • P.vec := by
          have heq := eq_leadCoeff_smul_normalizeVec hx0
          have hlc : leadCoeff (c • P.vec) ≠ 0 := leadCoeff_ne_zero hx0
          calc (normalizeVec (c • P.vec)).vec
              = (leadCoeff (c • P.vec))⁻¹ • (leadCoeff (c • P.vec) •
                  (normalizeVec (c • P.vec)).vec) := by
                rw [smul_smul, inv_mul_cancel₀ hlc, one_smul]
            _ = (leadCoeff (c • P.vec))⁻¹ • (c • P.vec) := by rw [← heq]
            _ = ((leadCoeff (c • P.vec))⁻¹ * c) • P.vec := by rw [smul_smul]
        obtain ⟨hPeq, hceq⟩ := SympPt.vec_smul_eq_iff hrel
        have hlc_eq : leadCoeff (c • P.vec) = c := by
          have hlc : leadCoeff (c • P.vec) ≠ 0 := leadCoeff_ne_zero hx0
          calc leadCoeff (c • P.vec)
              = leadCoeff (c • P.vec) * ((leadCoeff (c • P.vec))⁻¹ * c) := by rw [hceq, mul_one]
            _ = c := mul_inv_cancel_left₀ hlc c
        exact Prod.ext hlc_eq hPeq
  rw [← hS_nz, hbij, Finset.card_product, hNz]

/-! ## 2. Orthogonality counts (`|P^⊥| = p^2 + p + 1` and `|P^⊥ ∩ Q^⊥| = p + 1`) -/

/-- Orthogonality predicate on canonical points. -/
def SympPt.orth (P Q : SympPt p) : Prop :=
  sympForm P.vec Q.vec = 0

instance instDecidableRelSympOrth : DecidableRel (SympPt.orth (p := p)) :=
  fun P Q => inferInstanceAs (Decidable (sympForm P.vec Q.vec = 0))

lemma SympPt.orth_self (P : SympPt p) : P.orth P := sympForm_self P.vec

lemma SympPt.orth_symm (P Q : SympPt p) : P.orth Q ↔ Q.orth P := by
  unfold SympPt.orth
  rw [sympForm_skew]
  exact neg_eq_zero

/-- The hyperplane `P^⊥` in `(Fin 4 → ZMod p)` has cardinality `p ^ 3`. -/
lemma card_orthVec_single (P : SympPt p) :
    (Finset.univ.filter (fun x : Fin 4 → ZMod p => sympForm P.vec x = 0)).card = p ^ 3 := by
  have h1 : ∃ y₀ : Fin 4 → ZMod p, sympForm P.vec y₀ = 1 := by
    by_contra hall
    push Not at hall
    have hzero : ∀ y : Fin 4 → ZMod p, sympForm P.vec y = 0 := by
      intro y
      by_contra hne
      have := hall ((sympForm P.vec y)⁻¹ • y)
      rw [sympForm_smul_right, inv_mul_cancel₀ hne] at this
      exact this rfl
    exact P.vec_ne_zero (sympForm_nondegenerate P.vec hzero)
  obtain ⟨y₀, hy₀⟩ := h1
  let K := Finset.univ.filter (fun x : Fin 4 → ZMod p => sympForm P.vec x = 0)
  have hcard : Fintype.card (Fin 4 → ZMod p) = (K ×ˢ (Finset.univ : Finset (ZMod p))).card := by
    rw [← Finset.card_univ]
    refine Finset.card_bij
      (fun x _ => (x - sympForm P.vec x • y₀, sympForm P.vec x)) ?_ ?_ ?_
    · intro x _
      refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        Finset.mem_univ _⟩
      rw [sub_eq_add_neg, sympForm_add_right, ← neg_one_smul (ZMod p), sympForm_smul_right,
        sympForm_smul_right, hy₀]
      ring
    · intro x _ y _ heq
      have h1' : x - sympForm P.vec x • y₀ = y - sympForm P.vec y • y₀ := congrArg Prod.fst heq
      have h2' : sympForm P.vec x = sympForm P.vec y := congrArg Prod.snd heq
      rw [h2'] at h1'
      exact sub_left_inj.mp h1'
    · intro ⟨u, c⟩ hmem
      have hu : sympForm P.vec u = 0 := (Finset.mem_filter.mp (Finset.mem_product.mp hmem).1).2
      refine ⟨u + c • y₀, Finset.mem_univ _, ?_⟩
      have hval : sympForm P.vec (u + c • y₀) = c := by
        rw [sympForm_add_right, sympForm_smul_right, hu, hy₀]
        ring
      exact Prod.ext (by rw [hval, add_sub_cancel_right]) hval
  rw [Finset.card_product, Finset.card_univ, ZMod.card, Fintype.card_fun,
    Fintype.card_fin, ZMod.card] at hcard
  have hp : 0 < p := p_pos
  have : K.card * p = p ^ 3 * p := by
    calc K.card * p = p ^ 4 := hcard.symm
      _ = p ^ 3 * p := by ring
  exact Nat.eq_of_mul_eq_mul_right hp this

/-- For distinct `P ≠ Q`, the codimension-2 subspace `P^⊥ ∩ Q^⊥` has cardinality `p ^ 2`. -/
lemma card_orthVec_pair {P Q : SympPt p} (hPQ : P ≠ Q) :
    (Finset.univ.filter (fun x : Fin 4 → ZMod p =>
      sympForm P.vec x = 0 ∧ sympForm Q.vec x = 0)).card = p ^ 2 := by
  have hx0 : ∃ x₀ : Fin 4 → ZMod p, sympForm P.vec x₀ = 1 := by
    by_contra hall; push Not at hall
    have hzero : ∀ y, sympForm P.vec y = 0 := by
      intro y; by_contra hne
      have := hall ((sympForm P.vec y)⁻¹ • y)
      rw [sympForm_smul_right, inv_mul_cancel₀ hne] at this; exact this rfl
    exact P.vec_ne_zero (sympForm_nondegenerate P.vec hzero)
  obtain ⟨x₀, hx₀⟩ := hx0
  let v : Fin 4 → ZMod p := Q.vec - sympForm Q.vec x₀ • P.vec
  have hv_ne : v ≠ 0 := by
    intro h0
    have hEq : Q.vec = sympForm Q.vec x₀ • P.vec := sub_eq_zero.mp h0
    exact hPQ (SympPt.vec_smul_eq_iff hEq).1.symm
  have hy0 : ∃ y₀ : Fin 4 → ZMod p, sympForm v y₀ ≠ 0 := by
    by_contra hall; push Not at hall
    exact hv_ne (sympForm_nondegenerate v hall)
  obtain ⟨y₀, hy₀⟩ := hy0
  have hv_eval : ∀ z, sympForm v z = sympForm Q.vec z - sympForm Q.vec x₀ * sympForm P.vec z := by
    intro z
    change sympForm (Q.vec - sympForm Q.vec x₀ • P.vec) z = _
    rw [sub_eq_add_neg, sympForm_add_left, ← neg_one_smul (ZMod p), sympForm_smul_left,
      sympForm_smul_left]
    ring
  let y₁ : Fin 4 → ZMod p := (sympForm v y₀)⁻¹ • (y₀ - sympForm P.vec y₀ • x₀)
  have hy₁P : sympForm P.vec y₁ = 0 := by
    change sympForm P.vec ((sympForm v y₀)⁻¹ • (y₀ - sympForm P.vec y₀ • x₀)) = 0
    rw [sympForm_smul_right, sub_eq_add_neg, sympForm_add_right, ← neg_one_smul (ZMod p),
      sympForm_smul_right, sympForm_smul_right, hx₀]
    ring
  have hy₁Q : sympForm Q.vec y₁ = 1 := by
    have h1 : sympForm Q.vec (y₀ - sympForm P.vec y₀ • x₀) = sympForm v y₀ := by
      rw [hv_eval y₀, sub_eq_add_neg, sympForm_add_right, ← neg_one_smul (ZMod p),
        sympForm_smul_right, sympForm_smul_right]
      ring
    simp only [y₁, sympForm_smul_right, h1, inv_mul_cancel₀ hy₀]
  let x₁ : Fin 4 → ZMod p := x₀ - sympForm Q.vec x₀ • y₁
  have hx₁P : sympForm P.vec x₁ = 1 := by
    change sympForm P.vec (x₀ - sympForm Q.vec x₀ • y₁) = 1
    rw [sub_eq_add_neg, sympForm_add_right, ← neg_one_smul (ZMod p),
      sympForm_smul_right, sympForm_smul_right, hx₀, hy₁P]
    ring
  have hx₁Q : sympForm Q.vec x₁ = 0 := by
    change sympForm Q.vec (x₀ - sympForm Q.vec x₀ • y₁) = 0
    rw [sub_eq_add_neg, sympForm_add_right, ← neg_one_smul (ZMod p),
      sympForm_smul_right, sympForm_smul_right, hy₁Q]
    ring
  let K := Finset.univ.filter (fun x : Fin 4 → ZMod p =>
    sympForm P.vec x = 0 ∧ sympForm Q.vec x = 0)
  have hcard : Fintype.card (Fin 4 → ZMod p) =
      (K ×ˢ (Finset.univ : Finset (ZMod p × ZMod p))).card := by
    rw [← Finset.card_univ]
    refine Finset.card_bij
      (fun x _ => (x - sympForm P.vec x • x₁ - sympForm Q.vec x • y₁,
        (sympForm P.vec x, sympForm Q.vec x))) ?_ ?_ ?_
    · intro x _
      refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩,
        Finset.mem_univ _⟩
      · rw [sub_eq_add_neg, sympForm_add_right, ← neg_one_smul (ZMod p), sympForm_smul_right,
          sympForm_smul_right, sub_eq_add_neg, sympForm_add_right, ← neg_one_smul (ZMod p),
          sympForm_smul_right, sympForm_smul_right, hx₁P, hy₁P]
        ring
      · rw [sub_eq_add_neg, sympForm_add_right, ← neg_one_smul (ZMod p), sympForm_smul_right,
          sympForm_smul_right, sub_eq_add_neg, sympForm_add_right, ← neg_one_smul (ZMod p),
          sympForm_smul_right, sympForm_smul_right, hx₁Q, hy₁Q]
        ring
    · intro x _ y _ heq
      have h1' := congrArg Prod.fst heq
      have h2' := congrArg (Prod.fst ∘ Prod.snd) heq
      have h3' := congrArg (Prod.snd ∘ Prod.snd) heq
      dsimp only [Function.comp] at h1' h2' h3'
      rw [h2', h3'] at h1'
      exact sub_left_inj.mp (sub_left_inj.mp h1')
    · intro ⟨u, ⟨a, b⟩⟩ hmem
      have hu := (Finset.mem_filter.mp (Finset.mem_product.mp hmem).1).2
      refine ⟨u + a • x₁ + b • y₁, Finset.mem_univ _, ?_⟩
      have hPval : sympForm P.vec (u + a • x₁ + b • y₁) = a := by
        simp only [sympForm_add_right, sympForm_smul_right, hu.1, hx₁P, hy₁P]; ring
      have hQval : sympForm Q.vec (u + a • x₁ + b • y₁) = b := by
        simp only [sympForm_add_right, sympForm_smul_right, hu.2, hx₁Q, hy₁Q]; ring
      refine Prod.ext ?_ (Prod.ext hPval hQval)
      rw [hPval, hQval]
      ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [Finset.card_product, Finset.card_univ, Fintype.card_prod, ZMod.card,
    Fintype.card_fun, Fintype.card_fin, ZMod.card] at hcard
  have hp2 : 0 < p * p := Nat.mul_pos p_pos p_pos
  have : K.card * (p * p) = p ^ 2 * (p * p) := by
    calc K.card * (p * p) = p ^ 4 := hcard.symm
      _ = p ^ 2 * (p * p) := by ring
  exact Nat.eq_of_mul_eq_mul_right hp2 this

lemma card_orthPt_single (P : SympPt p) :
    (Finset.univ.filter (fun Q : SympPt p => P.orth Q)).card = p ^ 2 + p + 1 := by
  let S := Finset.univ.filter (fun x : Fin 4 → ZMod p => sympForm P.vec x = 0)
  have hcone := card_cone_eq_mul_card_pts S
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, sympForm_zero_right P.vec⟩)
    (fun c _ x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [sympForm_smul_right, (Finset.mem_filter.mp hx).2, mul_zero]⟩)
  rw [card_orthVec_single P] at hcone
  have hfilt : (Finset.univ.filter (fun Q : SympPt p => Q.vec ∈ S)) =
      Finset.univ.filter (fun Q : SympPt p => P.orth Q) := by
    ext Q
    exact ⟨fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_filter.mp h).2).2⟩,
           fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h).2⟩⟩⟩
  rw [hfilt] at hcone
  have hsub : 0 < p - 1 := Nat.sub_pos_of_lt p_gt_one
  have hp1 : 1 ≤ p := Nat.one_le_of_lt p_gt_one
  have hp3 : 1 ≤ p ^ 3 := Nat.one_le_pow 3 p p_pos
  have hmul : (p - 1) * (Finset.univ.filter (fun Q : SympPt p => P.orth Q)).card =
      (p - 1) * (p ^ 2 + p + 1) := by
    rw [← hcone]
    zify [hp1, hp3]
    ring
  exact Nat.eq_of_mul_eq_mul_left hsub hmul

lemma card_orthPt_pair {P Q : SympPt p} (hPQ : P ≠ Q) :
    (Finset.univ.filter (fun R : SympPt p => P.orth R ∧ Q.orth R)).card = p + 1 := by
  let S := Finset.univ.filter (fun x : Fin 4 → ZMod p =>
    sympForm P.vec x = 0 ∧ sympForm Q.vec x = 0)
  have hcone := card_cone_eq_mul_card_pts S
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, sympForm_zero_right _, sympForm_zero_right _⟩)
    (fun c _ x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have h := (Finset.mem_filter.mp hx).2
      exact ⟨by rw [sympForm_smul_right, h.1, mul_zero],
             by rw [sympForm_smul_right, h.2, mul_zero]⟩⟩)
  rw [card_orthVec_pair hPQ] at hcone
  have hfilt : (Finset.univ.filter (fun R : SympPt p => R.vec ∈ S)) =
      Finset.univ.filter (fun R : SympPt p => P.orth R ∧ Q.orth R) := by
    ext R
    exact ⟨fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_filter.mp h).2).2⟩,
           fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h).2⟩⟩⟩
  rw [hfilt] at hcone
  have hsub : 0 < p - 1 := Nat.sub_pos_of_lt p_gt_one
  have hp1 : 1 ≤ p := Nat.one_le_of_lt p_gt_one
  have hp2 : 1 ≤ p ^ 2 := by have := p_gt_one (p := p); nlinarith
  have hmul : (p - 1) * (Finset.univ.filter (fun R : SympPt p => P.orth R ∧ Q.orth R)).card =
      (p - 1) * (p + 1) := by
    rw [← hcone]
    zify [hp1, hp2]
    ring
  exact Nat.eq_of_mul_eq_mul_left hsub hmul

lemma d2_entry_symp (P Q : SympPt p) :
    (Finset.univ.filter (fun R : SympPt p => P.orth R ∧ Q.orth R)).card =
      (if P = Q then p ^ 2 else 0) + (p + 1) := by
  by_cases h : P = Q
  · subst h
    have heq : (Finset.univ.filter (fun R : SympPt p => P.orth R ∧ P.orth R)) =
        Finset.univ.filter (fun R : SympPt p => P.orth R) := by ext R; simp
    rw [heq, card_orthPt_single P]
    simp only [↓reduceIte]
    ring
  · simp only [h, ↓reduceIte, zero_add]
    exact card_orthPt_pair h

/-! ## 3. Canonical RREF totally isotropic lines `SympLn p` -/

/-- Totally isotropic 2D subspaces of `(Fin 4 → ZMod p)` in canonical RREF
(5 pivot cells `(0,1), (0,2), (0,3), (1,2), (1,3)`; cell `(2,3)` has no isotropic lines). -/
inductive SympLn (p : ℕ) : Type
  | l01 (a b c d : ZMod p) (h : b * c - a * d = 1)
  | l02 (a c : ZMod p)
  | l03 (a : ZMod p)
  | l12 (b : ZMod p)
  | l13
  deriving DecidableEq

/-- The `SL_2(F_p)` cell `{ (a, b, c, d) | b*c - a*d = 1 }` has cardinality `p^3 - p`. -/
private abbrev sl2Cell (p : ℕ) :=
  { t : ZMod p × ZMod p × ZMod p × ZMod p // t.2.1 * t.2.2.1 - t.1 * t.2.2.2 = 1 }

private lemma card_sl2Cell : Fintype.card (sl2Cell p) = p ^ 3 - p := by
  let S := Finset.univ.filter
    (fun t : ZMod p × ZMod p × ZMod p × ZMod p => t.2.1 * t.2.2.1 - t.1 * t.2.2.2 = 1)
  have hcardS : Fintype.card (sl2Cell p) = S.card := Fintype.card_subtype _
  rw [hcardS]
  let S₁ := S.filter (fun t => t.2.1 ≠ 0)
  let S₂ := S.filter (fun t => t.2.1 = 0)
  have hsplit : S.card = S₁.card + S₂.card := by
    have := Finset.card_filter_add_card_filter_not (s := S) (p := fun t => t.2.1 ≠ 0)
    simpa [S₁, S₂] using this.symm
  let Nz := Finset.univ.filter (fun x : ZMod p => x ≠ 0)
  have hNz : Nz.card = p - 1 := by
    have heq : Nz = (Finset.univ : Finset (ZMod p)).erase 0 := by ext x; simp [Nz]
    rw [heq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  have hS₁ : S₁.card = (p - 1) * p * p := by
    have hbij : S₁.card = (Nz ×ˢ (Finset.univ : Finset (ZMod p × ZMod p))).card := by
      refine Finset.card_bij (fun t _ => (t.2.1, (t.1, t.2.2.2))) ?_ ?_ ?_
      · intro t ht
        have hb : t.2.1 ≠ 0 := (Finset.mem_filter.mp ht).2
        exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩, Finset.mem_univ _⟩
      · intro t₁ ht₁ t₂ ht₂ heq
        have hdet₁ : t₁.2.1 * t₁.2.2.1 - t₁.1 * t₁.2.2.2 = 1 :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp ht₁).1).2
        have hdet₂ : t₂.2.1 * t₂.2.2.1 - t₂.1 * t₂.2.2.2 = 1 :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp ht₂).1).2
        have hb₁ : t₁.2.1 ≠ 0 := (Finset.mem_filter.mp ht₁).2
        rcases Prod.mk.inj heq with ⟨hb, h2⟩
        rcases Prod.mk.inj h2 with ⟨ha, hd⟩
        have hc : t₁.2.2.1 = t₂.2.2.1 := by
          have : t₁.2.1 * t₁.2.2.1 = t₁.2.1 * t₂.2.2.1 := by
            rw [← hb, ← ha, ← hd] at hdet₂; linear_combination hdet₁ - hdet₂
          exact mul_left_cancel₀ hb₁ this
        exact Prod.ext ha (Prod.ext hb (Prod.ext hc hd))
      · intro ⟨b, ⟨a, d⟩⟩ hmem
        have hb : b ≠ 0 := (Finset.mem_filter.mp (Finset.mem_product.mp hmem).1).2
        refine ⟨(a, b, b⁻¹ * (1 + a * d), d), ?_, rfl⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hb⟩
        rw [mul_inv_cancel_left₀ hb]; ring
    rw [hbij, Finset.card_product, hNz, Finset.card_univ, Fintype.card_prod, ZMod.card]
    ring
  have hS₂ : S₂.card = (p - 1) * p := by
    have hbij : S₂.card = (Nz ×ˢ (Finset.univ : Finset (ZMod p))).card := by
      refine Finset.card_bij (fun t _ => (t.1, t.2.2.1)) ?_ ?_ ?_
      · intro t ht
        have hb0 : t.2.1 = 0 := (Finset.mem_filter.mp ht).2
        have hdet : t.2.1 * t.2.2.1 - t.1 * t.2.2.2 = 1 :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2
        have ha : t.1 ≠ 0 := by
          intro ha0; rw [hb0, ha0] at hdet; simp at hdet
        exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, Finset.mem_univ _⟩
      · intro t₁ ht₁ t₂ ht₂ heq
        have hb₁ : t₁.2.1 = 0 := (Finset.mem_filter.mp ht₁).2
        have hb₂ : t₂.2.1 = 0 := (Finset.mem_filter.mp ht₂).2
        have hdet₁ : t₁.2.1 * t₁.2.2.1 - t₁.1 * t₁.2.2.2 = 1 :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp ht₁).1).2
        have hdet₂ : t₂.2.1 * t₂.2.2.1 - t₂.1 * t₂.2.2.2 = 1 :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp ht₂).1).2
        rcases Prod.mk.inj heq with ⟨ha, hc⟩
        have ha₁ : t₁.1 ≠ 0 := by
          intro h0; rw [hb₁, h0] at hdet₁; simp at hdet₁
        have hd : t₁.2.2.2 = t₂.2.2.2 := by
          rw [hb₁] at hdet₁; rw [hb₂, ← ha] at hdet₂
          have : t₁.1 * t₁.2.2.2 = t₁.1 * t₂.2.2.2 := by linear_combination hdet₂ - hdet₁
          exact mul_left_cancel₀ ha₁ this
        exact Prod.ext ha (Prod.ext (hb₁.trans hb₂.symm) (Prod.ext hc hd))
      · intro ⟨a, c⟩ hmem
        have ha : a ≠ 0 := (Finset.mem_filter.mp (Finset.mem_product.mp hmem).1).2
        refine ⟨(a, 0, c, -a⁻¹), ?_, rfl⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        simp [mul_inv_cancel₀ ha]
    rw [hbij, Finset.card_product, hNz, Finset.card_univ, ZMod.card]
  rw [hsplit, hS₁, hS₂]
  have hp1 : 1 ≤ p := Nat.one_le_of_lt p_gt_one
  have hp3 : p ≤ p ^ 3 := by
    have h2 : p ≤ p * p := Nat.le_mul_of_pos_right p p_pos
    calc p ≤ p * p := h2
      _ ≤ (p * p) * p := Nat.le_mul_of_pos_right _ p_pos
      _ = p ^ 3 := by ring
  zify [hp1, hp3]
  ring

private def sympLnEquiv (p : ℕ) :
    SympLn p ≃ ((sl2Cell p ⊕ (ZMod p × ZMod p)) ⊕ (ZMod p ⊕ (ZMod p ⊕ Unit))) where
  toFun
    | .l01 a b c d h => Sum.inl (Sum.inl ⟨(a, b, c, d), h⟩)
    | .l02 a c       => Sum.inl (Sum.inr (a, c))
    | .l03 a         => Sum.inr (Sum.inl a)
    | .l12 b         => Sum.inr (Sum.inr (Sum.inl b))
    | .l13           => Sum.inr (Sum.inr (Sum.inr ()))
  invFun
    | Sum.inl (Sum.inl ⟨(a, b, c, d), h⟩) => .l01 a b c d h
    | Sum.inl (Sum.inr (a, c))            => .l02 a c
    | Sum.inr (Sum.inl a)                 => .l03 a
    | Sum.inr (Sum.inr (Sum.inl b))       => .l12 b
    | Sum.inr (Sum.inr (Sum.inr ()))      => .l13
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with (⟨⟨a, b, c, d⟩, h⟩ | ⟨a, c⟩) | (a | (b | ⟨⟩)) <;> rfl

instance instFintypeSympLn (p : ℕ) [Fact p.Prime] : Fintype (SympLn p) :=
  Fintype.ofEquiv _ (sympLnEquiv p).symm

lemma card_sympLn : Fintype.card (SympLn p) = (p + 1) * (p ^ 2 + 1) := by
  rw [Fintype.card_congr (sympLnEquiv p)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_unit, card_sl2Cell, ZMod.card]
  have hp3 : p ≤ p ^ 3 := by
    calc p ≤ p * p := Nat.le_mul_of_pos_right p p_pos
      _ ≤ (p * p) * p := Nat.le_mul_of_pos_right _ p_pos
      _ = p ^ 3 := by ring
  zify [hp3]
  ring

/-- Canonical RREF basis vectors `u ℓ, v ℓ : Fin 4 → ZMod p` and pivot indices. -/
def SympLn.u {p : ℕ} : SympLn p → Fin 4 → ZMod p
  | .l01 a b _ _ _ => ![1, 0, a, b]
  | .l02 a _       => ![1, a, 0, 0]
  | .l03 a         => ![1, a, 0, 0]
  | .l12 _         => ![0, 1, 0, 0]
  | .l13           => ![0, 1, 0, 0]

def SympLn.v {p : ℕ} : SympLn p → Fin 4 → ZMod p
  | .l01 _ _ c d _ => ![0, 1, c, d]
  | .l02 _ c       => ![0, 0, 1, c]
  | .l03 _         => ![0, 0, 0, 1]
  | .l12 b         => ![0, 0, 1, b]
  | .l13           => ![0, 0, 0, 1]

def SympLn.piv1 {p : ℕ} : SympLn p → Fin 4
  | .l01 _ _ _ _ _ => 0
  | .l02 _ _       => 0
  | .l03 _         => 0
  | .l12 _         => 1
  | .l13           => 1

def SympLn.piv2 {p : ℕ} : SympLn p → Fin 4
  | .l01 _ _ _ _ _ => 1
  | .l02 _ _       => 2
  | .l03 _         => 3
  | .l12 _         => 2
  | .l13           => 3

lemma SympLn.sympForm_uv (ℓ : SympLn p) : sympForm ℓ.u ℓ.v = 0 := by
  cases ℓ with
  | l01 a b c d h =>
    simp only [SympLn.u, SympLn.v, sympForm, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    linear_combination -h
  | l02 a c => simp [SympLn.u, SympLn.v, sympForm]
  | l03 a => simp [SympLn.u, SympLn.v, sympForm]
  | l12 b => simp [SympLn.u, SympLn.v, sympForm]
  | l13 => simp [SympLn.u, SympLn.v, sympForm]

lemma SympLn.piv_props (ℓ : SympLn p) :
    ℓ.u ℓ.piv1 = 1 ∧ ℓ.u ℓ.piv2 = 0 ∧ ℓ.v ℓ.piv1 = 0 ∧ ℓ.v ℓ.piv2 = 1 := by
  cases ℓ <;> simp [SympLn.u, SympLn.v, SympLn.piv1, SympLn.piv2]

/-- Vector membership in the 2D subspace spanned by `ℓ.u, ℓ.v`. -/
def SympLn.memVec (ℓ : SympLn p) (x : Fin 4 → ZMod p) : Prop :=
  x = x ℓ.piv1 • ℓ.u + x ℓ.piv2 • ℓ.v

instance instDecidableSympLnMemVec (ℓ : SympLn p) : DecidablePred ℓ.memVec :=
  fun x => inferInstanceAs (Decidable (x = x ℓ.piv1 • ℓ.u + x ℓ.piv2 • ℓ.v))

lemma SympLn.memVec_iff (ℓ : SympLn p) (x : Fin 4 → ZMod p) :
    ℓ.memVec x ↔ ∃ c₁ c₂ : ZMod p, x = c₁ • ℓ.u + c₂ • ℓ.v := by
  obtain ⟨hu1, hu2, hv1, hv2⟩ := ℓ.piv_props
  constructor
  · intro h; exact ⟨x ℓ.piv1, x ℓ.piv2, h⟩
  · rintro ⟨c₁, c₂, rfl⟩
    simp only [SympLn.memVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      hu1, hu2, hv1, hv2, mul_one, mul_zero, add_zero, zero_add]

lemma SympLn.sympForm_eq_zero_of_memVec {ℓ : SympLn p} {x y : Fin 4 → ZMod p}
    (hx : ℓ.memVec x) (hy : ℓ.memVec y) : sympForm x y = 0 := by
  rw [hx, hy]
  simp only [sympForm_add_left, sympForm_add_right, sympForm_smul_left, sympForm_smul_right,
    sympForm_self, ℓ.sympForm_uv, sympForm_skew ℓ.v ℓ.u]
  ring

lemma SympLn.card_memVec (ℓ : SympLn p) :
    (Finset.univ.filter (fun x : Fin 4 → ZMod p => ℓ.memVec x)).card = p ^ 2 := by
  obtain ⟨hu1, hu2, hv1, hv2⟩ := ℓ.piv_props
  let S := Finset.univ.filter (fun x : Fin 4 → ZMod p => ℓ.memVec x)
  have hbij : S.card = (Finset.univ : Finset (ZMod p × ZMod p)).card := by
    refine Finset.card_bij (fun x _ => (x ℓ.piv1, x ℓ.piv2))
      (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro x hx y hy heq
      have hx' : ℓ.memVec x := (Finset.mem_filter.mp hx).2
      have hy' : ℓ.memVec y := (Finset.mem_filter.mp hy).2
      have h1 : x ℓ.piv1 = y ℓ.piv1 := congrArg Prod.fst heq
      have h2 : x ℓ.piv2 = y ℓ.piv2 := congrArg Prod.snd heq
      rw [hx', hy', h1, h2]
    · intro ⟨c₁, c₂⟩ _
      refine ⟨c₁ • ℓ.u + c₂ • ℓ.v,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (ℓ.memVec_iff _).mpr ⟨c₁, c₂, rfl⟩⟩, ?_⟩
      apply Prod.ext <;> simp [hu1, hu2, hv1, hv2]
  rw [hbij, Finset.card_univ, Fintype.card_prod, ZMod.card, sq]

/-- Point-line incidence in `W(p)`. -/
def sympInc (P : SympPt p) (ℓ : SympLn p) : Prop :=
  ℓ.memVec P.vec

instance instDecidableRelSympInc : DecidableRel (sympInc (p := p)) :=
  fun P ℓ => inferInstanceAs (Decidable (P.vec = P.vec ℓ.piv1 • ℓ.u + P.vec ℓ.piv2 • ℓ.v))

lemma sympInc_line_deg (ℓ : SympLn p) :
    (Finset.univ.filter (fun P : SympPt p => sympInc P ℓ)).card = p + 1 := by
  let S := Finset.univ.filter (fun x : Fin 4 → ZMod p => ℓ.memVec x)
  have hcone := card_cone_eq_mul_card_pts S
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (ℓ.memVec_iff 0).mpr ⟨0, 0, by simp⟩⟩)
    (fun c _ x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rcases (ℓ.memVec_iff x).mp (Finset.mem_filter.mp hx).2 with ⟨c₁, c₂, rfl⟩
      exact (ℓ.memVec_iff _).mpr ⟨c * c₁, c * c₂, by
        ext i; simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring⟩⟩)
  rw [ℓ.card_memVec] at hcone
  have hfilt : (Finset.univ.filter (fun P : SympPt p => P.vec ∈ S)) =
      Finset.univ.filter (fun P : SympPt p => sympInc P ℓ) := by
    ext P
    exact ⟨fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_filter.mp h).2).2⟩,
           fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h).2⟩⟩⟩
  rw [hfilt] at hcone
  have hsub : 0 < p - 1 := Nat.sub_pos_of_lt p_gt_one
  have hp1 : 1 ≤ p := Nat.one_le_of_lt p_gt_one
  have hp2 : 1 ≤ p ^ 2 := by have := p_gt_one (p := p); nlinarith
  have hmul : (p - 1) * (Finset.univ.filter (fun P : SympPt p => sympInc P ℓ)).card =
      (p - 1) * (p + 1) := by
    rw [← hcone]
    zify [hp1, hp2]
    ring
  exact Nat.eq_of_mul_eq_mul_left hsub hmul

lemma sympInc_line_nonempty (ℓ : SympLn p) : ∃ P : SympPt p, sympInc P ℓ := by
  have hpos : 0 < (Finset.univ.filter (fun P : SympPt p => sympInc P ℓ)).card := by
    rw [sympInc_line_deg ℓ]; omega
  obtain ⟨P, hP⟩ := Finset.card_pos.mp hpos
  exact ⟨P, (Finset.mem_filter.mp hP).2⟩

/-- Point `uPt ℓ` and `vPt ℓ` corresponding to the canonical basis vectors of `ℓ`. -/
def SympLn.uPt {p : ℕ} (ℓ : SympLn p) : SympPt p :=
  match ℓ with
  | .l01 a b _ _ _ => .c0 0 a b
  | .l02 a _       => .c0 a 0 0
  | .l03 a         => .c0 a 0 0
  | .l12 _         => .c1 0 0
  | .l13           => .c1 0 0

def SympLn.vPt {p : ℕ} (ℓ : SympLn p) : SympPt p :=
  match ℓ with
  | .l01 _ _ c d _ => .c1 c d
  | .l02 _ c       => .c2 c
  | .l03 _         => .c3
  | .l12 b         => .c2 b
  | .l13           => .c3

lemma SympLn.uPt_vec {p : ℕ} (ℓ : SympLn p) : ℓ.uPt.vec = ℓ.u := by cases ℓ <;> rfl
lemma SympLn.vPt_vec {p : ℕ} (ℓ : SympLn p) : ℓ.vPt.vec = ℓ.v := by cases ℓ <;> rfl

lemma SympLn.uPt_ne_vPt {p : ℕ} (ℓ : SympLn p) : ℓ.uPt ≠ ℓ.vPt := by
  cases ℓ <;> simp [SympLn.uPt, SympLn.vPt]

/-- Equality of subspaces implies equality of canonical RREF lines. -/
lemma SympLn.eq_of_memVec_eq {ℓ₁ ℓ₂ : SympLn p}
    (h : ∀ x, ℓ₁.memVec x ↔ ℓ₂.memVec x) : ℓ₁ = ℓ₂ := by
  have h1u : ℓ₂.memVec ℓ₁.u := (h ℓ₁.u).mp ((ℓ₁.memVec_iff _).mpr ⟨1, 0, by simp⟩)
  have h1v : ℓ₂.memVec ℓ₁.v := (h ℓ₁.v).mp ((ℓ₁.memVec_iff _).mpr ⟨0, 1, by simp⟩)
  cases ℓ₁ <;> cases ℓ₂ <;>
    simp only [SympLn.memVec, SympLn.u, SympLn.v, SympLn.piv1, SympLn.piv2] at h1u h1v
  all_goals
    have hu0 := congrFun h1u 0; have hu1 := congrFun h1u 1
    have hu2 := congrFun h1u 2; have hu3 := congrFun h1u 3
    have hv1 := congrFun h1v 1; have hv2 := congrFun h1v 2; have hv3 := congrFun h1v 3
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      mul_zero, mul_one, zero_mul, one_mul, add_zero, zero_add] at hu0 hu1 hu2 hu3 hv1 hv2 hv3
    first
      | exact absurd hu0 one_ne_zero
      | exact absurd hu1 one_ne_zero
      | exact absurd hv1 one_ne_zero
      | exact absurd hv2 one_ne_zero
      | exact absurd hv3 one_ne_zero
      | (subst_vars; rfl)

/-- Uniqueness of the line through two distinct points `P ≠ Q`. -/
lemma symp_unique_line {P Q : SympPt p} {ℓ₁ ℓ₂ : SympLn p} (hPQ : P ≠ Q)
    (hP1 : sympInc P ℓ₁) (hQ1 : sympInc Q ℓ₁)
    (hP2 : sympInc P ℓ₂) (hQ2 : sympInc Q ℓ₂) : ℓ₁ = ℓ₂ := by
  let SpanPQ : Finset (Fin 4 → ZMod p) :=
    (Finset.univ : Finset (ZMod p × ZMod p)).image (fun ab => ab.1 • P.vec + ab.2 • Q.vec)
  have hlin : Function.Injective (fun ab : ZMod p × ZMod p => ab.1 • P.vec + ab.2 • Q.vec) := by
    intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ heq
    have hdiff : (a₁ - a₂) • P.vec = (b₂ - b₁) • Q.vec := by
      ext i
      have hi := congrFun heq i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
      linear_combination hi
    by_cases ha : a₁ - a₂ = 0
    · rw [ha, zero_smul] at hdiff
      have hb : b₂ - b₁ = 0 := (smul_eq_zero.mp hdiff.symm).resolve_right Q.vec_ne_zero
      exact Prod.ext (sub_eq_zero.mp ha) (sub_eq_zero.mp hb).symm
    · exfalso
      have hrel : P.vec = ((a₁ - a₂)⁻¹ * (b₂ - b₁)) • Q.vec := by
        calc P.vec = (a₁ - a₂)⁻¹ • ((a₁ - a₂) • P.vec) := by
              rw [smul_smul, inv_mul_cancel₀ ha, one_smul]
          _ = (a₁ - a₂)⁻¹ • ((b₂ - b₁) • Q.vec) := by rw [hdiff]
          _ = ((a₁ - a₂)⁻¹ * (b₂ - b₁)) • Q.vec := by rw [smul_smul]
      exact hPQ (SympPt.vec_smul_eq_iff hrel).1
  have hcardPQ : SpanPQ.card = p ^ 2 := by
    rw [Finset.card_image_of_injective _ hlin, Finset.card_univ, Fintype.card_prod,
      ZMod.card, sq]
  have hsub : ∀ ℓ : SympLn p, sympInc P ℓ → sympInc Q ℓ →
      SpanPQ = Finset.univ.filter (fun x : Fin 4 → ZMod p => ℓ.memVec x) := by
    intro ℓ hP hQ
    refine Finset.eq_of_subset_of_card_le ?_ (by rw [hcardPQ, ℓ.card_memVec])
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨⟨a, b⟩, _, rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rcases (ℓ.memVec_iff P.vec).mp hP with ⟨p₁, p₂, hp⟩
    rcases (ℓ.memVec_iff Q.vec).mp hQ with ⟨q₁, q₂, hq⟩
    refine (ℓ.memVec_iff _).mpr ⟨a * p₁ + b * q₁, a * p₂ + b * q₂, ?_⟩
    rw [hp, hq]
    ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have h1 := hsub ℓ₁ hP1 hQ1
  have h2 := hsub ℓ₂ hP2 hQ2
  apply SympLn.eq_of_memVec_eq
  intro x
  have hmem : x ∈ Finset.univ.filter (fun y => ℓ₁.memVec y) ↔
      x ∈ Finset.univ.filter (fun y => ℓ₂.memVec y) := by rw [← h1, ← h2]
  simpa using hmem

/-- Leading pivot index of a canonical point `SympPt p`. -/
private def SympPt.rank {p : ℕ} : SympPt p → ℕ
  | .c0 _ _ _ => 0
  | .c1 _ _   => 1
  | .c2 _     => 2
  | .c3       => 3

/-- Construct the unique RREF line through two distinct orthogonal vectors `x, y`
whose leading pivot indices satisfy `piv(x) < piv(y)`. -/
private lemma exists_line_of_piv_lt {P Q : SympPt p}
    (horth : sympForm P.vec Q.vec = 0)
    (hord : P.rank < Q.rank) :
    ∃ ℓ : SympLn p, sympInc P ℓ ∧ sympInc Q ℓ := by
  cases P with
  | c0 a b c =>
    cases Q with
    | c0 _ _ _ => simp [SympPt.rank] at hord
    | c1 d e =>
      have hdet : (c - a * e) * d - (b - a * d) * e = 1 := by
        simp only [SympPt.vec, sympForm, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at horth
        linear_combination -horth
      refine ⟨.l01 (b - a * d) (c - a * e) d e hdet, ?_, ?_⟩
      · exact (SympLn.memVec_iff _ _).mpr ⟨1, a, by
          ext i; fin_cases i <;> simp [SympPt.vec, SympLn.u, SympLn.v]⟩
      · exact (SympLn.memVec_iff _ _).mpr ⟨0, 1, by
          ext i; fin_cases i <;> simp [SympPt.vec, SympLn.u, SympLn.v]⟩
    | c2 d =>
      have hc : c = b * d := by
        simp only [SympPt.vec, sympForm, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at horth
        linear_combination -horth
      refine ⟨.l02 a d, ?_, ?_⟩
      · exact (SympLn.memVec_iff _ _).mpr ⟨1, b, by
          ext i; fin_cases i <;> simp [SympPt.vec, SympLn.u, SympLn.v, hc]⟩
      · exact (SympLn.memVec_iff _ _).mpr ⟨0, 1, by
          ext i; fin_cases i <;> simp [SympPt.vec, SympLn.u, SympLn.v]⟩
    | c3 =>
      have hb : b = 0 := by
        simp only [SympPt.vec, sympForm, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at horth
        linear_combination horth
      refine ⟨.l03 a, ?_, ?_⟩
      · exact (SympLn.memVec_iff _ _).mpr ⟨1, c, by
          ext i; fin_cases i <;> simp [SympPt.vec, SympLn.u, SympLn.v, hb]⟩
      · exact (SympLn.memVec_iff _ _).mpr ⟨0, 1, by
          ext i; fin_cases i <;> simp [SympPt.vec, SympLn.u, SympLn.v]⟩
  | c1 a b =>
    cases Q with
    | c0 _ _ _ => simp [SympPt.rank] at hord
    | c1 _ _ => simp [SympPt.rank] at hord
    | c2 d =>
      have hb : b = a * d := by
        simp only [SympPt.vec, sympForm, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at horth
        linear_combination -horth
      refine ⟨.l12 d, ?_, ?_⟩
      · exact (SympLn.memVec_iff _ _).mpr ⟨1, a, by
          ext i; fin_cases i <;> simp [SympPt.vec, SympLn.u, SympLn.v, hb]⟩
      · exact (SympLn.memVec_iff _ _).mpr ⟨0, 1, by
          ext i; fin_cases i <;> simp [SympPt.vec, SympLn.u, SympLn.v]⟩
    | c3 =>
      have ha : a = 0 := by
        simp only [SympPt.vec, sympForm, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at horth
        linear_combination horth
      refine ⟨.l13, ?_, ?_⟩
      · exact (SympLn.memVec_iff _ _).mpr ⟨1, b, by
          ext i; fin_cases i <;> simp [SympPt.vec, SympLn.u, SympLn.v, ha]⟩
      · exact (SympLn.memVec_iff _ _).mpr ⟨0, 1, by
          ext i; fin_cases i <;> simp [SympPt.vec, SympLn.u, SympLn.v]⟩
  | c2 a =>
    cases Q with
    | c0 _ _ _ => simp [SympPt.rank] at hord
    | c1 _ _ => simp [SympPt.rank] at hord
    | c2 _ => simp [SympPt.rank] at hord
    | c3 =>
      simp only [SympPt.vec, sympForm, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at horth
      exfalso; simp at horth
  | c3 =>
    cases Q <;> simp [SympPt.rank] at hord

/-- Existence of a line through any two distinct orthogonal points `P ≠ Q`. -/
lemma exists_sympLn_of_orth {P Q : SympPt p} (hPQ : P ≠ Q) (horth : P.orth Q) :
    ∃ ℓ : SympLn p, sympInc P ℓ ∧ sympInc Q ℓ := by
  rcases lt_trichotomy P.rank Q.rank with hlt | heq | hgt
  · exact exists_line_of_piv_lt horth hlt
  · -- Same pivot cell: form `d = Q.vec - P.vec ≠ 0`, which has strictly larger pivot index.
    have hdiff_ne : Q.vec - P.vec ≠ 0 := fun h0 =>
      hPQ (SympPt.vec_injective (sub_eq_zero.mp h0).symm)
    let R := normalizeVec (Q.vec - P.vec)
    have hR_eq := eq_leadCoeff_smul_normalizeVec hdiff_ne
    have hlc : leadCoeff (Q.vec - P.vec) ≠ 0 := leadCoeff_ne_zero hdiff_ne
    have hPR_orth : sympForm P.vec R.vec = 0 := by
      have h1 : sympForm P.vec (Q.vec - P.vec) = 0 := by
        rw [sub_eq_add_neg, sympForm_add_right, ← neg_one_smul (ZMod p), sympForm_smul_right,
          sympForm_self]; simpa [SympPt.orth] using horth
      rw [hR_eq, sympForm_smul_right] at h1
      exact (mul_eq_zero.mp h1).resolve_left hlc
    have hrank_lt : P.rank < R.rank := by
      cases P with
      | c0 a₁ b₁ c₁ =>
        cases Q with
        | c0 a₂ b₂ c₂ =>
          have h0 : ((SympPt.c0 a₂ b₂ c₂).vec - (SympPt.c0 a₁ b₁ c₁).vec) 0 = 0 := by
            change (1 : ZMod p) - 1 = 0; ring
          unfold R normalizeVec
          simp only [h0, ne_eq, not_true_eq_false, ↓reduceIte]
          split_ifs <;> simp [SympPt.rank]
        | c1 _ _ => simp [SympPt.rank] at heq
        | c2 _ => simp [SympPt.rank] at heq
        | c3 => simp [SympPt.rank] at heq
      | c1 a₁ b₁ =>
        cases Q with
        | c0 _ _ _ => simp [SympPt.rank] at heq
        | c1 a₂ b₂ =>
          have h0 : ((SympPt.c1 a₂ b₂).vec - (SympPt.c1 a₁ b₁).vec) 0 = 0 := by
            change (0 : ZMod p) - 0 = 0; ring
          have h1 : ((SympPt.c1 a₂ b₂).vec - (SympPt.c1 a₁ b₁).vec) 1 = 0 := by
            change (1 : ZMod p) - 1 = 0; ring
          unfold R normalizeVec
          simp only [h0, h1, ne_eq, not_true_eq_false, ↓reduceIte]
          split_ifs <;> simp [SympPt.rank]
        | c2 _ => simp [SympPt.rank] at heq
        | c3 => simp [SympPt.rank] at heq
      | c2 a₁ =>
        cases Q with
        | c0 _ _ _ => simp [SympPt.rank] at heq
        | c1 _ _ => simp [SympPt.rank] at heq
        | c2 a₂ =>
          have h0 : ((SympPt.c2 a₂).vec - (SympPt.c2 a₁).vec) 0 = 0 := by
            change (0 : ZMod p) - 0 = 0; ring
          have h1 : ((SympPt.c2 a₂).vec - (SympPt.c2 a₁).vec) 1 = 0 := by
            change (0 : ZMod p) - 0 = 0; ring
          have h2 : ((SympPt.c2 a₂).vec - (SympPt.c2 a₁).vec) 2 = 0 := by
            change (1 : ZMod p) - 1 = 0; ring
          unfold R normalizeVec
          simp only [h0, h1, h2, ne_eq, not_true_eq_false, ↓reduceIte]
          simp [SympPt.rank]
        | c3 => simp [SympPt.rank] at heq
      | c3 =>
        cases Q with
        | c0 _ _ _ => simp [SympPt.rank] at heq
        | c1 _ _ => simp [SympPt.rank] at heq
        | c2 _ => simp [SympPt.rank] at heq
        | c3 => exact absurd rfl hPQ
    obtain ⟨ℓ, hPℓ, hRℓ⟩ := exists_line_of_piv_lt hPR_orth hrank_lt
    refine ⟨ℓ, hPℓ, ?_⟩
    rcases (ℓ.memVec_iff P.vec).mp hPℓ with ⟨p₁, p₂, hp⟩
    rcases (ℓ.memVec_iff R.vec).mp hRℓ with ⟨r₁, r₂, hr⟩
    set lam : ZMod p := leadCoeff (Q.vec - P.vec)
    refine (ℓ.memVec_iff Q.vec).mpr ⟨p₁ + lam * r₁, p₂ + lam * r₂, ?_⟩
    have hQ : Q.vec = P.vec + lam • R.vec := by
      rw [← hR_eq]; exact (add_sub_cancel P.vec Q.vec).symm
    rw [hQ, hp, hr]
    ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  · obtain ⟨ℓ, hQ, hP⟩ := exists_line_of_piv_lt ((SympPt.orth_symm P Q).mp horth) hgt
    exact ⟨ℓ, hP, hQ⟩

lemma sympInc_iff_orth {P Q : SympPt p} (hPQ : P ≠ Q) :
    (∃ ℓ : SympLn p, sympInc P ℓ ∧ sympInc Q ℓ) ↔ P.orth Q := by
  constructor
  · rintro ⟨ℓ, hP, hQ⟩
    exact ℓ.sympForm_eq_zero_of_memVec hP hQ
  · exact exists_sympLn_of_orth hPQ

/-- Every point lies on `p + 1` lines, proved by double counting `(Q, ℓ)`. -/
lemma sympInc_pt_deg (P : SympPt p) :
    (Finset.univ.filter (fun ℓ : SympLn p => sympInc P ℓ)).card = p + 1 := by
  let StarP := Finset.univ.filter (fun ℓ : SympLn p => sympInc P ℓ)
  let Pairs := (Finset.univ : Finset (SympPt p × SympLn p)).filter
    (fun q => q.1 ≠ P ∧ sympInc P q.2 ∧ sympInc q.1 q.2)
  have h1 : Pairs.card = StarP.card * p := by
    have hfib : Pairs.card = ∑ ℓ ∈ StarP,
        (Pairs.filter (fun q => q.2 = ℓ)).card := by
      refine Finset.card_eq_sum_card_fiberwise fun q hq => ?_
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2.2.1⟩
    rw [hfib]
    have heach : ∀ ℓ ∈ StarP, (Pairs.filter (fun q => q.2 = ℓ)).card = p := by
      intro ℓ hℓ
      have hPℓ : sympInc P ℓ := (Finset.mem_filter.mp hℓ).2
      let Lpts := (Finset.univ.filter (fun Q : SympPt p => sympInc Q ℓ)).erase P
      have hbij : (Pairs.filter (fun q => q.2 = ℓ)).card = Lpts.card := by
        refine Finset.card_bij (fun q _ => q.1) ?_ ?_ ?_
        · intro q hq
          rcases Finset.mem_filter.mp hq with ⟨hqP, rfl⟩
          rcases (Finset.mem_filter.mp hqP).2 with ⟨hne, _, hQℓ⟩
          exact Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hQℓ⟩⟩
        · intro q₁ hq₁ q₂ hq₂ heq
          exact Prod.ext heq ((Finset.mem_filter.mp hq₁).2.trans (Finset.mem_filter.mp hq₂).2.symm)
        · intro Q hQ
          rcases Finset.mem_erase.mp hQ with ⟨hne, hQ'⟩
          exact ⟨(Q, ℓ), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            hne, hPℓ, (Finset.mem_filter.mp hQ').2⟩, rfl⟩, rfl⟩
      rw [hbij]; dsimp only [Lpts]
      rw [Finset.card_erase_of_mem (s := Finset.univ.filter (fun Q : SympPt p => sympInc Q ℓ))
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPℓ⟩),
        sympInc_line_deg ℓ]
      omega
    rw [Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul]
  have h2 : Pairs.card = p ^ 2 + p := by
    let OrthP := (Finset.univ.filter (fun Q : SympPt p => P.orth Q)).erase P
    have hbij : Pairs.card = OrthP.card := by
      refine Finset.card_bij (fun q _ => q.1) ?_ ?_ ?_
      · intro q hq
        rcases (Finset.mem_filter.mp hq).2 with ⟨hne, hPℓ, hQℓ⟩
        exact Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (sympInc_iff_orth hne.symm).mp ⟨q.2, hPℓ, hQℓ⟩⟩⟩
      · intro q₁ hq₁ q₂ hq₂ heq
        rcases (Finset.mem_filter.mp hq₁).2 with ⟨hne₁, hP1, hQ1⟩
        rcases (Finset.mem_filter.mp hq₂).2 with ⟨_, hP2, hQ2⟩
        exact Prod.ext heq (symp_unique_line hne₁.symm hP1 hQ1 hP2 (heq ▸ hQ2))
      · intro Q hQ
        rcases Finset.mem_erase.mp hQ with ⟨hne, hQ'⟩
        have horth : P.orth Q := (Finset.mem_filter.mp hQ').2
        obtain ⟨ℓ, hPℓ, hQℓ⟩ := exists_sympLn_of_orth hne.symm horth
        exact ⟨(Q, ℓ), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, hPℓ, hQℓ⟩, rfl⟩
    rw [hbij, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, P.orth_self⟩),
      card_orthPt_single P]
    omega
  have hmul : StarP.card * p = (p + 1) * p := by
    rw [← h1, h2]; ring
  exact Nat.eq_of_mul_eq_mul_right p_pos hmul

/-- `(M Mᵀ)_{P, Q} = p δ_{P, Q} + D_{P, Q}`. -/
lemma mmt_entry_symp (P Q : SympPt p) :
    (Finset.univ.filter (fun ℓ : SympLn p => sympInc P ℓ ∧ sympInc Q ℓ)).card =
      (if P = Q then p else 0) + (if P.orth Q then 1 else 0) := by
  by_cases hPQ : P = Q
  · subst hPQ
    have heq : Finset.univ.filter (fun ℓ : SympLn p => sympInc P ℓ ∧ sympInc P ℓ) =
        Finset.univ.filter (fun ℓ : SympLn p => sympInc P ℓ) := by ext ℓ; simp
    rw [heq, sympInc_pt_deg P]
    simp [P.orth_self]
  · simp only [hPQ, ↓reduceIte, zero_add]
    by_cases ho : P.orth Q
    · simp only [ho, ↓reduceIte]
      obtain ⟨ℓ₀, hP0, hQ0⟩ := exists_sympLn_of_orth hPQ ho
      have heq : Finset.univ.filter (fun ℓ : SympLn p => sympInc P ℓ ∧ sympInc Q ℓ) = {ℓ₀} := by
        ext ℓ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun ⟨hP, hQ⟩ => symp_unique_line hPQ hP hQ hP0 hQ0,
               fun h => h ▸ ⟨hP0, hQ0⟩⟩
      rw [heq, Finset.card_singleton]
    · simp only [ho, ↓reduceIte]
      have heq : Finset.univ.filter (fun ℓ : SympLn p => sympInc P ℓ ∧ sympInc Q ℓ) = ∅ := by
        ext ℓ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro ⟨hP, hQ⟩
        exact ho ((sympInc_iff_orth hPQ).mp ⟨ℓ, hP, hQ⟩)
      rw [heq, Finset.card_empty]

/-- Generalized quadrangle (no-triangles) property for `W(p)` (`lines.md` §2). -/
lemma symp_gq_prop {P : SympPt p} {ℓ : SympLn p} (hnot : ¬ sympInc P ℓ) :
    ∃! Q : SympPt p, sympInc Q ℓ ∧ ∃ m : SympLn p, sympInc P m ∧ sympInc Q m := by
  -- First show `sympForm P.vec ℓ.u` and `sympForm P.vec ℓ.v` cannot both vanish.
  have hnot_both : ¬ (sympForm P.vec ℓ.u = 0 ∧ sympForm P.vec ℓ.v = 0) := by
    rintro ⟨hu, hv⟩
    let S₁ := Finset.univ.filter (fun x : Fin 4 → ZMod p => ℓ.memVec x)
    let S₂ := Finset.univ.filter (fun x : Fin 4 → ZMod p =>
      sympForm ℓ.uPt.vec x = 0 ∧ sympForm ℓ.vPt.vec x = 0)
    have hsub : S₁ ⊆ S₂ := by
      intro x hx
      have hmx : ℓ.memVec x := (Finset.mem_filter.mp hx).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · rw [ℓ.uPt_vec]
        exact ℓ.sympForm_eq_zero_of_memVec ((ℓ.memVec_iff _).mpr ⟨1, 0, by simp⟩) hmx
      · rw [ℓ.vPt_vec]
        exact ℓ.sympForm_eq_zero_of_memVec ((ℓ.memVec_iff _).mpr ⟨0, 1, by simp⟩) hmx
    have heq : S₁ = S₂ := Finset.eq_of_subset_of_card_le hsub
      (by rw [ℓ.card_memVec, card_orthVec_pair ℓ.uPt_ne_vPt])
    have hP_in_S₂ : P.vec ∈ S₂ := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · rw [ℓ.uPt_vec, sympForm_skew]; simp [hu]
      · rw [ℓ.vPt_vec, sympForm_skew]; simp [hv]
    rw [← heq] at hP_in_S₂
    exact hnot (Finset.mem_filter.mp hP_in_S₂).2
  -- Construct the unique vector `w = c₁ • ℓ.u + c₂ • ℓ.v ≠ 0` orthogonal to `P.vec`.
  let a := sympForm P.vec ℓ.u
  let b := sympForm P.vec ℓ.v
  let w : Fin 4 → ZMod p := b • ℓ.u + (-a) • ℓ.v
  have hw_ne : w ≠ 0 := by
    intro h0
    obtain ⟨hu1, hu2, hv1, hv2⟩ := ℓ.piv_props
    have h1 := congrFun h0 ℓ.piv1
    have h2 := congrFun h0 ℓ.piv2
    simp only [w, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      hu1, hu2, hv1, hv2, mul_one, mul_zero, add_zero, zero_add, neg_eq_zero] at h1 h2
    exact hnot_both ⟨h2, h1⟩
  let Q₀ := normalizeVec w
  have hQ₀_eq := eq_leadCoeff_smul_normalizeVec hw_ne
  have hlc : leadCoeff w ≠ 0 := leadCoeff_ne_zero hw_ne
  have hQ₀_inc : sympInc Q₀ ℓ := by
    have h1 : Q₀.vec = (leadCoeff w)⁻¹ • w := by
      calc Q₀.vec = (leadCoeff w)⁻¹ • (leadCoeff w • Q₀.vec) := by
            rw [smul_smul, inv_mul_cancel₀ hlc, one_smul]
        _ = (leadCoeff w)⁻¹ • w := congrArg ((leadCoeff w)⁻¹ • ·) hQ₀_eq.symm
    refine (ℓ.memVec_iff Q₀.vec).mpr ⟨(leadCoeff w)⁻¹ * b, (leadCoeff w)⁻¹ * (-a), ?_⟩
    rw [h1]; ext i; simp only [w, Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring
  have hQ₀_orth : P.orth Q₀ := by
    unfold SympPt.orth
    have hw_orth : sympForm P.vec w = 0 := by
      simp only [w, sympForm_add_right, sympForm_smul_right, a, b]; ring
    rw [hQ₀_eq, sympForm_smul_right] at hw_orth
    exact (mul_eq_zero.mp hw_orth).resolve_left hlc
  have hPQ₀ : P ≠ Q₀ := fun h => hnot (h ▸ hQ₀_inc)
  refine ⟨Q₀, ⟨hQ₀_inc, exists_sympLn_of_orth hPQ₀ hQ₀_orth⟩, ?_⟩
  rintro Q ⟨hQ_inc, m, hPm, hQm⟩
  have hPQ : P ≠ Q := fun h => hnot (h ▸ hQ_inc)
  have hQ_orth : sympForm P.vec Q.vec = 0 := (sympInc_iff_orth hPQ).mp ⟨m, hPm, hQm⟩
  rcases (ℓ.memVec_iff Q.vec).mp hQ_inc with ⟨c₁, c₂, hQvec⟩
  have hlin : c₁ * a + c₂ * b = 0 := by
    rw [hQvec, sympForm_add_right, sympForm_smul_right, sympForm_smul_right] at hQ_orth
    exact hQ_orth
  -- `(c₁, c₂)` is proportional to `(b, -a)` since `c₁ * a + c₂ * b = 0` and `(a, b) ≠ (0, 0)`.
  have hprop : ∃ k : ZMod p, Q.vec = k • w := by
    by_cases hb : b ≠ 0
    · refine ⟨c₁ * b⁻¹, ?_⟩
      have hc₂ : c₂ = -(c₁ * b⁻¹) * a := by
        have : c₂ * b = -(c₁ * a) := eq_neg_of_add_eq_zero_right hlin
        calc c₂ = (c₂ * b) * b⁻¹ := (mul_inv_cancel_right₀ hb c₂).symm
          _ = -(c₁ * a) * b⁻¹ := by rw [this]
          _ = -(c₁ * b⁻¹) * a := by ring
      rw [hQvec, hc₂]
      ext i; simp only [w, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hbb : c₁ * b⁻¹ * b = c₁ := inv_mul_cancel_right₀ hb c₁
      linear_combination -hbb * ℓ.u i
    · push Not at hb
      have ha : a ≠ 0 := fun ha0 => hnot_both ⟨ha0, hb⟩
      have hc₁ : c₁ = 0 := by
        rw [hb, mul_zero, add_zero] at hlin
        exact (mul_eq_zero.mp hlin).resolve_right ha
      refine ⟨-c₂ * a⁻¹, ?_⟩
      rw [hQvec, hc₁, zero_smul, zero_add]
      ext i; simp only [w, hb, zero_smul, zero_add, Pi.smul_apply, smul_eq_mul]
      have haa : c₂ * a⁻¹ * a = c₂ := inv_mul_cancel_right₀ ha c₂
      linear_combination -haa * ℓ.v i
  obtain ⟨k, hk⟩ := hprop
  rw [hQ₀_eq, smul_smul] at hk
  exact (SympPt.vec_smul_eq_iff hk).1

/-- The complete explicit symplectic generalized quadrangle `W(p)` over `ZMod p`
for any prime `p`, bundled as `SpectralGQ (SympPt p) (SympLn p) p`. -/
def sympSpectralGQ (p : ℕ) [Fact p.Prime] : SpectralGQ (SympPt p) (SympLn p) p where
  inc := sympInc
  line_nonempty := sympInc_line_nonempty
  unique_line := fun hPQ hP1 hQ1 hP2 hQ2 => symp_unique_line hPQ hP1 hQ1 hP2 hQ2
  gq_prop := symp_gq_prop
  incDec := instDecidableRelSympInc
  orth := SympPt.orth
  orthDec := instDecidableRelSympOrth
  orth_symm := SympPt.orth_symm
  card_pt := card_sympPt p
  card_ln := card_sympLn
  line_deg := sympInc_line_deg
  pt_deg := sympInc_pt_deg
  mmt_entry := mmt_entry_symp
  d2_entry := d2_entry_symp

end SymplecticGQ

end DensityFolkman
