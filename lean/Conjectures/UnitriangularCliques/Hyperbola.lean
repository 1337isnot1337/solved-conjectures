import Conjectures.UnitriangularCliques.Conic
import Conjectures.UnitriangularCliques.Squares

/-!
# Almost all points lie on a hyperbola

The dual of the conic found before contains almost all the given points. As the points have
distinct first and distinct second coordinates, the dual conic passes through both points at
infinity of the axes. So it is a hyperbola `(x - x₀)(y - y₀) = N` with `N ≠ 0`.
-/

namespace UnitriangularCliques

open Finset Polynomial

open scoped Polynomial.Bivariate

open Conjectures.AsgarliGhiocaYip (planeEval planeMap planeEval_map mem_base_of_pow_card)

universe u

section Global

variable {k : Type u} [Field k] [Fintype k] [DecidableEq k]

local notation "𝔼" => AlgebraicClosure k
local notation "ψ" => algebraMap k (AlgebraicClosure k)

/-- The conic in the dual plane with given coefficients. -/
noncomputable def dualConic {E : Type*} [Field E] (α β γ δ ε : E) : E[X][Y] :=
  X ^ 2 + C (C α * X + C β) * X + C (C γ * X ^ 2 + C δ * X + C ε)

theorem eq_dualConic {E : Type*} [Field E] {F : E[X][Y]} (hF : F.Monic) (hd : F.natDegree = 2)
    (hw : Bivariate.WeightedDegreeLE 1 2 F) : F = dualConic ((F.coeff 1).coeff 1)
      ((F.coeff 1).coeff 0) ((F.coeff 0).coeff 2) ((F.coeff 0).coeff 1) ((F.coeff 0).coeff 0) := by
  have h1 : (F.coeff 1).natDegree ≤ 1 := by
    by_cases h : F.coeff 1 = 0
    · simp [h]
    · have := hw 1 h; omega
  have h0 : (F.coeff 0).natDegree ≤ 2 := hw.coeff_natDegree_le 0
  have e1 := (F.coeff 1).as_sum_range' 2 (by omega)
  have e0 := (F.coeff 0).as_sum_range' 3 (by omega)
  have e := hF.as_sum
  rw [hd] at e
  simp only [sum_range_succ, range_zero, sum_empty, zero_add, pow_zero, mul_one, pow_one,
    ← C_mul_X_pow_eq_monomial] at e e1 e0
  conv_lhs => rw [e]
  rw [dualConic]
  conv_lhs => rw [e1, e0]
  ring_nf

theorem eval_dualConic {E : Type*} [Field E] (α β γ δ ε : E) (b : E × E) :
    (dualConic α β γ δ ε).eval (pencil b) =
      C (b.1 ^ 2 - α * b.1 + γ) * X ^ 2 + C (-(2 * b.2 * b.1) + α * b.2 - β * b.1 + δ) * X +
        C (b.2 ^ 2 + β * b.2 + ε) := by
  simp only [dualConic, pencil, eval_add, eval_mul, eval_pow, eval_X, eval_C, map_add, map_sub,
    map_mul, map_neg, map_pow, map_ofNat]
  ring

/-- A pencil tangent to the conic gives a point of the dual conic. -/
theorem disc_of_double {E : Type*} [Field E] {A B D c x : E}
    (h : C A * X ^ 2 + C B * X + C D = C c * (X - C x) ^ 2) : B ^ 2 = 4 * A * D := by
  have e : C c * (X - C x) ^ 2 = C c * X ^ 2 + C (-(2 * c * x)) * X + C (c * x ^ 2) := by
    simp only [map_neg, map_mul, map_pow, map_ofNat]; ring
  rw [e] at h
  have h2 := congrArg (coeff · 2) h
  have h1 := congrArg (coeff · 1) h
  have h0 := congrArg (coeff · 0) h
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at h0 h1 h2
  norm_num at h0 h1 h2
  rw [h0, h1, h2]; ring

/-- An irreducible conic is nondegenerate. -/
theorem disc_ne_zero {E : Type*} [Field E] [IsAlgClosed E] (h2 : (2 : E) ≠ 0) {α β γ δ ε : E}
    (h : Irreducible (dualConic α β γ δ ε)) :
    (2 * α * β - 4 * δ) ^ 2 - 4 * (α ^ 2 - 4 * γ) * (β ^ 2 - 4 * ε) ≠ 0 := by
  intro h0
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (α ^ 2 - 4 * γ) (n := 2) two_pos
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (β ^ 2 - 4 * ε) (n := 2) two_pos
  obtain ⟨b, hb, hab⟩ : ∃ b : E, b ^ 2 = β ^ 2 - 4 * ε ∧ 2 * a * b = 2 * α * β - 4 * δ := by
    have h3 : (2 * α * β - 4 * δ) ^ 2 = (2 * a * b) ^ 2 := by
      rw [← ha, ← hb] at h0; linear_combination h0
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h3 with h4 | h4
    · exact ⟨b, hb, h4.symm⟩
    · exact ⟨-b, by rw [neg_sq, hb], by rw [h4]; ring⟩
  have h4E : (4 : E) ≠ 0 := by
    rw [show (4 : E) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  -- the two lines
  have e : dualConic α β γ δ ε =
      (X + C (C ((α + a) / 2) * X + C ((β + b) / 2))) *
        (X + C (C ((α - a) / 2) * X + C ((β - b) / 2))) := by
    have e1 : α = (α + a) / 2 + (α - a) / 2 := by field_simp; ring
    have e2 : β = (β + b) / 2 + (β - b) / 2 := by field_simp; ring
    have e3 : γ = (α + a) / 2 * ((α - a) / 2) := by
      field_simp; linear_combination ha
    have e4 : ε = (β + b) / 2 * ((β - b) / 2) := by
      field_simp; linear_combination hb
    have e5 : δ = (α + a) / 2 * ((β - b) / 2) + (α - a) / 2 * ((β + b) / 2) := by
      field_simp
      refine mul_left_cancel₀ h2 ?_
      linear_combination 2 * hab
    rw [dualConic]
    generalize (α + a) / 2 = s at *
    generalize (α - a) / 2 = s' at *
    generalize (β + b) / 2 = r at *
    generalize (β - b) / 2 = r' at *
    rw [e1, e2, e3, e4, e5]
    simp only [map_add, map_mul, map_pow]
    ring
  rcases h.isUnit_or_isUnit e with h3 | h3
  · have := natDegree_eq_zero_of_isUnit h3
    rw [natDegree_X_add_C] at this; omega
  · have := natDegree_eq_zero_of_isUnit h3
    rw [natDegree_X_add_C] at this; omega

variable {S A : Finset (k × k)} {t : ℕ}

/-- The conic is defined over the finite field. -/
theorem exists_rational_conic (hchar : (2 : k) ≠ 0)
    (h₁ : Set.InjOn Prod.fst (S : Set (k × k)))
    (h₂ : Set.InjOn Prod.snd (S : Set (k × k))) (ht : S.card + t = Fintype.card k) (hA : A ⊆ S)
    (hs : ∀ b ∈ A, Simple S b) (hq : 10 ^ 4 ≤ Fintype.card k)
    (htq : (4 * t) ^ 8 ≤ Fintype.card k) (hAq : 3 * Fintype.card k ≤ 4 * A.card) :
    ∃ (α β γ δ ε : k) (A' : Finset (k × k)), A' ⊆ A ∧ A.card ≤ A'.card + 16 * t ^ 3 ∧
      (2 * α * β - 4 * δ) ^ 2 - 4 * (α ^ 2 - 4 * γ) * (β ^ 2 - 4 * ε) ≠ 0 ∧
      ∀ b ∈ A', (-(2 * b.2 * b.1) + α * b.2 - β * b.1 + δ) ^ 2 =
        4 * (b.1 ^ 2 - α * b.1 + γ) * (b.2 ^ 2 + β * b.2 + ε) := by
  classical
  obtain ⟨F, A', x, hF, hFi, hFd, hw, hA', hcard, hx⟩ :=
    exists_conic hchar h₁ h₂ ht hA hs hq htq hAq
  have hψ : Function.Injective ψ := (algebraMap k 𝔼).injective
  have hbig : 16 < A'.card := by
    have h3 := numeric_bound hq htq
    have h4 : 0 ≤ 32 * (t : ℝ) ^ 2 * √(Fintype.card k : ℝ) := by positivity
    have h5 : (A.card : ℝ) ≤ A'.card + 16 * (t : ℝ) ^ 3 := by exact_mod_cast hcard
    have h6 : 3 * (Fintype.card k : ℝ) ≤ 4 * A.card := by exact_mod_cast hAq
    have h7 : (10 : ℝ) ^ 4 ≤ Fintype.card k := by exact_mod_cast hq
    have : (16 : ℝ) < A'.card := by linarith
    exact_mod_cast this
  let φ : 𝔼 →+* 𝔼 := (FiniteField.frobeniusAlgHom k 𝔼).toRingHom
  have hφ : ∀ z, φ z = z ^ Fintype.card k := fun z => by
    simp [φ]
  let G : 𝔼[X][Y] := planeMap φ F
  have hGm : G.Monic := hF.map _
  have hGd : G.natDegree = 2 := by
    simp only [G, planeMap, coe_mapRingHom]; rw [hF.natDegree_map, hFd]
  have hGc : ∀ i j, (G.coeff i).coeff j = φ ((F.coeff i).coeff j) := fun i j => by
    simp [G, planeMap]
  have hdvd : F ∣ G := by
    by_contra hnd
    let g : k × k → 𝔼 × 𝔼 := fun b => (ψ (x b), ψ (b.2 - b.1 * x b))
    have hg : Set.InjOn g A' := by
      intro b hb c hc h
      obtain ⟨e1, e2⟩ := Prod.mk.inj h
      have e1 : x b = x c := hψ e1
      have e2 : b.2 - b.1 * x b = c.2 - c.1 * x c := hψ e2
      by_contra hbc
      have hbc1 : b.1 ≠ c.1 := fun e => hbc (h₁ (hA (hA' hb)) (hA (hA' hc)) e)
      have h3 : x b = slp b c := by
        rw [slp, eq_div_iff (sub_ne_zero.2 hbc1)]
        rw [← e1] at e2; linear_combination -e2
      have h4 := (hx b hb).1
      rw [h3] at h4
      exact slp_notMem_tang (hA (hA' hc)) (Ne.symm hbc) h4
    have hzero : ∀ b ∈ A', F.evalEval (g b).1 (g b).2 = 0 := by
      intro b hb
      obtain ⟨-, c, hc⟩ := hx b hb
      refine eval_component_root (R := {x b}) (c := c) (by rw [prod_singleton]; exact hc)
        (mem_singleton_self _)
    have h3 := Bivariate.card_le_of_evalEval_eq_zero_of_not_dvd hFi hnd (D := 2)
      (fun i => hw.coeff_natDegree_le i) (fun i => by
        simp only [G, planeMap, coe_mapRingHom, coeff_map]
        exact natDegree_map_le.trans (hw.coeff_natDegree_le i)) hFd.le hGd.le (A'.image g) (by
        intro p hp
        obtain ⟨b, hb, rfl⟩ := mem_image.1 hp
        refine ⟨hzero b hb, ?_⟩
        have h4 := planeEval_map φ (g b).1 (g b).2 F
        have h5 : φ (g b).1 = (g b).1 := by
          rw [hφ]; simp only [g]; rw [← map_pow, FiniteField.pow_card]
        have h6 : φ (g b).2 = (g b).2 := by
          rw [hφ]; simp only [g]; rw [← map_pow, FiniteField.pow_card]
        rw [h5, h6, planeEval_eq, planeEval_eq, hzero b hb, map_zero] at h4
        exact h4)
    rw [card_image_of_injOn hg] at h3
    omega
  have hFG : G = F := eq_of_monic_of_dvd_of_natDegree_le hF hGm hdvd (by omega)
  have hrat : ∀ i j, ∃ c : k, ψ c = (F.coeff i).coeff j := by
    intro i j
    have h3 := hGc i j
    rw [hFG, hφ] at h3
    exact mem_base_of_pow_card h3.symm
  obtain ⟨α, hα⟩ := hrat 1 1
  obtain ⟨β, hβ⟩ := hrat 1 0
  obtain ⟨γ, hγ⟩ := hrat 0 2
  obtain ⟨δ, hδ⟩ := hrat 0 1
  obtain ⟨ε, hε⟩ := hrat 0 0
  have hFe := eq_dualConic hF hFd hw
  rw [← hα, ← hβ, ← hγ, ← hδ, ← hε] at hFe
  have h2E : (2 : 𝔼) ≠ 0 := by
    have := (_root_.map_ne_zero ψ).2 hchar
    rwa [map_ofNat] at this
  refine ⟨α, β, γ, δ, ε, A', hA', hcard, ?_, fun b hb => ?_⟩
  · intro h0
    apply disc_ne_zero h2E (hFe ▸ hFi)
    have := congrArg ψ h0
    simpa only [map_sub, map_mul, map_pow, map_ofNat, map_zero] using this
  · obtain ⟨-, c, hc⟩ := hx b hb
    rw [hFe, eval_dualConic] at hc
    have h3 := disc_of_double hc
    apply hψ
    simp only [up] at h3
    simpa only [map_sub, map_add, map_neg, map_mul, map_pow, map_ofNat] using h3

end Global

/-- The quadratic `a X² + b X + c` with `a (b² - 4ac) ≠ 0` is not a square over the closure. -/
theorem not_square_of_disc {k : Type*} [Field k] (h2 : (2 : k) ≠ 0) {a b c : k} (ha : a ≠ 0)
    (hd : b ^ 2 - 4 * a * c ≠ 0) : ¬ ∃ s : (AlgebraicClosure k)[X],
      (C a * X ^ 2 + C b * X + C c).map (algebraMap k (AlgebraicClosure k)) = s ^ 2 := by
  let ψ := algebraMap k (AlgebraicClosure k)
  have h2E : (2 : AlgebraicClosure k) ≠ 0 := by
    have := (_root_.map_ne_zero ψ).2 h2
    rwa [map_ofNat] at this
  have haE : ψ a ≠ 0 := (_root_.map_ne_zero ψ).2 ha
  obtain ⟨d, hd'⟩ := IsAlgClosed.exists_pow_nat_eq (ψ (b ^ 2 - 4 * a * c)) (n := 2) two_pos
  have hd0 : d ≠ 0 := by
    rintro rfl
    rw [zero_pow two_ne_zero, eq_comm, map_eq_zero] at hd'
    exact hd hd'
  simp only [map_sub, map_mul, map_pow, map_ofNat] at hd'
  refine not_square_of_simple_root (r := (-ψ b + d) / (2 * ψ a)) ?_ ?_
  · simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_C, map_X, eval_add,
      eval_mul, eval_pow, eval_C, eval_X]
    change ψ a * _ ^ 2 + ψ b * _ + ψ c = 0
    field_simp
    linear_combination hd'
  · simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_C, map_X,
      derivative_add, derivative_C_mul, derivative_X_pow, derivative_X, derivative_C, eval_add,
      eval_mul, eval_pow, eval_C, eval_X, eval_one, eval_zero]
    change ψ a * (_ * _ ^ (2 - 1)) + ψ b * 1 + 0 ≠ 0
    have e : ψ a * (((2 : ℕ) : AlgebraicClosure k) * ((-ψ b + d) / (2 * ψ a)) ^ (2 - 1)) +
        ψ b * 1 + 0 = d := by
      push_cast; field_simp; ring
    rw [e]; exact hd0

/-- Let a conic contain at least `2q/3` points with distinct second coordinates. Then the
discriminant with respect to the first coordinate is a polynomial with a double root. -/
theorem exists_coeff_eq_zero : ∃ Q : ℕ, ∀ (k : Type u) [Field k] [Fintype k] [DecidableEq k],
    (2 : k) ≠ 0 → Q ≤ Fintype.card k → ∀ p u r s v w : k, r ^ 2 - 4 * u * p ≠ 0 →
    ∀ Z : Finset (k × k), Set.InjOn Prod.snd (Z : Set (k × k)) →
    2 * Fintype.card k ≤ 3 * Z.card →
    (∀ b ∈ Z, p * b.1 ^ 2 + u * b.2 ^ 2 + r * b.1 * b.2 + s * b.1 + v * b.2 + w = 0) →
    (2 * r * s - 4 * p * v) ^ 2 - 4 * (r ^ 2 - 4 * u * p) * (s ^ 2 - 4 * p * w) = 0 := by
  classical
  obtain ⟨K, hK, hbound⟩ := exists_card_square_values_le.{u}
  obtain ⟨Q, hQ⟩ := exists_nat_gt ((3 * K + 12) ^ 2)
  refine ⟨max Q 1, fun k _ _ _ h2 hqQ p u r s v w hd Z hZ hZq hcon => ?_⟩
  by_contra hne
  let g : k[X] := C (r ^ 2 - 4 * u * p) * X ^ 2 + C (2 * r * s - 4 * p * v) * X +
    C (s ^ 2 - 4 * p * w)
  have hgd : g.natDegree ≤ 2 := by simp only [g]; compute_degree
  have hg0 : g ≠ 0 := by
    intro h
    have h3 := congrArg (coeff · 2) h
    simp only [g, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, coeff_zero] at h3
    norm_num at h3
    exact hd h3
  have hev : ∀ b ∈ Z, g.eval b.2 = (2 * p * b.1 + r * b.2 + s) ^ 2 := by
    intro b hb
    simp only [g, eval_add, eval_mul, eval_pow, eval_X, eval_C]
    linear_combination (-4 * p) * hcon b hb
  let Z₁ := (Z.image Prod.snd).filter fun y => g.eval y ≠ 0
  let Z₀ := (Z.image Prod.snd).filter fun y => ¬ g.eval y ≠ 0
  have h3 : Z₁.card + Z₀.card = Z.card := by
    rw [← card_image_of_injOn hZ]; exact card_filter_add_card_filter_not _
  have h4 : Z₀.card ≤ 2 := by
    have : Z₀ ⊆ g.roots.toFinset := fun y hy =>
      Multiset.mem_toFinset.2 ((mem_roots hg0).2 (not_not.1 (mem_filter.1 hy).2))
    exact (card_le_card this).trans ((Multiset.toFinset_card_le _).trans
      ((card_roots' _).trans hgd))
  have h5 := hbound k h2 g (hgd.trans (by omega)) (not_square_of_disc h2 hd hne) Z₁ (Or.inl (by
    intro y hy
    obtain ⟨hy, hy'⟩ := mem_filter.1 hy
    obtain ⟨b, hb, rfl⟩ := mem_image.1 hy
    exact ⟨hy', by rw [hev b hb]; exact IsSquare.sq _⟩))
  have h6 : (Q : ℝ) ≤ Fintype.card k := by exact_mod_cast (le_max_left _ _).trans hqQ
  have h7 : (3 * K + 12) < √(Fintype.card k : ℝ) := by
    rw [Real.lt_sqrt (by positivity)]; linarith
  have h8 : √(Fintype.card k : ℝ) * √(Fintype.card k) = Fintype.card k :=
    Real.mul_self_sqrt (Nat.cast_nonneg _)
  have h9 : (Z.card : ℝ) = Z₁.card + Z₀.card := by exact_mod_cast h3.symm
  have h10 : (Z₀.card : ℝ) ≤ 2 := by exact_mod_cast h4
  have h11 : 2 * (Fintype.card k : ℝ) ≤ 3 * Z.card := by exact_mod_cast hZq
  nlinarith

/-- **The plane theorem.** Let `S` be a set of `q - t` affine points with distinct first and
distinct second coordinates, where `q` is a large odd prime power and `(4t)⁸ ≤ q`, and let `A` be
a subset of at least `3q/4` points, each on no line with two further points of `S`. Then all but at
most `16t³` points of `A` lie on one hyperbola `(x - x₀)(y - y₀) = N` with `N ≠ 0`. -/
theorem exists_hyperbola : ∃ Q : ℕ, ∀ (k : Type u) [Field k] [Fintype k] [DecidableEq k],
    (2 : k) ≠ 0 → Q ≤ Fintype.card k → ∀ (S A : Finset (k × k)) (t : ℕ),
    Set.InjOn Prod.fst (S : Set (k × k)) → Set.InjOn Prod.snd (S : Set (k × k)) →
    S.card + t = Fintype.card k → A ⊆ S → (∀ b ∈ A, Simple S b) →
    (4 * t) ^ 8 ≤ Fintype.card k → 3 * Fintype.card k ≤ 4 * A.card →
    ∃ (x₀ y₀ N : k) (A' : Finset (k × k)), N ≠ 0 ∧ A' ⊆ A ∧ A.card ≤ A'.card + 16 * t ^ 3 ∧
      ∀ b ∈ A', (b.1 - x₀) * (b.2 - y₀) = N := by
  obtain ⟨Q, hQ⟩ := exists_coeff_eq_zero.{u}
  refine ⟨max Q (10 ^ 4), fun k _ _ _ h2 hqQ S A t h₁ h₂ ht hA hs htq hAq => ?_⟩
  have hq := (le_max_right _ _).trans hqQ
  obtain ⟨α, β, γ, δ, ε, A', hA', hcard, hd, hZ⟩ :=
    exists_rational_conic h2 h₁ h₂ ht hA hs hq htq hAq
  have h4 : (4 : k) ≠ 0 := by
    rw [show (4 : k) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  have hbig : 2 * Fintype.card k ≤ 3 * A'.card := by
    have h3 := numeric_bound hq htq
    have h4 : 0 ≤ 32 * (t : ℝ) ^ 2 * √(Fintype.card k : ℝ) := by positivity
    have h5 : (A.card : ℝ) ≤ A'.card + 16 * (t : ℝ) ^ 3 := by exact_mod_cast hcard
    have h6 : 3 * (Fintype.card k : ℝ) ≤ 4 * A.card := by exact_mod_cast hAq
    have : 2 * (Fintype.card k : ℝ) ≤ 3 * A'.card := by linarith
    exact_mod_cast this
  have hA'S := hA'.trans hA
  have hinj : Function.Injective (Prod.swap : k × k → k × k) := Prod.swap_injective
  have h16 : (16 : k) * (α ^ 2 * ε - α * β * δ + β ^ 2 * γ + δ ^ 2 - 4 * ε * γ) ≠ 0 := by
    intro h0; apply hd; linear_combination h0
  have hDt := right_ne_zero_of_mul h16
  have h256 : (256 : k) ≠ 0 := by
    rw [show (256 : k) = 2 ^ 8 by norm_num]; exact pow_ne_zero _ h2
  have hp : β ^ 2 - 4 * ε = 0 := by
    have h3 := hQ k h2 ((le_max_left _ _).trans hqQ) (β ^ 2 - 4 * ε) (α ^ 2 - 4 * γ)
      (2 * α * β - 4 * δ) (-(2 * β * δ) + 4 * α * ε) (2 * α * δ - 4 * γ * β)
      (δ ^ 2 - 4 * γ * ε) hd A' (h₂.mono (coe_subset.2 hA'S)) hbig
      (fun b hb => by linear_combination hZ b hb)
    have h5 : 256 * (α ^ 2 * ε - α * β * δ + β ^ 2 * γ + δ ^ 2 - 4 * ε * γ) ^ 2 *
        (β ^ 2 - 4 * ε) = 0 := by linear_combination h3
    exact (mul_eq_zero.1 h5).resolve_left (mul_ne_zero h256 (pow_ne_zero 2 hDt))
  have hu : α ^ 2 - 4 * γ = 0 := by
    have h3 := hQ k h2 ((le_max_left _ _).trans hqQ) (α ^ 2 - 4 * γ) (β ^ 2 - 4 * ε)
      (2 * α * β - 4 * δ) (2 * α * δ - 4 * γ * β) (-(2 * β * δ) + 4 * α * ε)
      (δ ^ 2 - 4 * γ * ε) (by intro h0; apply hd; linear_combination h0)
      (A'.map ⟨Prod.swap, hinj⟩) (by
        intro a ha b hb hab
        obtain ⟨a', ha', rfl⟩ := mem_map.1 (mem_coe.1 ha)
        obtain ⟨b', hb', rfl⟩ := mem_map.1 (mem_coe.1 hb)
        exact congrArg Prod.swap (h₁ (hA'S ha') (hA'S hb') hab)) (by rw [card_map]; exact hbig)
      (fun b hb => by
        obtain ⟨b', hb', rfl⟩ := mem_map.1 hb
        change _ * b'.2 ^ 2 + _ * b'.1 ^ 2 + _ * b'.2 * b'.1 + _ * b'.2 + _ * b'.1 + _ = 0
        linear_combination hZ b' hb')
    have h5 : 256 * (α ^ 2 * ε - α * β * δ + β ^ 2 * γ + δ ^ 2 - 4 * ε * γ) ^ 2 *
        (α ^ 2 - 4 * γ) = 0 := by linear_combination h3
    exact (mul_eq_zero.1 h5).resolve_left (mul_ne_zero h256 (pow_ne_zero 2 hDt))
  have hr : 2 * α * β - 4 * δ ≠ 0 := by
    intro h0; apply hd; rw [h0, hp, hu]; ring
  obtain ⟨a, rfl⟩ : ∃ a, α = 2 * a := ⟨α / 2, (mul_div_cancel₀ _ h2).symm⟩
  obtain ⟨b, rfl⟩ : ∃ b, β = 2 * b := ⟨β / 2, (mul_div_cancel₀ _ h2).symm⟩
  obtain ⟨N, hN⟩ : ∃ N, 4 * N = δ - 2 * a * b := ⟨(δ - 2 * a * b) / 4, mul_div_cancel₀ _ h4⟩
  refine ⟨a, -b, N, A', ?_, hA', hcard, fun z hz => ?_⟩
  · rintro rfl
    exact hr (by linear_combination 4 * hN)
  · refine mul_left_cancel₀ hr ?_
    linear_combination hZ z hz - (z.1 ^ 2 - 2 * a * z.1 + γ) * hp -
      (z.2 ^ 2 + 2 * b * z.2 + b ^ 2) * hu - (2 * a * b - δ) * hN

end UnitriangularCliques
