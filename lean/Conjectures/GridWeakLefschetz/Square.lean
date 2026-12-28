import Conjectures.GridWeakLefschetz.Cone

/-!
# Square grids: the upper bound is attained

If `a = b`, every form on the quadric that lies in the right power of the ideal of the grid lifts to
a form with the same order of vanishing.
-/

namespace GridWeakLefschetz

open Polynomial Module
open scoped Polynomial.Bivariate

universe u

variable {K : Type u} [Field K] [CharZero K] {a b : ℕ}

/-- `G` is the restriction of a form of degree `j` that vanishes to order `β` on the grid. -/
def Lifts (x : Fin a → K) (y : Fin b → K) (j β : ℕ) (G : K[X][Y]) : Prop :=
  ∃ F : MvPolynomial (Fin 4) K, F.IsHomogeneous j ∧ rho F = G ∧
    ∀ i k, (shift (pt (x i) (y k)) F).natDegree + β ≤ j

variable {x : Fin a → K} {y : Fin b → K}

omit [CharZero K] in
theorem Lifts.mul {j j' β β' : ℕ} {G G' : K[X][Y]} (h : Lifts x y j β G)
    (h' : Lifts x y j' β' G') : Lifts x y (j + j') (β + β') (G * G') := by
  obtain ⟨F, h1, h2, h3⟩ := h
  obtain ⟨F', h1', h2', h3'⟩ := h'
  refine ⟨F * F', h1.mul h1', by rw [map_mul, h2, h2'], fun i k => ?_⟩
  have e1 := h3 i k
  have e2 := h3' i k
  have := natDegree_mul_le (p := shift (pt (x i) (y k)) F) (q := shift (pt (x i) (y k)) F')
  rw [map_mul]
  omega

omit [CharZero K] in
theorem Lifts.one : Lifts x y 0 0 1 :=
  ⟨1, MvPolynomial.isHomogeneous_one _ _, map_one _, fun i k => by simp⟩

omit [CharZero K] in
theorem Lifts.add {j β : ℕ} {G G' : K[X][Y]} (h : Lifts x y j β G) (h' : Lifts x y j β G') :
    Lifts x y j β (G + G') := by
  obtain ⟨F, h1, h2, h3⟩ := h
  obtain ⟨F', h1', h2', h3'⟩ := h'
  refine ⟨F + F', h1.add h1', by rw [map_add, h2, h2'], fun i k => ?_⟩
  have e1 := h3 i k
  have e2 := h3' i k
  have := natDegree_add_le (shift (pt (x i) (y k)) F) (shift (pt (x i) (y k)) F')
  rw [map_add]
  omega

omit [CharZero K] in
theorem Lifts.smul {j β : ℕ} {G : K[X][Y]} (c : K) (h : Lifts x y j β G) :
    Lifts x y j β (c • G) := by
  obtain ⟨F, h1, h2, h3⟩ := h
  refine ⟨c • F, (MvPolynomial.homogeneousSubmodule _ _ j).smul_mem c h1, by rw [map_smul, h2],
    fun i k => ?_⟩
  have e1 := h3 i k
  have := natDegree_smul_le c (shift (pt (x i) (y k)) F)
  rw [map_smul]
  omega

omit [CharZero K] in
theorem Lifts.zero {j β : ℕ} (h : β ≤ j) : Lifts x y j β 0 :=
  ⟨0, MvPolynomial.isHomogeneous_zero _ _ _, map_zero _, fun i k => by simpa using h⟩

/-- Every monomial of degree at most `m` in each variable lifts to a form of degree `m`. -/
theorem lifts_monomial (m c l : ℕ) (hc : c ≤ m) (hl : l ≤ m) :
    Lifts x y m 0 (Y ^ c * C (X ^ l) : K[X][Y]) := by
  have key : ∀ i : Fin 4, Lifts x y 1 0 (rho (MvPolynomial.X i : MvPolynomial (Fin 4) K)) :=
    fun i => ⟨_, MvPolynomial.isHomogeneous_X _ _, rfl, fun j k =>
      natDegree_shift_le _ (MvPolynomial.isHomogeneous_X _ _)⟩
  have k0 : Lifts x y 1 0 (1 : K[X][Y]) := by simpa [rho] using key 0
  have k1 : Lifts x y 1 0 (Y : K[X][Y]) := by simpa [rho] using key 1
  have k2 : Lifts x y 1 0 (C X : K[X][Y]) := by simpa [rho] using key 2
  have k3 : Lifts x y 1 0 (Y * C X : K[X][Y]) := by simpa [rho] using key 3
  induction m generalizing c l with
  | zero =>
    obtain rfl : c = 0 := by omega
    obtain rfl : l = 0 := by omega
    simpa using Lifts.one
  | succ m ih =>
    rcases c with _ | c <;> rcases l with _ | l
    · simpa using (ih 0 0 (by omega) (by omega)).mul k0
    · have := (ih 0 l (by omega) (by omega)).mul k2
      simpa [pow_succ] using this
    · have := (ih c 0 (by omega) (by omega)).mul k1
      simpa [pow_succ] using this
    · have := (ih c l (by omega) (by omega)).mul k3
      convert this using 1
      rw [pow_succ, pow_succ, C_mul]
      ring

omit [CharZero K] in
theorem natDegree_shift_linear (p : Fin 4 → K) (u v : Fin 4) (c : K) :
    (MvPolynomial.X u - MvPolynomial.C c * MvPolynomial.X v :
      MvPolynomial (Fin 4) K).IsHomogeneous 1 ∧
    (p u = c * p v →
      (shift p (MvPolynomial.X u - MvPolynomial.C c * MvPolynomial.X v)).natDegree = 0) := by
  refine ⟨(MvPolynomial.isHomogeneous_X _ _).sub (MvPolynomial.isHomogeneous_C_mul_X _ _),
    fun h => ?_⟩
  have : shift p (MvPolynomial.X u - MvPolynomial.C c * MvPolynomial.X v) =
      C (MvPolynomial.X u - MvPolynomial.C c * MvPolynomial.X v) := by
    rw [map_sub, map_mul, shift_X, shift_X, shift_C, h, MvPolynomial.C_mul, C_mul, C_sub, C_mul]
    ring
  rw [this, natDegree_C]

/-- A product of linear forms that vanish on different lines. -/
theorem natDegree_shift_prod {n : ℕ} (p : Fin 4 → K) (f : Fin n → MvPolynomial (Fin 4) K)
    (hf : ∀ i, (f i).IsHomogeneous 1) (i : Fin n) (h : (shift p (f i)).natDegree = 0) :
    (shift p (∏ k, f k)).natDegree + 1 ≤ n := by
  rw [map_prod]
  have h1 := natDegree_prod_le Finset.univ fun k => shift p (f k)
  have h2 : ∑ k, (shift p (f k)).natDegree < ∑ _k : Fin n, 1 :=
    Finset.sum_lt_sum (fun k _ => natDegree_shift_le p (hf k))
      ⟨i, Finset.mem_univ i, by rw [h]; exact one_pos⟩
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h2
  omega

theorem prod_ite_pow {A : Type*} [CommMonoid A] (n l : ℕ) (h : l ≤ n) (t : A) :
    ∏ i : Fin n, (if (i : ℕ) < l then t else 1) = t ^ l := by
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  congr 1
  rw [Fin.card_filter_val_lt]
  omega

omit [CharZero K] in
theorem isHomogeneous_prod_one {n : ℕ} (f : Fin n → MvPolynomial (Fin 4) K)
    (hf : ∀ i, (f i).IsHomogeneous 1) : (∏ i, f i).IsHomogeneous n := by
  simpa using MvPolynomial.IsHomogeneous.prod Finset.univ f (fun _ => 1) fun i _ => hf i

/-- The equation of the first family of lines, times a power of the other variable. -/
theorem lifts_first (l : ℕ) (hl : l ≤ a) :
    Lifts x y a 1 ((∏ i, (Y - C (C (x i)))) * C (X ^ l) : K[X][Y]) := by
  set f : Fin a → MvPolynomial (Fin 4) K := fun i =>
    if (i : ℕ) < l then MvPolynomial.X 3 - MvPolynomial.C (x i) * MvPolynomial.X 2
    else MvPolynomial.X 1 - MvPolynomial.C (x i) * MvPolynomial.X 0 with hf
  have h1 : ∀ i, (f i).IsHomogeneous 1 := by
    intro i
    simp only [hf]
    split_ifs
    · exact (natDegree_shift_linear 0 3 2 (x i)).1
    · exact (natDegree_shift_linear 0 1 0 (x i)).1
  refine ⟨∏ i, f i, isHomogeneous_prod_one f h1, ?_, fun i k => ?_⟩
  · rw [map_prod, C_pow, ← prod_ite_pow a l hl (C X : K[X][Y]), ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have e : algebraMap K K[X][Y] (x i) = C (C (x i)) := rfl
    simp only [hf]
    split_ifs
    · simp [rho, e]; ring
    · simp [rho, e]
  · refine natDegree_shift_prod _ f h1 i ?_
    simp only [hf]
    split_ifs
    · exact (natDegree_shift_linear _ 3 2 (x i)).2 (by simp [pt])
    · exact (natDegree_shift_linear _ 1 0 (x i)).2 (by simp [pt])

/-- The equation of the second family of lines, times a power of the other variable. -/
theorem lifts_second (l : ℕ) (hl : l ≤ b) :
    Lifts x y b 1 (Y ^ l * C (∏ i, (X - C (y i))) : K[X][Y]) := by
  set f : Fin b → MvPolynomial (Fin 4) K := fun i =>
    if (i : ℕ) < l then MvPolynomial.X 3 - MvPolynomial.C (y i) * MvPolynomial.X 1
    else MvPolynomial.X 2 - MvPolynomial.C (y i) * MvPolynomial.X 0 with hf
  have h1 : ∀ i, (f i).IsHomogeneous 1 := by
    intro i
    simp only [hf]
    split_ifs
    · exact (natDegree_shift_linear 0 3 1 (y i)).1
    · exact (natDegree_shift_linear 0 2 0 (y i)).1
  refine ⟨∏ i, f i, isHomogeneous_prod_one f h1, ?_, fun i k => ?_⟩
  · rw [map_prod, map_prod, ← prod_ite_pow b l hl (Y : K[X][Y]), ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have e : algebraMap K K[X][Y] (y i) = C (C (y i)) := rfl
    simp only [hf]
    split_ifs
    · simp [rho, e]; ring
    · simp [rho, e]
  · refine natDegree_shift_prod _ f h1 k ?_
    simp only [hf]
    split_ifs
    · exact (natDegree_shift_linear _ 3 1 (y k)).2 (by simp [pt, mul_comm])
    · exact (natDegree_shift_linear _ 2 0 (y k)).2 (by simp [pt])

theorem lifts_first_pow (n l : ℕ) (hl : l ≤ a * n) :
    Lifts x y (a * n) n ((∏ i, (Y - C (C (x i)))) ^ n * C (X ^ l) : K[X][Y]) := by
  induction n generalizing l with
  | zero =>
    obtain rfl : l = 0 := by simpa using hl
    simpa using Lifts.one
  | succ n ih =>
    rw [mul_add, mul_one] at hl ⊢
    have := (ih (min l (a * n)) (min_le_right _ _)).mul
      (lifts_first (x := x) (y := y) (l - min l (a * n)) (by omega))
    convert this using 1
    rw [show l = min l (a * n) + (l - min l (a * n)) by omega, pow_succ, pow_add, C_mul]
    rw [show min (min l (a * n) + (l - min l (a * n))) (a * n) = min l (a * n) by omega,
      Nat.add_sub_cancel_left]
    ring

theorem lifts_second_pow (n l : ℕ) (hl : l ≤ b * n) :
    Lifts x y (b * n) n (Y ^ l * C ((∏ i, (X - C (y i))) ^ n) : K[X][Y]) := by
  induction n generalizing l with
  | zero =>
    obtain rfl : l = 0 := by simpa using hl
    simpa using Lifts.one
  | succ n ih =>
    rw [mul_add, mul_one] at hl ⊢
    have := (ih (min l (b * n)) (min_le_right _ _)).mul
      (lifts_second (x := x) (y := y) (l - min l (b * n)) (by omega))
    convert this using 1
    rw [show l = min l (b * n) + (l - min l (b * n)) by omega, pow_succ, pow_add, C_mul]
    rw [show min (min l (b * n) + (l - min l (b * n))) (b * n) = min l (b * n) by omega,
      Nat.add_sub_cancel_left]
    ring

/-- For a square grid every element of the power of the ideal lifts. -/
theorem lifts_product {y : Fin a → K} (i i' σ c l : ℕ) (hc : c ≤ a * i' + σ) (hl : l ≤ a * i + σ) :
    Lifts x y (a * (i + i') + σ) (i + i')
      ((∏ k, (Y - C (C (x k)))) ^ i * Y ^ c *
        C ((∏ k, (X - C (y k))) ^ i' * X ^ l) : K[X][Y]) := by
  have h1 := lifts_first_pow (x := x) (y := y) i (min l (a * i)) (min_le_right _ _)
  have h2 := lifts_second_pow (x := x) (y := y) i' (min c (a * i')) (min_le_right _ _)
  have h3 := lifts_monomial (x := x) (y := y) σ (c - min c (a * i')) (l - min l (a * i))
    (by omega) (by omega)
  have h4 := (h1.mul h2).mul h3
  rw [mul_add]
  convert h4 using 1
  have e1 : (Y ^ c : K[X][Y]) = Y ^ min c (a * i') * Y ^ (c - min c (a * i')) := by
    rw [← pow_add]; congr 1; omega
  have e2 : (X ^ l : K[X]) = X ^ min l (a * i) * X ^ (l - min l (a * i)) := by
    rw [← pow_add]; congr 1; omega
  rw [e1, e2, C_mul, C_mul]
  ring

/-- Multiples of the second equation, in all allowed degrees. -/
theorem lifts_lineSpace {y : Fin a → K} (ha : 0 < a) (i i' σ c : ℕ) (hc : c ≤ a * i' + σ) {g : K[X]}
    (hg : g ∈ lineSpace y i' (a * (i + i') + σ + 1)) :
    Lifts x y (a * (i + i') + σ) (i + i')
      ((∏ k, (Y - C (C (x k)))) ^ i * Y ^ c * C g : K[X][Y]) := by
  rw [lineSpace_eq] at hg
  obtain ⟨h, hh, rfl⟩ := hg
  have hle : i + i' ≤ a * (i + i') + σ := by nlinarith
  rw [LinearMap.mulLeft_apply, h.as_sum_range, Finset.mul_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_induction _ (Lifts x y (a * (i + i') + σ) (i + i')) (fun _ _ => Lifts.add)
    (Lifts.zero hle) fun l hl => ?_
  by_cases hc0 : h.coeff l = 0
  · rw [hc0, monomial_zero_right, mul_zero, C_0, mul_zero]
    exact Lifts.zero hle
  have hl' : l ≤ a * i + σ := by
    by_contra hlt
    refine hc0 (coeff_eq_zero_of_degree_lt ((mem_degreeLT.1 hh).trans_le (Nat.cast_le.2 ?_)))
    rw [mul_add]
    omega
  have := (lifts_product (x := x) (y := y) i i' σ c l hc hl').smul (h.coeff l)
  convert this using 1
  rw [← C_mul_X_pow_eq_monomial, Algebra.smul_def, show algebraMap K K[X][Y] (h.coeff l) =
    C (C (h.coeff l)) from rfl, C_mul, C_mul, C_mul]
  ring

/-- The space of all lifted polynomials has at least the dimension of the upper bound. -/
theorem exists_lifted {y : Fin a → K} (ha : 0 < a) (β σ N : ℕ) (hN : N ≤ a * β + σ + 1) :
    ∃ T : Submodule K K[X][Y],
      ((∑ l ∈ Finset.range N, (a * β + σ + 1 - a * (β - l / a)) : ℕ) : Cardinal) ≤
        Module.rank K T ∧
      ∀ G ∈ T, (∀ k, N ≤ k → G.coeff k = 0) ∧ Lifts x y (a * β + σ) β G := by
  have hle : β ≤ a * β + σ := by nlinarith
  induction N with
  | zero =>
    refine ⟨⊥, by simp, fun G hG => ?_⟩
    rw [Submodule.mem_bot] at hG
    subst hG
    exact ⟨fun _ _ => coeff_zero _, Lifts.zero hle⟩
  | succ N ih =>
    obtain ⟨T, h1, h2⟩ := ih (by omega)
    -- `i` factors of the first equation and a power of the first variable
    set i := min (N / a) β with hi
    set P : K[X][Y] := (∏ k, (Y - C (C (x k)))) ^ i * Y ^ (N - a * i) with hP
    have hiN : a * i ≤ N := (Nat.mul_le_mul_left a (min_le_left _ _)).trans (Nat.mul_div_le N a)
    have hmonic : P.Monic :=
      ((monic_prod_of_monic _ _ fun k _ => monic_X_sub_C _).pow i).mul (monic_X_pow _)
    have hdeg : P.natDegree = N := by
      rw [hP, Monic.natDegree_mul ((monic_prod_of_monic _ _ fun k _ => monic_X_sub_C _).pow i)
        (monic_X_pow _), natDegree_X_pow, natDegree_pow,
        natDegree_prod_of_monic _ _ fun k _ => monic_X_sub_C _]
      simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, mul_one]
      rw [mul_comm i a]
      omega
    let ψ : K[X] →ₗ[K] K[X][Y] :=
      (LinearMap.mulLeft K P).comp ((CAlgHom (R := K) (A := K[X])).toLinearMap)
    have hψ : ∀ g, ψ g = P * C g := fun g => rfl
    refine ⟨T ⊔ (lineSpace y (β - i) (a * β + σ + 1)).map ψ, ?_, ?_⟩
    · have h3 := add_le_rank (S := T ⊔ (lineSpace y (β - i) (a * β + σ + 1)).map ψ)
        (T := lineSpace y (β - i) (a * β + σ + 1)) (S' := T)
        ((lcoeff K[X] N).restrictScalars K) LinearMap.id Function.injective_id
        (fun g hg => ⟨ψ g, Submodule.mem_sup_right ⟨g, hg, rfl⟩, by
          change (P * C g).coeff N = g
          rw [coeff_mul_C, ← hdeg, coeff_natDegree, hmonic.leadingCoeff, one_mul]⟩)
        (fun G hG => ⟨Submodule.mem_sup_left hG, (h2 G hG).1 N le_rfl⟩)
      refine le_trans ?_ h3
      rw [rank_lineSpace, Finset.sum_range_succ, add_comm, Nat.cast_add]
      refine add_le_add (Nat.cast_le.2 ?_) h1
      rw [show β - i = β - N / a by omega]
    · intro G hG
      obtain ⟨G1, hG1, _, ⟨g, hg, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hG
      constructor
      · intro k hk
        rw [coeff_add, (h2 G1 hG1).1 k (by omega), zero_add, hψ, coeff_mul_C,
          coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
      · refine (h2 G1 hG1).2.add ?_
        rw [hψ, hP]
        have hib : i + (β - i) = β := by omega
        have := lifts_lineSpace (x := x) (y := y) ha i (β - i) σ (N - a * i) (by
          rw [Nat.mul_sub]; omega) (g := g) (by rwa [hib])
        rwa [hib] at this

/-- The upper bound for `fat` is attained for square grids. -/
theorem le_rank_fat {y : Fin a → K} (ha : 0 < a) (k j : ℕ) (hj : ∀ m ≤ k, a * m ≤ j + 2 * m) :
    (((j + 3).choose 3 + ∑ m ∈ Finset.range k,
        boxBound a a (k - m) (j + 2 * k + 1 - 2 * m) : ℕ) : Cardinal) ≤
      Module.rank K (fat (gridPt x y) (j + 1 + k) (j + 2 * k)) := by
  induction k with
  | zero =>
    rw [Finset.sum_range_zero, add_zero, add_comm j 3, ← finrank_homogeneousSubmodule (K := K) 3 j]
    refine le_of_eq_of_le (finrank_eq_rank K _) (Submodule.rank_mono fun F hF => ?_)
    rw [mem_fat]
    refine ⟨hF, fun i => (iterate_der_eq_zero_iff _ _ _).2 fun k hk => ?_⟩
    exact coeff_eq_zero_of_natDegree_lt ((natDegree_shift_le _ hF).trans_lt (by omega))
  | succ k ih =>
    have e : (j + 3).choose 3 + ∑ m ∈ Finset.range (k + 1),
        boxBound a a (k + 1 - m) (j + 2 * (k + 1) + 1 - 2 * m) =
        boxBound a a (k + 1) (j + 2 * (k + 1) + 1) + ((j + 3).choose 3 + ∑ m ∈ Finset.range k,
          boxBound a a (k - m) (j + 2 * k + 1 - 2 * m)) := by
      rw [Finset.sum_range_succ', ← add_assoc, add_comm]
      congr 2
      refine Finset.sum_congr rfl fun m _ => ?_
      congr 1 <;> omega
    obtain ⟨σ, hσ⟩ := Nat.exists_eq_add_of_le (hj (k + 1) le_rfl)
    obtain ⟨T, h1, h2⟩ := exists_lifted (x := x) (y := y) ha (k + 1) σ (a * (k + 1) + σ + 1) le_rfl
    rw [e, Nat.cast_add]
    refine (add_le_add ?_ (ih fun m hm => hj m (by omega))).trans
      (add_le_rank (T := T) rho.toLinearMap (LinearMap.mulLeft K (quad K))
        (mul_right_injective₀ quad_ne_zero) ?_ ?_)
    · refine le_trans (le_of_eq ?_) h1
      rw [boxBound, hσ]
    · intro G hG
      obtain ⟨F, hF, h3, h4⟩ := (h2 G hG).2
      refine ⟨F, mem_fat.2 ⟨by rw [hσ]; exact hF, fun ij =>
        (iterate_der_eq_zero_iff _ _ _).2 fun k' hk' => ?_⟩, h3⟩
      have := h4 ij.1 ij.2
      exact coeff_eq_zero_of_natDegree_lt (by
        change (shift (pt (x ij.1) (y ij.2)) F).natDegree < k'
        omega)
    · intro H hH
      rw [mem_fat] at hH
      refine ⟨mem_fat.2 ⟨?_, fun ij => ?_⟩, ?_⟩
      · rw [show j + 2 * (k + 1) = 2 + (j + 2 * k) by ring]
        exact quad_isHomogeneous.mul hH.1
      · exact (iterate_der_quotient (d := j + 1 + k) _ _).2 (hH.2 ij)
      · change rho (quad K * H) = 0
        rw [map_mul, rho_quad, zero_mul]

end GridWeakLefschetz
