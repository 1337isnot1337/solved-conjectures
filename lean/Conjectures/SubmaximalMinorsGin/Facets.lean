import Conjectures.SubmaximalMinorsGin.Standard
import Conjectures.SubmaximalMinorsGin.Paths
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Monomials that are independent modulo the submaximal minors

We call a monomial in the entries of an `n × n` matrix *free* if for some `p ≤ k < q`, `p ≤ l < q`
the variables at the four cells `(p, p)`, `(q, q)`, `(k + 1, k)`, `(l, l + 1)` do not divide it. A
combination of free monomials in the ideal of the `(n - 1)`-minors is zero. For the proof
we evaluate at matrices of rank at most `n - 2` with entries in `K[s]`: the entry at
`(x, y)` has the order `E - x y` at `s = 0` with an arbitrary nonzero leading coefficient, except
at the four cells, where the order is larger.
-/

namespace SubmaximalMinorsGin

open Polynomial Finset

variable {K : Type*} [Field K]

/-! ### Leading terms in `s` -/

/-- The polynomial `f` is `b * s ^ e` up to terms of higher order. -/
def Lead (f : K[X]) (e : ℕ) (b : K) : Prop := ∃ r : K[X], f = X ^ e * (C b + X * r)

theorem Lead.mul {f g : K[X]} {e e' : ℕ} {b b' : K} (h : Lead f e b) (h' : Lead g e' b') :
    Lead (f * g) (e + e') (b * b') := by
  obtain ⟨r, rfl⟩ := h
  obtain ⟨r', rfl⟩ := h'
  exact ⟨C b * r' + r * C b' + X * r * r', by rw [C_mul]; ring⟩

theorem Lead.one : Lead (1 : K[X]) 0 1 := ⟨0, by simp⟩

theorem Lead.pow {f : K[X]} {e : ℕ} {b : K} (h : Lead f e b) (m : ℕ) :
    Lead (f ^ m) (m * e) (b ^ m) := by
  induction m with
  | zero => simpa using Lead.one
  | succ m ih => rw [pow_succ, pow_succ, add_mul, one_mul]; exact ih.mul h

theorem Lead.prod {ι : Type*} (s : Finset ι) {f : ι → K[X]} {e : ι → ℕ} {b : ι → K}
    (h : ∀ i ∈ s, Lead (f i) (e i) (b i)) : Lead (∏ i ∈ s, f i) (∑ i ∈ s, e i) (∏ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Lead.one
  | insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi, prod_insert hi]
    exact (h i (mem_insert_self i s)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

theorem Lead.sum {ι : Type*} (s : Finset ι) {f : ι → K[X]} {e : ℕ} {b : ι → K}
    (h : ∀ i ∈ s, Lead (f i) e (b i)) : Lead (∑ i ∈ s, f i) e (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    obtain ⟨r, hr⟩ := h i (mem_insert_self i s)
    obtain ⟨r', hr'⟩ := ih fun j hj => h j (mem_insert_of_mem hj)
    exact ⟨r + r', by rw [hr, hr', C_add]; ring⟩

theorem Lead.coeff {f : K[X]} {e : ℕ} {b : K} (h : Lead f e b) {w : ℕ} (hw : w ≤ e) :
    f.coeff w = if e = w then b else 0 := by
  obtain ⟨r, rfl⟩ := h
  rw [coeff_X_pow_mul']
  split_ifs with h1 h2 h2
  · subst h2; simp
  · omega
  · omega
  · rfl

theorem lead_monomial {c b : K} {e m : ℕ} (h : (c = b ∧ m = e) ∨ (b = 0 ∧ (c = 0 ∨ e < m))) :
    Lead (C c * X ^ m) e b := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl | h⟩
  · exact ⟨0, by ring⟩
  · exact ⟨0, by simp⟩
  · refine ⟨C c * X ^ (m - e - 1), ?_⟩
    have : m = e + 1 + (m - e - 1) := by omega
    conv_lhs => rw [this, pow_add, pow_add]
    simp only [C_0]
    ring

/-! ### Matrices of small rank -/

theorem det_mul_eq_zero {A : Type*} [CommRing A] [IsDomain A] {m ι : Type*} [Fintype m]
    [DecidableEq m] [Fintype ι] (M : Matrix m ι A) (N : Matrix ι m A)
    (h : Fintype.card ι < Fintype.card m) : (M * N).det = 0 := by
  let F := FractionRing A
  have hinj : Function.Injective (algebraMap A F) := IsFractionRing.injective A F
  apply hinj
  rw [map_zero, RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map_mul]
  by_contra hne
  have hu : IsUnit (M.map (algebraMap A F) * N.map (algebraMap A F)) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hne)
  have h1 := Matrix.rank_of_isUnit _ hu
  have h2 := (Matrix.rank_mul_le_left (M.map (algebraMap A F)) (N.map (algebraMap A F))).trans
    (Matrix.rank_le_card_width _)
  omega

variable {n p q k l : ℕ}

/-- For all nonzero values `a` there is a matrix over `K[s]` on which all `(n - 1)`-minors
vanish and whose entry at `(x, y)` is `a x y * s ^ (E - x * y)` up to higher order, with `0` instead
of `a x y` at the four removed cells. -/
theorem exists_curve (hpk : p ≤ k) (hkq : k < q) (hpl : p ≤ l) (hlq : l < q) (hq : q < n)
    (a : ℕ → ℕ → K) (ha : ∀ x y, a x y ≠ 0) :
    ∃ (Z : Matrix (Fin n) (Fin n) K[X]) (w : Fin n × Fin n → ℕ) (E : ℕ),
      (∀ x y : Fin n, w (x, y) + x * y = E) ∧
      (∀ x y : Fin n, Lead (Z x y) (w (x, y)) (if Removed p q k l x y then 0 else a x y)) ∧
      ∀ (r c : Fin (n - 1) → Fin n), (Z.submatrix r c).det = 0 := by
  classical
  let ι := {i : Fin n // i.1 ≠ p ∧ i.1 ≠ q}
  choose U V A B h using fun i : ι => exists_rank_one hpk hkq hpl hlq i.2.1 i.2.2 a ha
  -- a common shift of the exponents
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ (i : ι) (x : Fin n), 0 ≤ M + A i x ∧ 0 ≤ M + B i x := by
    refine ⟨∑ i : ι, ∑ x : Fin n, ((A i x).natAbs + (B i x).natAbs), fun i x => ?_⟩
    have h1 : (A i x).natAbs + (B i x).natAbs ≤
        ∑ i : ι, ∑ x : Fin n, ((A i x).natAbs + (B i x).natAbs) :=
      (single_le_sum (f := fun x : Fin n => (A i x).natAbs + (B i x).natAbs)
        (fun _ _ => Nat.zero_le _) (mem_univ x)).trans
        (single_le_sum (f := fun i : ι => ∑ x : Fin n, ((A i x).natAbs + (B i x).natAbs))
          (fun _ _ => Nat.zero_le _) (mem_univ i))
    omega
  let M' := M + n * n
  let Z₁ : Matrix (Fin n) ι K[X] := fun x i => C (U i x) * X ^ (M' + A i x).toNat
  let Z₂ : Matrix ι (Fin n) K[X] := fun i y => C (V i y) * X ^ (M' + B i y).toNat
  have hxy : ∀ x y : Fin n, x.1 * y.1 ≤ n * n := fun x y => Nat.mul_le_mul x.2.le y.2.le
  refine ⟨Z₁ * Z₂, fun z => 2 * M' - z.1 * z.2, 2 * M', fun x y => ?_, fun x y => ?_,
    fun r c => ?_⟩
  · have := hxy x y
    change 2 * M' - x.1 * y.1 + x.1 * y.1 = 2 * M'
    omega
  · rw [Matrix.mul_apply]
    have hterm : ∀ i : ι, Lead (Z₁ x i * Z₂ i y) (2 * M' - x.1 * y.1)
        (if center p q k l x y = i.1 ∧ ¬ Removed p q k l x y then a x y else 0) := by
      intro i
      have e : Z₁ x i * Z₂ i y =
          C (U i x * V i y) * X ^ ((M' + A i x).toNat + (M' + B i y).toNat) := by
        simp only [Z₁, Z₂, C_mul, pow_add]
        ring
      rw [e]
      apply lead_monomial
      have h1 := hxy x y
      have h2 := (hM i x).1
      have h3 := (hM i y).2
      have h4 : ((x.1 * y.1 : ℕ) : ℤ) = x.1 * y.1 := by push_cast; rfl
      split_ifs with hc
      · obtain ⟨h5, h6⟩ := (h i x y).1 hc
        exact .inl ⟨h5, by omega⟩
      · refine .inr ⟨rfl, ((h i x y).2 hc).imp_right fun h6 => ?_⟩
        omega
    have hs := Lead.sum univ fun i _ => hterm i
    convert hs using 1
    by_cases hr : Removed p q k l x y
    · simp [hr]
    · obtain ⟨h1, h2, h3⟩ := center_ne hpk hkq hpl hlq hr
      have h4 : center p q k l x y < n := by omega
      rw [sum_eq_single (⟨⟨_, h4⟩, h1, h2⟩ : ι)]
      · simp [hr]
      · intro i _ hi
        refine ite_eq_right fun hc => hi (Subtype.ext (Fin.ext hc.1.symm))
      · exact fun hc => absurd (mem_univ _) hc
  · have e : (Z₁ * Z₂).submatrix r c = Z₁.submatrix r id * Z₂.submatrix id c := by
      ext x y
      simp [Matrix.mul_apply]
    rw [e]
    apply det_mul_eq_zero
    have hcard : Fintype.card ι = n - 2 := by
      rw [Fintype.card_subtype]
      have e1 : (univ.filter fun i : Fin n => i.1 ≠ p ∧ i.1 ≠ q) =
          (univ.erase ⟨p, by omega⟩).erase ⟨q, hq⟩ := by
        ext i
        simp only [mem_filter, mem_univ, true_and, mem_erase, and_true, ne_eq, Fin.ext_iff]
        exact and_comm
      rw [e1, card_erase_of_mem, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
      · omega
      · simp only [mem_erase, mem_univ, and_true, ne_eq, Fin.ext_iff]; omega
    rw [hcard, Fintype.card_fin]
    omega

/-! ### Free monomials -/

/-- The variables at the four cells of `p, q, k, l` do not divide the monomial. -/
def Avoids (n p q k l : ℕ) (ν : Fin n × Fin n →₀ ℕ) : Prop :=
  p ≤ k ∧ k < q ∧ p ≤ l ∧ l < q ∧ q < n ∧ ∀ x y : Fin n, Removed p q k l x y → ν (x, y) = 0

/-- A free monomial. -/
def Free (n : ℕ) (ν : Fin n × Fin n →₀ ℕ) : Prop := ∃ p q k l, Avoids n p q k l ν

theorem isHomogeneous_minor {m n t : ℕ} (r : Fin t ↪o Fin m) (c : Fin t ↪o Fin n) :
    (minor K r c).IsHomogeneous t := by
  rw [minor, Matrix.det_apply]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun τ _ => ?_
  have h := MvPolynomial.IsHomogeneous.prod univ
    (fun i => (Matrix.mvPolynomialX (Fin m) (Fin n) K).submatrix r c (τ i) i) (fun _ => 1)
    fun i _ => by simpa using MvPolynomial.isHomogeneous_X K (r (τ i), c i)
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h
  rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h1 | h1
  · rw [h1, one_smul]; exact h
  · rw [h1, Units.neg_smul, one_smul]; exact h.neg

theorem homIdeal_minorsIdeal (m n t : ℕ) : HomIdeal (minorsIdeal K m n t) := by
  refine homIdeal_span ?_
  rintro _ ⟨rc, rfl⟩
  exact ⟨t, isHomogeneous_minor rc.1 rc.2⟩

/-- The previous statement for homogeneous polynomials. -/
theorem eq_zero_of_free_aux [Infinite K] {f : MvPolynomial (Fin n × Fin n) K} {d : ℕ}
    (hd : f.IsHomogeneous d) (hf : f ∈ minorsIdeal K n n (n - 1))
    (h : ∀ ν ∈ f.support, Free n ν) : f = 0 := by
  classical
  by_contra h0
  -- a monomial that maximizes the sum `S`
  let S : (Fin n × Fin n →₀ ℕ) → ℕ := fun ν => ∑ z : Fin n × Fin n, ν z * (z.1 * z.2)
  obtain ⟨ν₀, hν₀, hmax⟩ := exists_max_image f.support S (MvPolynomial.support_nonempty.mpr h0)
  obtain ⟨p, q, k, l, hpk, hkq, hpl, hlq, hq, hav⟩ := h ν₀ hν₀
  -- the part of `f` with the same sum and without the removed variables
  let T := f.support.filter fun ν => S ν = S ν₀ ∧
    ∀ x y : Fin n, Removed p q k l x y → ν (x, y) = 0
  let g : MvPolynomial (Fin n × Fin n) K := ∑ ν ∈ T, MvPolynomial.monomial ν (f.coeff ν)
  have hg : g = 0 := by
    refine MvPolynomial.funext_set (fun _ => {0}ᶜ)
      (fun _ => (Set.finite_singleton 0).infinite_compl)
      fun b hb => ?_
    rw [map_zero]
    have hb0 : ∀ z, b z ≠ 0 := fun z => hb z (Set.mem_univ z)
    let a : ℕ → ℕ → K := fun x y => if h : x < n ∧ y < n then b (⟨x, h.1⟩, ⟨y, h.2⟩) else 1
    have ha : ∀ x y, a x y ≠ 0 := by
      intro x y
      simp only [a]
      split_ifs
      · exact hb0 _
      · exact one_ne_zero
    have hab : ∀ x y : Fin n, a x y = b (x, y) := by
      intro x y
      simp [a]
    obtain ⟨Z, w, E, hw, hZ, hdet⟩ := exists_curve hpk hkq hpl hlq hq a ha
    -- `f` vanishes on the curve
    let ev : MvPolynomial (Fin n × Fin n) K →ₐ[K] K[X] := MvPolynomial.aeval fun z => Z z.1 z.2
    have hev : ev f = 0 := by
      have hle : minorsIdeal K n n (n - 1) ≤ RingHom.ker ev.toRingHom := by
        rw [minorsIdeal, Ideal.span_le]
        rintro _ ⟨rc, rfl⟩
        change ev.toRingHom (Matrix.det _) = 0
        rw [RingHom.map_det]
        have e : ev.toRingHom.mapMatrix
            ((Matrix.mvPolynomialX (Fin n) (Fin n) K).submatrix rc.1 rc.2) =
            Z.submatrix rc.1 rc.2 := by
          ext1 i j
          change ev (MvPolynomial.X (rc.1 i, rc.2 j)) = _
          rw [MvPolynomial.aeval_X]
          rfl
        rw [e]
        exact hdet _ _
      exact hle hf
    -- the leading terms of the monomials of `f`
    have hsum : ∀ ν ∈ f.support, (∑ z, ν z * w z) + S ν = d * E := by
      intro ν hν
      have h1 : ν.degree = d := by
        by_contra hc
        exact MvPolynomial.mem_support_iff.mp hν (hd.coeff_eq_zero hc)
      rw [Finsupp.degree_eq_sum] at h1
      simp only [S]
      rw [← sum_add_distrib, ← h1, sum_mul]
      refine sum_congr rfl fun z _ => ?_
      rw [← mul_add, hw z.1 z.2]
    have hlead : ∀ ν : Fin n × Fin n →₀ ℕ, Lead (∏ z, Z z.1 z.2 ^ ν z) (∑ z, ν z * w z)
        (∏ z : Fin n × Fin n, (if Removed p q k l z.1 z.2 then 0 else b z) ^ ν z) := by
      intro ν
      refine Lead.prod univ fun z _ => ?_
      have := (hZ z.1 z.2).pow (ν z)
      rwa [hab] at this
    set W := ∑ z, ν₀ z * w z
    have hcoeff := congrArg (fun P : K[X] => P.coeff W) hev
    simp only [ev, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', finsetSum_coeff,
      Polynomial.coeff_zero] at hcoeff
    have hν : ∀ ν ∈ f.support, (algebraMap K K[X] (f.coeff ν) * ∏ z, Z z.1 z.2 ^ ν z).coeff W =
        if ν ∈ T then f.coeff ν * ∏ z, b z ^ ν z else 0 := by
      intro ν hν
      have h1 := hsum ν hν
      have h2 := hsum ν₀ hν₀
      have h3 := hmax ν hν
      rw [← C_eq_algebraMap, coeff_C_mul, (hlead ν).coeff (by omega)]
      by_cases h4 : S ν = S ν₀
      · rw [ite_eq_left (by omega)]
        by_cases h5 : ∀ x y : Fin n, Removed p q k l x y → ν (x, y) = 0
        · rw [ite_eq_left (mem_filter.mpr ⟨hν, h4, h5⟩)]
          congr 1
          refine prod_congr rfl fun z _ => ?_
          split_ifs with h6
          · rw [h5 z.1 z.2 h6, pow_zero, pow_zero]
          · rfl
        · rw [ite_eq_right fun hc => h5 (mem_filter.mp hc).2.2]
          push Not at h5
          obtain ⟨x, y, h6, h7⟩ := h5
          rw [prod_eq_zero (mem_univ (x, y)) (by simp [h6, h7]), mul_zero]
      · rw [ite_eq_right (by omega), mul_zero, ite_eq_right fun hc => h4 (mem_filter.mp hc).2.1]
    rw [sum_congr rfl hν, ← sum_filter] at hcoeff
    rw [map_sum, ← hcoeff]
    refine sum_congr ?_ fun ν _ => ?_
    · ext ν
      simp only [T, mem_filter]
      tauto
    · rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (by simp)]
  have h1 : g.coeff ν₀ = f.coeff ν₀ := by
    simp only [g, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [sum_ite_eq' T ν₀, ite_eq_left (mem_filter.mpr ⟨hν₀, rfl, hav⟩)]
  rw [hg, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h1
  exact MvPolynomial.mem_support_iff.mp hν₀ h1.symm

/-- A combination of free monomials in the ideal of the `(n - 1)`-minors is zero. -/
theorem eq_zero_of_free [Infinite K] {f : MvPolynomial (Fin n × Fin n) K}
    (hf : f ∈ minorsIdeal K n n (n - 1)) (h : ∀ ν ∈ f.support, Free n ν) : f = 0 := by
  classical
  rw [← MvPolynomial.sum_homogeneousComponent f]
  refine sum_eq_zero fun d _ => ?_
  refine eq_zero_of_free_aux (MvPolynomial.homogeneousComponent_isHomogeneous d f)
    (homIdeal_minorsIdeal n n _ f hf d) fun ν hν => h ν ?_
  rw [MvPolynomial.support_homogeneousComponent] at hν
  exact (mem_filter.mp hν).1

end SubmaximalMinorsGin
