import Conjectures.ChromaticTuranSecondLayer.JoinShape
import Mathlib.Algebra.Polynomial.Roots

/-!
# The coefficients of the resolvent of a join of path blocks

The resolvent total of a join is a sum over the blocks. Each coefficient of a block is a polynomial
in `g` with integer coefficients, so identities between blocks are checked at finitely many integers.
-/

set_option linter.unusedSectionVars false

namespace ChromaticTuranSecondLayer

open Finset Polynomial

section Block

variable {A B : Type*} [CommRing A] [CommRing B]

/-- The nonadjacency indicator of two cells. -/
def cnb (A : Type*) [CommRing A] (x y : Cell) : A := if cellAdj x y then 0 else 1

/-- The corrected multiplicity of a cell in a block whose part `i` has excess `e i`. -/
def cw (c : ℕ) (e : Fin 4 → ℤ) (x : Cell) : ℤ := cellWt c (fun i => e i - mk c i) 1 1 x

/-- The leading coordinates of a block. -/
def blead (c : ℕ) (g : A) (x : Cell) : A := 1 - g * ∑ i ∈ parts c, cnb A x (ordCell c i)

/-- The reduced kernel of a block. -/
def bker (c : ℕ) (g : A) (x y : Cell) : A :=
  cnb A x y - g * ∑ i ∈ parts c, cnb A x (ordCell c i) * cnb A (ordCell c i) y

/-- The operator of a block. -/
def bop (c : ℕ) (e : Fin 4 → ℤ) (g : A) (f : Cell → A) (x : Cell) : A :=
  - ∑ y ∈ cells c, bker c g x y * ((cw c e y : A) * f y)

/-- The coefficients of a block. -/
def bcoef (c : ℕ) (e : Fin 4 → ℤ) (g : A) (j : ℕ) : A :=
  ∑ x ∈ cells c, (cw c e x : A) * blead c g x * ((bop c e g)^[j] (blead c g)) x

/-- A polynomial with the given six integer coefficients. -/
def tval (a : Fin 6 → ℤ) (g : A) : A := ∑ i, (a i : A) * g ^ i.val

variable (φ : A →+* B) {c : ℕ} {e : Fin 4 → ℤ} {g : A}

lemma map_cnb (x y : Cell) : φ (cnb A x y) = cnb B x y := by unfold cnb; split_ifs <;> simp

lemma map_bop (f : Cell → A) (x : Cell) :
    φ (bop c e g f x) = bop c e (φ g) (fun x => φ (f x)) x := by
  simp [bop, bker, map_cnb]

lemma map_bcoef (j : ℕ) : φ (bcoef c e g j) = bcoef c e (φ g) j := by
  have h0 : ∀ x, φ (blead c g x) = blead c (φ g) x := fun x => by simp [blead, map_cnb]
  have h1 : ∀ (j : ℕ) (x : Cell), φ ((bop c e g)^[j] (blead c g) x)
      = (bop c e (φ g))^[j] (blead c (φ g)) x := by
    intro j
    induction j with
    | zero => exact h0
    | succ j ih =>
      intro x
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', map_bop]
      congr 1; funext y; exact ih y
  simp [bcoef, h0, h1]

lemma map_tval (a : Fin 6 → ℤ) : φ (tval a g) = tval a (φ g) := by simp [tval]

lemma degree_cnb (x y : Cell) : (cnb ℤ[X] x y).natDegree ≤ 0 := by unfold cnb; split_ifs <;> simp

lemma degree_bcoef (j : ℕ) : (bcoef c e (X : ℤ[X]) j).natDegree ≤ j + 2 := by
  have hs : ∀ {n : ℕ} (f : Fin 4 → ℤ[X]), (∀ i, (f i).natDegree ≤ n) →
      (X * ∑ i ∈ parts c, f i).natDegree ≤ n + 1 := fun {n} f hf => by
    have h1 := natDegree_sum_le_of_forall_le (parts c) f fun i _ => hf i
    have h2 := natDegree_mul_le (p := (X : ℤ[X])) (q := ∑ i ∈ parts c, f i)
    have h3 := natDegree_X_le (R := ℤ)
    omega
  have h0 : ∀ x, (blead c (X : ℤ[X]) x).natDegree ≤ 1 := fun x => by
    exact (natDegree_sub_le _ _).trans (max_le (by simp) (hs (n := 0) _ fun i => degree_cnb _ _))
  have h1 : ∀ x y, (bker c (X : ℤ[X]) x y).natDegree ≤ 1 := fun x y => by
    refine (natDegree_sub_le _ _).trans (max_le ((degree_cnb _ _).trans (by omega))
      (hs (n := 0) _ fun i => ?_))
    exact natDegree_mul_le.trans (add_le_add (degree_cnb _ _) (degree_cnb _ _))
  have h2 : ∀ (j : ℕ) (x : Cell), ((bop c e (X : ℤ[X]))^[j] (blead c X) x).natDegree ≤ j + 1 := by
    intro j
    induction j with
    | zero => exact h0
    | succ j ih =>
      intro x
      rw [Function.iterate_succ_apply', bop, natDegree_neg]
      refine natDegree_sum_le_of_forall_le _ _ fun y _ => ?_
      have a1 := natDegree_mul_le (p := bker c (X : ℤ[X]) x y)
        (q := ((cw c e y : ℤ) : ℤ[X]) * (bop c e X)^[j] (blead c X) y)
      have a2 := natDegree_mul_le (p := ((cw c e y : ℤ) : ℤ[X]))
        (q := (bop c e X)^[j] (blead c X) y)
      have a3 := ih y
      have a4 := h1 x y
      have a5 := natDegree_intCast (R := ℤ) (cw c e y)
      omega
  refine natDegree_sum_le_of_forall_le _ _ fun x _ => ?_
  have a1 := natDegree_mul_le (p := ((cw c e x : ℤ) : ℤ[X]) * blead c X x)
    (q := (bop c e X)^[j] (blead c X) x)
  have a2 := natDegree_mul_le (p := ((cw c e x : ℤ) : ℤ[X])) (q := blead c X x)
  have a3 := h2 j x
  have a4 := h0 x
  have a5 := natDegree_intCast (R := ℤ) (cw c e x)
  omega

lemma degree_tval (a : Fin 6 → ℤ) : (tval a (X : ℤ[X])).natDegree ≤ 5 := by
  refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
  have a1 := natDegree_mul_le (p := ((a i : ℤ) : ℤ[X])) (q := X ^ i.val)
  have a2 := natDegree_intCast (R := ℤ) (a i)
  have a3 := natDegree_X_pow_le (R := ℤ) i.val
  omega

/-- An identity between block coefficients of order at most three holds as soon as it holds at the
integers `0, ..., 5`. -/
theorem bcoef_identity {c₁ c₂ : ℕ} {e₁ e₂ e₁' e₂' : Fin 4 → ℤ} {j : ℕ} (hj : j ≤ 3)
    {a : Fin 6 → ℤ} (h : ∀ x : Fin 6, bcoef c₁ e₁' ((x.val : ℕ) : ℤ) j + bcoef c₂ e₂' ((x.val : ℕ) : ℤ) j
      = bcoef c₁ e₁ ((x.val : ℕ) : ℤ) j + bcoef c₂ e₂ ((x.val : ℕ) : ℤ) j + tval a ((x.val : ℕ) : ℤ))
    (g : A) : bcoef c₁ e₁' g j + bcoef c₂ e₂' g j = bcoef c₁ e₁ g j + bcoef c₂ e₂ g j + tval a g := by
  have h1 : bcoef c₁ e₁' (X : ℤ[X]) j + bcoef c₂ e₂' X j
      - (bcoef c₁ e₁ X j + bcoef c₂ e₂ X j + tval a X) = 0 := by
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (f := fun x : Fin 6 => ((x.val : ℕ) : ℤ))
      (fun x y hxy => Fin.ext (by simpa using hxy)) (fun x => ?_) ?_
    · have h2 := h x
      have h3 : ∀ c e j, (bcoef c e (X : ℤ[X]) j).eval ((x.val : ℕ) : ℤ) = bcoef c e ((x.val : ℕ) : ℤ) j :=
        fun c e j => by
          rw [← coe_evalRingHom, map_bcoef]; simp
      have h4 : (tval a (X : ℤ[X])).eval ((x.val : ℕ) : ℤ) = tval a ((x.val : ℕ) : ℤ) := by
        rw [← coe_evalRingHom, map_tval]; simp
      rw [eval_sub, eval_add, eval_add, eval_add, h3, h3, h3, h3, h4, h2, sub_self]
    · have b1 := degree_bcoef (c := c₁) (e := e₁') j
      have b2 := degree_bcoef (c := c₂) (e := e₂') j
      have b3 := degree_bcoef (c := c₁) (e := e₁) j
      have b4 := degree_bcoef (c := c₂) (e := e₂) j
      have b5 := degree_tval a
      rw [Fintype.card_fin]
      refine lt_of_le_of_lt ((natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans ?_)
        ((natDegree_add_le _ _).trans ?_))) (show 5 < 6 by omega)
      · exact max_le (by omega) (by omega)
      · exact max_le ((natDegree_add_le _ _).trans (max_le (by omega) (by omega))) b5
  have h2 := congrArg (eval₂RingHom (Int.castRingHom A) g) (sub_eq_zero.1 h1)
  simp only [map_add, map_bcoef, map_tval] at h2
  simpa using h2

end Block

section Join

open scoped Classical

variable {ι : Type*} [Fintype ι] {c : ι → ℕ}

lemma corr_join (hc : ∀ b, c b ≤ 3) (n : ι → Fin 4 → ℕ) (p : ℕ) (x : JoinCell c) :
    corr (joinOrd c) (joinWeight c n) p x
      = (cw (c x.1) (fun i => (fullSize c n x.1 i : ℤ) - p) x.2.1 : ℤ) := by
  have h1 : ∀ i : PartIdx c, (if joinOrd c i = x then (1 : ℝ) else 0)
      = if i.1 = x.1 then (if ordCell (c i.1) i.2.1 = x.2.1 then 1 else 0) else 0 := by
    intro i
    by_cases h2 : i.1 = x.1
    · by_cases h3 : ordCell (c i.1) i.2.1 = x.2.1
      · have h4 : joinOrd c i = x := joinCell_ext h2 h3
        rw [ite_eq_left h4, ite_eq_left h2, ite_eq_left h3]
      · have h4 : joinOrd c i ≠ x := fun h => h3 (by rw [← h]; rfl)
        rw [ite_eq_right h4, ite_eq_left h2, ite_eq_right h3]
    · have h4 : joinOrd c i ≠ x := fun h => h2 (by rw [← h]; rfl)
      rw [ite_eq_right h4, ite_eq_right h2]
  have h2 : corr (joinOrd c) (joinWeight c n) p x = joinWeight c n x - p * ∑ i : PartIdx c,
      if i.1 = x.1 then (if ordCell (c i.1) i.2.1 = x.2.1 then (1 : ℝ) else 0) else 0 := by
    unfold corr; congr 2; exact sum_congr rfl fun i _ => by convert h1 i
  rw [h2, joinWeight_cast, sum_partIdx fun b i => if b = x.1 then
    (if ordCell (c b) i = x.2.1 then (1 : ℝ) else 0) else 0,
    sum_eq_single_of_mem x.1 (mem_univ _) fun b _ hne => by simp [hne]]
  obtain ⟨b, x, hx⟩ := x
  simp only [ite_true]
  rcases x with y | e
  · have hy := mem_parts.2 (mem_cells_inl (hc b) hx)
    by_cases h3 : y.2 = ends (c b) y.1
    · have h4 : ∀ i, ordCell (c b) i = Sum.inl y ↔ i = y.1 := fun i => by
        rw [ordCell, Sum.inl.injEq]
        constructor
        · intro h; exact congrArg Prod.fst h
        · rintro rfl; exact Prod.ext rfl h3.symm
      simp only [h4, sum_ite_eq', hy, ite_true, cw, cellWt, h3, fullSize]
      push_cast; ring
    · have h4 : ∀ i, ordCell (c b) i ≠ Sum.inl y := fun i h => h3 (by
        rw [ordCell, Sum.inl.injEq] at h; rw [← h])
      simp [h4, cw, cellWt, h3]
  · simp [ordCell, cw, cellWt]

/-- **The coefficients of a join are sums over the blocks.** -/
theorem coef_join (hc : ∀ b, c b ≤ 3) (n : ι → Fin 4 → ℕ) (p : ℕ) (g : ℝ) (j : ℕ) :
    coef (joinGraph c) (joinOrd c) (corr (joinOrd c) (joinWeight c n) p) g j
      = ∑ b, bcoef (c b) (fun i => (fullSize c n b i : ℤ) - p) g j := by
  have hnb : ∀ x y : JoinCell c, nb (joinGraph c) x y = if x.1 = y.1 then cnb ℝ x.2.1 y.2.1 else 0 := by
    intro x y
    by_cases h2 : x.1 = y.1 <;> by_cases h3 : cellAdj x.2.1 y.2.1 <;>
      simp [nb, cnb, joinGraph, h2, h3]
  have hnb1 : ∀ (x : JoinCell c) (i : PartIdx c), nb (joinGraph c) x (joinOrd c i)
      = if x.1 = i.1 then cnb ℝ x.2.1 (ordCell (c i.1) i.2.1) else 0 := fun x i => hnb _ _
  have hnb2 : ∀ (i : PartIdx c) (x : JoinCell c), nb (joinGraph c) (joinOrd c i) x
      = if i.1 = x.1 then cnb ℝ (ordCell (c i.1) i.2.1) x.2.1 else 0 := fun i x => hnb _ _
  have hlead : ∀ x : JoinCell c, lead (joinGraph c) (joinOrd c) g x = blead (c x.1) g x.2.1 := by
    intro x
    rw [lead, blead, sum_congr rfl fun i _ => hnb1 x i,
      sum_partIdx fun b i => if x.1 = b then cnb ℝ x.2.1 (ordCell (c b) i) else 0,
      sum_eq_single_of_mem x.1 (mem_univ _) fun b _ hne => by simp [hne.symm]]
    simp
  have hker : ∀ x y : JoinCell c, ker (joinGraph c) (joinOrd c) g x y
      = if x.1 = y.1 then bker (c y.1) g x.2.1 y.2.1 else 0 := by
    intro x y
    have h1 : ∀ i : PartIdx c, nb (joinGraph c) x (joinOrd c i) * nb (joinGraph c) (joinOrd c i) y
        = if x.1 = i.1 ∧ i.1 = y.1 then
          cnb ℝ x.2.1 (ordCell (c i.1) i.2.1) * cnb ℝ (ordCell (c i.1) i.2.1) y.2.1 else 0 := fun i => by
      rw [hnb1, hnb2]
      by_cases h2 : x.1 = i.1 <;> by_cases h3 : i.1 = y.1 <;> simp [h2, h3]
    rw [ker, hnb, sum_congr rfl fun i _ => h1 i, sum_partIdx fun b i => if x.1 = b ∧ b = y.1 then
      cnb ℝ x.2.1 (ordCell (c b) i) * cnb ℝ (ordCell (c b) i) y.2.1 else 0,
      sum_eq_single_of_mem y.1 (mem_univ _) fun b _ hne => by simp [hne]]
    by_cases h2 : x.1 = y.1 <;> simp [h2, bker]
  have hcorr := corr_join (c := c) hc n p
  have hit : ∀ (j : ℕ) (x : JoinCell c),
      (op (joinGraph c) (joinOrd c) (corr (joinOrd c) (joinWeight c n) p) g)^[j]
        (lead (joinGraph c) (joinOrd c) g) x
      = (bop (c x.1) (fun i => (fullSize c n x.1 i : ℤ) - p) g)^[j] (blead (c x.1) g) x.2.1 := by
    intro j
    induction j with
    | zero => exact hlead
    | succ j ih =>
      intro x
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', op, bop, neg_inj]
      have h1 : ∀ y : JoinCell c, ker (joinGraph c) (joinOrd c) g x y *
          (corr (joinOrd c) (joinWeight c n) p y * (op (joinGraph c) (joinOrd c)
            (corr (joinOrd c) (joinWeight c n) p) g)^[j] (lead (joinGraph c) (joinOrd c) g) y)
          = if x.1 = y.1 then bker (c y.1) g x.2.1 y.2.1 *
            ((cw (c y.1) (fun i => (fullSize c n y.1 i : ℤ) - p) y.2.1 : ℤ) *
              (bop (c y.1) (fun i => (fullSize c n y.1 i : ℤ) - p) g)^[j] (blead (c y.1) g) y.2.1)
            else 0 := fun y => by
        rw [hker, hcorr, ih]; split_ifs <;> simp
      rw [sum_congr rfl fun y _ => h1 y, sum_joinCell fun b y => if x.1 = b then
        bker (c b) g x.2.1 y * ((cw (c b) (fun i => (fullSize c n b i : ℤ) - p) y : ℤ) *
          (bop (c b) (fun i => (fullSize c n b i : ℤ) - p) g)^[j] (blead (c b) g) y) else 0,
        sum_eq_single_of_mem x.1 (mem_univ _) fun b _ hne => by simp [hne.symm]]
      simp
  rw [coef, sum_congr rfl fun x _ => by rw [hcorr x, hlead x, hit j x]]
  exact sum_joinCell fun b y => (cw (c b) (fun i => (fullSize c n b i : ℤ) - p) y : ℤ) * blead (c b) g y *
    (bop (c b) (fun i => (fullSize c n b i : ℤ) - p) g)^[j] (blead (c b) g) y

end Join

end ChromaticTuranSecondLayer
