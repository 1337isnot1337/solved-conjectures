import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Nat.Sqrt
import Mathlib.Algebra.BigOperators.Option
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Matrices of labels with a prescribed diagonal vector

`FacRank M k` says that `M` factors through a free module of rank `k`. Over the integers such
a factorization maps to every field, so it bounds the rank of `M` over all fields at once.

A vector `a : I → ℤ` is `Attainable` if for every `n` there is a symmetric labelling of the
off-diagonal positions of an `n × n` matrix by `I` such that, with `a` put on the diagonal, every
coordinate matrix factors through rank `O(√n)`.  `Attainable.product` is the product rule for
weighted tables.
-/

namespace BukhPrimitiveRelations

open Finset Matrix

section FacRank

variable {R : Type*} [CommRing R] {X Y X' Y' : Type*}

/-- `M` factors through a free module of rank `k`. -/
def FacRank (M : Matrix X Y R) (k : ℕ) : Prop :=
  ∃ (P : Matrix X (Fin k) R) (Q : Matrix (Fin k) Y R), M = P * Q

theorem FacRank.of_sum {κ : Type*} [Fintype κ] {M : Matrix X Y R} {k : ℕ}
    (hk : Fintype.card κ ≤ k) (P : X → κ → R) (Q : κ → Y → R)
    (h : ∀ x y, M x y = ∑ c, P x c * Q c y) : FacRank M k := by
  classical
  obtain ⟨e⟩ : Nonempty (κ ↪ Fin k) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hk)
  refine ⟨Matrix.of fun x j => ∑ c, if e c = j then P x c else 0,
    Matrix.of fun j y => ∑ c, if e c = j then Q c y else 0, ?_⟩
  ext x y
  rw [h, Matrix.mul_apply]
  simp_rw [Matrix.of_apply, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm, Finset.sum_eq_single c]
  · simp
  · intro d _ hd
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases h1 : e c = j
    · have : e d ≠ j := fun h2 => hd (e.injective (h2.trans h1.symm))
      simp [this]
    · simp [h1]
  · simp

theorem FacRank.mono {M : Matrix X Y R} {k l : ℕ} (h : FacRank M k) (hkl : k ≤ l) :
    FacRank M l := by
  obtain ⟨P, Q, rfl⟩ := h
  exact .of_sum (by simpa using hkl) P Q fun x y => Matrix.mul_apply

theorem FacRank.zero (k : ℕ) : FacRank (0 : Matrix X Y R) k := ⟨0, 0, by simp⟩

theorem FacRank.add {M N : Matrix X Y R} {k l : ℕ} (hM : FacRank M k) (hN : FacRank N l) :
    FacRank (M + N) (k + l) := by
  obtain ⟨P, Q, rfl⟩ := hM
  obtain ⟨P', Q', rfl⟩ := hN
  refine .of_sum (κ := Fin k ⊕ Fin l) (by simp) (fun x => Sum.elim (P x) (P' x))
    (fun c y => Sum.elim (fun c => Q c y) (fun c => Q' c y) c) fun x y => ?_
  simp [Matrix.mul_apply]

theorem FacRank.smul {M : Matrix X Y R} {k : ℕ} (hM : FacRank M k) (r : R) :
    FacRank (r • M) k := by
  obtain ⟨P, Q, rfl⟩ := hM
  exact ⟨r • P, Q, by simp⟩

theorem FacRank.sub {M N : Matrix X Y R} {k l : ℕ} (hM : FacRank M k) (hN : FacRank N l) :
    FacRank (M - N) (k + l) := by
  have := hM.add (hN.smul (-1))
  rwa [neg_one_smul, ← sub_eq_add_neg] at this

theorem FacRank.sum {ι : Type*} (s : Finset ι) {M : ι → Matrix X Y R} {k : ℕ}
    (h : ∀ i ∈ s, FacRank (M i) k) : FacRank (∑ i ∈ s, M i) (s.card * k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using FacRank.zero 0
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, add_mul, one_mul, add_comm (_ * k)]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

theorem FacRank.submatrix {M : Matrix X Y R} {k : ℕ} (h : FacRank M k) (f : X' → X)
    (g : Y' → Y) : FacRank (M.submatrix f g) k := by
  obtain ⟨P, Q, rfl⟩ := h
  exact ⟨P.submatrix f id, Q.submatrix id g, by ext; simp [Matrix.mul_apply]⟩

/-- The entries of a Kronecker product, with the index pairs written out. -/
theorem FacRank.kron {M : Matrix X Y R} {N : Matrix X' Y' R} {k l : ℕ} (hM : FacRank M k)
    (hN : FacRank N l) :
    FacRank (Matrix.of fun (x : X × X') (y : Y × Y') => M x.1 y.1 * N x.2 y.2) (k * l) := by
  obtain ⟨P, Q, rfl⟩ := hM
  obtain ⟨P', Q', rfl⟩ := hN
  refine .of_sum (κ := Fin k × Fin l) (by simp) (fun x c => P x.1 c.1 * P' x.2 c.2)
    (fun c y => Q c.1 y.1 * Q' c.2 y.2) fun x y => ?_
  simp only [Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem FacRank.map {S : Type*} [CommRing S] {M : Matrix X Y R} {k : ℕ} (h : FacRank M k)
    (f : R →+* S) : FacRank (M.map f) k := by
  obtain ⟨P, Q, rfl⟩ := h
  exact ⟨P.map f, Q.map f, by simp [Matrix.map_mul]⟩

theorem FacRank.one [Fintype X] [DecidableEq X] :
    FacRank (1 : Matrix X X R) (Fintype.card X) :=
  .of_sum le_rfl (fun x c => if x = c then 1 else 0) (fun c y => if c = y then 1 else 0)
    fun x y => by simp [Matrix.one_apply]

theorem FacRank.ones : FacRank (Matrix.of fun (_ : X) (_ : Y) => (1 : R)) 1 :=
  .of_sum (κ := Unit) (by simp) (fun _ _ => 1) (fun _ _ => 1) fun x y => by simp

theorem FacRank.rank_le {F : Type*} [Field F] [Fintype Y] {M : Matrix X Y F} {k : ℕ}
    (h : FacRank M k) : M.rank ≤ k := by
  obtain ⟨P, Q, rfl⟩ := h
  exact (Matrix.rank_mul_le_left P Q).trans (by simpa using P.rank_le_card_width)

end FacRank

/-- The coordinate matrix at the label `i` of the matrix with diagonal vector `a` and
off-diagonal labels `c`. -/
def coord {I X : Type*} [DecidableEq I] [DecidableEq X] (a : I → ℤ) (c : X → X → I) (i : I) :
    Matrix X X ℤ :=
  Matrix.of fun x y => if x = y then a i else if c x y = i then 1 else 0

/-- For every order `n` there is a symmetric off-diagonal labelling by `I` such that, with the
vector `a` on the diagonal, all coordinate matrices factor over `ℤ` through rank
`C (⌊√n⌋ + 1)`. The constant does not depend on `n`. -/
def Attainable {I : Type*} [DecidableEq I] (a : I → ℤ) : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, ∃ c : Fin n → Fin n → I, (∀ x y, c x y = c y x) ∧
    ∀ i, FacRank (coord a c i) (C * (Nat.sqrt n + 1))

theorem coord_submatrix {I X Y : Type*} [DecidableEq I] [DecidableEq X] [DecidableEq Y]
    (a : I → ℤ) (c : X → X → I) (i : I) (e : Y ↪ X) :
    coord a (fun x y => c (e x) (e y)) i = (coord a c i).submatrix e e := by
  ext x y
  simp [coord]

/-- Integer vectors that are a single unit vector. -/
def IsUnitVec {J : Type*} [DecidableEq J] (v : J → ℤ) : Prop := ∃ j, v = Pi.single j 1

/-- The weights in the product rule: `a` on the labels and `-1` on the extra index. -/
def weight {I : Type*} (a : I → ℤ) : Option I → ℤ := fun x => x.elim (-1) a

/-- The product rule. The table `E` has unit vectors everywhere except in the corner, and all its
weighted row and column sums equal the same vector `D`. -/
theorem Attainable.product {I J : Type*} [Fintype I] [DecidableEq I] [DecidableEq J]
    {a : I → ℤ} (ha : Attainable a) (hsum : ∑ i, a i = 1)
    (E : Option I → Option I → J → ℤ) (D : J → ℤ)
    (hE : ∀ x y, (x, y) ≠ (none, none) → IsUnitVec (E x y))
    (hrow : ∀ x j, ∑ y, weight a y * E x y j = D j)
    (hcol : ∀ y j, ∑ x, weight a x * E x y j = D j) :
    Attainable (E none none) := by
  classical
  obtain ⟨C, hC⟩ := ha
  have hne : Nonempty I := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hsum
  let i₀ : I := Classical.choice hne
  have hlab : ∀ x y, ∃ j, (x, y) ≠ (none, none) → E x y = Pi.single j 1 := by
    intro x y
    by_cases h : (x, y) = (none, none)
    · obtain ⟨j, -⟩ := hE (some i₀) (some i₀) (by simp)
      exact ⟨j, fun h' => absurd h h'⟩
    · obtain ⟨j, hj⟩ := hE x y h
      exact ⟨j, fun _ => hj⟩
  choose t ht using hlab
  refine ⟨Fintype.card I * (Fintype.card I * (4 * C ^ 2)) + 2, fun n => ?_⟩
  set m := Nat.sqrt n + 1 with hm
  obtain ⟨c, hcs, hcr⟩ := hC m
  let o : Fin m → Fin m → Option I := fun x y => if x = y then none else some (c x y)
  have ho : ∀ x y, o x y = o y x := by
    intro x y
    simp only [o, hcs x y, eq_comm]
  let c' : Fin m × Fin m → Fin m × Fin m → J := fun x y => t (o x.1 y.1) (o x.2 y.2)
  have hrank : ∀ j, FacRank (coord (E none none) c' j)
      ((Fintype.card I * (Fintype.card I * (4 * C ^ 2)) + 2) * m) := by
    intro j
    have key : coord (E none none) c' j =
        (∑ i, ∑ k, E (some i) (some k) j • Matrix.of fun (x y : Fin m × Fin m) =>
          coord a c i x.1 y.1 * coord a c k x.2 y.2) -
        ((D j • Matrix.of fun (x y : Fin m × Fin m) =>
            (1 : Matrix (Fin m) (Fin m) ℤ) x.1 y.1 * (Matrix.of fun _ _ => 1 :
              Matrix (Fin m) (Fin m) ℤ) x.2 y.2) +
          D j • Matrix.of fun (x y : Fin m × Fin m) => (Matrix.of fun _ _ => 1 :
            Matrix (Fin m) (Fin m) ℤ) x.1 y.1 * (1 : Matrix (Fin m) (Fin m) ℤ) x.2 y.2) := by
      ext ⟨x₁, x₂⟩ ⟨y₁, y₂⟩
      have hr := fun x => hrow x j
      have hc := fun y => hcol y j
      simp only [Fintype.sum_option, weight, Option.elim] at hr hc
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
        Matrix.of_apply, smul_eq_mul, Matrix.one_apply, mul_one, one_mul]
      by_cases h1 : x₁ = y₁ <;> by_cases h2 : x₂ = y₂
      · subst h1; subst h2
        have e1 : ∀ i, ∑ k, E (some i) (some k) j * (a i * a k) =
            a i * (D j + E (some i) none j) := by
          intro i
          have h3 : D j + E (some i) none j = ∑ k, a k * E (some i) (some k) j := by
            linarith [hr (some i)]
          rw [h3, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
        have e2 : ∑ i, a i * (D j + E (some i) none j) = D j + ∑ i, a i * E (some i) none j := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hsum, one_mul]
        simp only [coord, Matrix.of_apply, ite_true, e1, e2]
        linarith [hc none]
      · subst h1
        have hl := ht none (some (c x₂ y₂)) (by simp)
        have hl' := congrFun hl j
        simp only [coord, Matrix.of_apply, ite_true, h2, Prod.mk.injEq, and_false, ite_false, c', o,
          mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, add_zero]
        have := hc (some (c x₂ y₂))
        simp only [hl', Pi.single_apply] at this
        simp only [mul_comm (E _ _ _), eq_comm (b := j)] at this ⊢
        linarith
      · subst h2
        have hl := ht (some (c x₁ y₁)) none (by simp)
        have hl' := congrFun hl j
        simp only [coord, Matrix.of_apply, ite_true, h1, Prod.mk.injEq, false_and, ite_false, c', o,
          mul_ite, ite_mul, one_mul, mul_one, mul_zero, zero_mul, zero_add]
        rw [Finset.sum_comm]
        simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
        have := hr (some (c x₁ y₁))
        simp only [hl', Pi.single_apply] at this
        simp only [mul_comm (E _ _ _), eq_comm (b := j)] at this ⊢
        linarith
      · have hl' := congrFun (ht (some (c x₁ y₁)) (some (c x₂ y₂)) (by simp)) j
        simp [coord, h1, h2, c', o, hl', Pi.single_apply, eq_comm]
    rw [key]
    set s := Nat.sqrt m + 1 with hs
    have hsm : s * s ≤ 4 * m := by
      have h1 := Nat.sqrt_le m
      have h2 : 1 ≤ Nat.sqrt m := Nat.sqrt_pos.2 (by omega)
      nlinarith
    have hterm : ∀ i k, FacRank (E (some i) (some k) j • Matrix.of
        fun (x y : Fin m × Fin m) => coord a c i x.1 y.1 * coord a c k x.2 y.2)
        (4 * C ^ 2 * m) := fun i k =>
      (((hcr i).kron (hcr k)).smul _).mono (by nlinarith [Nat.zero_le (C ^ 2)])
    have hbig := FacRank.sum univ fun i _ => FacRank.sum univ fun k _ => hterm i k
    have hI1 : FacRank (Matrix.of fun (x y : Fin m × Fin m) =>
        (1 : Matrix (Fin m) (Fin m) ℤ) x.1 y.1 * (Matrix.of fun _ _ => 1 :
          Matrix (Fin m) (Fin m) ℤ) x.2 y.2) (Fintype.card (Fin m) * 1) :=
      FacRank.one.kron FacRank.ones
    have hI2 : FacRank (Matrix.of fun (x y : Fin m × Fin m) =>
        (Matrix.of fun _ _ => 1 : Matrix (Fin m) (Fin m) ℤ) x.1 y.1 *
          (1 : Matrix (Fin m) (Fin m) ℤ) x.2 y.2) (1 * Fintype.card (Fin m)) :=
      FacRank.ones.kron FacRank.one
    refine (hbig.sub ((hI1.smul (D j)).add (hI2.smul (D j)))).mono (le_of_eq ?_)
    simp only [Finset.card_univ, Fintype.card_fin]
    ring
  obtain ⟨e⟩ : Nonempty (Fin n ↪ Fin m × Fin m) := by
    refine Function.Embedding.nonempty_of_card_le ?_
    simpa using (Nat.lt_succ_sqrt n).le
  refine ⟨fun x y => c' (e x) (e y), fun x y => ?_, fun j => ?_⟩
  · simp only [c', ho (e x).1, ho (e x).2]
  · rw [coord_submatrix]
    exact (hrank j).submatrix _ _

end BukhPrimitiveRelations
