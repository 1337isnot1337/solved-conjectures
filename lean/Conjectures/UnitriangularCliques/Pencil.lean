import Conjectures.UnitriangularCliques.Long
import Conjectures.UnitriangularCliques.SmallCount
import Mathlib.LinearAlgebra.Matrix.Polynomial
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Pencils, polynomials in a nilpotent matrix, and a packing bound

Three tools for the matrices of smaller index: the rank drops for few members of a pencil `A + sB`,
a nilpotent matrix is a polynomial in any of its combinations of powers with nonzero linear
coefficient, and disjoint families bound the size of a noncommuting set.
-/

namespace UnitriangularCliques

open Finset Matrix

variable {F : Type*} [Field F]

/-! ### Rank in a pencil -/

theorem exists_rank_factor {n ρ : ℕ} (A : Matrix (Fin n) (Fin n) F) (hρ : A.rank = ρ) :
    ∃ (P : Matrix (Fin ρ) (Fin n) F) (Q : Matrix (Fin n) (Fin ρ) F), P * A * Q = 1 := by
  rw [Matrix.rank] at hρ
  obtain ⟨b⟩ : Nonempty (Module.Basis (Fin ρ) F (LinearMap.range A.mulVecLin)) :=
    ⟨Module.finBasisOfFinrankEq F _ hρ⟩
  have hb : ∀ i, ∃ x, A *ᵥ x = b i := fun i => (b i).2
  choose x hx using hb
  have hli : LinearIndependent F fun i => (b i : Fin n → F) :=
    b.linearIndependent.map' _ (Submodule.ker_subtype _)
  let ι : (Fin ρ → F) →ₗ[F] (Fin n → F) := Fintype.linearCombination F fun i => (b i : Fin n → F)
  have hι : LinearMap.ker ι = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro v hv
    exact funext (Fintype.linearIndependent_iff.1 hli v hv)
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective ι hι
  have hιi : ∀ i, ι (Pi.single i 1) = b i := by
    intro i
    simp [ι, Fintype.linearCombination_apply, Pi.single_apply]
  refine ⟨LinearMap.toMatrix' g, Matrix.of fun i j => x j i, ?_⟩
  ext i j
  have h1 : (LinearMap.toMatrix' g * A * Matrix.of fun i j => x j i) *ᵥ Pi.single j 1 =
      Pi.single j 1 := by
    have h2 : (Matrix.of fun i j => x j i : Matrix (Fin n) (Fin ρ) F) *ᵥ Pi.single j 1 =
        x j := by
      rw [mulVec_single_one]; rfl
    rw [← mulVec_mulVec, ← mulVec_mulVec, h2, LinearMap.toMatrix'_mulVec, hx, ← hιi,
      ← LinearMap.comp_apply, hg]
    rfl
  have h2 := congrFun h1 i
  rw [mulVec_single_one] at h2
  rw [Matrix.one_apply, ← Pi.single_apply]
  exact h2

/-- The rank of `A + sB` is below the rank of `A` for at most `n` values of `s`. -/
theorem card_rank_lt_le [Fintype F] [DecidableEq F] {n : ℕ} (A B : Matrix (Fin n) (Fin n) F) :
    (univ.filter fun s : F => (A + s • B).rank < A.rank).card ≤ n := by
  obtain ⟨P, Q, hPQ⟩ := exists_rank_factor A rfl
  let p : Polynomial F := ((Polynomial.X : Polynomial F) • (P * B * Q).map Polynomial.C +
    (1 : Matrix (Fin A.rank) (Fin A.rank) F).map Polynomial.C).det
  have hp : ∀ s, p.eval s = (P * (A + s • B) * Q).det := by
    intro s
    rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1
    rw [Matrix.mul_add, Matrix.add_mul, hPQ, Matrix.mul_smul, Matrix.smul_mul]
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_X, Polynomial.eval_C]
    ring
  have hp0 : p ≠ 0 := by
    intro h
    have := hp 0
    rw [h, zero_smul, add_zero, hPQ, Matrix.det_one] at this
    simp at this
  have hdeg : p.natDegree ≤ n := by
    refine (Polynomial.natDegree_det_X_add_C_le _ _).trans ?_
    rw [Fintype.card_fin]
    exact Matrix.rank_le_width A
  have hsub : (univ.filter fun s : F => (A + s • B).rank < A.rank) ⊆ p.roots.toFinset := by
    intro s hs
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp0, Polynomial.IsRoot, hp]
    by_contra hne
    have h1 := Matrix.rank_of_det_ne_zero hne
    rw [Fintype.card_fin] at h1
    have h2 := (Matrix.rank_mul_le_left (P * (A + s • B)) Q).trans
      (Matrix.rank_mul_le_right P (A + s • B))
    have h3 := (mem_filter.1 hs).2
    omega
  exact (card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans
    ((Polynomial.card_roots' p).trans hdeg))

theorem ncard_rank_ge [Fintype F] {n : ℕ} (A B : Matrix (Fin n) (Fin n) F) :
    Fintype.card F - n ≤ {s : F | A.rank ≤ (A + s • B).rank}.ncard := by
  classical
  have h1 := card_rank_lt_le A B
  have h2 := card_filter_add_card_filter_not (s := (univ : Finset F))
    (fun s : F => (A + s • B).rank < A.rank)
  have h3 : {s : F | A.rank ≤ (A + s • B).rank} =
      ((univ.filter fun s : F => ¬ (A + s • B).rank < A.rank : Finset F) : Set F) := by
    ext s; simp
  rw [h3, Set.ncard_coe_finset]
  rw [card_univ] at h2
  omega

/-! ### Polynomials in a nilpotent matrix -/

/-- A nilpotent element commutes with everything which commutes with a combination of its powers
with nonzero linear coefficient. -/
theorem commute_of_powSum {R : Type*} [Ring R] [Algebra F R] {r d : ℕ} {X Z : R}
    (hX : X ^ d = 0) {c : Fin (r + 1) → F} (hc : c 0 ≠ 0) (h : Commute (powSum X c) Z) :
    Commute X Z := by
  let g : Polynomial F := ∑ j : Fin r, Polynomial.C (c j.succ) * Polynomial.X ^ j.1
  let f : Polynomial F := Polynomial.X * (Polynomial.C (c 0) + Polynomial.X * g)
  have hf : powSum X c = Polynomial.aeval X f := by
    simp only [f, g, map_mul, map_add, map_sum, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
      powSum, Fin.sum_univ_succ, Fin.val_zero, zero_add, pow_one, mul_add, mul_sum]
    congr 1
    · rw [← Algebra.commutes, ← Algebra.smul_def]
    · refine sum_congr rfl fun j _ => ?_
      rw [← Algebra.smul_def, mul_smul_comm, mul_smul_comm, ← pow_succ', ← pow_succ', Fin.val_succ]
  have key : ∀ i k, d ≤ i + k → 0 < i → Commute (X ^ i) Z := by
    intro i k
    induction k generalizing i with
    | zero =>
      intro hi _
      obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le hi
      rw [add_zero] at hs
      rw [hs, pow_add, hX, zero_mul]
      exact Commute.zero_left Z
    | succ k ih =>
      intro hi hi0
      obtain ⟨h', hh'⟩ : Polynomial.X ∣ (Polynomial.C (c 0) + Polynomial.X * g) ^ i -
          Polynomial.C (c 0) ^ i := by
        refine dvd_trans ?_ (sub_dvd_pow_sub_pow _ _ i)
        rw [add_sub_cancel_left]
        exact dvd_mul_right _ _
      have h1 : f ^ i = Polynomial.C (c 0 ^ i) * Polynomial.X ^ i +
          Polynomial.X ^ (i + 1) * h' := by
        rw [Polynomial.C_pow]
        simp only [f, mul_pow]
        rw [sub_eq_iff_eq_add.1 hh']
        ring
      have h2 : Commute (Polynomial.aeval X (Polynomial.X ^ (i + 1) * h')) Z := by
        rw [map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_eq_sum_range, mul_sum]
        refine Commute.sum_left _ _ _ fun j _ => ?_
        rw [mul_smul_comm, ← pow_add]
        exact (ih (i + 1 + j) (by omega) (by omega)).smul_left _
      have h3 : c 0 ^ i • X ^ i = powSum X c ^ i -
          Polynomial.aeval X (Polynomial.X ^ (i + 1) * h') := by
        rw [hf, ← map_pow, h1, map_add, add_sub_cancel_right, map_mul, Polynomial.aeval_C,
          Algebra.smul_def, map_pow (Polynomial.aeval X) Polynomial.X, Polynomial.aeval_X]
      have h4 : Commute (c 0 ^ i • X ^ i) Z := by
        rw [h3]; exact (h.pow_left i).sub_left h2
      have h5 := h4.smul_left (c 0 ^ i)⁻¹
      rwa [smul_smul, inv_mul_cancel₀ (pow_ne_zero _ hc), one_smul] at h5
  simpa using key 1 d (by omega) one_pos

/-- A combination of powers with nonzero linear coefficient is the matrix times an invertible
one. -/
theorem powSum_eq_mul_unit {n r : ℕ} {X : Matrix (Fin n) (Fin n) F} (hX : StrictUpper X)
    {c : Fin (r + 1) → F} (hc : c 0 ≠ 0) :
    ∃ U : Matrix (Fin n) (Fin n) F, IsUnit U ∧ powSum X c = X * U := by
  let G : Matrix (Fin n) (Fin n) F := ∑ t : Fin r, c t.succ • X ^ (t.1 + 1)
  have hG : StrictUpper G := StrictUpper.sum _ _ fun _ _ => (hX.pow (Nat.succ_ne_zero _)).smul _
  have h1 : IsUnit (1 + (c 0)⁻¹ • G) :=
    IsNilpotent.isUnit_one_add ⟨n, pow_eq_zero_of_le (hG.smul _) le_rfl⟩
  refine ⟨c 0 • (1 + (c 0)⁻¹ • G), ?_, ?_⟩
  · have h2 : IsUnit (algebraMap F (Matrix (Fin n) (Fin n) F) (c 0)) := (isUnit_iff_ne_zero.2 hc).map _
    rw [Algebra.smul_def]
    exact h2.mul h1
  · rw [powSum, Fin.sum_univ_succ, smul_add, smul_smul, mul_inv_cancel₀ hc, one_smul, mul_add,
      mul_smul_comm, mul_one]
    congr 1
    · simp
    · rw [mul_sum]
      refine sum_congr rfl fun t _ => ?_
      rw [mul_smul_comm, ← pow_succ', Fin.val_succ]

theorem rank_powSum {n r : ℕ} {X : Matrix (Fin n) (Fin n) F} (hX : StrictUpper X)
    {c : Fin (r + 1) → F} (hc : c 0 ≠ 0) : (powSum X c).rank = X.rank := by
  obtain ⟨U, hU, h⟩ := powSum_eq_mul_unit hX hc
  rw [h, rank_mul_eq_left_of_isUnit_det]
  exact (Matrix.isUnit_iff_isUnit_det _).1 hU

/-! ### Packing -/

/-- Lower bound for the number of pairs with many second coordinates. -/
theorem le_ncard_fibre {α β : Type*} [Finite α] [Finite β] (A : Set α) (B : α → Set β) (b : ℕ)
    (h : ∀ a ∈ A, b ≤ (B a).ncard) :
    A.ncard * b ≤ {p : α × β | p.1 ∈ A ∧ p.2 ∈ B p.1}.ncard := by
  classical
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  let A' : Finset α := univ.filter (· ∈ A)
  let B' : α → Finset β := fun a => univ.filter (· ∈ B a)
  have hA : A = (A' : Set _) := by ext p; simp [A']
  have hB : ∀ a, B a = (B' a : Set _) := by intro a; ext p; simp [B']
  have hT : {p : α × β | p.1 ∈ A ∧ p.2 ∈ B p.1} =
      ((A'.sigma B').map (Equiv.sigmaEquivProd α β).toEmbedding : Finset _) := by
    ext ⟨a, c⟩
    simp only [coe_map, Set.mem_image, mem_coe, mem_sigma]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨a, c⟩, ⟨by simpa [A'] using h1, by simpa [B'] using h2⟩, rfl⟩
    · rintro ⟨⟨a', c'⟩, ⟨h1, h2⟩, e⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      exact ⟨by simpa [A'] using h1, by simpa [B'] using h2⟩
  rw [hT, Set.ncard_coe_finset, card_map, card_sigma]
  conv_lhs => rw [hA, Set.ncard_coe_finset]
  rw [← smul_eq_mul]
  refine card_nsmul_le_sum _ _ _ fun a ha => ?_
  rw [← Set.ncard_coe_finset, ← hB]
  exact h a (by simpa [A'] using ha)

/-- If the families attached to noncommuting elements are disjoint, a noncommuting set is small. -/
theorem card_mul_le_of_families {G : Type*} [Mul G] [Finite G] (I : Finset G)
    (hI : Noncomm (I : Set G)) (S : G → Set G) (T : Set G) (s : ℕ) (hT : ∀ X ∈ I, S X ⊆ T)
    (hs : ∀ X ∈ I, s ≤ (S X).ncard)
    (h : ∀ X ∈ I, ∀ X' ∈ I, ∀ Y, Y ∈ S X → Y ∈ S X' → Commute X X') :
    I.card * s ≤ T.ncard := by
  classical
  have := Fintype.ofFinite G
  let S' : G → Finset G := fun X => univ.filter (· ∈ S X)
  have hS : ∀ X, S X = (S' X : Set G) := by intro X; ext Y; simp [S']
  have hd : (I : Set G).PairwiseDisjoint S' := by
    intro X hX X' hX' hne
    rw [Function.onFun, disjoint_left]
    intro Y hY hY'
    exact hI hX hX' hne (h X hX X' hX' Y (by simpa [S'] using hY) (by simpa [S'] using hY'))
  calc I.card * s ≤ ∑ X ∈ I, (S' X).card := by
        rw [← smul_eq_mul]
        refine card_nsmul_le_sum _ _ _ fun X hX => ?_
        rw [← Set.ncard_coe_finset, ← hS]
        exact hs X hX
    _ = (I.biUnion S').card := (card_biUnion hd).symm
    _ ≤ T.ncard := by
        rw [← Set.ncard_coe_finset]
        refine Set.ncard_le_ncard ?_ (Set.toFinite _)
        intro Y hY
        obtain ⟨X, hX, hY⟩ := mem_biUnion.1 (mem_coe.1 hY)
        exact hT X hX (by simpa [S'] using hY)

end UnitriangularCliques
