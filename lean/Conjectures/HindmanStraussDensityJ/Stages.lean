import Conjectures.EssentialCrMatrixPreimages.Layers
import Conjectures.HindmanStraussDensityJ.Recurrence

/-!
# The layers of a matrix, one after the other

This file has the step of the induction in Lemma 4 of the written proof. The rows of an image
partition regular matrix have ranks, and for each rank some nonnegative input gives one on the rows
of this rank and zero on the rows of larger rank. An input that is good for all larger ranks is
corrected by a multiple of this vector.
-/

open Finset
open scoped Classical

namespace HindmanStraussDensityJ

open EssentialCrMatrixPreimages (im im_apply im_of_cast exists_denominator)

/-! ### Means on tuples of vectors -/

/-- The mean is concentrated on tuples of vectors with large entries. -/
def Far₂ {σ κ : Type} (M : Mean (σ → κ → ℤ)) : Prop := ∀ K : ℤ, M.mass {X | ∀ s j, K < X s j} = 1

/-- There is an invariant mean concentrated on vectors with large entries. -/
theorem exists_far (κ : Type) [Fintype κ] : ∃ M : Mean (κ → ℤ), M.Inv ∧ Far M :=
  let b : Boxes κ := ⟨fun _ _ => 0, fun L _ => L + 1, fun _ _ => le_rfl⟩
  ⟨b.mean, b.inv_mean, b.far_mean fun _ _ => le_rfl⟩

theorem exists_far₂ (σ κ : Type) [Fintype σ] [Fintype κ] :
    ∃ M : Mean (σ → κ → ℤ), M.Inv ∧ Far₂ M := by
  obtain ⟨M, h1, h2⟩ := exists_far (σ × κ)
  refine ⟨M.map fun x s j => x (s, j), h1.map (fun _ _ => rfl) fun x =>
    ⟨fun p => x p.1 p.2, rfl⟩, fun K => ?_⟩
  rw [← h2 K]
  exact congrArg M.mass (Set.ext fun x => ⟨fun h p => h p.1 p.2, fun h s j => h (s, j)⟩)

/-- The kernel of a homomorphism to a finite group has positive mass. -/
theorem Mean.Inv.ker_pos {G F : Type*} [AddCommGroup G] [AddCommGroup F] [Fintype F] {M : Mean G}
    (hM : M.Inv) (φ : G →+ F) : 0 < M.mass {x | φ x = 0} := by
  by_contra! hcon
  have h1 : ∀ r : F, M.mass {x | φ x = r} ≤ 0 := fun r => by
    by_cases hr : ∃ x₀, φ x₀ = r
    · obtain ⟨x₀, rfl⟩ := hr
      rw [← hM.mass x₀]
      refine le_trans (M.mass_mono fun x hx => ?_) hcon
      have hx : φ (x + x₀) = φ x₀ := hx
      rwa [map_add, add_eq_right] at hx
    · refine le_trans (M.mass_mono (B := ∅) fun x hx => (hr ⟨x, hx⟩).elim) M.mass_empty.le
  have h2 := M.mass_biUnion_le univ fun r : F => {x | φ x = r}
  have h3 : (⋃ r ∈ (univ : Finset F), {x | φ x = r}) = Set.univ :=
    Set.eq_univ_of_forall fun x => Set.mem_iUnion₂.2 ⟨φ x, mem_univ _, rfl⟩
  rw [h3, M.mass_univ] at h2
  linarith [sum_nonpos fun r (_ : r ∈ univ) => h1 r]

/-- If finitely many sets cover a set of positive mass, one of them has positive mass. -/
theorem Mean.exists_pos {X ι : Type*} (M : Mean X) (s : Finset ι) {A : Set X} {B : ι → Set X}
    (hA : 0 < M.mass A) (h : A ⊆ ⋃ i ∈ s, B i) : ∃ i ∈ s, 0 < M.mass (B i) := by
  by_contra! hcon
  linarith [sum_nonpos hcon, M.mass_mono h, M.mass_biUnion_le s B]

/-! ### One stage -/

variable {ι κ : Type} [Fintype κ]

/-- The input vectors divisible by `N` for which the outputs of rank at least `l` belong to `D`. -/
def stage (A : Matrix ι κ ℚ) (ρ : ι → ℕ) (D : Set ℤ) (N l : ℕ) : Set (κ → ℤ) :=
  {x | (∀ j, (N : ℤ) ∣ x j) ∧ ∀ i, l ≤ ρ i → ∃ y ∈ D, im A x i = (y : ℚ)}

/-- The data that are used to go from rank `l + 1` to rank `l`, with a modulus `N` for the new
inputs: `K` is a multiple of `N`, the vector `k` is `K` times the vector for rank `l`, and `B` is
`d` times the matrix. -/
structure Step (A : Matrix ι κ ℚ) (ρ : ι → ℕ) (l N : ℕ) where
  /-- The scale of the correction. -/
  K : ℕ
  /-- A common denominator of the matrix. -/
  d : ℕ
  /-- The correction. -/
  k : κ → ℤ
  /-- The integral multiple of the matrix. -/
  B : ι → κ → ℤ
  K_pos : 0 < K
  d_pos : 0 < d
  dvd_K : N ∣ K
  dvd_k : ∀ j, (N : ℤ) ∣ k j
  k_nonneg : ∀ j, 0 ≤ k j
  hB : ∀ i j, (d : ℚ) * A i j = B i j
  out : ∀ i, ρ i = l → im A k i = K
  out_zero : ∀ i, l < ρ i → im A k i = 0

theorem exists_step [Finite ι] {A : Matrix ι κ ℚ} {ρ : ι → ℕ} {g : ℕ → κ → ℚ} (hg : ∀ l j, 0 ≤ g l j)
    (hAg : ∀ l i, (ρ i = l → (A.mulVec (g l)) i = 1) ∧ (l < ρ i → (A.mulVec (g l)) i = 0))
    (l : ℕ) {N : ℕ} (hN : 0 < N) : Nonempty (Step A ρ l N) := by
  obtain ⟨c, hc, h1⟩ := exists_denominator (g l)
  obtain ⟨d, hd, h2⟩ := exists_denominator fun q : ι × κ => A q.1 q.2
  choose m hm using h1
  choose B hB using h2
  have hk : ∀ j, ((N * m j : ℤ) : ℚ) = ((N * c : ℕ) : ℚ) * g l j := fun j => by
    push_cast
    rw [mul_assoc, hm]
  refine ⟨⟨N * c, d, fun j => N * m j, fun i j => B (i, j), Nat.mul_pos hN hc, hd,
    dvd_mul_right _ _, fun j => dvd_mul_right _ _, fun j => ?_, fun i j => hB (i, j),
    fun i hi => ?_, fun i hi => ?_⟩⟩
  · have : (0 : ℚ) ≤ ((N * m j : ℤ) : ℚ) := by rw [hk]; exact mul_nonneg (Nat.cast_nonneg _) (hg _ _)
    exact_mod_cast this
  · rw [im_of_cast A hk, (hAg l i).1 hi, mul_one]
  · rw [im_of_cast A hk, (hAg l i).2 hi, mul_zero]

namespace Step

variable {A : Matrix ι κ ℚ} {ρ : ι → ℕ} {l N : ℕ} (S : Step A ρ l N)

/-- The modulus for the inputs of the previous stage. -/
def N' : ℕ := S.d * S.K

theorem N'_pos : 0 < S.N' := Nat.mul_pos S.d_pos S.K_pos

/-- The homomorphism given by a row. -/
def row (σ : Type) (i : ι) : (σ → κ → ℤ) →+ (σ → ℤ) where
  toFun z s := ∑ j, S.B i j * z s j
  map_zero' := by ext; simp
  map_add' z w := by ext s; simp [mul_add, sum_add_distrib]

theorem im_mul (i : ι) (z : κ → ℤ) :
    im A (fun j => S.N' * z j) i = S.K * ((∑ j, S.B i j * z j : ℤ) : ℚ) := by
  rw [im_apply, Matrix.mulVec, dotProduct]
  push_cast
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← S.hB, N']
  push_cast
  ring

/-- Adding a multiple of the correction. -/
theorem mem_stage {D : Set ℤ} {a : ℤ} {z : κ → ℤ}
    (hz : (fun j => (S.N' : ℤ) * z j) ∈ stage A ρ D S.N' (l + 1))
    (ha : ∀ i, ρ i = l → S.K * (a + ∑ j, S.B i j * z j) ∈ D) :
    (fun j => a * S.k j + S.N' * z j) ∈ stage A ρ D N l := by
  have h1 : ∀ i, im A (fun j => a * S.k j + S.N' * z j) i =
      a * im A S.k i + im A (fun j => S.N' * z j) i := fun i => by
    have h2 : (fun j => a * S.k j + S.N' * z j) = a • S.k + fun j => (S.N' : ℤ) * z j := rfl
    rw [h2, map_add, map_zsmul, Pi.add_apply, Pi.smul_apply, zsmul_eq_mul]
  refine ⟨fun j => dvd_add ((S.dvd_k j).mul_left _) ((Dvd.dvd.mul_right ?_ _)), fun i hi => ?_⟩
  · exact Int.natCast_dvd_natCast.2 (S.dvd_K.mul_left _)
  · rcases hi.eq_or_lt with h | h
    · refine ⟨_, ha i h.symm, ?_⟩
      rw [h1, S.out i h.symm, S.im_mul]
      push_cast
      ring
    · obtain ⟨y, hy, h2⟩ := hz.2 i h
      exact ⟨y, hy, by rw [h1, S.out_zero i h, mul_zero, zero_add, h2]⟩

/-- The set of the quotients of the tuples of `subsums σ D` by `K`. -/
def V (σ : Type) (D : Set ℤ) : Set (σ → ℤ) := {a | (fun s => S.K * a s) ∈ subsums σ D}

/-- The tuples of vectors that are good for all larger ranks and for which the correction works with
mass at least `η`. -/
def good (σ : Type) (D : Set ℤ) (ν : Mean (σ → ℤ)) (η : ℝ) : Set (σ → κ → ℤ) :=
  {Z | Z ∈ subsums σ (stage A ρ D S.N' (l + 1)) ∧ ∃ z : σ → κ → ℤ, (Z = fun s j => S.N' * z s j) ∧
    η ≤ ν.mass {a | ∀ i : {i // ρ i = l}, a + S.row σ i z ∈ S.V σ D}}

/-- If the good tuples have positive mass, then the tuples for rank `l` have positive mass. -/
theorem exists_mean {σ : Type} {D : Set ℤ} {ν : Mean (σ → ℤ)} (h1 : ν.Inv)
    (h2 : Far ν) {η : ℝ} (hη : 0 < η) {M : Mean (σ → κ → ℤ)} (h3 : M.Inv) (h4 : Far₂ M)
    (h : 0 < M.mass (S.good σ D ν η)) : ∃ M' : Mean (σ → κ → ℤ), M'.Inv ∧ Far₂ M' ∧
      0 < M'.mass (subsums σ (stage A ρ D N l)) := by
  let φ : (σ → κ → ℤ) × (σ → ℤ) → σ → κ → ℤ := fun p s j => p.2 s * S.k j + p.1 s j
  refine ⟨(M.prod ν).map φ, (h3.prod h1).map (fun x y => ?_) fun X => ⟨(X, 0), ?_⟩, fun K => ?_, ?_⟩
  · funext s j; simp only [φ, Prod.fst_add, Prod.snd_add, Pi.add_apply]; ring
  · funext s j; simp [φ]
  · change (M.prod ν).mass (φ ⁻¹' {X | ∀ s j, K < X s j}) = 1
    refine M.mass_prod_eq_one ν (h4 K) fun Z hZ => ?_
    refine le_antisymm (ν.mass_le_one _) ?_
    rw [← h2 0]
    refine ν.mass_mono fun a ha s j => ?_
    have h5 : K < Z s j := hZ s j
    have h6 := mul_nonneg (ha s).le (S.k_nonneg j)
    change K < a s * S.k j + Z s j
    linarith
  · change 0 < (M.prod ν).mass (φ ⁻¹' subsums σ (stage A ρ D N l))
    refine lt_of_lt_of_le (mul_pos hη h) (M.mul_le_mass_prod ν ?_)
    rintro Z ⟨hZ, z, rfl, hz⟩
    refine hz.trans (ν.mass_mono fun a ha I hI => ?_)
    have h5 : ∑ s ∈ I, φ (fun s j => S.N' * z s j, a) s =
        fun j => (∑ s ∈ I, a s) * S.k j + S.N' * (∑ s ∈ I, z s) j := by
      funext j
      simp only [φ, Finset.sum_apply, sum_add_distrib, sum_mul, mul_sum]
    change ∑ s ∈ I, φ (fun s j => S.N' * z s j, a) s ∈ _
    rw [h5]
    refine S.mem_stage ?_ fun i hi => ?_
    · have h6 := hZ I hI
      convert h6 using 1
      funext j
      simp only [Finset.sum_apply, mul_sum]
    · have h6 : ∑ s ∈ I, S.K * (a s + ∑ j, S.B i j * z s j) ∈ D := ha ⟨i, hi⟩ I hI
      convert h6 using 1
      rw [← mul_sum, sum_add_distrib]
      congr 2
      simp only [Finset.sum_apply, mul_sum]
      exact sum_comm

end Step

end HindmanStraussDensityJ
