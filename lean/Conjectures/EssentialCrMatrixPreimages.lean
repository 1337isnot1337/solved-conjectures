import Conjectures.EssentialCrMatrixPreimages.Necessity
import Conjectures.EssentialCrMatrixPreimages.Positive
import Mathlib.Tactic.FinCases

/-!
# Matrices preserving essential combinatorial richness

For a rational matrix `A` with at least one row, the preimages under `A` of all essential CR sets
are CR exactly when they are all essential CR, and exactly when `A z = 1` has a rational solution
and, over the positive integers, `A` is also image partition regular. Over the integers the
preimages of all CR sets are CR exactly when `A z = 1` has an integral solution. For the forms `x`,
`y`, `x + y` this answers Question 1.9 of Debnath (arXiv:2402.14732v2) in the negative, both for CR
targets and for essential CR targets.

The definitions are in `EssentialCrMatrixPreimages.Defs`. No published theorem is assumed: the
partition regularity of CR sets and J-sets, and the theorem of Hindman and Strauss that image
partition regular matrices pull C-sets back to C-sets, are proved here.
-/

open Filter Matrix

namespace EssentialCrMatrixPreimages

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

omit [Fintype ι] in
/-- If the preimages of all essential CR sets of positive integers are CR, then the matrix is image
partition regular. -/
theorem imagePartitionRegular_of_isCR {A : Matrix ι κ ℚ}
    (h : ∀ C, IsEssentialCR C → IsCR (solPNat A C)) : ImagePartitionRegular A := by
  intro r χ
  obtain ⟨p, hp, -, hCR⟩ := (regular_isCR (G := ℕ+)).exists_idempotent ⊤
    (fun V hV => by rw [mem_top.1 hV]; exact isCR_univ)
    (fun V hV => by rw [mem_top.1 hV]; simp)
  obtain ⟨a, ha⟩ := Ultrafilter.eventually_exists_iff.1
    (Eventually.of_forall (f := (p : Filter ℕ+)) (p := fun n => ∃ a, χ n = a) fun n => ⟨_, rfl⟩)
  exact ⟨a, (h _ ⟨p, hp, ha, hCR⟩).nonempty⟩

/-- **The criterion over the positive integers.** -/
theorem tfae_pnat [Nonempty ι] (A : Matrix ι κ ℚ) : List.TFAE
    [∀ C : Set ℕ+, IsEssentialCR C → IsCR (solPNat A C),
     ∀ C : Set ℕ+, IsEssentialCR C → IsEssentialCR (solPNat A C),
     (∃ z : κ → ℚ, A *ᵥ z = 1) ∧ ImagePartitionRegular A] := by
  tfae_have 1 → 3 := fun h => by
    refine ⟨?_, imagePartitionRegular_of_isCR h⟩
    by_contra hz
    obtain ⟨C, hC, h1⟩ := exists_failure_pnat hz
    obtain ⟨R, -, h2⟩ := h C hC 2 (by norm_num)
    exact h1 R (solPNat_eq A C ▸ h2)
  tfae_have 3 → 2 := by
    rintro ⟨⟨z, hz⟩, hA⟩ C ⟨p, hp, hC, hCR⟩
    rw [solPNat_eq]
    exact essential_sol A regular_isCR hp (fun P hP => isCR_sol_pnat hA hz hp hCR hP) hC
  tfae_have 2 → 1 := fun h C hC => (h C hC).mem
  tfae_finish

/-- **The criterion over the integers for essential CR targets.** -/
theorem tfae_int [Nonempty ι] (A : Matrix ι κ ℚ) : List.TFAE
    [∀ C : Set ℤ, IsEssentialCR C → IsCR (solInt A C),
     ∀ C : Set ℤ, IsEssentialCR C → IsEssentialCR (solInt A C),
     ∃ z : κ → ℚ, A *ᵥ z = 1] := by
  tfae_have 1 → 3 := fun h => by
    by_contra hz
    obtain ⟨C, hC, h1⟩ := exists_failure_int hz
    obtain ⟨R, -, h2⟩ := h C hC 2 (by norm_num)
    exact h1 R h2
  tfae_have 3 → 2 := by
    rintro ⟨z, hz⟩ C ⟨p, hp, hC, hCR⟩
    exact essential_sol A regular_isCR hp (fun P hP => isCR_sol_int hz hp hCR hP) hC
  tfae_have 2 → 1 := fun h C hC => (h C hC).mem
  tfae_finish

/-- **The integral criterion for all CR targets over the integers.** -/
theorem isCR_solInt_iff [Nonempty ι] (A : Matrix ι κ ℚ) :
    (∀ C : Set ℤ, IsCR C → IsCR (solInt A C)) ↔
      ∃ z : κ → ℤ, (A *ᵥ fun j => (z j : ℚ)) = 1 := by
  constructor
  · intro h
    by_contra hz
    obtain ⟨d, hd, h1⟩ := exists_empty_preimage (A := A) fun ⟨z, h2⟩ => hz ⟨z, funext h2⟩
    have h2 := (h _ (isCR_residue (S := ℤ) hd)).nonempty
    exact h2.ne_empty h1
  · rintro ⟨z, hz⟩ C hC
    exact isCR_sol_of_integral (fun i => congrFun hz i) hC

/-- Without a rational solution of `A z = 1`, for some essential CR set of positive integers no
number of rows is enough for all arrays with two columns. -/
theorem exists_two_column_failure_pnat {A : Matrix ι κ ℚ} (h : ¬ ∃ z : κ → ℚ, A *ᵥ z = 1) :
    ∃ C : Set ℕ+, IsEssentialCR C ∧ ∀ R, ¬ RowBound (solPNat A C) 2 R := by
  obtain ⟨C, hC, h1⟩ := exists_failure_pnat h
  exact ⟨C, hC, solPNat_eq A C ▸ h1⟩

/-- The two-column failure over the integers. -/
theorem exists_two_column_failure_int {A : Matrix ι κ ℚ} (h : ¬ ∃ z : κ → ℚ, A *ᵥ z = 1) :
    ∃ C : Set ℤ, IsEssentialCR C ∧ ∀ R, ¬ RowBound (solInt A C) 2 R := exists_failure_int h

/-- **Hindman and Strauss.** Image partition regular matrices pull C-sets of positive integers back
to C-sets. -/
theorem isCSet_solPNat {A : Matrix ι κ ℚ} (hA : ImagePartitionRegular A) {C : Set ℕ+}
    (hC : IsCSet C) : IsCSet (solPNat A C) := by
  obtain ⟨p, hp, hC, hJ⟩ := hC
  rw [solPNat_eq]
  exact essential_sol A regular_isJSet hp (fun P hP => hA.isJSet_sol hp hJ hP) hC

/-! ### The forms `x`, `y`, `x + y` -/

theorem mem_solPNat_schur {C : Set ℕ+} {x : Fin 2 → ℕ+} :
    x ∈ solPNat schur C ↔ x 0 ∈ C ∧ x 1 ∈ C ∧ x 0 + x 1 ∈ C := by
  have key : ∀ (y : ℕ+) (q : ℚ), q = ((y : ℕ) : ℚ) →
      ((∃ c ∈ C, q = ((c : ℕ) : ℚ)) ↔ y ∈ C) := by
    rintro y _ rfl
    refine ⟨fun ⟨c, hc, h⟩ => ?_, fun h => ⟨y, h, rfl⟩⟩
    rwa [PNat.coe_injective (Nat.cast_injective h : (y : ℕ) = c)]
  simp only [solPNat, Set.mem_ofPred_eq, Fin.forall_fin_succ, IsEmpty.forall_iff, and_true]
  rw [key (x 0), key (x 1), key (x 0 + x 1)]
  all_goals simp [schur, mulVec, dotProduct, Fin.sum_univ_two]

/-- Schur's theorem: the matrix of the forms `x`, `y`, `x + y` is image partition regular. -/
theorem imagePartitionRegular_schur : ImagePartitionRegular schur := by
  intro r χ
  obtain ⟨p, hp, -, -⟩ := (regular_isCR (G := ℕ+)).exists_idempotent ⊤
    (fun V hV => by rw [mem_top.1 hV]; exact isCR_univ)
    (fun V hV => by rw [mem_top.1 hV]; simp)
  obtain ⟨a, ha⟩ := Ultrafilter.eventually_exists_iff.1
    (Eventually.of_forall (f := (p : Filter ℕ+)) (p := fun n => ∃ a, χ n = a) fun n => ⟨_, rfl⟩)
  obtain ⟨x, hx, hx'⟩ := (p : Filter ℕ+).nonempty_of_mem (star_mem hp ha)
  obtain ⟨y, hy, hy'⟩ := (p : Filter ℕ+).nonempty_of_mem (inter_mem ha hx')
  exact ⟨a, ![x, y], mem_solPNat_schur.2 ⟨hx, hy, hy'⟩⟩

theorem schur_no_solution : ¬ ∃ z : Fin 2 → ℚ, schur *ᵥ z = 1 := by
  rintro ⟨z, hz⟩
  have h0 := congrFun hz 0
  have h1 := congrFun hz 1
  have h2 := congrFun hz 2
  simp [schur, mulVec, dotProduct, Fin.sum_univ_two] at h0 h1 h2
  rw [h0, h1] at h2
  norm_num at h2

/-- **The counterexample with an essential CR target.** For some essential CR set `C` of positive
integers, the pairs `(x, y)` with `x`, `y`, `x + y` in `C` form a C-set, but no number of rows is
enough for all arrays of pairs with two columns. -/
theorem schur_counterexample : ∃ C : Set ℕ+, IsEssentialCR C ∧ IsCSet (solPNat schur C) ∧
    (∀ R, ¬ RowBound (solPNat schur C) 2 R) ∧ ¬ IsCR (solPNat schur C) := by
  obtain ⟨C, hC, h⟩ := exists_two_column_failure_pnat schur_no_solution
  refine ⟨C, hC, isCSet_solPNat imagePartitionRegular_schur hC.isCSet, h, fun h1 => ?_⟩
  obtain ⟨R, -, h2⟩ := h1 2 (by norm_num)
  exact h R h2

/-- The odd positive integers are CR. -/
theorem isCR_odd : IsCR {n : ℕ+ | Odd (n : ℕ)} := by
  refine (isCR_residue (S := ℕ+) (d := 2) (by norm_num)).mono fun n hn => ?_
  change ((2 : ℕ) : ℤ) ∣ ((n : ℕ) : ℤ) - 1 at hn
  rw [Set.mem_ofPred_eq, Nat.odd_iff]
  omega

/-- **The counterexample with a CR target.** The odd numbers are CR, but contain no `x`, `y`,
`x + y`. -/
theorem solPNat_schur_odd : solPNat schur {n : ℕ+ | Odd (n : ℕ)} = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 fun x hx => ?_
  obtain ⟨h0, h1, h2⟩ := mem_solPNat_schur.1 hx
  simp only [Set.mem_ofPred_eq, PNat.add_coe, Nat.odd_iff] at h0 h1 h2
  omega

/-! ### The square matrix with an unused third variable -/

/-- The forms `x`, `y`, `x + y` on three variables. -/
def schur₃ : Matrix (Fin 3) (Fin 3) ℚ := !![1, 0, 0; 0, 1, 0; 1, 1, 0]

theorem mem_solPNat_schur₃ {C : Set ℕ+} {x : Fin 3 → ℕ+} :
    x ∈ solPNat schur₃ C ↔ ![x 0, x 1] ∈ solPNat schur C := by
  refine forall_congr' fun i => ?_
  have : (schur₃ *ᵥ fun j => ((x j : ℕ) : ℚ)) i =
      (schur *ᵥ fun j => ((![x 0, x 1] j : ℕ) : ℚ)) i := by
    fin_cases i <;> simp [schur, schur₃, mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three]
  rw [this]

theorem imagePartitionRegular_schur₃ : ImagePartitionRegular schur₃ := fun r χ => by
  obtain ⟨a, x, hx⟩ := imagePartitionRegular_schur r χ
  refine ⟨a, ![x 0, x 1, 1], mem_solPNat_schur₃.2 ?_⟩
  rw [mem_solPNat_schur] at hx ⊢
  simpa using hx

theorem not_isCR_schur₃ {C : Set ℕ+} (h : ¬ IsCR (solPNat schur C)) :
    ¬ IsCR (solPNat schur₃ C) := by
  refine fun h1 => h ((isCR_image (f := fun x : Fin 3 → ℕ+ => ![x 0, x 1]) ?_ ?_ h1).mono ?_)
  · intro a b
    ext i
    fin_cases i <;> rfl
  · intro y
    refine ⟨![y 0, y 1, 1], ?_⟩
    ext i
    fin_cases i <;> rfl
  · rintro _ ⟨x, hx, rfl⟩
    exact mem_solPNat_schur₃.1 hx

/-- **The answer to Question 1.9 of Debnath**, for square matrices: there is an image partition
regular `3 × 3` matrix that pulls neither all CR sets nor all essential CR sets of positive
integers back to CR sets. -/
theorem debnath_question : ∃ A : Matrix (Fin 3) (Fin 3) ℚ, ImagePartitionRegular A ∧
    (∃ C : Set ℕ+, IsCR C ∧ solPNat A C = ∅ ∧ ¬ IsCR (solPNat A C)) ∧
    ∃ C : Set ℕ+, IsEssentialCR C ∧ ¬ IsCR (solPNat A C) := by
  refine ⟨schur₃, imagePartitionRegular_schur₃, ⟨_, isCR_odd, ?_, not_isCR_schur₃ ?_⟩, ?_⟩
  · refine Set.eq_empty_iff_forall_notMem.2 fun x hx => ?_
    have h1 := mem_solPNat_schur₃.1 hx
    rw [solPNat_schur_odd] at h1
    exact h1
  · rw [solPNat_schur_odd]
    exact SplittingRichSets.not_isCR_empty
  · obtain ⟨C, hC, -, -, h⟩ := schur_counterexample
    exact ⟨C, hC, not_isCR_schur₃ h⟩

/-! ### Doubling -/

/-- The matrix of the single form `2 x`. -/
def double : Matrix (Fin 1) (Fin 1) ℚ := !![2]

/-- Doubling pulls essential CR sets back to essential CR sets in both domains, but the preimage of
the CR set of odd integers is empty. -/
theorem double_example :
    (∀ C : Set ℕ+, IsEssentialCR C → IsEssentialCR (solPNat double C)) ∧
    (∀ C : Set ℤ, IsEssentialCR C → IsEssentialCR (solInt double C)) ∧
    IsCR {n : ℤ | Odd n} ∧ solInt double {n : ℤ | Odd n} = ∅ := by
  have hz : double *ᵥ (fun _ => (1 / 2 : ℚ)) = 1 := by
    ext i
    fin_cases i
    simp [double, mulVec, dotProduct]
  have hA : ImagePartitionRegular double := fun r χ =>
    ⟨χ 2, fun _ => 1, fun i => ⟨2, rfl, by
      fin_cases i
      simp [double, mulVec, dotProduct]⟩⟩
  have h1 : (∃ z : Fin 1 → ℚ, double *ᵥ z = 1) ∧ ImagePartitionRegular double := ⟨⟨_, hz⟩, hA⟩
  refine ⟨((tfae_pnat double).out 2 3).2 h1, ((tfae_int double).out 2 3).2 h1.1,
    (isCR_residue (S := ℤ) (d := 2) (by norm_num)).mono fun n hn => ?_, ?_⟩
  · change ((2 : ℕ) : ℤ) ∣ n - 1 at hn
    rw [Set.mem_ofPred_eq, Int.odd_iff]
    omega
  · refine Set.eq_empty_iff_forall_notMem.2 fun x hx => ?_
    obtain ⟨c, hc, h⟩ := hx 0
    simp only [double, mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Matrix.cons_val_fin_one, Matrix.of_apply] at h
    have h1 : 2 * x 0 = c := by exact_mod_cast h
    rw [Set.mem_ofPred_eq, Int.odd_iff] at hc
    omega

/-- Doubling misses the odd positive integers, although these are CR by `isCR_odd`. -/
theorem solPNat_double_odd : solPNat double {n : ℕ+ | Odd (n : ℕ)} = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 fun x hx => ?_
  obtain ⟨c, hc, h⟩ := hx 0
  simp only [double, mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, Matrix.cons_val_fin_one, Matrix.of_apply] at h
  have h1 : 2 * (x 0 : ℕ) = c := by exact_mod_cast h
  rw [Set.mem_ofPred_eq, Nat.odd_iff] at hc
  omega

end EssentialCrMatrixPreimages
