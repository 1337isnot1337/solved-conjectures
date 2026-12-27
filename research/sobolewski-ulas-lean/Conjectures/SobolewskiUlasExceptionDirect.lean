module

public import Conjectures.GaussLegendre.Main
public import Conjectures.SobolewskiUlasExceptionBlockAlign
public import Conjectures.SobolewskiUlasExceptionBlockError
public import Conjectures.SobolewskiUlasExceptionBlockOdd
public import Conjectures.SobolewskiUlasExceptionBlockRepeat
public import Conjectures.SobolewskiUlasExceptionBlockStep
public import Conjectures.SobolewskiUlasExceptionBlockWindow

/-!
# Nonregularity of the binary partition exceptions

The residue certificate and the three-square theorem identify the actual
exception set. Equal blocks in the finite kernel of the gaps force the base
to be a power of two. This avoids any appeal to a substitution theorem.
-/

@[expose] public section
namespace SobolewskiUlasException

/-- Integer sufficiency in the Gauss–Legendre criterion. -/
theorem threeSquares_of_not_forbidden : ThreeSquaresOfNotForbidden := by
  intro v hv
  obtain ⟨x, y, z, h⟩ := ThreeSquares.sum_three_sq_of_not v hv
  exact ⟨x, y, z, h.symm⟩

/-- The residue test classifies exceptions to representing the actual count. -/
theorem binary_exception_classification : BinaryExceptionClassification :=
  binary_exception_classification_of_legendre threeSquares_of_not_forbidden

/-- The displacement is positive and at most a fixed multiple of the length. -/
private theorem gap_dist_bounds (a b q : ℕ) (hab : a < b) (hq : 0 < q) :
    0 < gapDist a b q ∧ gapDist a b q ≤ (8*b+5)*q := by
  have h := Nat.mul_lt_mul_of_pos_left hab hq
  have hab' : gapStart a q < gapStart b q :=
    nthException_strictMono (Nat.add_lt_add_right h 1)
  have hi : gapStart b q ≤ 8*(q*b)+5 := nthException_le_linear _
  have hle : 8*(q*b)+5 ≤ (8*b+5)*q := by
    rw [show (8*b+5)*q = 8*(q*b)+5*q by ring]
    omega
  unfold gapDist
  omega

/-- The forbidden residues and the linear estimate leave no odd factor. -/
theorem gap_kernel_forces_power_two (m : ℕ) (hm : 2 ≤ m)
    (hf : (kernelSequences m gapWord).Finite) : ∃ e : ℕ, m = 2^e := by
  obtain ⟨a, b, hab, he⟩ := kernel_repeats m hf
  let D (k : ℕ) := gapDist a b (m^k)
  have bounds (k : ℕ) : 0 < D k ∧ D k ≤ (8*b+5)*m^k :=
    gap_dist_bounds a b _ hab (by positivity)
  have hdvd (k r : ℕ) (hr : 12 * 4^r ≤ m^k) : 4^r ∣ D k := by
    have h : gapStart a (m^k) ≤ gapStart b (m^k) :=
      nthException_strictMono.monotone
        (Nat.add_le_add_right (Nat.mul_le_mul_left _ hab.le) 1)
    exact equal_windows_pow_dvd _ _ _ h (equal_gap_windows a b _ (he k)) r hr
  obtain ⟨C, herr⟩ := block_length_estimate m a b hab
  have hrec := eventual_block_recursion m (6*(b-a)) C hm D herr hdvd
  exact recursion_forces_power_two m (8*b+5) hm D bounds hdvd hrec

/-- The explicit layer enumeration is nonregular in every base. -/
theorem sourceLayerEnumeration_not_regular (m : ℕ) (hm : 2 ≤ m) :
    ¬ IsRegular m (fun k => (sourceLayerEnumeration k : ℤ)) := by
  intro h
  obtain ⟨e, rfl⟩ := gap_kernel_forces_power_two m hm
    (source_regular_implies_gap_finite_kernel h)
  have he : 0 < e := by
    by_contra! hzero
    have : e = 0 := by omega
    simp [this] at hm
  exact sourceLayerEnumeration_not_regular_power_two e he h

/-- The explicit enumeration exists and has exactly the required range. -/
theorem range_sourceLayerEnumeration :
    Set.range sourceLayerEnumeration = {n | IsBinaryPartitionException n} := by
  ext n
  exact ((binary_exception_classification n).trans (inSourceLayer_eq_enumeration n)).symm

/-- Nonregularity of any increasing enumeration, starting at index zero. -/
theorem binaryPartitionEnumeration_not_regular (f : ℕ → ℕ) (hf : StrictMono f)
    (hr : Set.range f = {n | IsBinaryPartitionException n}) (m : ℕ) (hm : 2 ≤ m) :
    ¬ IsRegular m (fun k => (f k : ℤ)) := by
  rw [binaryPartitionEnumeration_eq_sourceLayer binary_exception_classification f hf hr]
  exact sourceLayerEnumeration_not_regular m hm

/-- Sobolewski–Ulas, Conjecture 7.1, including the positive-index tail. -/
theorem binaryPartitionEnumeration_nonregular (f : ℕ → ℕ) (hf : StrictMono f)
    (hr : Set.range f = {n | IsBinaryPartitionException n}) (m : ℕ) (hm : 2 ≤ m) :
    ¬ IsRegular m (fun k => (f (k+1) : ℤ)) := by
  intro h
  exact binaryPartitionEnumeration_not_regular f hf hr m hm
    (regular_of_tail (show 0 < m by omega) h)

/-- A simultaneous witness for every base and both indexing conventions. -/
theorem sobolewski_ulas :
    ∃ f : ℕ → ℕ, StrictMono f ∧ Set.range f = {n | IsBinaryPartitionException n} ∧
      ∀ m : ℕ, 2 ≤ m → ¬ IsRegular m (fun n => (f n : ℤ)) ∧
        ¬ IsRegular m (fun n => (f (n+1) : ℤ)) := by
  refine ⟨sourceLayerEnumeration, sourceLayerEnumeration_strictMono,
    range_sourceLayerEnumeration, ?_⟩
  intro m hm
  exact ⟨sourceLayerEnumeration_not_regular m hm,
    binaryPartitionEnumeration_nonregular _ sourceLayerEnumeration_strictMono
      range_sourceLayerEnumeration m hm⟩

end SobolewskiUlasException
