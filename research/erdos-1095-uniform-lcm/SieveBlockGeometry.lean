import Init

set_option autoImplicit false

namespace ErdosSelfridgeInterval

/-- The four integer parameters of a finite multiplier-sieve block. -/
structure SieveBlock where
  lower : Nat
  upper : Nat
  cutoff : Nat
  omittedAbove : Nat

/-- The range and separation inequalities tested before the prime sums in `bridge.py`. -/
def SieveBlock.Geometry (block : SieveBlock) : Prop :=
  let a := block.lower
  let b := block.upper
  let y := block.cutoff
  let z := block.omittedAbove
  3 ≤ y ∧ y < z ∧ z < a ∧ a ≤ b ∧ b < 2 * z ∧ 2 * b < y * y ∧ 2 * (b - z + 1) < z

instance (block : SieveBlock) : Decidable block.Geometry := by
  unfold SieveBlock.Geometry
  infer_instance

private def blockLimit : Nat := 4000000

private def sieveBlocksFrom : Nat → Nat → List SieveBlock
  | 0, _ => []
  | fuel + 1, a =>
      if a ≤ blockLimit then
        let b := min blockLimit (a + a / 200)
        ⟨a, b, a / 72, a - a / 16⟩ :: sieveBlocksFrom fuel (b + 1)
      else []

/-- The consecutive blocks constructed by the Python bridge for the finite sieve range. -/
def finiteSieveBlocks : List SieveBlock :=
  sieveBlocksFrom 740 100000

private def checkBlockGeometry (stop : Nat) : Nat → List SieveBlock → Bool
  | start, [] => start == stop
  | start, block :: rest =>
      decide (block.lower = start ∧ block.Geometry ∧ block.upper < stop) &&
        checkBlockGeometry stop (block.upper + 1) rest

private theorem checkBlockGeometry_sound {stop start k : Nat} {blocks : List SieveBlock}
    (checked : checkBlockGeometry stop start blocks = true)
    (hlo : start ≤ k) (hhi : k < stop) :
    ∃ block ∈ blocks, block.Geometry ∧ block.lower ≤ k ∧ k ≤ block.upper := by
  induction blocks generalizing start with
  | nil =>
    have h : start = stop := by simpa [checkBlockGeometry] using checked
    omega
  | cons block rest ih =>
    simp only [checkBlockGeometry, Bool.and_eq_true, decide_eq_true_eq] at checked
    by_cases hk : k ≤ block.upper
    · refine ⟨block, List.mem_cons_self, checked.1.2.1, ?_, hk⟩
      simpa only [checked.1.1] using hlo
    · obtain ⟨other, mem, facts⟩ := ih checked.2 (by omega)
      exact ⟨other, List.mem_cons_of_mem _ mem, facts⟩

private theorem checkBlockGeometry_all {stop start : Nat} {blocks : List SieveBlock}
    (checked : checkBlockGeometry stop start blocks = true) :
    ∀ block ∈ blocks, block.Geometry := by
  induction blocks generalizing start with
  | nil => simp
  | cons current rest ih =>
    simp only [checkBlockGeometry, Bool.and_eq_true, decide_eq_true_eq] at checked
    intro block hmem
    rcases List.mem_cons.mp hmem with rfl | hmem
    · exact checked.1.2.1
    · exact ih checked.2 block hmem

set_option maxRecDepth 65536 in
private theorem finiteSieveBlocks_checked :
    finiteSieveBlocks.length = 740 ∧ checkBlockGeometry 4000001 100000 finiteSieveBlocks = true :=
  by decide +kernel

theorem finiteSieveBlocks_count : finiteSieveBlocks.length = 740 :=
  finiteSieveBlocks_checked.1

theorem finiteSieveBlocks_all_geometric :
    ∀ block ∈ finiteSieveBlocks, block.Geometry :=
  checkBlockGeometry_all finiteSieveBlocks_checked.2

/-- The 740 geometrically valid blocks cover every integer in the finite sieve range. -/
theorem finiteSieveBlocks_cover {k : Nat} (hlo : 100000 ≤ k) (hhi : k ≤ 4000000) :
    ∃ block ∈ finiteSieveBlocks, block.Geometry ∧ block.lower ≤ k ∧ k ≤ block.upper :=
  checkBlockGeometry_sound finiteSieveBlocks_checked.2 hlo (by omega)

/-- The integer margin in `bridge.py` bounds the finite multiplier discrepancy after
clearing its power-of-two denominator. -/
theorem scaledSieveDiscrepancy_le {k b r m H : Nat} (hkb : k ≤ b)
    (margin : 2 * r * (b.log2 + 1) + 3 * m + 3 ≤ H) :
    2 * k ^ (2 * r) * 2 ^ (3 * m + 2) ≤ 2 ^ H := by
  let bits := b.log2 + 1
  have hk : k ≤ 2 ^ bits := Nat.le_trans hkb (Nat.le_of_lt Nat.lt_log2_self)
  calc
    2 * k ^ (2 * r) * 2 ^ (3 * m + 2) ≤ 2 * (2 ^ bits) ^ (2 * r) * 2 ^ (3 * m + 2) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hk _))
    _ = 2 ^ (1 + bits * (2 * r) + (3 * m + 2)) := by
      change (2 : Nat) ^ 1 * (2 ^ bits) ^ (2 * r) * 2 ^ (3 * m + 2) = _
      rw [← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_add]
    _ ≤ 2 ^ H := by
      apply Nat.pow_le_pow_right (by decide)
      rw [Nat.mul_comm bits (2 * r)]
      change 1 + 2 * r * (b.log2 + 1) + (3 * m + 2) ≤ H
      omega

end ErdosSelfridgeInterval
