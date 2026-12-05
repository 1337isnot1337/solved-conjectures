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

end ErdosSelfridgeInterval
