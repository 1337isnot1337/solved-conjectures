import Conjectures.JointWordCycleCounts
import Conjectures.JointWordFreeLabel
import Conjectures.JointWordBlockChoice
import Conjectures.JointWordCircuitPhases

/-! Shortest signed roots and the finite law of the actual word evaluations.
The input equivalence is common to all words. Only the pointwise conjugators
may vary, so a prescribed label is treated separately by averaging. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open Circuits
open scoped Classical
noncomputable section

open BlockCircuit

variable {α J K : Type} {w : K → FreeGroup α}

/-- A choice of distinct shortest signed blocks representing the given words.
All indices are used, and powers of either orientation may select the same index. -/
structure WordRoots (w : K → FreeGroup α) (J : Type) where
  block : J → List (α × Bool)
  pick : K → J
  exponent : K → ℕ
  used : Function.Surjective pick
  positive : ∀ k, 0 < exponent k
  represents : ∀ k, SameRoot (w k) (FreeGroup.mk (block (pick k)) ^ exponent k)
  nonempty : ∀ j, 0 < (block j).length
  reduced : ∀ j, FreeGroup.IsCyclicallyReduced (block j)
  minimal : ∀ j (v : List (α × Bool)) (n : ℕ), 0 < n →
    SameRoot (FreeGroup.mk (block j)) (FreeGroup.mk v ^ n) → (block j).length ≤ v.length
  distinct : ∀ i j, SameRoot (FreeGroup.mk (block i)) (FreeGroup.mk (block j)) → i = j

theorem word_roots [Fintype K] (hw : ∀ k, w k ≠ 1) :
    ∃ (J : Type) (_ : Fintype J), Nonempty (WordRoots w J) := by
  obtain ⟨J,inst,b,a,d,hu,hd,he,hp,hr,hm,hs⟩ := choose_blocks w hw
  exact ⟨J,inst,⟨⟨b,a,d,hu,hd,he,hp,hr,hm,hs⟩⟩⟩

namespace WordRoots

variable (r : WordRoots w J)

/-- This choice of modulus also covers the empty family. -/
theorem common_multiple [Fintype K] :
    ∃ m : ℕ, 0 < m ∧ ∀ k, r.exponent k ∣ m :=
  ⟨∏ k, r.exponent k, prod_pos (fun k _ => r.positive k),
    fun k => dvd_prod_of_mem r.exponent (mem_univ k)⟩

abbrev base := start r.block r.nonempty
abbrev sign := oriented r.block r.reduced

variable {N : ℕ} (g : Inputs (Prod.snd : α × Bool → Bool) N)

theorem evaluated (k : K) :
    SameRoot (FreeGroup.lift (inputTuple α _ g) (w k))
      (walk (target := Prod.snd) r.sign g (r.base (r.pick k))
        (len r.block (r.base (r.pick k))) ^ r.exponent k) :=
  walk_sameRoot r.sign (fun _ => rfl) g _ _
    (read_start r.block r.nonempty r.reduced (r.pick k)) (r.represents k)

theorem ranks :
    wordRanks w N (inputTuple α _ g) =
      powerRanks (target := Prod.snd) r.sign (len r.block) r.base r.pick r.exponent N g := by
  funext k
  exact Subtype.ext (r.evaluated g k).ranked

theorem counts (D : ℕ) :
    wordCounts w D (inputTuple α _ g) =
      binCounts (shortBins (target := Prod.snd) r.sign (len r.block)
        (r.base ∘ r.pick) r.exponent D g) := by
  funext k l
  rw [wordCounts, ← recover_cycle_count _ (Nat.succ_pos l.val), (r.evaluated g k).profile]
  rfl

theorem fixed [Fintype α] (k : K) (f : ℝ → ℝ) (N : ℕ) (j : Fin (N+1)) :
    fixedWord (w k) f N j = fixedPower (target := Prod.snd) r.sign (r.base (r.pick k))
      (len r.block (r.base (r.pick k))) (r.exponent k) f N j :=
  fixedWord_eq_power (target := Prod.snd) r.sign _ _ _ (r.positive k) f N j
    (inputTuple α _) (fun a => r.evaluated a k)

end WordRoots

end
end FerayNonpower.Joint
