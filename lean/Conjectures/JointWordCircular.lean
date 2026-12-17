import Conjectures.JointWordRealization
import Conjectures.JointWordRootUnique

/-! The group description agrees with cyclic reduction and the shortest
circular blocks, including when generators, words or roots repeat. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open Circuits
open scoped Classical
noncomputable section

open FreeGroup
variable {α J K : Type} {w : K → FreeGroup α}

namespace WordRoots

variable (r : WordRoots w J)

theorem circular [DecidableEq α] (k : K) :
    let L := reduceCyclically (w k).toWord
    let b := r.block (r.pick k)
    List.IsRotated L (List.replicate (r.exponent k) b).flatten ∨
      List.IsRotated L (List.replicate (r.exponent k) (invRev b)).flatten := by
  have h := r.represents k
  rw [pow_mk] at h
  have he := cyclic_word_rotation ((r.reduced _).flatten_replicate _) h
  rw [inverse_replication] at he
  exact he

/-- Even an unreduced competing block cannot be shorter. -/
theorem shortest (k : K) {v : List (α × Bool)} {d : ℕ}
    (h : SameRoot (w k) (FreeGroup.mk v ^ d)) : (r.block (r.pick k)).length ≤ v.length := by
  obtain ⟨u,hu,he,hl⟩ := cyclic_representative v
  exact (root_length_le (r.reduced _) hu (r.nonempty _) (r.positive k) (r.minimal _)
    ((r.represents k).symm.trans (h.trans (he.power d)))).trans hl

/-- Two choices for the same word have the same exponent and agree up to
rotation or rotation after inversion. -/
theorem unique {I : Type} (s : WordRoots w I) (k : K) :
    (List.IsRotated (r.block (r.pick k)) (s.block (s.pick k)) ∨
      List.IsRotated (r.block (r.pick k)) (invRev (s.block (s.pick k)))) ∧
      r.exponent k = s.exponent k := by
  rw [← sameRoot_iff_rotation (r.reduced _) (s.reduced _)]
  exact root_unique (r.reduced _) (s.reduced _) (r.nonempty _) (s.nonempty _)
    (r.positive k) (s.positive k) (r.minimal _) (s.minimal _)
    ((r.represents k).symm.trans (s.represents k))

theorem same_class (i j : K) :
    r.pick i = r.pick j ↔
      (List.IsRotated (r.block (r.pick i)) (r.block (r.pick j)) ∨
        List.IsRotated (r.block (r.pick i)) (invRev (r.block (r.pick j)))) := by
  rw [← sameRoot_iff_rotation (r.reduced _) (r.reduced _)]
  exact ⟨fun h => by rw [h]; exact SameRoot.refl _, r.distinct _ _⟩

/-- The combinatorial selection can also be read off from the group
alone. Two words use one partition exactly when some positive powers are
conjugate up to inversion. -/
theorem share_iff (i j : K) :
    r.pick i = r.pick j ↔ ∃ p q : ℕ, 0 < p ∧ 0 < q ∧ SameRoot (w i ^ p) (w j ^ q) := by
  constructor
  · intro he
    refine ⟨r.exponent j,r.exponent i,r.positive j,r.positive i,
      ((r.represents i).power _).trans ?_⟩
    rw [he, ← pow_mul, Nat.mul_comm, pow_mul]
    exact ((r.represents j).power _).symm
  rintro ⟨p,q,hp,hq,he⟩
  have h := ((r.represents i).power p).symm.trans (he.trans ((r.represents j).power q))
  rw [← pow_mul, ← pow_mul] at h
  exact r.distinct _ _ (root_unique (r.reduced _) (r.reduced _) (r.nonempty _) (r.nonempty _)
    (Nat.mul_pos (r.positive i) hp) (Nat.mul_pos (r.positive j) hq)
    (r.minimal _) (r.minimal _) h).1

end WordRoots

end
end FerayNonpower.Joint
