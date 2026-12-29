import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.Perm.Centralizer
import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Algebra.IsPrimePow

/-!
# Definitions, and the reduction from conjugacy classes to partitions

The basic objects of the Erdős–Turán question on the common order of the elements of a
uniformly chosen conjugacy class of the symmetric group.
-/

open Real

namespace ErdosTuranConjugacyClassOrders

/-- The constant `b = π / √6`. -/
noncomputable def bc : ℝ := π / √6

/-- The parameter `t = b / √n`. -/
noncomputable def scale (n : ℕ) : ℝ := bc / √n

/-- The lower threshold `B_n(x) = (2b√n / L)(1 + (5 log L - x) / L)` with `L = log n`. -/
noncomputable def lowerThreshold (n : ℕ) (x : ℝ) : ℝ :=
  2 * bc * √n / log n * (1 + (5 * log (log n) - x) / log n)

/-- The upper threshold `C_n(y) = (L - 2 log L + y) / (2t)` with `L = log n`. -/
noncomputable def upperThreshold (n : ℕ) (y : ℝ) : ℝ :=
  (log n - 2 * log (log n) + y) / (2 * scale n)

/-- The product `D(z) = ∏_{j ≥ 1} (1 - e^{-jz})`. -/
noncomputable def eulerD (z : ℝ) : ℝ := ∏' j : ℕ, (1 - exp (-((j + 1 : ℕ) * z)))

/-- The common order of the elements of a conjugacy class of `S_n`. -/
noncomputable def classOrder {n : ℕ} : ConjClasses (Equiv.Perm (Fin n)) → ℕ :=
  Quotient.lift orderOf fun _ _ h => by
    rw [← Equiv.Perm.lcm_cycleType, ← Equiv.Perm.lcm_cycleType,
      Equiv.Perm.isConj_iff_cycleType_eq.1 h]

@[simp] lemma classOrder_mk {n : ℕ} (g : Equiv.Perm (Fin n)) :
    classOrder (ConjClasses.mk g) = orderOf g := rfl

/-- The proportion of conjugacy classes of `S_n` whose common element order lies in `E`:
the law of `O(H)` for a uniformly chosen class `H`. -/
noncomputable def orderProb (n : ℕ) (E : Set ℕ) : ℝ :=
  (Nat.card {c : ConjClasses (Equiv.Perm (Fin n)) // classOrder c ∈ E} : ℝ) /
    Nat.card (ConjClasses (Equiv.Perm (Fin n)))

/-- The proportion of partitions of `n` in a set. -/
noncomputable def partProb (n : ℕ) (E : Set (Nat.Partition n)) : ℝ :=
  (Nat.card E : ℝ) / Nat.card (Nat.Partition n)

/-- Conjugacy classes of `S_n` correspond to partitions of `n`. -/
noncomputable def classEquiv (n : ℕ) :
    ConjClasses (Equiv.Perm (Fin n)) ≃ (Fintype.card (Fin n)).Partition :=
  Equiv.ofBijective
    (Quotient.lift Equiv.Perm.partition fun _ _ h => Equiv.Perm.partition_eq_of_isConj.1 h) <| by
    constructor
    · rintro ⟨g⟩ ⟨h⟩ hgh
      exact Quotient.sound (Equiv.Perm.partition_eq_of_isConj.2 hgh)
    · intro μ
      have hdec : μ.parts.filter (2 ≤ ·) + Multiset.replicate
          (μ.parts.filter (¬ 2 ≤ ·)).card 1 = μ.parts := by
        conv_rhs => rw [← Multiset.filter_add_not (2 ≤ ·) μ.parts]
        congr 1
        symm
        rw [Multiset.eq_replicate]
        refine ⟨rfl, fun b hb => ?_⟩
        rw [Multiset.mem_filter] at hb
        have := μ.parts_pos hb.1
        omega
      have hsum := congrArg Multiset.sum hdec
      rw [Multiset.sum_add, μ.parts_sum] at hsum
      obtain ⟨g, hg⟩ := (Equiv.Perm.exists_with_cycleType_iff (α := Fin n)
        (m := μ.parts.filter (2 ≤ ·))).2 ⟨by omega, fun a ha => (Multiset.mem_filter.1 ha).2⟩
      refine ⟨ConjClasses.mk g, ?_⟩
      change g.partition = μ
      rw [Nat.Partition.ext_iff, Equiv.Perm.parts_partition, ← Equiv.Perm.sum_cycleType, hg]
      conv_rhs => rw [← hdec]
      congr 2
      rw [Multiset.sum_replicate, smul_eq_mul, mul_one] at hsum
      omega

lemma classEquiv_mk {n : ℕ} (g : Equiv.Perm (Fin n)) :
    classEquiv n (ConjClasses.mk g) = g.partition := rfl

lemma lcm_partition {n : ℕ} (g : Equiv.Perm (Fin n)) : g.partition.parts.lcm = orderOf g := by
  rw [Equiv.Perm.parts_partition, Multiset.lcm_add, Equiv.Perm.lcm_cycleType]
  have : (Multiset.replicate (Fintype.card (Fin n) - g.support.card) 1).lcm ∣ 1 :=
    Multiset.lcm_dvd.2 fun b hb => by rw [Multiset.eq_of_mem_replicate hb]
  rw [Nat.dvd_one.1 this]
  simp

/-- The number of conjugacy classes of `S_n` is the partition number `p(n)`. -/
theorem card_conjClasses (n : ℕ) :
    Nat.card (ConjClasses (Equiv.Perm (Fin n))) = Nat.card (Nat.Partition n) := by
  rw [Nat.card_congr (classEquiv n), Fintype.card_fin]

/-- The order of a random conjugacy class is the least common multiple of the parts of a random
partition. -/
theorem orderProb_eq (n : ℕ) (E : Set ℕ) :
    orderProb n E = partProb n {μ | μ.parts.lcm ∈ E} := by
  have key : ∀ (m : ℕ) (h : Fintype.card (Fin n) = m),
      Nat.card {c : ConjClasses (Equiv.Perm (Fin n)) // classOrder c ∈ E} =
        Nat.card {μ : m.Partition | μ.parts.lcm ∈ E} := by
    rintro m rfl
    refine Nat.card_congr ((classEquiv n).subtypeEquiv ?_)
    rintro ⟨g⟩
    change orderOf g ∈ E ↔ g.partition.parts.lcm ∈ E
    rw [lcm_partition]
  rw [orderProb, partProb, card_conjClasses, key n (Fintype.card_fin n)]

end ErdosTuranConjugacyClassOrders
