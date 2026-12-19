import Conjectures.JointWordInputMove

/-! The marked transition computes independent transpositions on an
actual finite permutation, including repeated lengths. This identifies
any fixed iterate of the discrete kernel before taking the limit. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology FerayConjugatePowerWord.Mixture
open scoped Classical
noncomputable section

variable {m N : ℕ} {H : SlotTest ℕ (ZMod m)}

def tagged (m N : ℕ) (W : Perm (Fin (N+1))) := gridTags m N (rankedCycles N W)

def onTagged (H : SlotTest ℕ (ZMod m)) (N : ℕ) (W : Perm (Fin (N+1))) :=
  H (tagged m N W)

theorem mesh_finite {x : RankSpace} {n : ℕ} (hz : ∀ i ≥ n, x i = 0) (D : ℕ) :
    meshKernel insertFront D H (gridTags m N x) =
      rankPairMean n x (fun i j => offsetPlay insertFront (i,j) D H (gridTags m N x)) := by
  rw [meshKernel,tsum_eq_sum (s := range n ×ˢ range n),sum_product,rankPairMean]
  · exact sum_congr rfl fun i _ => by
      rw [Finset.mul_sum]
      exact sum_congr rfl fun j _ => mul_assoc _ _ _
  intro p hp
  simp only [mem_product,mem_range] at hp
  change x p.1 * x p.2 * _ = 0
  by_cases h : p.1 < n
  · rw [hz p.2 (not_lt.mp fun he => hp ⟨h,he⟩),mul_zero,zero_mul]
  rw [hz p.1 (not_lt.mp h),zero_mul,zero_mul]

theorem SymmetricSlots.one_step (h : SymmetricSlots H) (N : ℕ) :
    oneCut (onTagged H N) = onTagged (meshKernel insertFront (N+1) H) N := by
  funext W
  let f := fun x => H (gridTags m N x)
  let n := (firstLetters W).card
  have ht (i) (hi : n ≤ i) : rankedCycles N W i = 0 := ranked_zero W hi
  have hn := ranked_subPartition W
  refine (oneCut_by_ranks f W).trans ?_
  rw [onTagged,tagged,mesh_finite ht]
  unfold rankPairMean
  refine sum_congr rfl fun i hi => ?_
  rcases (hn.1 i).eq_or_lt with he|hp
  · rw [← he,zero_mul,zero_mul]
  refine congrArg (rankedCycles N W i * ·) (sum_congr rfl fun j hj => ?_)
  refine congrArg (rankedCycles N W j * ·) ?_
  exact (h.discrete (rank_grid W) hn.1 hn.2.1 ht (mem_range.mp hi) (mem_range.mp hj) hp).symm

theorem SymmetricSlots.actual_steps (h : SymmetricSlots H) (N r : ℕ) :
    oneCut^[r] (onTagged H N) =
      onTagged ((meshKernel insertFront (N+1))^[r] H) N := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih]
    exact (h.iterate insertFront (N+1) r).one_step N

theorem marked_steps [NeZero m] {M : ℝ} (hr : RegularSlot H M) (hc : StableTest H)
    (hs : SymmetricSlots H) {d : ℕ → ℕ} (hd : Tendsto d atTop atTop)
    (W : ∀ n, Perm (Fin (d n+1))) {z : SlotState ℕ (ZMod m)}
    (hz : Matches (fun n => tagged m (d n) (W n)) z) (r : ℕ) :
    Tendsto (fun n => (oneCut^[r] (onTagged H (d n))) (W n))
      atTop (𝓝 ((slotKernel insertFront)^[r] H z)) := by
  have hφ : Tendsto (fun n => d n + 1) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_succ (d n)) hd
  have ht : TestLimit (fun n => (meshKernel insertFront n)^[r] H)
      ((slotKernel insertFront)^[r] H) :=
    TestLimit.iterate insertFront (F := fun _ => H) (L := H)
      (by exact hc.fixed) (fun _ => hr.2.2) hr r
  refine (ht hφ hz).congr fun n => ?_
  rw [hs.actual_steps]
  rfl

end
end FerayNonpower.Joint
