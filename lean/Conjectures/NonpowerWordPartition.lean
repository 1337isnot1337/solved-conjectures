import Conjectures.NonpowerWordSamples

/-! Total variation on the partition of a fixed finite set of sampled indices.
A partition is encoded by its binary equivalence relation. Relations that
are not equivalence relations automatically have probability zero. -/

namespace FerayNonpower

open Equiv Equiv.Perm Filter Topology Finset
open scoped Classical
noncomputable section

variable {N n : ℕ} [NeZero n] {J : Type*} [Fintype J]

def atomTest (r s : J → J → Prop) : ℝ := if s = r then 1 else 0

def sampleProbability (r : J → J → Prop) (W : Perm (Fin N)) : ℝ :=
  fraction fun p => sampleRelation W p = r

theorem atom_sample (r : J → J → Prop) :
    sampleTest (N := N) (atomTest r) = sampleProbability r := by
  funext W
  unfold sampleTest atomTest sampleProbability
  convert mean_event (fun p => sampleRelation W p = r) using 1
  congr!

def originalLaw (w : Fin n → Bool) (N : ℕ) (r : J → J → Prop) : ℝ :=
  uniformMean (fun g : Bool → Perm (Fin N) => sampleProbability r (prefixPerm w g n))

def switchedLaw (w : Fin n → Bool) (b : Bool) (N : ℕ) (r : J → J → Prop) : ℝ :=
  uniformMean (fun g : Bool → Perm (Fin N) =>
    pairMean (fun x y : Fin n → Fin N => sampleProbability r (prefixPerm w g n * switches w b x y n)))

theorem atom_stationarity {w : Fin n → Bool} (hw : NonPower w) (b : Bool) (r : J → J → Prop) :
    Tendsto (fun N => switchedLaw w b N r - originalLaw w N r) atTop (𝓝 0) := by
  have h (s : J → J → Prop) : |atomTest r s| ≤ 1 := by
    unfold atomTest
    split <;> norm_num
  refine (sample_stationarity hw b zero_le_one h).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
  have : NeZero m := ⟨hm.ne'⟩
  unfold switchedLaw originalLaw
  rw [← mean_sub, atom_sample]
  apply congrArg uniformMean
  funext g
  rw [iterate_cut w b (sampleProbability r) (prefixPerm w g n) le_rfl]

/-- The full sample partition has asymptotically the same law after the cuts.
This is a statement on a fixed sample, not on the law of the entire permutation. -/
theorem partition_tv (J : Type*) [Fintype J] {w : Fin n → Bool} (hw : NonPower w) (b : Bool) :
    Tendsto (fun N =>
      (∑ r : J → J → Prop, |switchedLaw w b N r - originalLaw w N r|) / 2) atTop (𝓝 0) := by
  have h := tendsto_finsetSum (s := (univ : Finset (J → J → Prop)))
    (fun r _ => (atom_stationarity hw b r).abs)
  simpa only [abs_zero, sum_const_zero, zero_div] using h.div_const 2

end
end FerayNonpower
