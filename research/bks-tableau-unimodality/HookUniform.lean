import HookLongGain
import HookLongGap

/-!
# A fixed fraction of the initial interval for all aspect ratios

For a nonrectangular partition of n ≥ 7 with m cells outside a longest
line, the major-index counts are weakly increasing, starting at the
minimum, through floor(mn/1000).
-/

namespace HookAudit
open Gaps Forms Long Cells Sporadic Formula Rows Finset

private theorem upper_set (n p : ℕ) : ((numbers n).drop p).toFinset = Ioc p n := by
  ext i
  rw [List.mem_toFinset,mem_Ioc]
  constructor
  · intro h
    exact ⟨above_cut n p i h,(number_mem.mp (List.mem_of_mem_drop h)).2⟩
  rintro ⟨l,r⟩
  have m := number_mem.mpr (show 1 ≤ i ∧ i ≤ n by omega)
  rw [number_split (by omega : p ≤ n),List.mem_append] at m
  exact m.resolve_left fun h => l.not_ge (number_mem.mp h).2

private theorem long_interval {a : Shape} (shape : a.Pairwise (· ≥ ·))
    (pos : ∀ x ∈ a, 0 < x) (big : 500 ≤ offLine a) (wide : 40*offLine a ≤ a.sum) :
    ∀ j, 1 ≤ j → j ≤ offLine a * a.sum / 1000 →
      distribution (diagram a) (shift a + (j-1)) ≤ distribution (diagram a) (shift a + j) := by
  let m := offLine a
  let p := a.sum-2*m
  have pd : ∀ j ∈ second m 0, 0 < j :=
    fun _ h => numbers_pos _ _ (List.erase_subset (List.erase_subset h))
  have pn : ∀ j ∈ (numbers a.sum).drop p, 0 < j :=
    fun _ h => numbers_pos _ _ (List.mem_of_mem_drop h)
  obtain ⟨A,product⟩ := divide_factors pd (factors ((numbers a.sum).drop p) HookAudit.start)
  obtain ⟨const,step⟩ := recurrence pd pn product
  rw [log_bottom,log_mass (number_nodup a.sum).drop,upper_set] at step
  change euler A = conv (B m - E m a.sum) A at step
  have inc := long_transfer shape pos (show a.sum = p+2*m by unfold p m; omega)
    (show offLine a = m from rfl) (by unfold m; omega) (by unfold p m; omega)
    (k := m*a.sum/1000) product (fun j h =>
      long_positive big wide (show 1000*j ≤ m*a.sum by omega) const product step)
  exact inc

theorem uniform_prefix {a : Shape} (shape : a.Pairwise (· ≥ ·))
    (pos : ∀ x ∈ a, 0 < x) (unequal : Unequal a) (seven : 7 ≤ a.sum) :
    ∀ j, 1 ≤ j → j ≤ offLine a * a.sum / 1000 →
      distribution (diagram a) (shift a + (j-1)) ≤ distribution (diagram a) (shift a + j) := by
  rcases le_total a.sum (40*offLine a) with h|h
  · exact short_fraction shape pos unequal seven h
  rcases le_total 500 (offLine a) with b|b
  · exact long_interval shape pos b h
  intro j lo hi
  have := Nat.mul_le_mul_right a.sum b
  exact (early shape pos unequal seven).2.2 j lo (by omega)

end HookAudit
