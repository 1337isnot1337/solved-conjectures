import GrekosSegmentAssembly
import GrekosScalarNat

/-!
# Counting exceptional deletions by segments

We transfer the segment density to the exceptional set through the finite box.
The first ceiling logarithm of the box dimension splits exactly into the
segment cost and the ceiling logarithm of the prefactor. Taking a second
ceiling logarithm separates the main term from the smaller dependence on
the number of positions.
-/
namespace GrekosScalar
open GrekosOrderGrowth.Uniform GrekosGroupOrders
open Pointwise
open scoped symmDiff

variable {H : Type*} [AddCommGroup H] {m h n : ℕ}

private theorem clog_mul_pow {x : ℕ} (hx : 0 < x) (e : ℕ) :
    Nat.clog 2 (x * 2^e) = e + Nat.clog 2 x := by
  apply le_antisymm
  · apply Nat.clog_le_of_le_pow
    rw [Nat.pow_add, mul_comm x]
    exact Nat.mul_le_mul_left _ (Nat.le_pow_clog (by decide) x)
  have up := Nat.le_pow_clog (by decide : 1 < 2) (x * 2^e)
  have lo : e ≤ Nat.clog 2 (x * 2^e) :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp ((Nat.le_mul_of_pos_left _ hx).trans up)
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le lo
  rw [hr, Nat.pow_add, mul_comm x] at up
  rw [hr]
  exact Nat.add_le_add_left (Nat.clog_le_of_le_pow
    (Nat.le_of_mul_le_mul_left up (by positivity))) _

/-- Exact first ceiling logarithm of the dimension used in the box argument. -/
theorem segment_size_log (hm : 2 ≤ m) :
    Nat.clog 2 (6*m^2*segmentN m) =
      16*(segmentA m+3)*segmentL m + Nat.clog 2 (6*m^2) :=
  clog_mul_pow (by nlinarith : 0 < 6*m^2) _

/-- Preserve the ceiling on the full exponent when an exact numerical
bound is wanted. -/
theorem segment_clog_exact (hm : 2 ≤ m) (hn : n ≤ 6*m^2*segmentN m) :
    Nat.clog 2 (Nat.clog 2 n) ≤
      Nat.clog 2 (16*(segmentA m+3)*segmentL m + Nat.clog 2 (6*m^2)) := by
  rw [← segment_size_log hm]
  exact Nat.clog_mono_right 2 (Nat.clog_mono_right 2 hn)

/-- The second ceiling logarithm is bounded by the ceiling logarithm
of a power of three, a double logarithmic correction and five. -/
theorem segment_clog_rate (hm : 2 ≤ m) (hn : n ≤ 6*m^2*segmentN m) :
    Nat.clog 2 (Nat.clog 2 n) ≤
      Nat.clog 2 (segmentL m) + Nat.clog 2 (segmentA m+1) + 5 := by
  have small : Nat.clog 2 (6*m^2) ≤ 2*segmentA m := by
    apply Nat.clog_le_of_le_pow
    rw [mul_comm 2, Nat.pow_mul]
    exact (show 6*m^2 ≤ (8*m)^2 by nlinarith).trans
      (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _)
  have lower : 2 ≤ segmentA m :=
    (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (by omega : 2^1 < 8*m)
  have extra : 2*segmentA m ≤ 2*segmentA m*segmentL m :=
    Nat.le_mul_of_pos_right _ (by unfold segmentL; positivity)
  apply (segment_clog_exact hm hn).trans
  apply Nat.clog_le_of_le_pow
  calc
    _ ≤ (16*(segmentA m+3)+2*segmentA m)*segmentL m := by
      rw [Nat.add_mul]
      exact Nat.add_le_add_left (small.trans extra) _
    _ ≤ 32*(segmentA m+1)*segmentL m := Nat.mul_le_mul_right _ (by omega)
    _ ≤ _ := by
      rw [Nat.pow_add, Nat.pow_add, Nat.mul_comm _ (2^5),
        Nat.mul_comm (2^Nat.clog 2 (segmentL m)), ← Nat.mul_assoc]
      exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.le_pow_clog (by decide) _))
        (Nat.le_pow_clog (by decide) _)

private theorem segment_rounding {r : ℕ} (hr : 12 ≤ r) :
    3*r+2 ≤ 2^(r-4) := by
  induction r, hr using Nat.le_induction with
  | base => decide
  | succ r hr ih =>
    rw [show r+1-4 = r-4+1 by omega, pow_succ]
    omega

/-- The scalar bound at small orders and the segment bound at large orders
give a second ceiling logarithm at most h+4 for every h ≥ 3. -/
theorem segment_four (hh : 3 ≤ h) (scalar : n < 2*(16*(h-1)^2)^(2^h))
    (seg : n ≤ 6*(h-1)^2*segmentN (h-1)) :
    Nat.clog 2 (Nat.clog 2 n) ≤ h+4 := by
  by_cases large : 32 ≤ h-1
  · let r := (h-1+4)/3
    have main : Nat.clog 2 (segmentL (h-1)) ≤ 2*r := by
      apply Nat.clog_le_of_le_pow
      rw [Nat.pow_mul]
      exact Nat.pow_le_pow_left (by decide : 3 ≤ 2^2) r
    have a : segmentA (h-1) ≤ 3+(h-1) := by
      apply Nat.clog_le_of_le_pow
      rw [Nat.pow_add]
      exact Nat.mul_le_mul_left 8 Nat.lt_two_pow_self.le
    have corr : Nat.clog 2 (segmentA (h-1)+1) ≤ r-4 := by
      apply Nat.clog_le_of_le_pow
      exact (by omega : segmentA (h-1)+1 ≤ 3*r+2).trans (segment_rounding (by omega))
    exact (segment_clog_rate (by omega : 2 ≤ h-1) seg).trans (by omega)
  have base : 2*(16*(h-1)^2) ≤ 2^16 := by
    have := Nat.pow_le_pow_left (by omega : h-1 ≤ 32) 2
    omega
  apply Nat.clog_le_of_le_pow
  apply Nat.clog_le_of_le_pow
  refine scalar.le.trans ?_
  calc
    _ ≤ (2*(16*(h-1)^2))^(2^h) := by
      rw [Nat.mul_pow 2 (16*(h-1)^2)]
      exact Nat.mul_le_mul_right _ (Nat.le_self_pow (by positivity : (2:ℕ)^h ≠ 0) _)
    _ ≤ (2^16)^(2^h) := Nat.pow_le_pow_left base _
    _ = _ := by rw [← Nat.pow_mul, Nat.pow_add (2 : ℕ) h 4, Nat.mul_comm 16]

/-- A finite pool of exceptional elements has at most the box dimension. -/
theorem segment_pool_lt [DecidableEq H] {T A : Set H} {pool : Finset H}
    (hm : 2 ≤ m) (hyp : Hyp T A m pool) :
    pool.card < 6*m^2*segmentN m + 1 :=
  pool_of_seed (n := segmentN m) hm (by unfold segmentN; positivity) hyp
    (fun _ _ _ _ size u => segment_seed hm hyp size u)

/-- The relative version needs only one direction of translation invariance. -/
theorem segment_relative_bound (hh : 3 ≤ h) (T A : Set H)
    (shift : ∀ g, {n | n ∈ T ∧ n - g ∉ T}.Finite) (base : (T \ h • A).Finite) :
    let E := {a | a ∈ A ∧ (T \ (2*h-1) • (A \ {a})).Infinite}
    E.Finite ∧ E.ncard ≤ 6*(h-1)^2*segmentN (h-1) ∧
      Nat.clog 2 (Nat.clog 2 E.ncard) ≤
        Nat.clog 2 (segmentL (h-1)) + Nat.clog 2 (segmentA (h-1)+1) + 5 := by
  classical
  obtain ⟨fin, sz⟩ := relative_from_pool hh T A shift base
    (fun _ hyp => segment_pool_lt (by omega) hyp)
  have bound := Nat.le_of_lt_succ sz
  exact ⟨fin, bound, segment_clog_rate (by omega : 2 ≤ h-1) bound⟩

/-- Explicit bounds for sets invariant under translations up to finite
symmetric differences. -/
theorem segment_uniform_rate (hh : 3 ≤ h) (T A : Set H)
    (diff : ∀ g : H, ((T + {g}) ∆ T).Finite) (base : (T \ h • A).Finite) :
    let E := {a | a ∈ A ∧ (T \ (2*h-1) • (A \ {a})).Infinite}
    E.Finite ∧ E.ncard ≤ 6*(h-1)^2*segmentN (h-1) ∧
      Nat.clog 2 (Nat.clog 2 E.ncard) ≤
        Nat.clog 2 (segmentL (h-1)) + Nat.clog 2 (segmentA (h-1)+1) + 5 :=
  segment_relative_bound hh T A (shift_of_symm_diff diff) base

/-- The same quantitative estimate for translatable semigroups. -/
theorem segment_semigroup_rate (hh : 3 ≤ h) (T A : Set H)
    (closed : ∀ a ∈ T, ∀ b ∈ T, a+b ∈ T) (diff : T - T = Set.univ)
    (shift : ∀ a ∈ T, (T \ (T + {a})).Finite) (base : (T \ h • A).Finite) :
    let E := {a | a ∈ A ∧ (T \ (2*h-1) • (A \ {a})).Infinite}
    E.Finite ∧ E.ncard ≤ 6*(h-1)^2*segmentN (h-1) ∧
      Nat.clog 2 (Nat.clog 2 E.ncard) ≤
        Nat.clog 2 (segmentL (h-1)) + Nat.clog 2 (segmentA (h-1)+1) + 5 :=
  segment_relative_bound hh T A (translatable closed diff shift) base

/-- A uniform h+4 estimate for the relative exceptional set. -/
theorem segment_relative_four (hh : 3 ≤ h) (T A : Set H)
    (shift : ∀ g, {n | n ∈ T ∧ n - g ∉ T}.Finite) (base : (T \ h • A).Finite) :
    let E := {a | a ∈ A ∧ (T \ (2*h-1) • (A \ {a})).Infinite}
    E.Finite ∧ Nat.clog 2 (Nat.clog 2 E.ncard) ≤ h+4 := by
  obtain ⟨fin, sz⟩ := relative_bound hh T A shift base
  have scalar := sz.trans_le (pool_size (by omega : 2 ≤ h-1))
  rw [Nat.sub_add_cancel (by omega : 1 ≤ h)] at scalar
  exact ⟨fin, segment_four hh scalar (segment_relative_bound hh T A shift base).2.1⟩

/-- All deletions of an asymptotic basis of ℕ that leave infinitely many
omissions at order 2h−1 are counted, including essential elements. -/
theorem segment_nat_rate (hh : 3 ≤ h) (A : Set ℕ) (base : (Set.univ \ h • A).Finite) :
    let E := {a | a ∈ A ∧ (Set.univ \ (2*h-1) • (A \ {a})).Infinite}
    E.Finite ∧ E.ncard ≤ 6*(h-1)^2*segmentN (h-1) ∧
      Nat.clog 2 (Nat.clog 2 E.ncard) ≤
        Nat.clog 2 (segmentL (h-1)) + Nat.clog 2 (segmentA (h-1)+1) + 5 :=
  nat_transfer (fun n => n ≤ 6*(h-1)^2*segmentN (h-1) ∧ Nat.clog 2 (Nat.clog 2 n) ≤
        Nat.clog 2 (segmentL (h-1)) + Nat.clog 2 (segmentA (h-1)+1) + 5)
    A base (segment_uniform_rate hh _ _ nat_translate)

/-- The uniform h+4 estimate for asymptotic bases of ℕ. -/
theorem segment_nat_four (hh : 3 ≤ h) (A : Set ℕ) (base : (Set.univ \ h • A).Finite) :
    let E := {a | a ∈ A ∧ (Set.univ \ (2*h-1) • (A \ {a})).Infinite}
    E.Finite ∧ Nat.clog 2 (Nat.clog 2 E.ncard) ≤ h+4 := by
  obtain ⟨fin, scalar⟩ := nat_rate hh A base
  exact ⟨fin, segment_four hh scalar (segment_nat_rate hh A base).2.1⟩

end GrekosScalar
