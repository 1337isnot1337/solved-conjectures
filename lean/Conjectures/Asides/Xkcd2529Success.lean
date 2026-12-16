import Conjectures.Asides.Xkcd2529TransferRows

/-! # From the finite certificate to every coefficient -/

namespace MarbleWalk.Sweep
open PowerSeries
noncomputable section

def directional (d : Axis) : PowerSeries ℤ :=
  PowerSeries.mk fun n => (portion d.N d.v (n+2) : ℤ)

def whole (d : Axis) : PowerSeries ℤ :=
  X * PowerSeries.C ((space d.N).card : ℤ) + X^2 * directional d

theorem directional_at (d : Axis) (n : ℕ) :
    coeff n (directional d) = (portion d.N d.v (n+2) : ℤ) := coeff_mk n _

theorem whole_at (d : Axis) (n : ℕ) :
    coeff (n+1) (whole d) = (portion d.N d.v (n+1) : ℤ) := by
  rw [whole,map_add,coeff_succ_X_mul,coeff_C,coeff_X_pow_mul']
  cases n with
  | zero =>
    have h (w : Path) : alignedWith d.v d.N 1 w := by
      simp [alignedWith,beads,marks,parallel]
    simp [portion,h]
  | succ n => simp [directional_at]

theorem whole_match (d : Axis) (r n : ℕ) (hr : 6*n ≤ r) :
    coeff n (whole d) = coeff n (observed [] (d.val r 0 .start)) := by
  rw [observe,ink_nil,one_mul,Axis.val]
  cases n with
  | zero =>
    rw [Track.root,mul_assoc,Track.cW,map_zero]
    simp [whole,coeff_zero_eq_constantCoeff]
  | succ n => rw [whole_at,d.extreme n r (by omega)]

theorem certificate {d : Axis} {b : Band} {T : Table} {q p : Poly}
    (hs : b.safe) (hr : b.represents d) (hv : b.valid T q)
    (hp : (0,p) ∈ T .start) :
    poly q * whole d = poly p := by
  apply PowerSeries.ext
  intro n
  let r := 6*n+3
  have h : 0+3*(2*n+State.start.pending)+3 ≤ r := by
    change 0+3*(2*n+0)+3 ≤ 6*n+3
    omega
  have e := Band.valid_sound hs hr hv (b.empty d 0 .start) h p hp
  rw [poly_at,e]
  change _ = coeff n (poly q * observed [] (d.val r 0 .start))
  rw [coeff_mul,coeff_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  have := Finset.mem_antidiagonal.mp hi
  rw [whole_match d r _ (by unfold r;omega)]

theorem truncate {d : Axis} {q p : Poly} {c : ℕ}
    (hd : (space d.N).card = c)
    (h : poly q * whole d = poly p)
    {a : Poly} (ha : poly p = poly q * (X * PowerSeries.C (c:ℤ)) + X^2 * poly a) :
    poly q * directional d = poly a := by
  rw [whole,hd,mul_add,mul_left_comm (poly q) (X^2),ha] at h
  replace h := add_left_cancel h
  apply PowerSeries.ext
  intro n
  have e := congrArg (fun f : PowerSeries ℤ => coeff (n+2) f) h
  simpa only [coeff_X_pow_mul',Nat.le_add_left,ite_true,Nat.add_sub_cancel] using e

end
end MarbleWalk.Sweep
