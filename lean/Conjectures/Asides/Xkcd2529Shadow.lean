import Conjectures.Asides.Xkcd2529Polys

/-! # Reading an integer count from a footprint series with earlier sites blocked -/

namespace MarbleWalk.Sweep
open PowerSeries
noncomputable section

def observed (P : Path) : Series →+ PowerSeries ℤ where
  toFun f := PowerSeries.mk fun n => (mass (ink P * co n f) : ℤ)
  map_zero' := by
    apply PowerSeries.ext
    intro n
    rw [coeff_mk,map_zero,map_zero,mul_zero,map_zero,Int.ofNat_zero]
  map_add' f g := by
    apply PowerSeries.ext
    intro n
    rw [coeff_mk,map_add,map_add,coeff_mk,coeff_mk,mul_add,map_add,Int.natCast_add]

theorem observe (P : Path) (n : ℕ) (f : Series) :
    coeff n (observed P f) = (mass (ink P * co n f) : ℤ) := coeff_mk n (fun i => (mass (ink P * co i f) : ℤ))

theorem observe_one {P : Path} (h : P.Nodup) : observed P 1 = 1 := by
  apply PowerSeries.ext
  intro n
  rw [observe,co,coeff_one,coeff_one]
  split <;> simp [h]

theorem observe_bad {P : Path} (h : ¬P.Nodup) (f : Series) : observed P f = 0 := by
  apply PowerSeries.ext
  intro n
  rw [observe,ink_bad h,zero_mul,map_zero,map_zero,Int.ofNat_zero]

theorem observe_add (P w : Path) (f : Series) :
    observed P (liftT (ink w) * f) = observed (P++w) f := by
  apply PowerSeries.ext
  intro n
  rw [observe,observe,co,liftT,coeff_C_mul,ink_append,mul_assoc]

theorem observe_shift (P : Path) (f : Series) (j : ℕ) :
    observed P (X^j * f) = X^j * observed P f := by
  apply PowerSeries.ext
  intro n
  rw [observe,co,coeff_X_pow_mul',coeff_X_pow_mul']
  split
  · rw [observe]
  simp

def readAt (q : Poly) (n : ℕ) (P : Path) : Series →+ ℤ where
  toFun f := coeff n (poly q * observed P f)
  map_zero' := by simp
  map_add' f g := by simp [mul_add]

theorem read_one (q : Poly) (n : ℕ) {P : Path} (h : P.Nodup) :
    readAt q n P 1 = atDeg q n := by
  change coeff n (poly q * observed P 1) = _
  rw [observe_one h,mul_one,poly_at]

theorem read_bad (q : Poly) (n : ℕ) {P : Path} (h : ¬P.Nodup) (f : Series) :
    readAt q n P f = 0 := by
  change coeff n (poly q * observed P f) = _
  rw [observe_bad h,mul_zero,map_zero]

theorem read_shift (q : Poly) (n j : ℕ) (P : Path) (f : Series) :
    readAt q n P (X^j * f) = if j ≤ n then readAt q (n-j) P f else 0 := by
  change coeff n (poly q * observed P (X^j * f)) = _
  rw [observe_shift,mul_left_comm,coeff_X_pow_mul']
  rfl

theorem read_letter (q : Poly) (n : ℕ) (P : Path) (d : Axis) (l : ℕ) (c : Letter) (f : Series) :
    readAt q n P (liftT (d.letter l c) * f) =
      ((d.letters c).map fun w => readAt q n (P++shift (d.pos l) w) f).sum := by
  unfold Axis.letter
  induction d.letters c with
  | nil => simp
  | cons w ws ih =>
    rw [List.map_cons,List.sum_cons,map_add,add_mul,map_add,ih,List.map_cons,List.sum_cons]
    change coeff n (poly q * observed P (liftT (ink (shift (d.pos l) w)) * f)) + _ = _
    rw [observe_add]
    rfl

end
end MarbleWalk.Sweep
