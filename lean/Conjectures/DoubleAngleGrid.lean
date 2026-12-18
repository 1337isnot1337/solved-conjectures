import Conjectures.DoubleAnglePieces

/-! Subdivision of parallelograms into grids and of similar triangles
by lines parallel to their sides. -/

namespace DoubleAngle
noncomputable section

@[simp] theorem sm_zero (x : P) : sm 0 x = 0 := by ext <;> simp [sm]
@[simp] theorem sm_one (x : P) : sm 1 x = x := by ext <;> simp [sm]
theorem sm_add (a b : ℝ) (x : P) : sm (a+b) x = sm a x + sm b x := by
  ext <;> simp [sm,add_mul]
theorem sm_mul (a b : ℝ) (x : P) : sm a (sm b x) = sm (a*b) x := by
  ext <;> simp [sm,mul_assoc]

theorem split_h (p x y : P) (a b : ℝ) (e : Edge) :
    cell p (sm a x) y e + cell (p+sm a x) (sm b x) y e = cell p (sm (a+b) x) y e := by
  have h := e.line p (p+sm a x) (p+sm (a+b) x) (by simp [sm,det]; ring)
  have k := e.line (p+sm (a+b) x+y) (p+sm a x+y) (p+y) (by simp [sm,det]; ring)
  simp only [cell,quad]
  rw [add_assoc p (sm a x) (sm b x),← sm_add,← h,← k,e.flip (p+sm a x+y) (p+sm a x)]
  ring

theorem split_v (p x y : P) (a b : ℝ) (e : Edge) :
    cell p x (sm a y) e + cell (p+sm a y) x (sm b y) e = cell p x (sm (a+b) y) e := by
  have h := e.line (p+x) (p+x+sm a y) (p+x+sm (a+b) y) (by simp [sm,det]; ring)
  have k := e.line (p+sm (a+b) y) (p+sm a y) p (by simp [sm,det]; ring)
  simp only [cell,quad]
  rw [show p+sm a y+x = p+x+sm a y by abel,
    add_assoc (p+x) (sm a y),add_assoc p (sm a y),← sm_add,← h,← k,
    e.flip (p+sm a y) (p+x+sm a y)]
  ring

theorem grid {s : Tile} {x y : P} (h : Basic s x y) (m n : ℕ) (p : P) :
    Pieces s (cell p (sm m x) (sm n y)) := by
  have row (q : P) : Pieces s (cell q (sm m x) y) := by
    induction m with
    | zero =>
      refine (empty s).congr fun e => ?_
      simp only [cell,quad,Nat.cast_zero,sm_zero,add_zero,e.zero]
      rw [e.flip (q+y) q]
      ring
    | succ m ih =>
      refine (ih.join (basic_cell h (q+sm m x))).congr fun e => ?_
      simpa only [Nat.cast_succ,sm_one] using split_h q x y m 1 e
  induction n with
  | zero =>
    refine (empty s).congr fun e => ?_
    simp only [cell,quad,Nat.cast_zero,sm_zero,add_zero,e.zero]
    rw [e.flip (p+sm m x) p]
    ring
  | succ n ih =>
    refine (ih.join (row (p+sm n y))).congr fun e => ?_
    simpa only [Nat.cast_succ,sm_one] using split_v p (sm m x) y n 1 e

theorem strip (p x y : P) (r : ℝ) (e : Edge) :
    cell p x (sm r y) e + tri (p+sm r y) (p+sm r y+x) (p+sm r y+y) e +
      tri (p+x) (p+x+sm r x) (p+x+sm r y) e =
    tri p (p+sm (r+1) x) (p+sm (r+1) y) e := by
  have h := e.line p (p+x) (p+sm (r+1) x) (by simp [sm,det]; ring)
  have k := e.line (p+sm (r+1) y) (p+sm r y) p (by simp [sm,det]; ring)
  have l := e.line (p+sm (r+1) x) (p+x+sm r y) (p+sm (r+1) y) (by simp [sm,det]; ring)
  simp only [cell,quad,tri,face]
  rw [show p+x+sm r x = p+sm (r+1) x by rw [sm_add,sm_one]; abel,
    show p+sm r y+y = p+sm (r+1) y by rw [sm_add,sm_one]; abel,
    show p+sm r y+x = p+x+sm r y by abel,
    ← h,← k,← l,e.flip (p+x+sm r y) (p+x),e.flip (p+sm r y) (p+x+sm r y)]
  ring

theorem similar {s : Tile} {x y : P} (h : Basic s x y) (n : ℕ) (p : P) :
    Pieces s (tri p (p+sm n x) (p+sm n y)) := by
  induction n generalizing p with
  | zero =>
    refine (empty s).congr fun e => ?_
    simp [tri,face,e.zero]
  | succ n ih =>
    have a := grid h 1 n p
    rw [Nat.cast_one,sm_one] at a
    refine ((a.join (basic_tri h (p+sm n y))).join (ih (p+x))).congr fun e => ?_
    simpa only [Nat.cast_succ] using strip p x y n e

end
end DoubleAngle
