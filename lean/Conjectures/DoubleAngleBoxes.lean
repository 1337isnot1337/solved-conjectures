import Conjectures.DoubleAngleSimilar

/-! The three tiled parallelograms. The first two allow both choices
of grid orientation with the same long dimension. -/

namespace DoubleAngle.Param
noncomputable section
variable (p : Param)
attribute [local simp] A B C M Q R S L P₀ V X Y Z j w east sm sq sideSq cross det
  real_a real_b real_c real_y real_z real_g real_v
set_option maxHeartbeats 2000000

theorem gridEW : Basic p.shape (sm p.b east) (sm p.c p.w) := by
  have h1 : sq (sm p.b east) = (p.b:ℝ)^2 := by
    simp

  have h2 : sq (sm p.c p.w - sm p.b east) = (p.a:ℝ)^2 := by
    simp
    ring_nf
    rw [p.height_sq]
    ring
  have h3 : sq (sm p.c p.w) = (p.c:ℝ)^2 := by
    simp
    ring_nf
    rw [p.height_sq]
    ring
  constructor
  · rw [h1,h2,h3]
    change lengths _ _ _ = lengths p.a p.b p.c
    exact swap _ _ _
  · simp [shape]
    ring

theorem gridJE : Basic p.shape (sm p.b p.j) (sm p.c east) := by
  have h1 : sq (sm p.b p.j) = (p.b:ℝ)^2 := by
    simp
    ring_nf
    rw [p.height_sq]
    ring
  have h2 : sq (sm p.c east - sm p.b p.j) = (p.a:ℝ)^2 := by
    simp
    ring_nf
    rw [p.height_sq]
    ring
  have h3 : sq (sm p.c east) = (p.c:ℝ)^2 := by
    simp

  constructor
  · rw [h1,h2,h3]
    change lengths _ _ _ = lengths p.a p.b p.c
    exact swap _ _ _
  · simp [shape]
    ring

theorem gridEWrev : Basic p.shape (sm p.c east) (sm p.b p.w) := by
  have h1 : sq (sm p.c east) = (p.c:ℝ)^2 := by
    simp

  have h2 : sq (sm p.b p.w - sm p.c east) = (p.a:ℝ)^2 := by
    simp
    ring_nf
    rw [p.height_sq]
    ring
  have h3 : sq (sm p.b p.w) = (p.b:ℝ)^2 := by
    simp
    ring_nf
    rw [p.height_sq]
    ring
  constructor
  · rw [h1,h2,h3]
    change lengths _ _ _ = lengths p.a p.b p.c
    exact (cycL _ _ _).trans (cycL _ _ _)
  · simp [shape]
    ring

theorem gridJErev : Basic p.shape (sm p.c p.j) (sm p.b east) := by
  have h1 : sq (sm p.c p.j) = (p.c:ℝ)^2 := by
    simp
    ring_nf
    rw [p.height_sq]
    ring
  have h2 : sq (sm p.b east - sm p.c p.j) = (p.a:ℝ)^2 := by
    simp
    ring_nf
    rw [p.height_sq]
    ring
  have h3 : sq (sm p.b east) = (p.b:ℝ)^2 := by
    simp

  constructor
  · rw [h1,h2,h3]
    change lengths _ _ _ = lengths p.a p.b p.c
    exact (cycL _ _ _).trans (cycL _ _ _)
  · simp [shape]
    ring

theorem gridJW : Basic p.shape (sm p.b p.j) (sm p.a p.w) := by
  have h1 : sq (sm p.b p.j) = (p.b:ℝ)^2 := by
    simp
    ring_nf
    rw [p.height_sq]
    ring
  have h2 : sq (sm p.a p.w - sm p.b p.j) = (p.c:ℝ)^2 := by
    simp
    ring_nf
    rw [p.height_sq]
    ring
  have h3 : sq (sm p.a p.w) = (p.a:ℝ)^2 := by
    simp
    ring_nf
    rw [p.height_sq]
    ring
  constructor
  · rw [h1,h2,h3]
    change lengths _ _ _ = lengths p.a p.b p.c
    exact cycL _ _ _
  · simp [shape]
    ring

theorem pieceAQPM : Pieces p.shape (quad p.A p.Q p.P₀ p.M) := by
  have t := from_grid p.gridEW p.gridEWrev (p.z + p.a - p.c) (p.b-p.c) p.b p.c rfl rfl p.A
  have first : p.A + sm (((p.z+p.a-p.c : ℕ):ℝ) * p.b + ((p.b-p.c:ℕ):ℝ)*p.c) east = p.Q := by
    rw [Nat.cast_sub p.za, Nat.cast_sub p.cb.le,Nat.cast_add]
    ext <;> simp
    ring
  have second : p.Q + sm ((p.b:ℝ)*p.c) p.w = p.P₀ := by unfold Q; abel
  have third : p.A + sm ((p.b:ℝ)*p.c) p.w = p.M := by unfold A; abel
  unfold cell at t
  rwa [first,second,third] at t

theorem pieceVSBX : Pieces p.shape (quad p.V p.S p.B p.X) := by
  have t := from_grid p.gridJE p.gridJErev p.a (p.b-p.c) p.b p.c rfl rfl p.V
  have first : p.V + sm ((p.a:ℝ) * p.b + ((p.b-p.c:ℕ):ℝ)*p.c) p.j = p.S := by
    rw [Nat.cast_sub p.cb.le]
    ext <;> simp <;> ring
  unfold cell at t
  rw [first] at t
  exact t

theorem pieceLZYC : Pieces p.shape (quad p.L p.Z p.Y p.C) := by
  have t := grid p.gridJW p.y (p.b-p.y) p.L
  have first : p.L + sm ((p.y:ℝ)*p.b) p.j = p.Z := by unfold L; abel
  have second : p.Z + sm (((p.b-p.y : ℕ):ℝ)*p.a) p.w = p.Y := by
    rw [Nat.cast_sub p.yb.le]
    ext <;> simp <;> ring
  have third : p.L + sm (((p.b-p.y : ℕ):ℝ)*p.a) p.w = p.C := by
    unfold C L
    rw [← second]; abel
  unfold cell at t
  rwa [sm_mul,sm_mul,first,second,third] at t

end
end DoubleAngle.Param
