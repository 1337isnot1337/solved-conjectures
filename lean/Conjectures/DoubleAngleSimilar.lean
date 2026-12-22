import Conjectures.DoubleAngleFrame

/-! The seven similar triangles, measured in the Cartesian frame. -/

namespace DoubleAngle.Param
noncomputable section
variable (p : Param)
attribute [local simp] A B C M Q R S L P₀ V X Y Z j w east sm sq sideSq cross det
  real_a real_b real_c real_y real_z real_g real_v
set_option maxHeartbeats 2000000

theorem pieceOPR : Pieces p.shape (tri 0 p.P₀ p.R) := by
  refine big (x := p.a) (y := p.b) (z := p.c) p.va ?_ ?_ ?_ ?_ ?_
  · change lengths _ _ _ = lengths p.a p.b p.c
    exact rfl
  all_goals simp [shape]
  all_goals ring_nf
  all_goals rw [p.height_sq]
  all_goals ring

theorem piecePQR : Pieces p.shape (tri p.P₀ p.Q p.R) := by
  refine big (x := p.c) (y := p.b) (z := p.a) p.vb ?_ ?_ ?_ ?_ ?_
  · change lengths _ _ _ = lengths p.a p.b p.c
    exact (swap _ _ _).trans (cycL _ _ _)
  all_goals simp [shape]
  all_goals ring_nf
  all_goals rw [p.height_sq]
  all_goals ring

theorem pieceORS : Pieces p.shape (tri 0 p.R p.S) := by
  refine big (x := p.a) (y := p.c) (z := p.b) p.vc ?_ ?_ ?_ ?_ ?_
  · change lengths _ _ _ = lengths p.a p.b p.c
    exact (swap _ _ _).trans ((cycL _ _ _).trans (cycL _ _ _))
  all_goals simp [shape]
  all_goals ring_nf
  all_goals rw [p.height_sq]
  all_goals ring

theorem pieceOVY : Pieces p.shape (tri 0 p.V p.Y) := by
  refine big (x := p.a) (y := p.c) (z := p.b) p.va ?_ ?_ ?_ ?_ ?_
  · change lengths _ _ _ = lengths p.a p.b p.c
    exact (swap _ _ _).trans ((cycL _ _ _).trans (cycL _ _ _))
  all_goals simp [shape]
  all_goals ring_nf
  all_goals rw [p.height_sq]
  all_goals ring

theorem pieceVXY : Pieces p.shape (tri p.V p.X p.Y) := by
  refine big (x := p.b) (y := p.c) (z := p.a) p.vc ?_ ?_ ?_ ?_ ?_
  · change lengths _ _ _ = lengths p.a p.b p.c
    exact cycL _ _ _
  all_goals simp [shape]
  all_goals ring_nf
  all_goals rw [p.height_sq]
  all_goals ring

theorem pieceOZL : Pieces p.shape (tri 0 p.Z p.L) := by
  refine big (x := p.a) (y := p.b) (z := p.c) p.vy ?_ ?_ ?_ ?_ ?_
  · change lengths _ _ _ = lengths p.a p.b p.c
    exact rfl
  all_goals simp [shape]
  all_goals ring_nf
  all_goals rw [p.height_sq]
  all_goals ring

theorem pieceOLM : Pieces p.shape (tri 0 p.L p.M) := by
  refine big (x := p.a) (y := p.c) (z := p.b) p.vz ?_ ?_ ?_ ?_ ?_
  · change lengths _ _ _ = lengths p.a p.b p.c
    exact (swap _ _ _).trans ((cycL _ _ _).trans (cycL _ _ _))
  all_goals simp [shape]
  all_goals ring_nf
  all_goals rw [p.height_sq]
  all_goals ring

end
end DoubleAngle.Param
