import Conjectures.DoubleAngleBoxes

/-! Straight-line cancellations leave exactly the three target sides. -/

namespace DoubleAngle.Param
noncomputable section
variable (p : Param)
attribute [local simp] A B C M Q R S L P₀ V X Y Z j w east sm sq sideSq cross det
  real_a real_b real_c real_y real_z real_g real_v
set_option maxHeartbeats 2400000

theorem assembled : Pieces p.shape (tri p.A p.B p.C) := by
  have t := (((((((((p.pieceOPR.join p.piecePQR).join p.pieceORS).join p.pieceOVY).join p.pieceVXY).join p.pieceOZL).join p.pieceOLM).join p.pieceAQPM).join p.pieceVSBX).join p.pieceLZYC)
  refine t.congr fun e => ?_
  simp only [tri,face,quad]
  have hOPM := e.line 0 p.P₀ p.M (by simp)
  have hOVS := e.line 0 p.V p.S (by simp; ring)
  have hOZY := e.line 0 p.Z p.Y (by simp; ring)
  have hAQR := e.line p.A p.Q p.R (by simp)
  have hARS := e.line p.A p.R p.S (by simp)
  have hASB := e.line p.A p.S p.B (by simp)
  have hBXY := e.line p.B p.X p.Y (by simp; ring)
  have hBYC := e.line p.B p.Y p.C (by simp; ring)
  have hCLM := e.line p.C p.L p.M (by simp; ring)
  have hCMA := e.line p.C p.M p.A (by simp; ring)
  linarith only [hOPM,hOVS,hOZY,hAQR,hARS,hASB,hBXY,hBYC,hCLM,hCMA,
    e.flip p.P₀ p.R,e.flip p.R 0,e.flip p.V p.Y,e.flip p.L 0,e.flip p.Z p.L,e.flip p.V p.X,e.flip p.P₀ p.Q,e.flip 0 p.M,e.flip 0 p.S,e.flip 0 p.Y]

theorem exact_area :
    det p.A p.B p.C = ((p.b * p.g^2 : ℕ):ℝ) * p.shape.area := by
  simp [shape]
  ring

theorem target_tiling : Tiling p.shape ⟨p.A,p.B,p.C⟩ (p.b * p.g^2) := by
  have hg : 0 < p.g := by unfold g; have := p.hu; omega
  exact realize p.assembled p.area_pos (Nat.mul_pos p.vb (pow_pos hg _)) p.exact_area

theorem outer_sides :
    sideSq p.A p.B = ((p.g:ℝ)*p.v*p.b)^2 ∧
    sideSq p.A p.C = ((p.g:ℝ)*p.u*p.b)^2 ∧
    sideSq p.B p.C = ((p.g:ℝ)*p.u*p.b)^2 := by
  refine ⟨?_,?_,?_⟩
  all_goals simp
  all_goals ring_nf
  all_goals rw [p.height_sq]
  all_goals ring

end
end DoubleAngle.Param
