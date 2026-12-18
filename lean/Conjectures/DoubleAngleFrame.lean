import Conjectures.DoubleAngleScale
import Mathlib.Analysis.Real.Sqrt

/-! Cartesian coordinates for the dissection, with w and j reflected
in the horizontal axis. All widths and subdivision factors are integers. -/

namespace DoubleAngle
noncomputable section

structure Param where
  u : ℕ
  v : ℕ
  q : ℕ
  hu : 0 < u
  hv : u < v
  huge : v < 2*u
  order : u*v < v^2-u^2
  pos : 0 < q
  bot : u*(v-u) ≤ v*q
  top : q ≤ v-u

def east : P := (1,0)
namespace Param
variable (p : Param)

def a := p.u^2
def b := p.v^2-p.u^2
def c := p.u*p.v
def y := p.u*p.q
def z := p.v*p.q
def g := p.u+p.v+p.q

theorem va : 0 < p.a := pow_pos p.hu _
theorem vc : 0 < p.c := Nat.mul_pos p.hu (p.hu.trans p.hv)
theorem cb : p.c < p.b := p.order
theorem vb : 0 < p.b := p.vc.trans p.cb
theorem vy : 0 < p.y := Nat.mul_pos p.hu p.pos
theorem vz : 0 < p.z := Nat.mul_pos (p.hu.trans p.hv) p.pos
theorem ac : p.a < p.c := by
  unfold a c
  rw [pow_two]
  exact Nat.mul_lt_mul_of_pos_left p.hv p.hu
theorem yb : p.y < p.b := by
  have e := Nat.mul_le_mul_left p.u p.top
  rw [Nat.mul_sub] at e
  exact lt_of_le_of_lt (e.trans (Nat.sub_le _ _)) p.cb
theorem za : p.c ≤ p.z+p.a := by
  have h := p.bot
  rw [Nat.mul_sub] at h
  unfold c z a
  rw [pow_two]
  omega

def d : ℝ := p.v / (2*(p.u:ℝ))
def height := Real.sqrt (1-p.d^2)
def w : P := (p.d,p.height)
def j : P := (p.d,-p.height)
def shape : Tile := ⟨lengths p.a p.b p.c,(p.b:ℝ)*p.c*p.height⟩

theorem real_v : (p.v:ℝ) = 2*p.d*p.u := by
  have h : (0:ℝ) < p.u := by exact_mod_cast p.hu
  unfold d
  field_simp

theorem real_a : (p.a:ℝ) = (p.u:ℝ)^2 := by simp [a]
theorem real_b : (p.b:ℝ) = (p.v:ℝ)^2 - (p.u:ℝ)^2 := by
  unfold b
  rw [Nat.cast_sub (Nat.pow_le_pow_left p.hv.le _)]
  push_cast
  rfl
theorem real_c : (p.c:ℝ) = (p.u:ℝ)*p.v := by simp [c]
theorem real_y : (p.y:ℝ) = (p.u:ℝ)*p.q := by simp [y]
theorem real_z : (p.z:ℝ) = (p.v:ℝ)*p.q := by simp [z]
theorem real_g : (p.g:ℝ) = (p.u:ℝ)+p.v+p.q := by simp [g]

theorem altitude : 0 < 1-p.d^2 := by
  have hu : (0:ℝ) < p.u := by exact_mod_cast p.hu
  have hv : (p.v:ℝ) < 2*p.u := by exact_mod_cast p.huge
  have l : 0 ≤ p.d := by unfold d; positivity
  have h : p.d < 1 := by unfold d; exact (div_lt_one (by positivity)).mpr hv
  nlinarith

theorem height_sq : p.height ^ 2 = 1-p.d^2 := Real.sq_sqrt p.altitude.le
theorem area_pos : 0 < p.shape.area :=
  mul_pos (mul_pos (by exact_mod_cast p.vb) (by exact_mod_cast p.vc))
    (Real.sqrt_pos_of_pos p.altitude)

def M := sm (-(p.z:ℝ)*p.b) east
def A := p.M - sm ((p.b:ℝ)*p.c) p.w
def S := sm ((p.b:ℝ)*p.c) p.j
def B := p.S + sm ((p.b:ℝ)*p.c) east
def Y := sm ((p.a:ℝ)*p.b) p.w
def C := p.Y - sm ((p.y:ℝ)*p.b) p.j
def P₀ := sm (-(p.a:ℝ)^2) east
def Q := p.P₀ - sm ((p.b:ℝ)*p.c) p.w
def R := p.Q + sm ((p.b:ℝ)^2) east
def V := sm ((p.a:ℝ)^2) p.j
def X := p.V + sm ((p.b:ℝ)*p.c) east
def Z := sm ((p.a:ℝ)*p.y) p.w
def L := p.Z - sm ((p.y:ℝ)*p.b) p.j

end Param
end
end DoubleAngle
