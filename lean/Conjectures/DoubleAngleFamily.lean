import Conjectures.DoubleAngleAssembly

/-! The ceiling parameter and the integer scale, including the two
explicit tilings with the stated sides and tile counts. -/

namespace DoubleAngle
noncomputable section

def width (u v : ℕ) := (v-u) - (v-u)^2/v
def scale (u v : ℕ) := u+v+width u v

theorem floor_lt {u v : ℕ} (hu : 0 < u) (h : u < v) :
    (v-u)^2/v < v-u := by
  rw [Nat.div_lt_iff_lt_mul (hu.trans h),pow_two]
  exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)

theorem scale_eq {u v : ℕ} (hu : 0 < u) (h : u < v) :
    scale u v = 2*v - (v-u)^2/v := by
  have := floor_lt hu h
  unfold scale width
  omega

theorem ceiling {u v : ℕ} (hu : 0 < u) (h : u < v) :
    u*(v-u) ≤ v*width u v ∧ v*(width u v - 1) < u*(v-u) := by
  let k := (v-u)^2/v
  have hv := hu.trans h
  have lt : k < v-u := floor_lt hu h
  have b : v*k ≤ (v-u)^2 := Nat.mul_div_le _ _
  have a : (v-u)^2 < (k+1)*v := (Nat.div_lt_iff_lt_mul hv).mp (Nat.lt_succ_self k)
  have e : v*(v-u) = u*(v-u)+(v-u)^2 := by
    rw [pow_two,← Nat.add_mul,Nat.add_sub_of_le h.le]
  change u*(v-u) ≤ v*(v-u-k) ∧ v*(v-u-k-1) < u*(v-u)
  rw [Nat.mul_sub v (v-u-k),Nat.mul_sub v (v-u),Nat.mul_one]
  rw [Nat.succ_mul,Nat.mul_comm k v] at a
  have := Nat.mul_pos hu (Nat.sub_pos_of_lt h)
  omega

def Tiled (a b c base leg count : ℕ) : Prop :=
  ∃ T : Triangle, sideSq T.a T.b = (base:ℝ)^2 ∧
    sideSq T.a T.c = (leg:ℝ)^2 ∧ sideSq T.b T.c = (leg:ℝ)^2 ∧
      ∃ area : ℝ, Tiling ⟨lengths a b c,area⟩ T count

theorem measured (p : Param) :
    Tiled p.a p.b p.c (p.g*p.v*p.b) (p.g*p.u*p.b) (p.b*p.g^2) := by
  refine ⟨⟨p.A,p.B,p.C⟩,?_,?_,?_,p.shape.area,p.target_tiling⟩
  · push_cast; exact p.outer_sides.1
  · push_cast; exact p.outer_sides.2.1
  · push_cast; exact p.outer_sides.2.2

theorem family (u v : ℕ) (hu : 0 < u) (h : u < v) (hl : v < 2*u)
    (hb : u*v < v^2-u^2) :
    let b := v^2-u^2
    let g := scale u v
    0 < g ∧ g ≤ 2*v ∧ Tiled (u^2) b (u*v) (g*v*b) (g*u*b) (b*g^2) := by
  have t := floor_lt hu h
  let p : Param := ⟨u,v,width u v,hu,h,hl,hb,by unfold width; omega,(ceiling hu h).1,
    Nat.sub_le _ _⟩
  exact ⟨by dsimp [scale,width]; omega,(scale_eq hu h).le.trans (Nat.sub_le _ _), measured p⟩

theorem strict_counterexample :
    Nat.Coprime 4 7 ∧ 4 < (7:ℕ) ∧ 7 < (2*4:ℕ) ∧
    (4-1)/(7-4)+1 < (13:ℕ) ∧ scale 4 7 = 13 ∧ 13 < 2*(7:ℕ) ∧
    Tiled 16 33 28 3003 1716 5577 :=
  ⟨by decide,by decide,by decide,by decide,by decide,by decide,
    (family 4 7 (by decide) (by decide) (by decide) (by decide)).2.2⟩

theorem threshold_example : scale 3 5 = 10 ∧ Tiled 9 16 15 800 480 1600 :=
  ⟨by decide,(family 3 5 (by decide) (by decide) (by decide) (by decide)).2.2⟩

theorem primitive (u : ℕ) (h : 3 ≤ u) :
    let v := 2*u-1
    Nat.Coprime u v ∧ u < v ∧ v < 2*u ∧ u*v < v^2-u^2 := by
  intro v
  have hv : v+1 = 2*u := by unfold v; omega
  refine ⟨?_,by omega,by omega,?_⟩
  · apply Nat.coprime_iff_gcd_eq_one.mpr
    apply Nat.eq_one_of_dvd_one
    have a := Nat.dvd_sub (dvd_mul_of_dvd_right (Nat.gcd_dvd_left u v) 2) (Nat.gcd_dvd_right u v)
    rwa [show 2*u-v=1 by omega] at a
  · have e : u*v+u^2 < v^2 := by
      nlinarith [Nat.mul_le_mul_left u h,congrArg (· * u) hv,congrArg (· * v) hv]
    omega

end
end DoubleAngle
