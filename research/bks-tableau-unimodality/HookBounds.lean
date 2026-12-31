import HookQuartic

/-!
# The quartic estimate for tails of size six

Put r = 2L+5, y = D+1-2k. With a_i = i-ν_i the shifts of the
numerator are L+a_i. The moments below use 2a_i-5, whose sum is
zero. The last subtraction accounts for the one triple of shifts
that can reach the upper end of the first half.
-/

namespace HookAudit.Six

open Five (ext)

def total (c : Curve) (A : List ℤ) (u : ℤ) :=
  (A.map fun d => ext c.value (u-d)).sum

def moment (A : List ℤ) (w : ℤ) (j : ℕ) := (A.map fun d => (2*d-w)^j).sum

private def mainTerm (A : List ℤ) (w z : ℤ) :=
  A.length * z^4 - 4*z^3*moment A w 1 + 6*z^2*moment A w 2 -
    4*z*moment A w 3 + moment A w 4

private def quad (A : List ℤ) (w z : ℤ) := A.length * z^2 - 2*z*moment A w 1 + moment A w 2

private theorem estimate {c : Curve} (h : c.bounds) (A : List ℤ) (u w z : ℤ)
    (eq : 2*u+c.s = z+w) (lo : ∀ d ∈ A, -12 ≤ z+w-2*d) :
    mainTerm A w z - 400*quad A w z - 108000*A.length ≤ total c A u ∧
    total c A u ≤ mainTerm A w z + 64*quad A w z + 108000*A.length := by
  induction A with
  | nil => simp [mainTerm,quad,moment,total]
  | cons d A ih =>
    obtain ⟨l,r⟩ := ih (fun x hx => lo x (List.mem_cons_of_mem d hx))
    have e := envelope h (u-d) (by have := lo d List.mem_cons_self; omega)
    rw [show 2*(u-d)+c.s=z+w-2*d by omega] at e
    simp only [mainTerm,quad,moment,total,List.map_cons,List.sum_cons,List.length_cons,
      Nat.cast_add,Nat.cast_one] at l r ⊢
    exact ⟨by linarith only [l,e.1],by linarith only [r,e.2]⟩

private theorem outer (r z M T U : ℤ) (large : 75 ≤ r) (lo : -2 ≤ z) (hi : z ≤ r)
    (m0 : 0 ≤ M) (m1 : M ≤ 310) (t : -2880 ≤ T) (tp : T ≤ 0) (u : U ≤ 53734) :
    0 ≤ (z+r)^4 - 400*(z+r)^2 - 108000 -
      (6*z^4 + 6*z^2*M - 4*z*T + U + 64*(6*z^2+M) + 108000*6) - 276480 := by
  have r0 : 0 ≤ r := by omega
  have sq : 5625 ≤ r^2 := by nlinarith
  have fourth : 5625*r^2 ≤ r^4 := by
    linarith only [mul_le_mul_of_nonneg_right sq (sq_nonneg r)]
  have zsq : z^2 ≤ r^2 := by
    linarith only [mul_nonneg (show 0 ≤ r+z by omega) (sub_nonneg.mpr hi)]
  have main : 17*r^4 ≤ 20*((z+r)^4-6*z^4) := by
    by_cases pos : 0 ≤ z
    · have q : 0 ≤ 6*r^2 - 5*z^2 := by linarith only [zsq,sq_nonneg r]
      linarith only [mul_nonneg q (sq_nonneg z),mul_nonneg (pow_nonneg r0 3) pos,
        mul_nonneg r0 (pow_nonneg pos 3),fourth,sq]
    have g : 0 ≤ -z := by omega
    have a := pow_le_pow_left₀ (show 0 ≤ 34*r by omega)
      (show 34*r ≤ 35*(z+r) by omega) 4
    have b := pow_le_pow_left₀ g (show -z ≤ 2 by omega) 4
    linarith only [a,b,fourth,sq]
  have zm := mul_le_mul zsq m1 m0 (sq_nonneg r)
  have rm := mul_le_mul_of_nonneg_left t r0
  have zz := mul_le_mul_of_nonpos_right hi tp
  have r2 := pow_le_pow_left₀ (show 0 ≤ z+r by omega) (show z+r ≤ 2*r by omega) 2
  have r1 : 75*r ≤ r^2 := by linarith only [mul_le_mul_of_nonneg_right large r0]
  linarith only [zm,rm,zz,r2,zsq,m1,u,sq,fourth,r1,main]

private theorem central (r y M T U : ℤ) (large : 75 ≤ r) (lo : 1 ≤ y)
    (hi : y ≤ r) (prod : 732 ≤ r*y) (m0 : 0 ≤ M) (m1 : M ≤ 310)
    (t : -2880 ≤ T) (u : U ≤ M^2) :
    0 ≤ 24*r*y*(r^2-y^2-M)+10*y^4+18*M*y^2+4*T*y+3*(M^2-U) -
      400*(3*r-y)^2 - 64*(6*(2*r-y)^2+M) - 400*(15*(r-y)^2+4*M) - 2652480 := by
  have y0 : 0 ≤ y := by omega
  have r0 : 0 ≤ r := by omega
  have sq : 5625 ≤ r^2 := by nlinarith
  have cost : 24*r*M-4*T ≤ 2*r^3 := by
    linarith only [mul_le_mul_of_nonneg_left m1 r0,mul_le_mul_of_nonneg_right sq r0,
      t,large]
  have main : 11712*r^2 ≤ (22*r^3-24*r*y^2+10*y^3)*y := by
    by_cases h : 2*y ≤ r
    · have p := pow_le_pow_left₀ (show 0 ≤ 2*y by omega) h 2
      have a : 16*r^3 ≤ 22*r^3-24*r*y^2+10*y^3 := by
        linarith only [mul_le_mul_of_nonneg_left p r0,pow_nonneg y0 3]
      linarith only [mul_le_mul_of_nonneg_right a y0,
        mul_le_mul_of_nonneg_right prod (sq_nonneg r)]
    have b : 0 ≤ 14*r^2+14*r*y-10*y^2 := by
      linarith only [sq,mul_le_mul_of_nonneg_right hi y0,sq_nonneg y]
    have a : 8*r^3 ≤ 22*r^3-24*r*y^2+10*y^3 := by
      linarith only [mul_nonneg (sub_nonneg.mpr hi) b]
    have p : 1464 ≤ r*y := by
      linarith only [mul_le_mul_of_nonneg_left (show r ≤ 2*y by omega) r0,sq]
    linarith only [mul_le_mul_of_nonneg_right a y0,
      mul_le_mul_of_nonneg_right p (sq_nonneg r)]
  have a := pow_le_pow_left₀ (show 0 ≤ 3*r-y by omega) (show 3*r-y ≤ 3*r by omega) 2
  have b := pow_le_pow_left₀ (show 0 ≤ 2*r-y by omega) (show 2*r-y ≤ 2*r by omega) 2
  have d := pow_le_pow_left₀ (show 0 ≤ r-y by omega) (show r-y ≤ r by omega) 2
  linarith only [a,b,d,main,sq,m1,mul_nonneg m0 (sq_nonneg y),u,
    mul_le_mul_of_nonneg_right cost y0]

structure Tail where
  curve : Curve
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  e : ℤ
  f : ℤ

def Tail.one (t : Tail) := [t.a,t.b,t.c,t.d,t.e,t.f]

def Tail.two (t : Tail) :=
  [t.a+t.b,t.a+t.c,t.a+t.d,t.a+t.e,t.a+t.f,
   t.b+t.c,t.b+t.d,t.b+t.e,t.b+t.f,t.c+t.d,
   t.c+t.e,t.c+t.f,t.d+t.e,t.d+t.f,t.e+t.f]

def Tail.data (t : Tail) :=
  (∀ d ∈ t.one, d ≤ 6) ∧ (∀ d ∈ t.two, d ≤ 11) ∧
  moment t.one 5 1 = 0 ∧ moment t.two 10 1 = 0 ∧
  0 ≤ moment t.one 5 2 ∧ moment t.one 5 2 ≤ 310 ∧
  -2880 ≤ moment t.one 5 3 ∧ moment t.one 5 3 ≤ 0 ∧
  moment t.one 5 4 ≤ 53734 ∧ moment t.one 5 4 ≤ (moment t.one 5 2)^2 ∧
  moment t.two 10 2 = 4 * moment t.one 5 2 ∧ moment t.two 10 3 = 2 * moment t.one 5 3 ∧
  moment t.two 10 4 = 3*(moment t.one 5 2)^2 - 2*moment t.one 5 4

instance (t : Tail) : Decidable t.data := by unfold Tail.data; infer_instance

def gap (t : Tail) (L k : ℤ) :=
  ext t.curve.value k - total t.curve t.one (k-L) + total t.curve t.two (k-2*L)
    - ext t.curve.value (k-3*L-t.a-t.b-t.c)

theorem large_row {t : Tail} (v : Valid t.curve) (a : t.data) (L r y k : ℤ)
    (line : r = 2*L+5) (eq : 2*k+t.curve.s = 3*r-y)
    (pos : 1 ≤ y) (cut : L ≤ k+5) (three : k ≤ 3*L+t.a+t.b+t.c)
    (big : 75 ≤ r) (far : 732 ≤ r*y) : 0 ≤ gap t L k := by
  obtain ⟨u,w,o,p,m0,m1,m2,m3,m4,m5,q,s,z⟩ := a
  have low : -2 ≤ 2*r-y := by have := v.bounds.1; omega
  have lead := (envelope v.bounds k (by omega)).1
  rw [eq] at lead
  have last := before v (k-3*L-t.a-t.b-t.c) (by omega)
  have neg := (estimate v.bounds t.one (k-L) 5 (2*r-y) (by omega) (by
    intro d hd
    have := u d hd
    omega)).2
  rw [mainTerm,quad,o,show t.one.length=6 by rfl] at neg
  norm_num only [Nat.cast_ofNat,mul_zero,sub_zero] at neg
  unfold gap
  by_cases high : y ≤ r
  · have pair := (estimate v.bounds t.two (k-2*L) 10 (r-y) (by omega) (by
      intro d hd
      have := w d hd
      omega)).1
    rw [mainTerm,quad,p,q,s,z,show t.two.length=15 by rfl] at pair
    norm_num only [Nat.cast_ofNat,mul_zero,sub_zero] at pair
    linarith only [lead,neg,pair,last,central r y _ _ _ big pos high far m0 m1 m2 m5]
  have pair : 0 ≤ total t.curve t.two (k-2*L) := by
    unfold total
    apply List.sum_nonneg
    intro x h
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp h
    exact nonneg v _
  have h := outer r (2*r-y) _ _ _ big low (by omega) m0 m1 m2 m3 m4
  rw [show 2*r-y+r=3*r-y by omega] at h
  linarith only [h,lead,neg,pair,last]

end HookAudit.Six
