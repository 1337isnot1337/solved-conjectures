import HookCubic

/-!
# A uniform bound for the differences at five cells

Write r = L+2 and y = D+1-2k. The five numerator shifts are r+d
with ∑ d = 0. Expanding through the pairs gives a lower bound with
leading term 6y(5r²-y²-M), where M is the sum of (2d)².
-/

namespace HookAudit.Five

def total (c : Curve) (A : List ℤ) (u : ℤ) :=
  (A.map fun d => ext c.value (u-d)).sum

def moment (A : List ℤ) (j : ℕ) := (A.map fun d => (2*d)^j).sum

private def mainTerm (A : List ℤ) (z : ℤ) :=
  A.length * z^3 - 3*z^2*moment A 1 + 3*z*moment A 2 - moment A 3

private def linear (A : List ℤ) (z : ℤ) := A.length * z - moment A 1

private theorem estimate {c : Curve} (h : c.bounds) (A : List ℤ) (u z : ℤ)
    (eq : 2*u+c.s = z) (lo : ∀ d ∈ A, -10 ≤ z-2*d) :
    mainTerm A z - 144*linear A z - 2512*A.length ≤ total c A u ∧
    total c A u ≤ mainTerm A z + 36*linear A z + 2512*A.length := by
  induction A with
  | nil => simp [mainTerm,linear,moment,total]
  | cons d A ih =>
    obtain ⟨l,r⟩ := ih (fun x hx => lo x (List.mem_cons_of_mem d hx))
    have e := envelope h (u-d) (by have := lo d List.mem_cons_self; omega)
    rw [show 2*(u-d)+c.s=z-2*d by omega] at e
    simp only [mainTerm,linear,moment,total,List.map_cons,List.sum_cons,List.length_cons,
      Nat.cast_add,Nat.cast_one] at l r ⊢
    exact ⟨by linarith only [l,e.1],by linarith only [r,e.2]⟩

private theorem outer (r z M T : ℤ) (large : 22 ≤ r) (lo : -2 ≤ z) (hi : z ≤ 2*r)
    (m0 : 0 ≤ M) (m1 : M ≤ 200) (t : -1440 ≤ T) :
    0 ≤ (z+2*r)^3 - 144*(z+2*r) - 2512 -
      (5*z^3 + 3*z*M - T + 36*(5*z) + 2512*5) := by
  have r0 : 0 ≤ r := by omega
  have sq : 484 ≤ r^2 := by nlinarith
  have base : 6*r^3 ≥ 2136*r + 16512 := by
    nlinarith [mul_le_mul_of_nonneg_right sq r0]
  have zm : z*M ≤ 400*r := by
    nlinarith [mul_le_mul_of_nonneg_right hi m0,mul_le_mul_of_nonneg_left m1 r0]
  have main : 6*r^3 ≤ (z+2*r)^3-5*z^3 := by
    by_cases pos : 0 ≤ z
    · have u : 0 ≤ 12*r^2 + 6*r*z - 4*z^2 := by
        nlinarith [mul_le_mul_of_nonneg_right hi pos,mul_le_mul_of_nonneg_right hi r0]
      nlinarith [mul_nonneg u pos, mul_nonneg (sq_nonneg r) r0]
    · have a : 0 ≤ 6*r*z^2 - 4*z^3 := by
        nlinarith [mul_nonneg r0 (sq_nonneg z),
          mul_nonpos_of_nonpos_of_nonneg (lt_of_not_ge pos).le (sq_nonneg z)]
      nlinarith [mul_nonneg (show 0 ≤ 2*r + 12*z by omega) (sq_nonneg r)]
  linarith

private theorem central (r y M : ℤ) (large : 22 ≤ r) (lo : 1 ≤ y)
    (hi : y ≤ r) (prod : 216 ≤ r*y) (m1 : M ≤ 200) :
    0 ≤ 6*y*(5*r^2-y^2-M) - 2700*r - 40192 := by
  have r0 : 0 ≤ r := by omega
  have y0 : 0 ≤ y := by omega
  have sq : 484 ≤ r^2 := by nlinarith
  have h : 21*r^2 ≤ 6*(5*r^2-y^2-M) := by
    nlinarith [mul_le_mul_of_nonneg_right hi y0,mul_le_mul_of_nonneg_right hi r0]
  nlinarith [mul_le_mul_of_nonneg_right prod r0,mul_le_mul_of_nonneg_left h y0]

structure Tail where
  curve : Curve
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  e : ℤ

def Tail.one (t : Tail) := [t.a,t.b,t.c,t.d,t.e]

def Tail.two (t : Tail) :=
  [t.a+t.b,t.a+t.c,t.a+t.d,t.a+t.e,t.b+t.c,t.b+t.d,t.b+t.e,t.c+t.d,t.c+t.e,t.d+t.e]

def Tail.data (t : Tail) :=
  (∀ d ∈ t.one, d ≤ 3) ∧ (∀ d ∈ t.two, d ≤ 5) ∧
  moment t.one 1 = 0 ∧ moment t.two 1 = 0 ∧
  0 ≤ moment t.one 2 ∧ moment t.one 2 ≤ 200 ∧ -1440 ≤ moment t.one 3 ∧
  moment t.two 2 = 3 * moment t.one 2 ∧ moment t.two 3 = moment t.one 3

instance (t : Tail) : Decidable t.data := by unfold Tail.data; infer_instance

def gap (t : Tail) (r k : ℤ) :=
  ext t.curve.value k - total t.curve t.one (k-r) + total t.curve t.two (k-2*r)


theorem large_row {t : Tail} (v : Valid t.curve) (a : t.data) (r y k : ℤ)
    (eq : 2*k+t.curve.s = 5*r-y) (pos : 1 ≤ y) (cut : r ≤ k+6)
    (big : 22 ≤ r) (far : 216 ≤ r*y) : 0 ≤ gap t r k := by
  obtain ⟨u,w,o,p,m0,m1,m2,q,s⟩ := a
  have low : -2 ≤ 3*r-y := by have := v.bounds.1; omega
  have lead := (envelope v.bounds k (by omega)).1
  rw [eq] at lead
  have neg := (estimate v.bounds t.one (k-r) (3*r-y) (by omega) (by
    intro d hd
    have := u d hd
    omega)).2
  rw [mainTerm,linear,o,show t.one.length=5 by rfl] at neg
  norm_num only [Nat.cast_ofNat,mul_zero,sub_zero] at neg
  unfold gap
  by_cases high : y ≤ r
  · have pair := (estimate v.bounds t.two (k-2*r) (r-y) (by omega) (by
      intro d hd
      have := w d hd
      omega)).1
    rw [mainTerm,linear,p,q,s,show t.two.length=10 by rfl] at pair
    norm_num only [Nat.cast_ofNat,mul_zero,sub_zero] at pair
    linarith only [pos,lead,neg,pair,central r y _ big pos high far m1]
  have pair : 0 ≤ total t.curve t.two (k-2*r) := by
    unfold total
    apply List.sum_nonneg
    intro x h
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp h
    exact nonneg v _
  have h := outer r (3*r-y) _ _ big low (by omega) m0 m1 m2
  rw [show 3*r-y+2*r=5*r-y by omega] at h
  linarith only [h,lead,neg,pair]

end HookAudit.Five
