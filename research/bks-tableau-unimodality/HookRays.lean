import HookSeries

/-!
# A finite test on unbounded rays

For k at or above L-3 use u=k+3-L. The second parameter v measures
distance to the middle. With the constants below k+z=r*u+v. Increasing
v by 12 increases the leading term. Increasing u by 12 gives an affine
sequence once all the subtractions have entered.
-/

namespace HookAudit.Thin

structure Region where
  s : Series
  r : ℕ
  z : ℕ
  loss : List ℕ
  least : ℕ
  odd : Bool
  middle : Bool

def p3 : Region := ⟨b32,3,6,[1,5,6],4,false,false⟩
def p21 : Region := ⟨b31,3,7,[2,4,6],2,false,false⟩
def p111 : Region := ⟨b32,3,6,[3,4,5],1,false,false⟩
def p4 : Region := ⟨b432,2,4,[0,5,6,7],4,true,false⟩
def p31 : Region := ⟨b421,2,5,[1,4,6,7],3,false,true⟩
def p211 : Region := ⟨b421,2,5,[2,4,5,7],2,true,false⟩
def p1111 : Region := ⟨b432,2,4,[3,4,5,6],1,false,false⟩

def subterm (s : Series) (u j : ℕ) : ℤ := if j ≤ u then s.coeff (u-j) else 0

def charge (s : Series) (A : List ℕ) (u : ℕ) : ℤ := (A.map (subterm s u)).sum

def gap (p : Region) (u v : ℕ) : ℤ :=
  p.s.coeff (p.r*u+v-p.z) - charge p.s p.loss u +
    if p.middle = true ∧ v = 0 then 1 else 0

def fits (p : Region) (u v : ℕ) : Bool :=
  let x := p.r*u+v
  decide (p.z+1 ≤ x ∧ p.least + u + p.z ≤ x+3 ∧
    (p.odd = true → (x+3-p.z-u)%2 = 1))

private theorem curve_sub (s : Series) (A : List ℕ) (le : ∀ j ∈ A, j ≤ 7)
    (u : ℕ) (hi : 7 ≤ u) :
    charge s A (u+24) - 2*charge s A (u+12) + charge s A u =
      A.length * (2*(s.curve : ℤ)) := by
  induction A with
  | nil => simp [charge]
  | cons j l ih =>
    have h := le j List.mem_cons_self
    have recu := ih (fun k hk => le k (List.mem_cons_of_mem _ hk))
    have e := curve12 s (u-j)
    rw [show u-j+12=u+12-j by omega,show u-j+24=u+24-j by omega] at e
    simp only [charge,List.map_cons,List.sum_cons,subterm,ite_eq_left (h.trans hi),
      ite_eq_left (show j ≤ u+12 by omega),ite_eq_left (show j ≤ u+24 by omega),
      List.length_cons,Int.natCast_add,Int.natCast_one,add_mul,one_mul] at recu ⊢
    omega

variable {p : Region}

private theorem slope
    (shape : (p.r = 2 ∧ p.loss.length = 4) ∨ (p.r = 3 ∧ p.s.curve = 0))
    (le : ∀ j ∈ p.loss, j ≤ 7) (hz : p.z ≤ 7)
    (u v : ℕ) (big : 7 ≤ u) :
    gap p (u+24) v - 2*gap p (u+12) v + gap p u v = 0 := by
  have h := curve_sub p.s p.loss le u big
  unfold gap
  rcases shape with ⟨r,len⟩ | ⟨r,c⟩
  · rw [len] at h
    have hh := curve24 p.s (2*u+v-p.z)
    rw [r,show 2*(u+12)+v-p.z = 2*u+v-p.z+24 by omega,
      show 2*(u+24)+v-p.z = 2*u+v-p.z+48 by omega]
    omega
  · rw [c,Int.natCast_zero,mul_zero,mul_zero] at h
    have hh := curve36 p.s (3*u+v-p.z)
    rw [c,Int.natCast_zero,mul_zero] at hh
    rw [r,show 3*(u+12)+v-p.z = 3*u+v-p.z+36 by omega,
      show 3*(u+24)+v-p.z = 3*u+v-p.z+72 by omega]
    omega


private theorem all_uv
    (shape : (p.r = 2 ∧ p.loss.length = 4) ∨ (p.r = 3 ∧ p.s.curve = 0))
    (le : ∀ j ∈ p.loss, j ≤ 7) (hz : p.z ≤ 7) (lo : p.least + p.z ≤ 10)
    (base : ∀ u : Fin 19, ∀ v : Fin 22, fits p u.val v.val = true → 0 ≤ gap p u.val v.val)
    (step : ∀ u : Fin 12, ∀ v : Fin 22,
      gap p (u.val+7) v.val ≤ gap p (u.val+19) v.val)
    (u v : ℕ) (ok : fits p u v = true) : 0 ≤ gap p u v := by
  have r : p.r = 2 ∨ p.r = 3 := by omega
  have mono (x y : ℕ) (h : 7 ≤ x) (hy : y < 22) :
      gap p x y ≤ gap p (x+12) y := by
    induction x using Nat.strong_induction_on with
    | h x ih =>
      by_cases b : x < 19
      · have e := step ⟨x-7,by omega⟩ ⟨y,hy⟩
        simpa only [show x-7+7=x by omega,show x-7+19=x+12 by omega] using e
      have a := ih (x-12) (by omega) (by omega)
      have e := slope shape le hz (x-12) y (by omega)
      rw [show x-12+12=x by omega] at a
      rw [show x-12+12=x by omega,show x-12+24=x+12 by omega] at e
      omega
  induction v using Nat.strong_induction_on with
  | h v ih =>
    by_cases b : v < 22
    · clear ih
      induction u using Nat.strong_induction_on with
      | h u iu =>
        by_cases c : u < 19
        · exact base ⟨u,c⟩ ⟨v,b⟩ ok
        have f : fits p (u-12) v = true := by
          simp only [fits,decide_eq_true_eq] at ok ⊢
          rcases r with e|e <;> rw [e] at ok ⊢ <;>
            refine ⟨by omega,by omega,fun odd => ?_⟩ <;> have parity := ok.2.2 odd <;> omega
        have a := mono (u-12) v (by omega) b
        rw [show u-12+12=u by omega] at a
        exact (iu _ (by omega) f).trans a
    have f : fits p u (v-12) = true := by
      simp only [fits,decide_eq_true_eq] at ok ⊢
      rcases r with e|e <;> rw [e] at ok ⊢ <;>
            refine ⟨by omega,by omega,fun odd => ?_⟩ <;> have parity := ok.2.2 odd <;> omega
    apply (ih _ (by omega) f).trans
    have a := increase p.s (p.r*u+(v-12)-p.z)
    rw [show p.r*u+(v-12)-p.z+12 = p.r*u+v-p.z by omega] at a
    unfold gap
    rw [ite_eq_right (show ¬(p.middle = true ∧ v-12 = 0) by omega),
      ite_eq_right (show ¬(p.middle = true ∧ v = 0) by omega)]
    omega


theorem sign_p3 (u v : ℕ) (ok : fits p3 u v = true) : 0 ≤ gap p3 u v :=
  all_uv (p := p3) (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) u v ok

theorem sign_p21 (u v : ℕ) (ok : fits p21 u v = true) : 0 ≤ gap p21 u v :=
  all_uv (p := p21) (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) u v ok

theorem sign_p111 (u v : ℕ) (ok : fits p111 u v = true) : 0 ≤ gap p111 u v :=
  all_uv (p := p111) (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) u v ok

theorem sign_p4 (u v : ℕ) (ok : fits p4 u v = true) : 0 ≤ gap p4 u v :=
  all_uv (p := p4) (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) u v ok

theorem sign_p31 (u v : ℕ) (ok : fits p31 u v = true) : 0 ≤ gap p31 u v :=
  all_uv (p := p31) (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) u v ok

theorem sign_p211 (u v : ℕ) (ok : fits p211 u v = true) : 0 ≤ gap p211 u v :=
  all_uv (p := p211) (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) u v ok

theorem sign_p1111 (u v : ℕ) (ok : fits p1111 u v = true) : 0 ≤ gap p1111 u v :=
  all_uv (p := p1111) (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) u v ok
end HookAudit.Thin
