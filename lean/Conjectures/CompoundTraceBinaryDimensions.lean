import Conjectures.CompoundTraceBinarySchedule

/-! The cost polynomial includes the input lengths of both rational
precisions. Their reciprocal ceilings alone need not bound those lengths. -/

namespace CompoundTrace.RandomTape.Binary
open AssignmentSolver

def major (x : ℕ) :=
  let t := 16*x*x+1
  x+t+x*(x+x+1)*2*t

noncomputable def majorPoly : Polynomial ℕ :=
  let x := Polynomial.X (R := ℕ)
  let t := 16*x*x+1
  x+t+x*(x+x+1)*2*t

private noncomputable def divPoly (w : Polynomial ℕ) :=
  2*(w+1)+w*(2*(w+1)+5*w+1+7*w)

private noncomputable def ceilPoly (w : Polynomial ℕ) :=
  4*(w+1)+w*(6*w+2)+5*w+7*w+divPoly w

private noncomputable def prepPoly (x : Polynomial ℕ) :=
  let u := 16*x+x+1
  let v := 1+x+1
  ceilPoly u+ceilPoly v+(1+5*v)+u+v+u+v+6

private noncomputable def gridPoly (x : Polynomial ℕ) :=
  let w := 2+3*x*(x+1)+x+1+(x+1)
  let n := x*x
  let u := w*(6*w+2)
  let c := 6*(w+1)+(3*x+1)*(u+u)+2*(w+1)+(u+u)
  let g := 1+(2*w+1)*((w+1)+5*w+1+divPoly w)+divPoly w+divPoly w
  let a := c+2*(w+1)+4*x + 2*x + (1+x*(6*x+7)) + (5*w+1) + g
  (2*x+1)*(1+n*(1+n*(a+3)))

noncomputable def setupPoly (A d : ℕ) :=
  prepPoly majorPoly + (Formula.sumCost (Formula.programs A d)).comp majorPoly +
    gridPoly majorPoly

theorem setup_eval (A d x : ℕ) :
    let y := major x
    (setupPoly A d).eval x = precisionCost (16*y+y+1) (1+y+1) +
      (Formula.sumCost (Formula.programs A d)).eval y + requestBudget y := by
  simp only [setupPoly,prepPoly,gridPoly,majorPoly,ceilPoly,divPoly,Polynomial.eval_comp,
    Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_one,
    Polynomial.eval_ofNat]
  rfl

structure Dimensions where
  widths : List ℕ
  work : ℕ

variable {I : Type} [Fintype I] (Q : I → I → ℚ) (ε δ : ℚ) (k : Degree I)

def inputSize := parameter Q ε δ + precisionBits ε + precisionBits δ

def dimensionsOf (A d : ℕ) : Dimensions :=
  let v := prepare (Fintype.card I) ε δ
  let r := environment (Fintype.card I) (digits Q) k.val v
  let xs := (Formula.programs A d).map (Formula.run r)
  ⟨xs.map (fun x => x.bits.length),v.work + Formula.total xs⟩

theorem dimensions_eq (A d : ℕ) (he : 0 < ε) (hd : 0 < δ) :
    let n := Fintype.card I
    let t := duration n ε
    let h := height n (digits Q)
    let s := steps n (digits Q) t
    let R := 3*rounds (Fintype.card (Schedule Q ε)) δ
    (dimensionsOf Q ε δ k A d).widths =
      [postWidth Q ε k A d,inputWidth Q ε,t,h,s,2*s+1,order Q ε,width Q ε,
       packet (order Q ε) (width Q ε),block A d Q ε,R,2*R+1,2*(h+1)+t] := by
  obtain ⟨ht,hc,_⟩ := prepare_spec (Fintype.card I) he hd
  have hm : Fintype.card (Schedule Q ε) =
      2*steps (Fintype.card I) (digits Q) (duration (Fintype.card I) ε)+1 := Fintype.card_fin _
  simp only [dimensionsOf,Formula.program_values,environment,ht,hc,hm]
  rfl

theorem major_bounds (he : 0 < ε) :
    let y := major (inputSize Q ε δ)
    let n := Fintype.card I
    let t := duration n ε
    inputSize Q ε δ ≤ y ∧ n ≤ y ∧ digits Q ≤ y ∧ t ≤ y ∧ steps n (digits Q) t ≤ y := by
  let n := Fintype.card I
  let x := inputSize Q ε δ
  have hn : n ≤ x := by unfold x n inputSize parameter; omega
  have hb : digits Q ≤ x := by unfold x inputSize parameter; omega
  have hx : ⌈1/ε⌉₊ ≤ x := by unfold x inputSize parameter; omega
  have ht : duration n ε ≤ 16*x*x+1 := by
    apply Nat.succ_le_succ
    apply Nat.ceil_le.mpr
    have hv : 1/ε ≤ (x:ℚ) := (Nat.le_ceil _).trans (by exact_mod_cast hx)
    rw [show 16*(n:ℚ)/ε = 16*n*(1/ε) by ring]
    push_cast
    gcongr
  have hs : steps n (digits Q) (duration n ε) ≤ x*(x+x+1)*2*(16*x*x+1) := by
    unfold steps height
    gcongr
  change x ≤ major x ∧ n ≤ major x ∧ digits Q ≤ major x ∧
    duration n ε ≤ major x ∧ steps n (digits Q) (duration n ε) ≤ major x
  dsimp only [major]
  omega

variable [LinearOrder I] (e : I ≃ Fin (Fintype.card I))

theorem setup_bound (hQ : ∀ i j, 0 ≤ Q i j) (he : 0 < ε) (hd : 0 < δ) (A d : ℕ) :
    (dimensionsOf Q ε δ k A d).work + buildWork Q ε (materialize e Q ε) ≤
      (setupPoly A d).eval (inputSize Q ε δ) := by
  obtain ⟨hx,hn,hb,ht,hs⟩ := major_bounds Q ε δ he
  obtain ⟨ha,hc,hp⟩ := prepare_spec (Fintype.card I) he hd
  let y := major (inputSize Q ε δ)
  have h1 : precisionBits ε ≤ y := (by unfold inputSize; omega : precisionBits ε ≤
    inputSize Q ε δ).trans hx
  have h2 : precisionBits δ ≤ y := (Nat.le_add_left _ _).trans hx
  have hk : k.val ≤ y := (Nat.le_of_lt_succ k.isLt).trans hn
  have hm : ⌈1/δ⌉₊.size ≤ y := (by unfold inputSize parameter; omega :
    ⌈1/δ⌉₊.size ≤ inputSize Q ε δ).trans hx
  have hr : ∀ i, environment (Fintype.card I) (digits Q) k.val
      (prepare (Fintype.card I) ε δ) i ≤ y := by
    intro i
    cases i <;> simp only [environment,ha,hc] <;> assumption
  rw [setup_eval]
  refine Nat.add_le_add (Nat.add_le_add (hp.trans ?_) (Formula.total_bound hr _))
    (request_bound e Q ε hQ hn hb ht hs)
  unfold precisionCost ceilCost unitCost divisionCost
  gcongr

end CompoundTrace.RandomTape.Binary
