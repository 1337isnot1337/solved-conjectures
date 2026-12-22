import Conjectures.CompoundTraceBinaryBounds

/-! Binary implementation of the reduction on stored rational requests.
Matrix access and stored-vector access cost one step. The charges include
the sampler's reported work. Generation of the requests, the assignment
solver, the schedule dimensions and the two assignment flags are separate. -/

namespace CompoundTrace.RandomTape.Binary

/-- Substitute the previous table-size polynomial into the work bound. -/
noncomputable def workPolynomial (A d : ℕ) : Polynomial ℕ :=
  let x := polynomial A d
  let a := 2+3*x*(x+1)
  let b := 2*x+(1+x*(1+x*a))
  let w := x+1+a+2*(2*x)+2*b+(x+1+x)+1+x*(x+1+x)
  let u := w*(6*w+2)
  let c := u+u+5*w
  let f := 1+(2*x+1)*(c+4)+x
  let m := 1+(2*x+1)*(f+c+7)+1
  let p := m+(2*x+1)*(8*x+x*(3*(x*(6*x+2)+x+1)+2)+(4*(w+1)+(u+u))+2)
  let g := 6*(w+1)+(3*x+1)*(u+u)+4*(w+1)+(x+x+1)*(u+u)
  let z := 1+(2*x+1)*(0+c+7)+1+(2*x+1)*(p+g+2)
  let r := 20*w+(2*(w+1)+x*(u+u))+c+1
  z+4*(w+1)+c+(2*(w+1)+(w+x)+(1+x*r))+3

theorem eval_work (A d n : ℕ) :
    (workPolynomial A d).eval n = bound ((polynomial A d).eval n) := by
  simp only [workPolynomial,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_one,
    Polynomial.eval_zero,Polynomial.eval_ofNat]
  rfl

variable {I : Type} [Fintype I] [LinearOrder I] {A d : ℕ}
  (S : Sampler A d) (e : I ≃ Fin (Fintype.card I)) (Q : I → I → ℚ)
  (ε δ : ℚ) (k : Degree I)

def compute (constant unsupported : Bool) (ω : Tape A d Q ε δ) : Calc :=
  let n := Fintype.card I
  let t := duration n ε
  let h := height n (digits Q)+1
  let w := working (trialBits Q ε A d) t (steps n (digits Q) t) k.val h (2*h+t)
  post w k.val constant unsupported (atPoint S e Q ε δ ω w)

private theorem assemble {b n d t k h m r L : ℕ} (v : Grid n d t → Calc)
    (f : Grid n d t → ℚ) (ht : 0 < t) (hh : h = height n d + 1) (hm : m = 2*h+t)
    (a : Limits b t (steps n d t) k h m r L) (constant unsupported : Bool)
    (hv : let w := working b t (steps n d t) k h m
      b+b ≤ w → ∀ i, Rep w b (v i).out (f i) ∧ (v i).work ≤ pointCost w r L) :
    let w := working b t (steps n d t) k h m
    let y := post w k constant unsupported v
    read y.out = (if constant then 1 else if unsupported then 0 else result n d t k f) ∧
      y.work ≤ bound L := by
  let w := working b t (steps n d t) k h m
  have hz : b+b ≤ w := by unfold w working; omega
  have hw : t+1 ≤ w := by unfold w working; omega
  have hs : scalarSize t (steps n d t) ≤ w := by unfold w working; omega
  have hb : scoreSize b t (steps n d t) k + scoreSize b t (steps n d t) k ≤ w := by
    unfold w working
    omega
  have hu : h+1+m ≤ w := by unfold w working; omega
  have hq : scoreSize b t (steps n d t) k + (1+t*(h+1+m)) ≤ w := by
    unfold w working
    omega
  obtain ⟨he,hc⟩ := post_spec ht hw hs hb hh hm hu hq
    (fun i => (hv hz i).1) (fun i => (hv hz i).2) constant unsupported
  exact ⟨he.value,hc.trans a.cost⟩

theorem compute_spec (hQ : ∀ i j, 0 ≤ Q i j) (he : 0 < ε) (h1 : ε < 1) (hd : 0 < δ)
    {constant unsupported : Bool} (hc : constant = true ↔ k.val = 0)
    (hu : unsupported = true ↔ value Q (AssignmentSolver.solve Q).e < k.val)
    (ω : Tape A d Q ε δ) :
    let y := compute S e Q ε δ k constant unsupported ω
    read y.out = output (magnitudes S).oracle e Q ε δ k ω ∧
    y.work ≤ (workPolynomial A d).eval (parameter Q ε δ) := by
  obtain ⟨ht,ha,hb,_,_⟩ := reduction S e Q ε δ k hQ he h1 hd
  have hl := limits Q ε δ k ht (ha ω).depth
  have hv := assemble (answers (magnitudes S).oracle e Q ε δ ω)
    (duration_pos _ _) rfl rfl hl constant unsupported
    (v:=atPoint S e Q ε δ ω _) (fun hw i =>
      ⟨(point_spec S e Q ε δ ω hQ hw i).1,point_bound Q ε δ k S e ω hQ hw (hb ω).2.1 i⟩)
  rw [eval_work]
  simp only [hc,hu] at hv
  exact hv

/-- The assumptions on the sampler are exactly its declared probability,
reply-width and charge guarantees. The two flags are inputs supplied by
the support test. Every tape has the work bound, even on sampling failure. -/
theorem final (hQ : ∀ i j, 0 ≤ Q i j) (he : 0 < ε) (h1 : ε < 1) (hd : 0 < δ)
    {constant unsupported : Bool} (hc : constant = true ↔ k.val = 0)
    (hu : unsupported = true ↔ value Q (AssignmentSolver.solve Q).e < k.val) :
    let F := compute S e Q ε δ k constant unsupported
    (∀ ω, (F ω).work ≤ (workPolynomial A d).eval (parameter Q ε δ) ∧ 0 ≤ read (F ω).out) ∧
    (rho (lift Q) k = 0 → ∀ ω, read (F ω).out = 0) ∧
    1-(δ:ℝ) ≤ chance fair (fun ω => Close ε (rho (lift Q) k) (read (F ω).out)) := by
  have hx := compute_spec S e Q ε δ k hQ he h1 hd hc hu
  obtain ⟨hn,hz,hp⟩ := success (magnitudes S).oracle e Q ε δ hQ k he h1 hd
  have h (ω : Tape A d Q ε δ) := (hx ω).1
  simp only [h]
  exact ⟨fun ω => ⟨(hx ω).2,hn ω⟩,hz,hp⟩

end CompoundTrace.RandomTape.Binary
