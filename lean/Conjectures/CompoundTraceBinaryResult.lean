import Conjectures.CompoundTraceBinaryScores
import Conjectures.CompoundTraceBinaryBisection

/-! The postprocessing circuit takes two flags from the assignment stage
and the grid of estimates. The output is a binary numerator and positive
denominator, without a final cancellation step. -/

namespace CompoundTrace.RandomTape.Binary

def chooseResult (w t h m : ℕ) (constant unsupported : Bool) (x : Calc) : Calc :=
  let z := words w 0 1
  let u := words w 1 1
  let c := leTest x.out z
  let y := bisection w t h m x.out
  let a := if constant then u else if unsupported then z else if c.yes then z else y.out
  ⟨a,x.work+4*(w+1)+c.work+y.work+3⟩

def finishCost (w t h m c : ℕ) :=
  c+4*(w+1)+crossCost w+(2*(w+1)+(w+h)+(1+m*roundCost w t))+3

variable {w b s n d t k h m c : ℕ} {x : Calc} {q : ℚ}

theorem choose_spec (hx : Rep w s x.out q) (hc : x.work ≤ c)
    (hu : h+1+m ≤ w) (hw : s+(1+t*(h+1+m)) ≤ w) (constant unsupported : Bool) :
    let y := chooseResult w t h m constant unsupported x
    Rep w (h+1+m) y.out
      (if constant then 1 else if unsupported then 0 else
        if 0 < q then bisect t q m 0 (2^h) else 0) ∧
    y.work ≤ finishCost w t h m c := by
  have h1 : 1 ≤ h+1+m := by omega
  have hz : Rep w 1 (words w 0 1) 0 :=
    ⟨h1.trans hu,0,1,by decide,by decide,by decide,by norm_num,rfl⟩
  have ho : Rep w 1 (words w 1 1) 1 :=
    ⟨h1.trans hu,1,1,by decide,by decide,by decide,by norm_num,rfl⟩
  have he := hx.le hz (by omega)
  obtain ⟨hr,hb⟩ := bisection_spec hx t h m hu hw
  simp only [chooseResult,he,hb,decide_eq_true_eq]
  constructor
  · split
    · exact ho.enlarge h1 hu
    split
    · exact hz.enlarge h1 hu
    split
    · rename_i hh
      rw [ite_eq_right (not_lt_of_ge hh)]
      exact hz.enlarge h1 hu
    rename_i hh
    rw [ite_eq_left (lt_of_not_ge hh)]
    exact hr
  unfold finishCost
  omega

def post (w k : ℕ) (constant unsupported : Bool) (v : Grid n d t → Calc) : Calc :=
  let h := height n d + 1
  chooseResult w t h (2*h+t) constant unsupported (leastCalc w k v)

def postCost (w t s k h m c : ℕ) := finishCost w t h m (gridCost w t s k c)

theorem post_spec (ht : 0 < t) (hw : t+1 ≤ w) (hs : scalarSize t (steps n d t) ≤ w)
    (hb : scoreSize b t (steps n d t) k + scoreSize b t (steps n d t) k ≤ w)
    (hh : h = height n d + 1) (hm : m = 2*h+t)
    (hu : h+1+m ≤ w) (hq : scoreSize b t (steps n d t) k+(1+t*(h+1+m)) ≤ w)
    {f : Grid n d t → ℚ} {v : Grid n d t → Calc}
    (hv : ∀ i, Rep w b (v i).out (f i)) (hc : ∀ i, (v i).work ≤ c)
    (constant unsupported : Bool) :
    let y := post w k constant unsupported v
    Rep w (h+1+m) y.out
      (if constant then 1 else if unsupported then 0 else result n d t k f) ∧
    y.work ≤ postCost w t (steps n d t) k h m c := by
  subst h
  subst m
  obtain ⟨hr,he⟩ := least_spec ht hw hs hb hv hc
  exact choose_spec hr he hu hq constant unsupported

end CompoundTrace.RandomTape.Binary
