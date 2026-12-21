import Conjectures.CompoundTraceBinaryMinimum

/-! Compute the normalized rational scores and their least value using
unreduced binary fractions. Tabulate each input and score once. -/

namespace CompoundTrace.RandomTape.Binary
open Finset

def scalarSize (t s : ℕ) := 2 + (3*s)*(t+1)

def scoreSize (b t s k : ℕ) := b + (1+t*(1+k*scalarSize t s))

def scalarCost (w s : ℕ) := 6*(w+1)+(3*s+1)*multCost w

def scoreCost (w t s k : ℕ) := scalarCost w s + 4*(w+1)+(k+t+1)*multCost w

def gridCost (w t s k c : ℕ) :=
  1+(2*s+1)*(0+crossCost w+7)+1 + (2*s+1)*(c+scoreCost w t s k+2)

variable {n d t w b k c : ℕ}

def ratioCalc (w : ℕ) (i : Grid n d t) : Calc :=
  let r := words w (t+1) t
  let p := power w r i.val
  let q := power w r (steps n d t)
  let z := divide p.out q.out
  ⟨z.out,2*(w+1)+p.work+q.work+z.work⟩

theorem ratio_spec (ht : 0 < t) (hw : t+1 ≤ w) (hs : scalarSize t (steps n d t) ≤ w)
    (i : Grid n d t) :
    Rep w (scalarSize t (steps n d t)) (ratioCalc w i).out (scalar n d t i) ∧
    (ratioCalc w i).work ≤ scalarCost w (steps n d t) := by
  let s := steps n d t
  have hr : Rep w (t+1) (words w (t+1) t) (1+1/(t:ℚ)) := by
    refine ⟨hw,t+1,t,ht,Nat.size_le.mpr Nat.lt_two_pow_self,
      (Nat.size_le.mpr Nat.lt_two_pow_self).trans (Nat.le_succ _),?_,rfl⟩
    rw [Nat.cast_add,Nat.cast_one,add_div,div_self (by positivity)]
  have hi : i.val+s ≤ 3*s := by
    have h : i.val < 2*s+1 := i.isLt
    omega
  have hsize : (1+i.val*(t+1))+(1+s*(t+1)) ≤ scalarSize t s := by
    have ha := Nat.mul_le_mul_right (t+1) hi
    rw [add_mul] at ha
    unfold scalarSize
    omega
  have hm := hsize.trans hs
  obtain ⟨hp,hc⟩ := hr.pow i.val (by omega)
  obtain ⟨hq,he⟩ := hr.pow s (by omega)
  obtain ⟨hz,hf⟩ := hp.div hq (by positivity) hm
  refine ⟨hz.enlarge hsize hs,?_⟩
  have hu := Nat.mul_le_mul_right (multCost w) hi
  rw [add_mul] at hu
  dsimp only [ratioCalc,scalarCost]
  rw [hc,he,hf,Nat.succ_mul (3*s)]
  omega

def scored (w k : ℕ) (i : Grid n d t) (x : Calc) : Calc :=
  let a := ratioCalc w i
  let u := power w a.out k
  let v := power w u.out t
  let z := divide x.out v.out
  ⟨z.out,x.work+(a.work+u.work+v.work+z.work)⟩

theorem scored_spec (ht : 0 < t) (hw : t+1 ≤ w) (hs : scalarSize t (steps n d t) ≤ w)
    (hb : scoreSize b t (steps n d t) k ≤ w)
    {f : Grid n d t → ℚ} (i : Grid n d t) {x : Calc} (hx : Rep w b x.out (f i)) :
    Rep w (scoreSize b t (steps n d t) k) (scored w k i x).out (normalized n d t k f i) ∧
    (scored w k i x).work ≤ x.work+scoreCost w t (steps n d t) k := by
  obtain ⟨ha,hc⟩ := ratio_spec ht hw hs i
  have hp : 1+k*scalarSize t (steps n d t) ≤ w := by
    have hu := Nat.le_mul_of_pos_left (1+k*scalarSize t (steps n d t)) ht
    unfold scoreSize at hb
    omega
  obtain ⟨hu,he⟩ := ha.pow k hp
  obtain ⟨hv,hg⟩ := hu.pow t (by unfold scoreSize at hb; omega)
  obtain ⟨hz,hf⟩ := hx.div hv (by unfold scalar; positivity) hb
  refine ⟨hz,?_⟩
  dsimp only [scored,scoreCost]
  rw [he,hg,hf,Nat.succ_mul (k+t),add_mul k t]
  omega

def leastCalc (w k : ℕ) (v : Grid n d t → Calc) : Calc :=
  let a := Vector.ofFn fun i : Grid n d t => scored w k i (v i)
  let r := scan (fun i : Grid n d t => a[i.val].out) (fun _ => ⟨true,0⟩) 0
    (List.finRange (2*steps n d t+1))
  ⟨a[r.idx.val].out,r.work+1 + ∑ i : Grid n d t, (a[i.val].work+2)⟩

theorem least_spec (ht : 0 < t) (hw : t+1 ≤ w) (hs : scalarSize t (steps n d t) ≤ w)
    (hb : scoreSize b t (steps n d t) k + scoreSize b t (steps n d t) k ≤ w)
    {f : Grid n d t → ℚ} {v : Grid n d t → Calc}
    (hv : ∀ i, Rep w b (v i).out (f i)) (hc : ∀ i, (v i).work ≤ c) :
    Rep w (scoreSize b t (steps n d t) k) (leastCalc w k v).out (least n d t k f) ∧
    (leastCalc w k v).work ≤ gridCost w t (steps n d t) k c := by
  have hu : scoreSize b t (steps n d t) k ≤ w := by omega
  have he (i : Grid n d t) := scored_spec ht hw hs hu (f:=f) i (hv i)
  have h (i : Grid n d t) := (he i).1
  simp only [leastCalc,Vector.getElem_ofFn]
  constructor
  · exact scan_eq h hb 0 (List.finRange _) (by simp) univ_nonempty (by simp)
  have hr := scan_work h hb (good:=fun _ => ⟨true,0⟩) (p:=0) (fun _ => le_rfl)
    0 (List.finRange (2*steps n d t+1))
  rw [List.length_finRange] at hr
  refine Nat.add_le_add (Nat.add_le_add_right hr _) ?_
  calc
    _ ≤ ∑ _ : Grid n d t, (c+scoreCost w t (steps n d t) k+2) := sum_le_sum fun i _ =>
      Nat.add_le_add_right ((he i).2.trans (Nat.add_le_add_right (hc i) _)) _
    _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]

end CompoundTrace.RandomTape.Binary
