import Conjectures.CompoundTraceBinaryMinimum

/-! Test each possible median value using a unary counter. After m
accepted comparisons, the next success admits the candidate. Scan the
accepted candidates for their minimum using the same Boolean comparator. -/

namespace CompoundTrace.RandomTape.Binary
open Finset Amplification

variable {I : Type} {w b m : ℕ}

private def enough (test : I → Test) : List I → List Unit → Test
  | [], _ => ⟨false,1⟩
  | i::is, fuel =>
    let a := test i
    let t := if a.yes then
        match fuel with
        | [] => (⟨true,1⟩ : Test)
        | _::fs => enough test is fs
      else enough test is fuel
    ⟨t.yes,a.work+4+t.work⟩

private theorem enough_spec {test : I → Test} {p : ℕ}
    (ht : ∀ i, (test i).work ≤ p) (xs : List I) (fuel : List Unit) :
    ((enough test xs fuel).yes = true ↔ fuel.length < xs.countP (fun i => (test i).yes)) ∧
    (enough test xs fuel).work ≤ 1 + xs.length*(p+4) := by
  induction xs generalizing fuel with
  | nil => simp [enough]
  | cons i xs ih =>
    have hw := ht i
    cases he : (test i).yes with
    | false =>
      obtain ⟨hr,hc⟩ := ih fuel
      simp only [enough,he,Bool.false_eq_true,ite_false,List.countP_cons,List.length_cons,
        Nat.succ_mul,hr]
      exact ⟨by simp,by omega⟩
    | true =>
      cases fuel with
      | nil =>
        simp only [enough,he,ite_true,List.countP_cons,List.length_cons,List.length_nil,Nat.succ_mul]
        exact ⟨by simp,by omega⟩
      | cons u fuel =>
        obtain ⟨hr,hc⟩ := ih fuel
        simp only [enough,he,ite_true,List.countP_cons,List.length_cons,Nat.succ_mul,hr]
        exact ⟨by simp,by omega⟩

def admitTest (v : Samples m → Fraction) (i : Samples m) : Test :=
  let r := enough (fun j => leTest (v j) (v i)) (List.finRange (2*m+1)) (List.replicate m ())
  ⟨r.yes,r.work+m⟩

def middle (v : Samples m → Fraction) : Calc :=
  let r := scan v (admitTest v) 0 (List.finRange (2*m+1))
  ⟨v r.idx,r.work+1⟩

def testCost (w m : ℕ) := 1 + (2*m+1)*(crossCost w+4)+m

def medianCost (w m : ℕ) := 1 + (2*m+1)*(testCost w m+crossCost w+7)+1

variable {v : Samples m → Fraction} {f : Samples m → ℚ}

theorem admit_spec (hv : ∀ i, Rep w b (v i) (f i)) (hw : b+b ≤ w) (i : Samples m) :
    ((admitTest v i).yes = true ↔ m < (univ.filter fun j => f j ≤ f i).card) ∧
    (admitTest v i).work ≤ testCost w m := by
  let t := fun j => leTest (v j) (v i)
  have h (j : Samples m) : t j = ⟨decide (f j ≤ f i),crossCost w⟩ := (hv j).le (hv i) hw
  obtain ⟨hr,hc⟩ := enough_spec (test:=t) (p:=crossCost w)
    (fun j => (congrArg Test.work (h j)).le) (List.finRange (2*m+1)) (List.replicate m ())
  have e := (List.nodup_finRange (2*m+1)).card_eq_countP (P:=fun j => f j ≤ f i)
  have hu : (List.finRange (2*m+1)).toFinset = univ := by ext; simp
  rw [hu] at e
  simp only [List.length_replicate,h] at hr
  rw [List.length_finRange] at hc
  rw [e]
  exact ⟨hr,Nat.add_le_add_right hc _⟩

theorem middle_spec (hv : ∀ i, Rep w b (v i) (f i)) (hw : b+b ≤ w) :
    Rep w b (middle v).out (median m f) ∧ (middle v).work ≤ medianCost w m := by
  constructor
  · unfold median
    refine scan_eq hv hw 0 (List.finRange (2*m+1)) (by simp) _ ?_
    intro i
    change (admitTest v i).yes = true ↔
      i ∈ (univ.filter fun i => m < (univ.filter fun j => f j ≤ f i).card)
    simpa only [mem_filter,mem_univ,true_and] using (admit_spec hv hw i).1
  have h := scan_work hv hw (fun i => (admit_spec hv hw i).2) 0 (List.finRange (2*m+1))
  rw [List.length_finRange] at h
  exact Nat.add_le_add_right h _

end CompoundTrace.RandomTape.Binary
