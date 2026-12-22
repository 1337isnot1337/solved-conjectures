import Conjectures.CompoundTraceJSVMeasure

/-! Binary observations and empirical averages. Indices address stored
tables of sampled states and matrix entries. The fixed overheads pay
for addressing and control, including both tests for a punctured state. -/

namespace CompoundTrace.RandomTape.JSV.Measure
open CompoundTrace.RandomTape.Binary Encoding Finset

variable {n N w h : ℕ} {M M' : Input n}

def charge (k : ℕ) (x : Calc) : Calc := ⟨x.out,x.work+k⟩

theorem Priced.charge {b l : ℕ} {x : Calc} {p : ℚ} (a : Priced w b l x p) (k : ℕ) :
    Priced w b (l+k) (charge k x) p := ⟨a.rep,Nat.add_le_add_right a.work k⟩

def productCost (w n : ℕ) := w+1+n*step w + (w+1) + 6*(n+1)

def productQ (w : ℕ) (M : Input n) (σ : Matching n) : Calc :=
  let p := multiplyList w n fun i => M (σ i) i
  ⟨⟨p.bits,(word w 1).bits⟩,p.work+(w+1)+6*(n+1)⟩

theorem product_spec (hu : ∀ i j, M i j ≤ 2^h) (hw : n*h+1 ≤ w) (σ : Matching n) :
    Priced w (n*h+1) (productCost w n) (productQ w M σ) (fullNat M σ) := by
  unfold productQ
  rw [multiplyList_eq _ (fun j => hu (σ j) j) hw]
  exact ⟨⟨hw,fullNat M σ,1,one_pos,list_size _ (fun j => hu (σ j) j),
    (show 1 ≤ n*h+1 by omega),by simp,rfl⟩,le_rfl⟩

def observationCost (w n : ℕ) :=
  productCost w n + (readCost w + productCost w n + multCost w) + divCost w + 12

def observation (w : ℕ) (M M' : Input n) (i : JSV.Test n) (s : State n) : Calc :=
  charge 12 <| match i with
  | none => if s.1 = none then lit w 1 else lit w 0
  | some none => if s.1 = none then
      divQ w (productQ w M' s.2) (mulQ (lit w 2) (productQ w M s.2)) else lit w 0
  | some (some (x,v)) => if s.1 = some x ∧ s.2 x = v then lit w 1 else lit w 0

theorem observation_spec (hu : ∀ i j, M i j ≤ 2^h) (hv : ∀ i j, M' i j ≤ 2^h)
    (hw : obsBits n h ≤ w) (i : JSV.Test n) (s : State n) :
    Priced w (obsBits n h) (observationCost w n) (observation w M M' i s)
      (observe M M' i s) := by
  have hi : obsBits n h = (n*h+1)+(2+(n*h+1)) := by unfold obsBits; ring
  have high : n*h+1 ≤ w := by omega
  have cost : readCost w+12 ≤ observationCost w n := by unfold observationCost; omega
  have z := ((lit_spec (a:=0) (by simp) (by omega) hw).charge 12).enlarge le_rfl hw cost
  have o := ((lit_spec (a:=1) (show 1 ≤ obsBits n h by omega)
    (by omega) hw).charge 12).enlarge le_rfl hw cost
  rw [Nat.cast_zero] at z
  rw [Nat.cast_one] at o
  rcases i with _|(_|⟨x,v⟩)
  · simp only [observation,observe]
    split
    · exact o
    exact z
  · simp only [observation,observe]
    split
    · have two := lit_spec (a:=2) (b:=2) le_rfl (by decide) (by omega : 2 ≤ w)
      rw [Nat.cast_ofNat] at two
      rw [hi] at hw ⊢
      exact ((product_spec hv high _).div
        (two.mul (product_spec hu high _) (by omega)) hw).charge 12
    exact z
  simp only [observation,observe]
  split
  · exact o
  exact z

def sumCost (w n N : ℕ) := readCost w + 1 + N*(observationCost w n + plusCost w + 5)

def accumulate (w : ℕ) (M M' : Input n) (i : JSV.Test n) :
    ∀ N, (Fin N → State n) → Calc
  | 0,_ => charge 1 (lit w 0)
  | N+1,v => charge 5 (plusQ (observation w M M' i (v 0))
      (accumulate w M M' i N fun j => v j.succ))

theorem accumulate_spec (hu : ∀ i j, M i j ≤ 2^h) (hv : ∀ i j, M' i j ≤ 2^h)
    (i : JSV.Test n) (v : Fin N → State n) (hw : 1+N*(obsBits n h+1) ≤ w) :
    Priced w (1+N*(obsBits n h+1)) (sumCost w n N) (accumulate w M M' i N v)
      (∑ j, observe M M' i (v j)) := by
  induction N with
  | zero =>
    simp only [zero_mul,add_zero] at hw
    have z := (lit_spec (a:=0) (by simp) le_rfl hw).charge 1
    simpa [sumCost,accumulate] using z
  | succ N ih =>
    rw [Nat.succ_mul] at hw
    have a := observation_spec (w:=w) hu hv (by omega) i (v 0)
    have b := ih (fun j => v j.succ) (by omega)
    rw [Fin.sum_univ_succ,accumulate,Nat.succ_mul]
    refine ((a.add b (by omega)).charge 5).enlarge (by omega) hw ?_
    unfold sumCost
    rw [Nat.succ_mul]
    omega

def empiricalCost (w n N : ℕ) := sumCost w n N + readCost w + divCost w

def meanQ (w : ℕ) (M M' : Input n) (v : Fin N → State n) (i : JSV.Test n) :=
  divQ w (accumulate w M M' i N v) (lit w N)

theorem mean_spec (hu : ∀ i j, M i j ≤ 2^h) (hv : ∀ i j, M' i j ≤ 2^h)
    (hw : meanBits n h N ≤ w) (v : Fin N → State n) (i : JSV.Test n) :
    Priced w (meanBits n h N) (empiricalCost w n N) (meanQ w M M' v i)
      (empirical M M' v i) := by
  unfold meanBits at hw
  have hn : N.size ≤ N+1 := (Nat.size_le.mpr Nat.lt_two_pow_self).trans (by omega)
  exact (accumulate_spec hu hv i v (by omega)).div
    (lit_spec hn (by omega) (by omega)) hw

end CompoundTrace.RandomTape.JSV.Measure
