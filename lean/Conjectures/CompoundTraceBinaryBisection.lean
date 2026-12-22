import Conjectures.CompoundTraceBinaryFraction

/-! Bisection with a common binary denominator for the two endpoints.
Each step doubles that denominator. Midpoints therefore use addition
alone, and the bit width increases by at most one per step. -/

namespace CompoundTrace.RandomTape.Binary
open Encoding

variable {a b d w s u m : ℕ}

theorem add_word (ha : a.size ≤ u) (hb : b.size ≤ u) (hw : u+1 ≤ w) :
    add (word w a).bits (word w b).bits false =
      ⟨(word w (a+b)).bits,5*w⟩ ∧ (a+b).size ≤ u+1 := by
  have hu : u ≤ w := by omega
  have hp : (a+b).size ≤ u+1 := by
    have h1 := Nat.size_le.mp ha
    have h2 := Nat.size_le.mp hb
    rw [Nat.size_le,pow_succ]
    omega
  have ht := add_spec (word w a).bits (word w b).bits false
    ((word_shape w a).1.trans (word_shape w b).1.symm).le
  rw [read_word (Nat.size_le.mp (ha.trans hu)),read_word (Nat.size_le.mp (hb.trans hu)),
    (word_shape w a).1,show digit false = 0 by rfl,add_zero] at ht
  obtain ⟨hr,hl,hc⟩ := ht (Nat.size_le.mp (hp.trans hw))
  have he := word_read (add (word w a).bits (word w b).bits false).bits
  rw [hr,hl] at he
  rw [he,← hc]
  exact ⟨rfl,hp⟩

def interval (w t : ℕ) (x : Fraction) :
    ℕ → List Bool → List Bool → List Bool → Calc
  | 0, _, r, d => ⟨⟨r,d⟩,1⟩
  | k+1, l, r, d =>
    let a := add l l false
    let b := add r r false
    let j := add l r false
    let e := add d d false
    let p := power w ⟨j.bits,e.bits⟩ t
    let c := leTest x p.out
    let y := if c.yes then interval w t x k a.bits j.bits e.bits
             else interval w t x k j.bits b.bits e.bits
    ⟨y.out,a.work+b.work+j.work+e.work+p.work+c.work+1+y.work⟩

def roundCost (w t : ℕ) := 20*w+(2*(w+1)+t*multCost w)+crossCost w+1

private theorem half_eq (a b : ℕ) (hd : 0 < d) :
    (a:ℚ)/d + (b:ℚ)/d = 2 * ((↑(a+b) : ℚ) / ↑(d+d)) := by
  have : (d:ℚ) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

private theorem twice (a : ℕ) (hd : 0 < d) :
    (↑(a+a) : ℚ) / ↑(d+d) = (a:ℚ)/d := by
  linarith only [half_eq a a hd]

theorem interval_spec {x : Fraction} {q : ℚ} (hx : Rep w s x q)
    (ha : a.size ≤ u) (hb : b.size ≤ u) (hd : d.size ≤ u) (hp : 0 < d)
    (t m : ℕ) (hu : u+m ≤ w) (hw : s+(1+t*(u+m)) ≤ w) :
    let r := interval w t x m (word w a).bits (word w b).bits (word w d).bits
    Rep w (u+m) r.out (bisect t q m ((a:ℚ)/d) ((b:ℚ)/d)) ∧
    r.work = 1 + m*roundCost w t := by
  induction m generalizing a b d u with
  | zero =>
    simp only [interval,bisect,Nat.add_zero,Nat.zero_mul]
    exact ⟨⟨hu,b,d,hp,hb,hd,rfl,rfl⟩,trivial⟩
  | succ m ih =>
    have h : u+1 ≤ w := by omega
    obtain ⟨ea,sa⟩ := add_word ha ha h
    obtain ⟨eb,sb⟩ := add_word hb hb h
    obtain ⟨ej,sj⟩ := add_word ha hb h
    obtain ⟨ed,sd⟩ := add_word hd hd h
    have he : u+(m+1) = u+1+m := by omega
    rw [he] at hu hw
    have hm : Rep w (u+1) (words w (a+b) (d+d)) (((a:ℚ)/d+(b:ℚ)/d)/2) := by
      refine ⟨h,a+b,d+d,by omega,sj,sd,?_,rfl⟩
      rw [half_eq a b hp]
      ring
    have ht : s+(1+t*(u+1)) ≤ w := by
      have := Nat.mul_le_mul_left t (show u+1 ≤ u+1+m by omega)
      omega
    obtain ⟨hz,hc⟩ := hm.pow t (by omega)
    have htest := hx.le hz ht
    have hl := ih sa sj sd (by omega) hu hw
    have hr := ih sj sb sd (by omega) hu hw
    rw [twice a hp] at hl
    rw [twice b hp] at hr
    have hj : (↑(a+b) : ℚ) / ↑(d+d) = ((a:ℚ)/d+(b:ℚ)/d)/2 := by
      rw [half_eq a b hp]
      ring
    rw [hj] at hl hr
    simp only [words] at hc htest
    simp only [interval,ea,eb,ej,ed,htest,hc,bisect,he,decide_eq_true_eq]
    split
    · exact ⟨hl.1,by rw [hl.2,Nat.succ_mul]; unfold roundCost; ring⟩
    exact ⟨hr.1,by rw [hr.2,Nat.succ_mul]; unfold roundCost; ring⟩

/-- Form the single set bit directly, without computing an integer power. -/
def oneHot (w h : ℕ) := List.replicate h false ++ true :: List.replicate (w-h-1) false

theorem oneHot_eq {h : ℕ} (hw : h+1 ≤ w) : oneHot w h = (word w (2^h)).bits := by
  have hz (k : ℕ) : readWord (List.replicate k false) = 0 := by
    induction k with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ,readWord,ih]
  have hr (k : ℕ) :
      readWord (List.replicate h false ++ true :: List.replicate k false) = 2^h := by
    clear hw
    induction h with
    | zero => simp [readWord,hz]
    | succ h ih => simp [List.replicate_succ,readWord,ih,pow_succ']
  have he := word_read (oneHot w h)
  have hl : (oneHot w h).length = w := by
    simp only [oneHot,List.length_append,List.length_replicate,List.length_cons]
    omega
  rw [hl,show readWord (oneHot w h) = 2^h from hr _] at he
  exact he.symm

def bisection (w t h m : ℕ) (x : Fraction) : Calc :=
  let y := interval w t x m (word w 0).bits (oneHot w h) (word w 1).bits
  ⟨y.out,2*(w+1)+(w+h)+y.work⟩

theorem bisection_spec {x : Fraction} {q : ℚ} (hx : Rep w s x q)
    (t h m : ℕ) (hu : h+1+m ≤ w) (hw : s+(1+t*(h+1+m)) ≤ w) :
    Rep w (h+1+m) (bisection w t h m x).out (bisect t q m 0 (2^h)) ∧
    (bisection w t h m x).work = 2*(w+1)+(w+h)+(1+m*roundCost w t) := by
  have ha : (0:ℕ).size ≤ h+1 := by simp
  have hb : (2^h:ℕ).size ≤ h+1 := by rw [Nat.size_pow]
  have hd : (1:ℕ).size ≤ h+1 := by rw [show (1:ℕ).size = 1 by decide]; omega
  obtain ⟨hr,hc⟩ := interval_spec hx ha hb hd (by decide) t m hu hw
  simp only [bisection,oneHot_eq (show h+1 ≤ w by omega),hc]
  simpa only [Nat.cast_zero,Nat.cast_one,div_one,Nat.cast_pow,Nat.cast_ofNat,and_true] using hr

end CompoundTrace.RandomTape.Binary
