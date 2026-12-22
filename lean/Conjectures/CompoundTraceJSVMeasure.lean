import Conjectures.CompoundTraceJSVWidths
import Conjectures.CompoundTraceJSVProductCost
import Conjectures.CompoundTraceBinaryBisection
import Conjectures.CompoundTraceBinaryReduce

/-! Unsigned fraction arithmetic for the stage estimates. Even on a
failed tape, a zero divisor yields zero as in the rational calculation. -/

namespace CompoundTrace.RandomTape.JSV
open CompoundTrace.RandomTape.Binary Encoding Finset

variable {n N : ℕ} {x : Estimate n}

def Estimate.Nonnegative (x : Estimate n) := 0 ≤ x.P ∧ ∀ i v, 0 ≤ x.H i v

theorem Estimate.Nonnegative.advance (hx : x.Nonnegative) (M M' : Input n)
    (v : Fin N → State n) : (x.advance M M' v).Nonnegative := by
  have pos (i : JSV.Test n) : 0 ≤ empirical M M' v i := by
    refine div_nonneg (sum_nonneg fun j _ => ?_) (by positivity)
    rcases i with _|(_|⟨a,b⟩) <;> simp only [observe] <;> split <;> positivity
  exact ⟨mul_nonneg hx.1 (div_nonneg (mul_nonneg (by norm_num) (pos _)) (pos _)),
    fun i j => div_nonneg (mul_nonneg (hx.2 i j) (pos _)) (pos _)⟩

namespace Measure

structure Priced (w b cost : ℕ) (x : Calc) (q : ℚ) : Prop where
  rep : Rep w b x.out q
  work : x.work ≤ cost

def readCost (w : ℕ) := 2*(w+1)

def lit (w a : ℕ) : Calc := ⟨words w a 1,readCost w⟩

def copy (w : ℕ) (q : ℚ) : Calc := ⟨words w q.num.natAbs q.den,readCost w⟩

def mulQ (x y : Calc) : Calc :=
  let z := times x.out y.out
  ⟨z.out,x.work+y.work+z.work⟩

def divCost (w : ℕ) := w+1+5*w+1+readCost w+multCost w

def divQ (w : ℕ) (x y : Calc) : Calc :=
  let d := cmp y.out.top (word w 0).bits true
  let z := if d.yes then lit w 0 else divide x.out y.out
  ⟨z.out,x.work+y.work+(w+1+d.work+1+z.work)⟩

def plusCost (w : ℕ) := 3*unitCost w + 5*w

def plusQ (x y : Calc) : Calc :=
  let a := mul x.out.top y.out.bot
  let b := mul y.out.top x.out.bot
  let d := mul x.out.bot y.out.bot
  let s := add a.bits b.bits false
  ⟨⟨s.bits,d.bits⟩,x.work+y.work+(a.work+b.work+d.work+s.work)⟩

variable {w b c k l : ℕ} {p q : ℚ} {u v : Calc}

theorem Priced.enlarge (h : Priced w b k u p) (hb : b ≤ c) (hw : c ≤ w)
    (hk : k ≤ l) : Priced w c l u p := ⟨h.rep.enlarge hb hw,h.work.trans hk⟩

theorem lit_spec {a : ℕ} (ha : a.size ≤ b) (hb : 1 ≤ b) (hw : b ≤ w) :
    Priced w b (readCost w) (lit w a) a :=
  ⟨⟨hw,a,1,one_pos,ha,hb,by simp,rfl⟩,le_rfl⟩

theorem copy_spec (hq : 0 ≤ q) (hb : Width q b) (hw : b ≤ w) :
    Priced w b (readCost w) (copy w q) q := by
  refine ⟨⟨hw,q.num.natAbs,q.den,q.den_pos,hb.1,hb.2,?_,rfl⟩,le_rfl⟩
  rw [← Int.cast_natCast,Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hq),Rat.num_div_den]

theorem Priced.mul (a : Priced w b k u p) (d : Priced w c l v q) (hw : b+c ≤ w) :
    Priced w (b+c) (k+l+multCost w) (mulQ u v) (p*q) := by
  obtain ⟨e,f⟩ := a.rep.mul d.rep hw
  exact ⟨e,Nat.add_le_add (Nat.add_le_add a.work d.work) f.le⟩

theorem Priced.div (a : Priced w b k u p) (d : Priced w c l v q) (hw : b+c ≤ w) :
    Priced w (b+c) (k+l+divCost w) (divQ w u v) (p/q) := by
  obtain ⟨hc,m,r,hr,hm,hs,he,hv⟩ := d.rep
  have test : cmp v.out.top (word w 0).bits true = ⟨decide (m ≤ 0),5*w⟩ := by
    rw [hv]
    exact cmp_word (hm.trans hc) (by simp)
  simp only [divQ,test]
  have cost := Nat.add_le_add a.work d.work
  by_cases h : m ≤ 0
  · have one : 1 ≤ c := (Nat.size_le_size hr).trans hs
    have hz : q = 0 := by rw [he,Nat.eq_zero_of_le_zero h]; simp
    simp only [h,decide_true,ite_true,hz,div_zero]
    have z := lit_spec (a:=0) (b:=b+c) (by simp) (by omega) hw
    rw [Nat.cast_zero] at z
    refine ⟨z.rep,?_⟩
    simp only [lit,divCost]
    omega
  have hq : 0 < q := by rw [he]; exact div_pos (by exact_mod_cast Nat.lt_of_not_ge h) (by positivity)
  obtain ⟨e,f⟩ := a.rep.div d.rep hq hw
  simp only [h,decide_false,Bool.false_eq_true,ite_false]
  refine ⟨e,?_⟩
  simp only [divCost,f]
  omega

theorem Priced.add (a : Priced w b k u p) (d : Priced w c l v q) (hw : b+c+1 ≤ w) :
    Priced w (b+c+1) (k+l+plusCost w) (plusQ u v) (p+q) := by
  obtain ⟨hb,x,y,hy,hx,hy',rfl,h1⟩ := a.rep
  obtain ⟨hc,s,t,ht,hs,ht',rfl,h2⟩ := d.rep
  have i := size_mul hx ht'
  have j := size_mul hs hy'
  rw [add_comm c b] at j
  have m := size_mul hy' ht'
  obtain ⟨sum,sz⟩ := add_word i j hw
  have big : b+c ≤ w := by omega
  have cost := Nat.add_le_add a.work d.work
  simp only [plusQ,h1,h2,words,mul_word (hx.trans hb) (ht'.trans hc) (i.trans big),
    mul_word (hs.trans hc) (hy'.trans hb) (j.trans big),
    mul_word (hy'.trans hb) (ht'.trans hc) (m.trans big),sum]
  refine ⟨⟨hw,x*t+s*y,y*t,mul_pos hy ht,sz,by omega,?_,rfl⟩,?_⟩
  · push_cast
    field_simp
  dsimp only [plusCost]
  omega

end Measure
end CompoundTrace.RandomTape.JSV
