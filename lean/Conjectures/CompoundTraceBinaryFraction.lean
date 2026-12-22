import Conjectures.CompoundTraceBinaryCompare

/-! Unreduced fractions with natural numerators and positive denominators.
The common word width w may exceed the b bits occupied by the values. -/

namespace CompoundTrace.RandomTape.Binary
open Encoding

structure Fraction where
  top : List Bool
  bot : List Bool

structure Calc where
  out : Fraction
  work : ℕ

def words (w a b : ℕ) : Fraction := ⟨(word w a).bits,(word w b).bits⟩

def read (x : Fraction) : ℚ := (readWord x.top : ℚ) / readWord x.bot

def Rep (w b : ℕ) (x : Fraction) (q : ℚ) : Prop :=
  b ≤ w ∧ ∃ a d : ℕ, 0 < d ∧ a.size ≤ b ∧ d.size ≤ b ∧ q = (a:ℚ) / d ∧ x = words w a d

def leTest (x y : Fraction) := cross x.top y.bot y.top x.bot

def times (x y : Fraction) : Calc :=
  let u := mul x.top y.top
  let v := mul x.bot y.bot
  ⟨⟨u.bits,v.bits⟩,u.work+v.work⟩

def flip (x : Fraction) : Fraction := ⟨x.bot,x.top⟩

def divide (x y : Fraction) := times x (flip y)

def multCost (w : ℕ) := unitCost w + unitCost w

def power (w : ℕ) (x : Fraction) : ℕ → Calc
  | 0 => ⟨words w 1 1,2*(w+1)⟩
  | k+1 =>
    let t := power w x k
    let y := times t.out x
    ⟨y.out,t.work+y.work⟩

theorem size_mul {a b n m : ℕ} (ha : a.size ≤ n) (hb : b.size ≤ m) :
    (a*b).size ≤ n+m := by
  rw [Nat.size_le,pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt (Nat.size_le.mp ha) (Nat.size_le.mp hb)

namespace Rep
variable {w b c : ℕ} {x y : Fraction} {p q : ℚ}

theorem enlarge (h : Rep w b x p) (hbc : b ≤ c) (hcw : c ≤ w) : Rep w c x p := by
  obtain ⟨_,a,d,hd,ha,hb,hq,hx⟩ := h
  exact ⟨hcw,a,d,hd,ha.trans hbc,hb.trans hbc,hq,hx⟩

theorem value (h : Rep w b x p) : read x = p := by
  obtain ⟨hw,a,d,_,ha,hd,rfl,rfl⟩ := h
  simp only [read,words,read_word (Nat.size_le.mp (ha.trans hw)),
    read_word (Nat.size_le.mp (hd.trans hw))]

theorem nonneg (h : Rep w b x p) : 0 ≤ p := by
  obtain ⟨_,a,d,_,_,_,rfl,_⟩ := h
  positivity

theorem le (h : Rep w b x p) (g : Rep w c y q) (hw : b+c ≤ w) :
    leTest x y = ⟨decide (p ≤ q),crossCost w⟩ := by
  obtain ⟨hx,a,d,hd,ha,hb,rfl,rfl⟩ := h
  obtain ⟨hy,u,v,hv,hu,hc,rfl,rfl⟩ := g
  have he : (a:ℚ)/d ≤ (u:ℚ)/v ↔ a*v ≤ u*d := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    norm_cast
  have hv' : c+b ≤ w := by omega
  simp only [leTest,words,cross_spec (ha.trans hx) (hc.trans hy) (hu.trans hy) (hb.trans hx)
    ((size_mul ha hc).trans hw) ((size_mul hu hb).trans hv'),he]

theorem swap (h : Rep w b x p) (hp : 0 < p) : Rep w b (flip x) p⁻¹ := by
  obtain ⟨hw,a,d,_,ha,hd,rfl,rfl⟩ := h
  have hz : 0 < a := Nat.pos_of_ne_zero (by intro he; simp [he] at hp)
  exact ⟨hw,d,a,hz,hd,ha,by rw [inv_div],rfl⟩

theorem mul (h : Rep w b x p) (g : Rep w c y q) (hw : b+c ≤ w) :
    Rep w (b+c) (times x y).out (p*q) ∧ (times x y).work = multCost w := by
  obtain ⟨hx,a,d,hd,ha,hb,rfl,rfl⟩ := h
  obtain ⟨hy,u,v,hv,hu,hc,rfl,rfl⟩ := g
  have hn := size_mul ha hu
  have hm := size_mul hb hc
  simp only [times,words,mul_word (ha.trans hx) (hu.trans hy) (hn.trans hw),
    mul_word (hb.trans hx) (hc.trans hy) (hm.trans hw)]
  exact ⟨⟨hw,a*u,d*v,mul_pos hd hv,hn,hm,by rw [div_mul_div_comm,Nat.cast_mul,Nat.cast_mul],rfl⟩,rfl⟩

theorem div (h : Rep w b x p) (g : Rep w c y q) (hq : 0 < q) (hw : b+c ≤ w) :
    Rep w (b+c) (divide x y).out (p/q) ∧ (divide x y).work = multCost w := by
  rw [div_eq_mul_inv]
  exact h.mul (g.swap hq) hw

theorem pow (h : Rep w b x p) (k : ℕ) (hw : 1+k*b ≤ w) :
    Rep w (1+k*b) (power w x k).out (p^k) ∧
    (power w x k).work = 2*(w+1)+k*multCost w := by
  induction k with
  | zero =>
    rw [pow_zero,zero_mul,zero_mul,add_zero,add_zero]
    rw [zero_mul,add_zero] at hw
    exact ⟨⟨hw,1,1,by decide,by decide,by decide,by norm_num,rfl⟩,rfl⟩
  | succ k ih =>
    rw [Nat.succ_mul,← add_assoc] at hw
    obtain ⟨ht,hc⟩ := ih (by omega)
    obtain ⟨hu,hd⟩ := ht.mul h hw
    simp only [power,pow_succ,hc,hd,Nat.succ_mul,← add_assoc]
    exact ⟨hu,trivial⟩

end Rep
end CompoundTrace.RandomTape.Binary
