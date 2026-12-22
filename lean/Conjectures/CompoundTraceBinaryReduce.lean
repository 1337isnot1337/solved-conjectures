import Conjectures.CompoundTraceBinaryFraction
import Conjectures.CompoundTraceBinaryGcd

/-! Reduce nonnegative binary fractions to the canonical numerator and
denominator used by the packet builder. -/

namespace CompoundTrace.RandomTape.Binary
open Encoding

def reduce (w : ℕ) (x : Fraction) : Calc :=
  let g := common w x.top x.bot
  let a := longDiv w g.bits x.top
  let b := longDiv w g.bits x.bot
  ⟨⟨a.quot,b.quot⟩,g.work+a.work+b.work⟩

def reduceCost (w : ℕ) := euclidCost w (2*w+1)+divisionCost w w+divisionCost w w

private theorem reduced_pair {q : ℚ} {n d : ℕ} (hd : 0 < d) (he : q = (n:ℚ)/d) :
    n / Nat.gcd n d = q.num.natAbs ∧ d / Nat.gcd n d = q.den := by
  rw [Rat.natCast_div_eq_divInt] at he
  obtain ⟨c,hn,hb⟩ := Rat.num_den_mk (by positivity : (d:ℤ) ≠ 0) he
  have ha := congrArg Int.natAbs hn
  have hv := congrArg Int.natAbs hb
  simp only [Int.natAbs_mul,Int.natAbs_natCast] at ha hv
  have hp : 0 < c.natAbs := Nat.pos_of_ne_zero (by intro hz; rw [hz,zero_mul] at hv; omega)
  have hr : Nat.gcd q.num.natAbs q.den = 1 := q.reduced
  rw [ha,hv,Nat.gcd_mul_left,hr,mul_one,Nat.mul_div_cancel_left _ hp,Nat.mul_div_cancel_left _ hp]
  exact ⟨rfl,rfl⟩

def Canonical (w : ℕ) (x : Fraction) (q : ℚ) :=
  x = words w q.num.natAbs q.den ∧ q.num.natAbs.size ≤ w ∧ q.den.size ≤ w

theorem Canonical.inputs {w : ℕ} {x : Fraction} {q : ℚ} (h : Canonical w x q) :
    readWord x.top = q.num.natAbs ∧ readWord x.bot = q.den := by
  rw [h.1]
  exact ⟨read_word (Nat.size_le.mp h.2.1),read_word (Nat.size_le.mp h.2.2)⟩

theorem reduce_spec {w b : ℕ} {x : Fraction} {q : ℚ} (h : Rep w b x q) :
    Canonical w (reduce w x).out q ∧ (reduce w x).work ≤ reduceCost w := by
  obtain ⟨hw,n,d,hp,ha,hb,he,rfl⟩ := h
  have hn := ha.trans hw
  have hd := hb.trans hw
  have hg := (Nat.size_le_size (Nat.gcd_le_right n hp)).trans hd
  have ht := Nat.gcd_pos_of_pos_right n hp
  obtain ⟨hr,hc⟩ := common_spec hn hd
  obtain ⟨hv,_,hu⟩ := div_word hn hg ht
  obtain ⟨hj,_,hk⟩ := div_word hd hg ht
  obtain ⟨hf,hs⟩ := reduced_pair hp he
  have h1 := (Nat.size_le_size (Nat.div_le_self n (Nat.gcd n d))).trans hn
  have h2 := (Nat.size_le_size (Nat.div_le_self d (Nat.gcd n d))).trans hd
  rw [hf] at hv h1
  rw [hs] at hj h2
  simp only [reduce,words,hr,hv,hj]
  exact ⟨⟨rfl,h1,h2⟩,Nat.add_le_add (Nat.add_le_add hc hu) hk⟩

end CompoundTrace.RandomTape.Binary
