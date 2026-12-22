import Conjectures.ErdosFaudreeOrdmanCappedProfile

/-! Pack linear forms as base-B integers. A second counter bounds the
sum of the coefficients, so equality of two packed nonnegative sums
below this bound implies equality at arbitrary real inputs. Signed
forms are differences of two such sums. -/

namespace ErdosFaudreeOrdmanRectangle.Star

def radix : ℕ := 2^192

structure Side where
  code : ℕ
  size : ℕ

def zero : Side := ⟨0,0⟩
def bit (i : ℕ) : Side := ⟨radix^i,1⟩
def plus (a b : Side) : Side := ⟨a.code + b.code,a.size + b.size⟩
def times (k : ℕ) (a : Side) : Side := ⟨k*a.code,k*a.size⟩

inductive Rep (x : ℕ → ℝ) : Side → ℝ → Prop
  | nil : Rep x zero 0
  | var (i : ℕ) : Rep x (bit i) (x i)
  | add {a b u v} : Rep x a u → Rep x b v → Rep x (plus a b) (u+v)
  | mul (k : ℕ) {a u} : Rep x a u → Rep x (times k a) (k*u)

variable {x : ℕ → ℝ} {a b : Side} {u v : ℝ}

private theorem pos : 0 < radix := by decide

private theorem Rep.empty (h : Rep x a u) (he : a.code = 0) : u = 0 := by
  induction h with
  | nil => rfl
  | var i => exact False.elim ((pow_pos pos i).ne' he)
  | add _ _ l r =>
    obtain ⟨ha,hb⟩ := Nat.add_eq_zero_iff.mp he
    rw [l ha,r hb,add_zero]
  | mul k _ ih =>
    rcases Nat.mul_eq_zero.mp he with e|e
    · simp [e]
    rw [ih e,mul_zero]

private theorem Rep.peel (h : Rep x a u) :
    ∃ (c : ℕ) (r : Side) (w : ℝ), a.code = c + radix*r.code ∧
      a.size = c+r.size ∧ u = c*x 0 + w ∧ Rep (fun i => x (i+1)) r w := by
  induction h with
  | nil => exact ⟨0,zero,0,by simp [zero],rfl,by simp,.nil⟩
  | var i =>
    cases i with
    | zero => exact ⟨1,zero,0,by simp [bit,zero],rfl,by simp,.nil⟩
    | succ i => exact ⟨0,bit i,x (i+1),by simp [bit,pow_succ'],rfl,by simp,.var i⟩
  | add _ _ l r =>
    obtain ⟨c,s,w,hc,hs,hw,hl⟩ := l
    obtain ⟨d,t,z,hd,ht,hz,hr⟩ := r
    exact ⟨c+d,plus s t,w+z,by simp only [plus,hc,hd]; ring,
      by simp only [plus,hs,ht]; ring,by rw [hw,hz,Nat.cast_add]; ring,.add hl hr⟩
  | mul k _ ih =>
    obtain ⟨c,s,w,hc,hs,hw,hl⟩ := ih
    exact ⟨k*c,times k s,k*w,by simp only [times,hc]; ring,
      by simp only [times,hs]; ring,by rw [hw,Nat.cast_mul]; ring,.mul k hl⟩

theorem Rep.unique {x : ℕ → ℝ} {a b : Side} {u v : ℝ}
    (ha : Rep x a u) (hb : Rep x b v) (sa : a.size < radix)
    (sb : b.size < radix) (he : a.code = b.code) : u = v := by
  by_cases h : a.code = 0
  · exact (ha.empty h).trans (hb.empty (he.symm.trans h)).symm
  obtain ⟨c,s,w,hc,hs,hw,hl⟩ := ha.peel
  obtain ⟨d,t,z,hd,ht,hz,hr⟩ := hb.peel
  have eq : c = d := by
    have hm := congrArg (· % radix) he
    rw [hc,hd,Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (show c < radix by omega),Nat.mod_eq_of_lt (show d < radix by omega)] at hm
    exact hm
  subst d
  have ee : s.code = t.code := Nat.eq_of_mul_eq_mul_left pos
    (Nat.add_left_cancel ((hc.symm.trans he).trans hd))
  have small : s.code < a.code := by
    rcases Nat.eq_zero_or_pos s.code with e|e
    · omega
    have h' := Nat.mul_le_mul_right s.code (by decide : 2 ≤ radix)
    omega
  rw [hw,hz,Rep.unique hl hr (by omega) (by omega) ee]
termination_by a.code

structure Form where
  left : Side
  right : Side

def var (i : ℕ) : Form := ⟨bit i,zero⟩
def add (p q : Form) : Form := ⟨plus p.left q.left,plus p.right q.right⟩
def sub (p q : Form) : Form := ⟨plus p.left q.right,plus p.right q.left⟩
def mul (k : ℕ) (p : Form) : Form := ⟨times k p.left,times k p.right⟩
def const (k : ℕ) := mul k (var 0)

def Eval (x : ℕ → ℝ) (f : Form) (t : ℝ) : Prop :=
  ∃ l r, Rep x f.left l ∧ Rep x f.right r ∧ t = l-r

def Valid (x : ℕ → ℝ) (f : Form) := ∃ t, Eval x f t ∧ t ≤ 0

variable {p q : Form}

theorem Eval.var (x : ℕ → ℝ) (i : ℕ) : Eval x (Star.var i) (x i) :=
  ⟨_,_,.var i,.nil,(sub_zero _).symm⟩

theorem Eval.add (a : Eval x p u) (b : Eval x q v) : Eval x (Star.add p q) (u+v) := by
  obtain ⟨_,_,al,ar,rfl⟩ := a
  obtain ⟨_,_,bl,br,rfl⟩ := b
  exact ⟨_,_,al.add bl,ar.add br,by ring⟩

theorem Eval.sub (a : Eval x p u) (b : Eval x q v) : Eval x (Star.sub p q) (u-v) := by
  obtain ⟨_,_,al,ar,rfl⟩ := a
  obtain ⟨_,_,bl,br,rfl⟩ := b
  exact ⟨_,_,al.add br,ar.add bl,by ring⟩

theorem Eval.mul (k : ℕ) (a : Eval x p u) : Eval x (Star.mul k p) (k*u) := by
  obtain ⟨_,_,al,ar,rfl⟩ := a
  exact ⟨_,_,al.mul k,ar.mul k,by ring⟩

theorem Eval.const (hx : x 0 = 1) (k : ℕ) : Eval x (Star.const k) (k:ℝ) := by
  simpa only [hx,mul_one,Star.const] using (Eval.var x 0).mul k

theorem Eval.valid (a : Eval x p u) (hu : u ≤ 0) : Valid x p := ⟨u,a,hu⟩

theorem Valid.add (a : Valid x p) (b : Valid x q) : Valid x (Star.add p q) := by
  obtain ⟨_,al,ar⟩ := a
  obtain ⟨_,bl,br⟩ := b
  exact (al.add bl).valid (add_nonpos ar br)

theorem Valid.mul (k : ℕ) (a : Valid x p) : Valid x (Star.mul k p) := by
  obtain ⟨_,al,ar⟩ := a
  exact (al.mul k).valid (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) ar)

def check (objective combination : Form) (den gap : ℕ) : Bool :=
  let delta := sub combination (add (mul den objective) (const gap))
  0 < den && delta.left.size < radix && delta.right.size < radix &&
    delta.left.code == delta.right.code

theorem sound {den gap : ℕ} (hx : x 0 = 1) (a : Eval x p u) (b : Valid x q)
    (hc : check p q den gap) : u ≤ 0 := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hc
  obtain ⟨⟨⟨hd,hs⟩,ht⟩,he⟩ := hc
  obtain ⟨w,hv,hw⟩ := b
  obtain ⟨l,r,hl,hr,h⟩ := hv.sub ((a.mul den).add (.const hx gap))
  rw [hl.unique hr hs ht he] at h
  apply le_of_mul_le_mul_left _ (show 0 < (den:ℝ) by exact_mod_cast hd)
  linarith only [hw,h,Nat.cast_nonneg (α:=ℝ) gap]

end ErdosFaudreeOrdmanRectangle.Star
