import HookFamilies
import Mathlib.Tactic.Linarith

/-!
# Reciprocal products for the seven tails of size five

After removing one corner there are four hook factors. We work
with integer multiples of the coefficients. For n ≥ 0 each multiple
is a monic cubic in 2n+s plus an affine correction by residue class.
We certify the formula directly by the denominator recurrence.
-/

namespace HookAudit.Five

structure Curve where
  H : List ℕ
  scale : ℤ
  even : ℤ
  odd : ℤ
  table : List ℤ

def Curve.s (c : Curve) : ℤ := c.H.sum

def Curve.mult (c : Curve) (n : ℕ) : ℤ := if n % 2 = 0 then c.even else c.odd

def Curve.value (c : Curve) (n : ℕ) : ℤ :=
  let x := 2 * (n : ℤ) + c.s
  x^3 + c.mult n * x + c.table[n % c.table.length]?.getD 0

def ext (f : Seq) (n : ℤ) := if n < 0 then (0 : ℤ) else f n.toNat

def law (p i : ℕ) (f : Seq) : Prop :=
  f (i+p+p+p+p) - 4*f (i+p+p+p) + 6*f (i+p+p) - 4*f (i+p) + f i = 0

private theorem cubic (c : Curve) (ev : c.table.length % 2 = 0) (i : ℕ) :
    law c.table.length i c.value := by
  simp only [law,Curve.value,Curve.mult,Nat.add_mod_right,Nat.cast_add]
  have same (j : ℕ) : (j+c.table.length)%2 = j%2 := by omega
  simp only [same]
  ring

private theorem apply_law (c : Curve) (ev : c.table.length % 2 = 0)
    (A : List ℕ) (i : ℕ) (lo : A.sum ≤ i) :
    law c.table.length i (factors A c.value) := by
  induction A generalizing i with
  | nil => exact cubic c ev i
  | cons a A ih =>
    rw [List.sum_cons] at lo
    have row := ih i (by omega)
    have col := ih (i-a) (by omega)
    let p := c.table.length
    have flip (j : ℕ) (le : a ≤ j) : j+p-a = j-a+p := by omega
    rw [factors,← factors_comm]
    change law p _ _ at row col ⊢
    simp only [law, diff, ite_eq_left (show a ≤ i by omega),
      ite_eq_left (show a ≤ i+p by omega), ite_eq_left (show a ≤ i+p+p by omega),
      ite_eq_left (show a ≤ i+p+p+p by omega),ite_eq_left (show a ≤ i+p+p+p+p by omega),
      flip _ (show a ≤ i+p+p+p by omega),flip _ (show a ≤ i+p+p by omega),
      flip _ (show a ≤ i+p by omega),flip _ (show a ≤ i by omega)] at row col ⊢
    omega

def Curve.check (c : Curve) :=
  ∀ n : Fin (c.H.sum+4*c.table.length+1),
    factors c.H c.value n.val = c.scale * start n.val

instance (c : Curve) : Decidable c.check := by unfold Curve.check; infer_instance

theorem reciprocal {c : Curve} (period : 0 < c.table.length) (ev : c.table.length%2 = 0)
    (base : c.check) : factors c.H c.value = fun k => c.scale * start k := by
  suffices ∀ i, factors c.H c.value i = c.scale * start i by exact funext this
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases near : i < c.H.sum+4*c.table.length+1
    · exact base ⟨i,near⟩
    let p := c.table.length
    let j := i - 4*p
    have a (k : ℕ) (pos : 0 < k) (lt : k < i) : factors c.H c.value k = 0 := by
      rw [ih k lt,start,ite_eq_right (by omega),mul_zero]
    have h := apply_law c ev c.H j (by omega)
    change law p _ _ at h
    rw [law,show j+p+p+p+p = i by omega,a (j+p+p+p) (by omega) (by omega),
      a (j+p+p) (by omega) (by omega),a (j+p) (by omega) (by omega),a j (by omega) (by omega)] at h
    rw [start,ite_eq_right (by omega),mul_zero]
    omega

private theorem positive_of_difference (h : ℕ) (pos : 0 < h) (f : Seq)
    (nonneg : ∀ n, 0 ≤ diff h f n) (i : ℕ) : 0 ≤ f i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have a := nonneg i
    unfold diff at a
    split at a
    · have := ih (i-h) (by omega)
      omega
    omega

theorem positive_of_factors (H : List ℕ) (pos : ∀ i ∈ H, 0 < i) (f : Seq)
    (h : ∀ i, 0 ≤ factors H f i) : ∀ i, 0 ≤ f i := by
  induction H generalizing f with
  | nil => exact h
  | cons j H ih =>
    exact positive_of_difference j (pos _ List.mem_cons_self) f
      (ih (fun k hk => pos k (List.mem_cons_of_mem j hk)) _ h)

def Curve.bounds (c : Curve) : Prop :=
  10 ≤ c.s ∧ c.s ≤ 14 ∧ -144 ≤ c.even ∧ c.even ≤ 36 ∧ -144 ≤ c.odd ∧ c.odd ≤ 36 ∧
    ∀ i ∈ c.table, -2512 ≤ i ∧ i ≤ 2512

instance (c : Curve) : Decidable c.bounds := by unfold Curve.bounds; infer_instance

structure Valid (c : Curve) : Prop where
  bounds : c.bounds
  pos : 0 < c.scale
  hooks : ∀ i ∈ c.H, 0 < i
  denom : factors c.H c.value = fun k => c.scale * start k

theorem nonneg {c : Curve} (h : Valid c) (n : ℤ) : 0 ≤ ext c.value n := by
  have a : ∀ i, 0 ≤ factors c.H c.value i := by
    intro i
    rw [h.denom]
    have := h.pos
    simp only [start]
    split <;> simp; omega
  unfold ext
  split
  · exact le_rfl
  exact positive_of_factors _ h.hooks _ a _

private theorem below (x : ℤ) (l : -10 ≤ x) (u : x ≤ 12) :
    x^3 - 144*x - 2512 ≤ 0 ∧ 0 ≤ x^3 + 36*x + 2512 := by
  have cert : ∀ t : Fin 23,
      ((t.val:ℤ)-10)^3 - 144*(t.val-10:ℤ) - 2512 ≤ 0 ∧
      0 ≤ ((t.val:ℤ)-10)^3 + 36*(t.val-10:ℤ) + 2512 := by decide +kernel
  have a := cert ⟨(x+10).toNat,by omega⟩
  simp only [show ((x+10).toNat:ℤ)-10=x by omega] at a
  exact a

theorem envelope {c : Curve} (h : c.bounds) (n : ℤ) (lo : -10 ≤ 2*n+c.s) :
    (2*n+c.s)^3 - 144*(2*n+c.s) - 2512 ≤ ext c.value n ∧
    ext c.value n ≤ (2*n+c.s)^3 + 36*(2*n+c.s) + 2512 := by
  obtain ⟨hs,ht,h1,h2,h3,h4,he⟩ := h
  unfold ext
  split
  · exact below _ lo (by omega)
  let i := n.toNat % c.table.length
  have a : -2512 ≤ c.table[i]?.getD 0 ∧ c.table[i]?.getD 0 ≤ 2512 := by
    cases e : c.table[i]? with
    | none => decide
    | some y => exact he y (List.mem_of_getElem? e)
  have b : -144 ≤ c.mult n.toNat ∧ c.mult n.toNat ≤ 36 := by
    unfold Curve.mult
    split <;> omega
  have pos : 0 ≤ 2*n+c.s := by omega
  have x := mul_le_mul_of_nonneg_right b.1 pos
  have y := mul_le_mul_of_nonneg_right b.2 pos
  simp only [Curve.value,show ((n.toNat):ℤ)=n by omega]
  dsimp [i] at a
  constructor <;> linarith


def b5 : Curve := ⟨[5,4,3,2],5760,36,-144,
  [2512,-1792,-720,640,80,1152,-1232,-640,720,640,-208,-1152,
   1360,-640,-720,1792,-1072,0,-80,-640,1872,-512,-1360,0,
   1360,512,-1872,640,80,0,1072,-1792,720,640,-1360,1152,
   208,-640,-720,640,1232,-1152,-80,-640,720,1792,-2512,0,
   1360,-640,432,-512,80,0,-80,512,-432,640,-1360,0]⟩

private theorem check5 : b5.check := by decide +kernel

theorem certified5 : Valid b5 :=
  ⟨by decide,by decide,by decide,reciprocal (by decide) (by decide) check5⟩

def b41 : Curve := ⟨[5,3,2,1],1440,-39,-39,
  [538,-250,90,70,-358,198,250,-250,90,-218,218,-90,
   250,-250,-198,358,-70,-90,250,-538,378,70,-70,-90,
   -38,38,90,70,-70,-378]⟩

private theorem check41 : b41.check := by decide +kernel

theorem certified41 : Valid b41 :=
  ⟨by decide,by decide,by decide,reciprocal (by decide) (by decide) check41⟩

def b32 : Curve := ⟨[4,3,2,1],1152,-12,-48,
  [272,0,-272,128,144,-128,-16,0,16,128,-144,-128]⟩

private theorem check32 : b32.check := by decide +kernel

theorem certified32 : Valid b32 :=
  ⟨by decide,by decide,by decide,reciprocal (by decide) (by decide) check32⟩

def b311 : Curve := ⟨[5,2,2,1],960,-4,-64,
  [0,0,192,-192,0,0,0,192,-192,0]⟩

private theorem check311 : b311.check := by decide +kernel

theorem certified311 : Valid b311 :=
  ⟨by decide,by decide,by decide,reciprocal (by decide) (by decide) check311⟩

end HookAudit.Five
