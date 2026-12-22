import Conjectures.NHLocalIMarkBase

/-!
# Sharp gap for Grundy value three in i-Mark: IMarkRules

Contributed by NHLOCAL with OpenAI ChatGPT (GPT-6.2) in
https://github.com/1337isnot1337/solved-conjectures/issues/997.
Port of IMarkRules.lean to Lean 4.35.
-/

namespace NHLocal

namespace IMark
set_option maxRecDepth 10000
/-- Exact local recurrence at an arithmetic progression with slope divisible by six. -/
theorem eqAt (k t j : Nat) :
    value ((6*t)*k+(j+1)) = mex (value ((6*t)*k+j))
     (if (j+1)%2=0 then value ((3*t)*k+(j+1)/2) else 3)
     (if (j+1)%3=0 then value ((2*t)*k+(j+1)/3) else 3) := by
  rw [value.eq_def]
  simp only [Nat.mul_assoc]
  generalize t*k = w
  simp only [show 6*w+(j+1) ≠ 0 by omega, ite_false,
    show 6*w+(j+1)-1=6*w+j by omega,
    show (6*w+(j+1))%2=(j+1)%2 by omega,
    show (6*w+(j+1))%3=(j+1)%3 by omega,
    show (6*w+(j+1))/2=3*w+(j+1)/2 by omega,
    show (6*w+(j+1))/3=2*w+(j+1)/3 by omega]

theorem allVals (a : GVal) : a ≠ 0 → a ≠ 1 → a ≠ 2 → a ≠ 3 → False := by
  decide +revert

theorem distinct01 (a : GVal) : a = 0 → a = 1 → False := by
  decide +revert

theorem distinct02 (a : GVal) : a = 0 → a = 2 → False := by
  decide +revert

theorem distinct03 (a : GVal) : a = 0 → a = 3 → False := by
  decide +revert

theorem distinct12 (a : GVal) : a = 1 → a = 2 → False := by
  decide +revert

theorem distinct13 (a : GVal) : a = 1 → a = 3 → False := by
  decide +revert

theorem distinct23 (a : GVal) : a = 2 → a = 3 → False := by
  decide +revert

theorem monex00 (a : GVal) {z : GVal} (e : z = mex a 3 3) : z = 0 → a = 0 → False := by
  subst z
  decide +revert

theorem monex10 (a : GVal) {z : GVal} (e : z = mex a 3 3) : z = 1 → a = 1 → False := by
  subst z
  decide +revert

theorem money10 (a : GVal) {z : GVal} (e : z = mex a 3 3) : z = 1 → a ≠ 0 → False := by
  subst z
  decide +revert

theorem monex20 (a : GVal) {z : GVal} (e : z = mex a 3 3) : z = 2 → a = 2 → False := by
  subst z
  decide +revert

theorem money20 (a : GVal) {z : GVal} (e : z = mex a 3 3) : z = 2 → a ≠ 0 → False := by
  subst z
  decide +revert

theorem money21 (a : GVal) {z : GVal} (e : z = mex a 3 3) : z = 2 → a ≠ 1 → False := by
  subst z
  decide +revert

theorem monex30 (a : GVal) {z : GVal} (e : z = mex a 3 3) : z = 3 → a = 3 → False := by
  subst z
  decide +revert

theorem money30 (a : GVal) {z : GVal} (e : z = mex a 3 3) : z = 3 → a ≠ 0 → False := by
  subst z
  decide +revert

theorem money31 (a : GVal) {z : GVal} (e : z = mex a 3 3) : z = 3 → a ≠ 1 → False := by
  subst z
  decide +revert

theorem money32 (a : GVal) {z : GVal} (e : z = mex a 3 3) : z = 3 → a ≠ 2 → False := by
  subst z
  decide +revert

theorem m23x00 (a b c : GVal) {z : GVal} (e : z = mex a b c) : z = 0 → a = 0 → False := by
  subst z
  decide +revert

theorem m23x01 (a b c : GVal) {z : GVal} (e : z = mex a b c) : z = 0 → b = 0 → False := by
  subst z
  decide +revert

theorem m23x02 (a b c : GVal) {z : GVal} (e : z = mex a b c) : z = 0 → c = 0 → False := by
  subst z
  decide +revert

theorem m23x10 (a b c : GVal) {z : GVal} (e : z = mex a b c) : z = 1 → a = 1 → False := by
  subst z
  decide +revert

theorem m23x11 (a b c : GVal) {z : GVal} (e : z = mex a b c) : z = 1 → b = 1 → False := by
  subst z
  decide +revert

theorem m23x12 (a b c : GVal) {z : GVal} (e : z = mex a b c) : z = 1 → c = 1 → False := by
  subst z
  decide +revert

theorem m23y10 (a b c : GVal) {z : GVal} (e : z = mex a b c) : z = 1 → a ≠ 0 → b ≠ 0 → c ≠ 0 → False := by
  subst z
  decide +revert

theorem m23x20 (a b c : GVal) {z : GVal} (e : z = mex a b c) : z = 2 → a = 2 → False := by
  subst z
  decide +revert

theorem m23x21 (a b c : GVal) {z : GVal} (e : z = mex a b c) : z = 2 → b = 2 → False := by
  subst z
  decide +revert

theorem m23x22 (a b c : GVal) {z : GVal} (e : z = mex a b c) : z = 2 → c = 2 → False := by
  subst z
  decide +revert

theorem m23y20 (a b c : GVal) {z : GVal} (e : z = mex a b c) : z = 2 → a ≠ 0 → b ≠ 0 → c ≠ 0 → False := by
  subst z
  decide +revert

theorem m23y21 (a b c : GVal) {z : GVal} (e : z = mex a b c) : z = 2 → a ≠ 1 → b ≠ 1 → c ≠ 1 → False := by
  subst z
  decide +revert

theorem m23x30 (a b c : GVal) {z : GVal} (e : z = mex a b c) : z = 3 → a = 3 → False := by
  subst z
  decide +revert

theorem m23x31 (a b c : GVal) {z : GVal} (e : z = mex a b c) : z = 3 → b = 3 → False := by
  subst z
  decide +revert

theorem m23x32 (a b c : GVal) {z : GVal} (e : z = mex a b c) : z = 3 → c = 3 → False := by
  subst z
  decide +revert

theorem m23y30 (a b c : GVal) {z : GVal} (e : z = mex a b c) : z = 3 → a ≠ 0 → b ≠ 0 → c ≠ 0 → False := by
  subst z
  decide +revert

theorem m23y31 (a b c : GVal) {z : GVal} (e : z = mex a b c) : z = 3 → a ≠ 1 → b ≠ 1 → c ≠ 1 → False := by
  subst z
  decide +revert

theorem m23y32 (a b c : GVal) {z : GVal} (e : z = mex a b c) : z = 3 → a ≠ 2 → b ≠ 2 → c ≠ 2 → False := by
  subst z
  decide +revert

theorem m3x00 (a c : GVal) {z : GVal} (e : z = mex a 3 c) : z = 0 → a = 0 → False := by
  subst z
  decide +revert

theorem m3x01 (a c : GVal) {z : GVal} (e : z = mex a 3 c) : z = 0 → c = 0 → False := by
  subst z
  decide +revert

theorem m3x10 (a c : GVal) {z : GVal} (e : z = mex a 3 c) : z = 1 → a = 1 → False := by
  subst z
  decide +revert

theorem m3x11 (a c : GVal) {z : GVal} (e : z = mex a 3 c) : z = 1 → c = 1 → False := by
  subst z
  decide +revert

theorem m3y10 (a c : GVal) {z : GVal} (e : z = mex a 3 c) : z = 1 → a ≠ 0 → c ≠ 0 → False := by
  subst z
  decide +revert

theorem m3x20 (a c : GVal) {z : GVal} (e : z = mex a 3 c) : z = 2 → a = 2 → False := by
  subst z
  decide +revert

theorem m3x21 (a c : GVal) {z : GVal} (e : z = mex a 3 c) : z = 2 → c = 2 → False := by
  subst z
  decide +revert

theorem m3y20 (a c : GVal) {z : GVal} (e : z = mex a 3 c) : z = 2 → a ≠ 0 → c ≠ 0 → False := by
  subst z
  decide +revert

theorem m3y21 (a c : GVal) {z : GVal} (e : z = mex a 3 c) : z = 2 → a ≠ 1 → c ≠ 1 → False := by
  subst z
  decide +revert

theorem m3x30 (a c : GVal) {z : GVal} (e : z = mex a 3 c) : z = 3 → a = 3 → False := by
  subst z
  decide +revert

theorem m3x31 (a c : GVal) {z : GVal} (e : z = mex a 3 c) : z = 3 → c = 3 → False := by
  subst z
  decide +revert

theorem m3y30 (a c : GVal) {z : GVal} (e : z = mex a 3 c) : z = 3 → a ≠ 0 → c ≠ 0 → False := by
  subst z
  decide +revert

theorem m3y31 (a c : GVal) {z : GVal} (e : z = mex a 3 c) : z = 3 → a ≠ 1 → c ≠ 1 → False := by
  subst z
  decide +revert

theorem m3y32 (a c : GVal) {z : GVal} (e : z = mex a 3 c) : z = 3 → a ≠ 2 → c ≠ 2 → False := by
  subst z
  decide +revert

theorem m2x00 (a b : GVal) {z : GVal} (e : z = mex a b 3) : z = 0 → a = 0 → False := by
  subst z
  decide +revert

theorem m2x01 (a b : GVal) {z : GVal} (e : z = mex a b 3) : z = 0 → b = 0 → False := by
  subst z
  decide +revert

theorem m2x10 (a b : GVal) {z : GVal} (e : z = mex a b 3) : z = 1 → a = 1 → False := by
  subst z
  decide +revert

theorem m2x11 (a b : GVal) {z : GVal} (e : z = mex a b 3) : z = 1 → b = 1 → False := by
  subst z
  decide +revert

theorem m2y10 (a b : GVal) {z : GVal} (e : z = mex a b 3) : z = 1 → a ≠ 0 → b ≠ 0 → False := by
  subst z
  decide +revert

theorem m2x20 (a b : GVal) {z : GVal} (e : z = mex a b 3) : z = 2 → a = 2 → False := by
  subst z
  decide +revert

theorem m2x21 (a b : GVal) {z : GVal} (e : z = mex a b 3) : z = 2 → b = 2 → False := by
  subst z
  decide +revert

theorem m2y20 (a b : GVal) {z : GVal} (e : z = mex a b 3) : z = 2 → a ≠ 0 → b ≠ 0 → False := by
  subst z
  decide +revert

theorem m2y21 (a b : GVal) {z : GVal} (e : z = mex a b 3) : z = 2 → a ≠ 1 → b ≠ 1 → False := by
  subst z
  decide +revert

theorem m2x30 (a b : GVal) {z : GVal} (e : z = mex a b 3) : z = 3 → a = 3 → False := by
  subst z
  decide +revert

theorem m2x31 (a b : GVal) {z : GVal} (e : z = mex a b 3) : z = 3 → b = 3 → False := by
  subst z
  decide +revert

theorem m2y30 (a b : GVal) {z : GVal} (e : z = mex a b 3) : z = 3 → a ≠ 0 → b ≠ 0 → False := by
  subst z
  decide +revert

theorem m2y31 (a b : GVal) {z : GVal} (e : z = mex a b 3) : z = 3 → a ≠ 1 → b ≠ 1 → False := by
  subst z
  decide +revert

theorem m2y32 (a b : GVal) {z : GVal} (e : z = mex a b 3) : z = 3 → a ≠ 2 → b ≠ 2 → False := by
  subst z
  decide +revert

end IMark

end NHLocal
