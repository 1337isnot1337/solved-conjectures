import Conjectures.NHLocalIMarkBase

/-!
# Sharp gap for Grundy value three in i-Mark: IMarkWitness

Contributed by NHLOCAL with OpenAI ChatGPT (GPT-6.2) in
https://github.com/1337isnot1337/solved-conjectures/issues/997.
Port of IMarkWitness.lean to Lean 4.35.
-/

namespace NHLocal

namespace IMark

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
set_option Elab.async false

/-! This sparse certificate checks the recurrence exactly near the critical gap. Each transition allows every possible predecessor in its recorded mask. The division values in each certificate come from earlier verified statements. -/

private theorem step (n : Nat) (hn : n ≠ 0) (b c : GVal) (hb : (if n%2=0 then value (n/2) else 3)=b) (hc : (if n%3=0 then value (n/3) else 3)=c) : value n = mex (value (n-1)) b c := by
  rw [value, ite_eq_right hn, hb, hc]

private theorem tm_1_0_0 (z : GVal) (_hz : z = 0) : mex z 0 0 = 1 := by
  decide +revert

private theorem tm_1_0_3 (z : GVal) (_hz : z = 0) : mex z 0 3 = 1 := by
  decide +revert

private theorem tm_1_1_0 (z : GVal) (_hz : z = 0) : mex z 1 0 = 2 := by
  decide +revert

private theorem tm_1_1_1 (z : GVal) (_hz : z = 0) : mex z 1 1 = 2 := by
  decide +revert

private theorem tm_1_1_2 (z : GVal) (_hz : z = 0) : mex z 1 2 = 3 := by
  decide +revert

private theorem tm_1_1_3 (z : GVal) (_hz : z = 0) : mex z 1 3 = 2 := by
  decide +revert

private theorem tm_1_2_0 (z : GVal) (_hz : z = 0) : mex z 2 0 = 1 := by
  decide +revert

private theorem tm_1_2_1 (z : GVal) (_hz : z = 0) : mex z 2 1 = 3 := by
  decide +revert

private theorem tm_1_2_2 (z : GVal) (_hz : z = 0) : mex z 2 2 = 1 := by
  decide +revert

private theorem tm_1_2_3 (z : GVal) (_hz : z = 0) : mex z 2 3 = 1 := by
  decide +revert

private theorem tm_1_3_0 (z : GVal) (_hz : z = 0) : mex z 3 0 = 1 := by
  decide +revert

private theorem tm_1_3_1 (z : GVal) (_hz : z = 0) : mex z 3 1 = 2 := by
  decide +revert

private theorem tm_1_3_2 (z : GVal) (_hz : z = 0) : mex z 3 2 = 1 := by
  decide +revert

private theorem tm_1_3_3 (z : GVal) (_hz : z = 0) : mex z 3 3 = 1 := by
  decide +revert

private theorem tm_2_0_1 (z : GVal) (_hz : z = 1) : mex z 0 1 = 2 := by
  decide +revert

private theorem tm_2_0_2 (z : GVal) (_hz : z = 1) : mex z 0 2 = 3 := by
  decide +revert

private theorem tm_2_0_3 (z : GVal) (_hz : z = 1) : mex z 0 3 = 2 := by
  decide +revert

private theorem tm_2_1_1 (z : GVal) (_hz : z = 1) : mex z 1 1 = 0 := by
  decide +revert

private theorem tm_2_1_3 (z : GVal) (_hz : z = 1) : mex z 1 3 = 0 := by
  decide +revert

private theorem tm_2_2_1 (z : GVal) (_hz : z = 1) : mex z 2 1 = 0 := by
  decide +revert

private theorem tm_2_2_2 (z : GVal) (_hz : z = 1) : mex z 2 2 = 0 := by
  decide +revert

private theorem tm_2_2_3 (z : GVal) (_hz : z = 1) : mex z 2 3 = 0 := by
  decide +revert

private theorem tm_2_3_0 (z : GVal) (_hz : z = 1) : mex z 3 0 = 2 := by
  decide +revert

private theorem tm_2_3_1 (z : GVal) (_hz : z = 1) : mex z 3 1 = 0 := by
  decide +revert

private theorem tm_2_3_2 (z : GVal) (_hz : z = 1) : mex z 3 2 = 0 := by
  decide +revert

private theorem tm_2_3_3 (z : GVal) (_hz : z = 1) : mex z 3 3 = 0 := by
  decide +revert

private theorem tm_3_1_0 (z : GVal) (_hz : z = 0 ∨ z = 1) : mex z 1 0 = 2 := by
  decide +revert

private theorem tm_4_0_3 (z : GVal) (_hz : z = 2) : mex z 0 3 = 1 := by
  decide +revert

private theorem tm_4_1_3 (z : GVal) (_hz : z = 2) : mex z 1 3 = 0 := by
  decide +revert

private theorem tm_4_2_3 (z : GVal) (_hz : z = 2) : mex z 2 3 = 0 := by
  decide +revert

private theorem tm_4_3_0 (z : GVal) (_hz : z = 2) : mex z 3 0 = 1 := by
  decide +revert

private theorem tm_4_3_1 (z : GVal) (_hz : z = 2) : mex z 3 1 = 0 := by
  decide +revert

private theorem tm_4_3_2 (z : GVal) (_hz : z = 2) : mex z 3 2 = 0 := by
  decide +revert

private theorem tm_4_3_3 (z : GVal) (_hz : z = 2) : mex z 3 3 = 0 := by
  decide +revert

private theorem tm_5_3_0 (z : GVal) (_hz : z = 0 ∨ z = 2) : mex z 3 0 = 1 := by
  decide +revert

private theorem tm_6_1_3 (z : GVal) (_hz : z = 1 ∨ z = 2) : mex z 1 3 = 0 := by
  decide +revert

private theorem tm_6_2_3 (z : GVal) (_hz : z = 1 ∨ z = 2) : mex z 2 3 = 0 := by
  decide +revert

private theorem tm_6_3_1 (z : GVal) (_hz : z = 1 ∨ z = 2) : mex z 3 1 = 0 := by
  decide +revert

private theorem tm_6_3_2 (z : GVal) (_hz : z = 1 ∨ z = 2) : mex z 3 2 = 0 := by
  decide +revert

private theorem tm_6_3_3 (z : GVal) (_hz : z = 1 ∨ z = 2) : mex z 3 3 = 0 := by
  decide +revert

private theorem tm_8_3_3 (z : GVal) (_hz : z = 3) : mex z 3 3 = 0 := by
  decide +revert

private theorem tm_10_3_3 (z : GVal) (_hz : z = 1 ∨ z = 3) : mex z 3 3 = 0 := by
  decide +revert

private theorem tm_12_3_3 (z : GVal) (_hz : z = 2 ∨ z = 3) : mex z 3 3 = 0 := by
  decide +revert

private theorem tm_15_0_0 (z : GVal) (_hz : True) : mex z 0 0 = 1 ∨ mex z 0 0 = 2 := by
  decide +revert

private theorem tm_15_0_1 (z : GVal) (_hz : True) : mex z 0 1 = 2 ∨ mex z 0 1 = 3 := by
  decide +revert

private theorem tm_15_0_2 (z : GVal) (_hz : True) : mex z 0 2 = 1 ∨ mex z 0 2 = 3 := by
  decide +revert

private theorem tm_15_0_3 (z : GVal) (_hz : True) : mex z 0 3 = 1 ∨ mex z 0 3 = 2 := by
  decide +revert

private theorem tm_15_1_0 (z : GVal) (_hz : True) : mex z 1 0 = 2 ∨ mex z 1 0 = 3 := by
  decide +revert

private theorem tm_15_1_3 (z : GVal) (_hz : True) : mex z 1 3 = 0 ∨ mex z 1 3 = 2 := by
  decide +revert

private theorem tm_15_2_0 (z : GVal) (_hz : True) : mex z 2 0 = 1 ∨ mex z 2 0 = 3 := by
  decide +revert

private theorem tm_15_3_0 (z : GVal) (_hz : True) : mex z 3 0 = 1 ∨ mex z 3 0 = 2 := by
  decide +revert

private theorem tm_15_3_3 (z : GVal) (_hz : True) : mex z 3 3 = 0 ∨ mex z 3 3 = 1 := by
  decide +revert

/- Keeping the recurrence abstract here prevents definitional equality
from unfolding the game at large literal arguments. -/
section
variable (f : Nat → GVal) (h0 : f 0 = 0)
  (nextStep : ∀ (n : Nat) (_hn : n ≠ 0) (b c : GVal) (_hb : (if n%2=0 then f (n/2) else 3)=b) (_hc : (if n%3=0 then f (n/3) else 3)=c), f n = mex (f (n-1)) b c)

include h0 nextStep

omit nextStep in
private theorem z0 : f 0 = 0 := h0

private theorem z1 : f 1 = 1 := by
  rewrite [nextStep 1 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 0) (z0 f h0)

private theorem z2 : f 2 = 0 := by
  rewrite [nextStep 2 (by decide) 1 3 (z1 f h0 nextStep) rfl]
  exact tm_2_1_3 (f 1) (z1 f h0 nextStep)

private theorem z3 : f 3 = 2 := by
  rewrite [nextStep 3 (by decide) 3 1 rfl (z1 f h0 nextStep)]
  exact tm_1_3_1 (f 2) (z2 f h0 nextStep)

private theorem z4 : f 4 = 1 := by
  rewrite [nextStep 4 (by decide) 0 3 (z2 f h0 nextStep) rfl]
  exact tm_4_0_3 (f 3) (z3 f h0 nextStep)

private theorem z5 : f 6 = 1 ∨ f 6 = 3 := by
  rewrite [nextStep 6 (by decide) 2 0 (z3 f h0 nextStep) (z2 f h0 nextStep)]
  exact tm_15_2_0 (f 5) True.intro

private theorem z6 : f 7 = 0 := by
  rewrite [nextStep 7 (by decide) 3 3 rfl rfl]
  exact tm_10_3_3 (f 6) (z5 f h0 nextStep)

private theorem z7 : f 8 = 2 := by
  rewrite [nextStep 8 (by decide) 1 3 (z4 f h0 nextStep) rfl]
  exact tm_1_1_3 (f 7) (z6 f h0 nextStep)

private theorem z8 : f 9 = 0 := by
  rewrite [nextStep 9 (by decide) 3 2 rfl (z3 f h0 nextStep)]
  exact tm_4_3_2 (f 8) (z7 f h0 nextStep)

private theorem z9 : f 5 = 0 := by
  rewrite [nextStep 5 (by decide) 3 3 rfl rfl]
  exact tm_2_3_3 (f 4) (z4 f h0 nextStep)

private theorem z10 : f 6 = 1 := by
  rewrite [nextStep 6 (by decide) 2 0 (z3 f h0 nextStep) (z2 f h0 nextStep)]
  exact tm_1_2_0 (f 5) (z9 f h0 nextStep)

private theorem z11 : f 10 = 1 := by
  rewrite [nextStep 10 (by decide) 0 3 (z9 f h0 nextStep) rfl]
  exact tm_1_0_3 (f 9) (z8 f h0 nextStep)

private theorem z12 : f 11 = 0 := by
  rewrite [nextStep 11 (by decide) 3 3 rfl rfl]
  exact tm_2_3_3 (f 10) (z11 f h0 nextStep)

private theorem z13 : f 12 = 2 := by
  rewrite [nextStep 12 (by decide) 1 1 (z10 f h0 nextStep) (z4 f h0 nextStep)]
  exact tm_1_1_1 (f 11) (z12 f h0 nextStep)

private theorem z14 : f 13 = 0 := by
  rewrite [nextStep 13 (by decide) 3 3 rfl rfl]
  exact tm_4_3_3 (f 12) (z13 f h0 nextStep)

private theorem z15 : f 14 = 1 := by
  rewrite [nextStep 14 (by decide) 0 3 (z6 f h0 nextStep) rfl]
  exact tm_1_0_3 (f 13) (z14 f h0 nextStep)

private theorem z16 : f 15 = 2 := by
  rewrite [nextStep 15 (by decide) 3 0 rfl (z9 f h0 nextStep)]
  exact tm_2_3_0 (f 14) (z15 f h0 nextStep)

private theorem z17 : f 27 = 1 ∨ f 27 = 2 := by
  rewrite [nextStep 27 (by decide) 3 0 rfl (z8 f h0 nextStep)]
  exact tm_15_3_0 (f 26) True.intro

private theorem z18 : f 28 = 0 := by
  rewrite [nextStep 28 (by decide) 1 3 (z15 f h0 nextStep) rfl]
  exact tm_6_1_3 (f 27) (z17 f h0 nextStep)

private theorem z19 : f 29 = 1 := by
  rewrite [nextStep 29 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 28) (z18 f h0 nextStep)

private theorem z20 : f 30 = 0 := by
  rewrite [nextStep 30 (by decide) 2 1 (z16 f h0 nextStep) (z11 f h0 nextStep)]
  exact tm_2_2_1 (f 29) (z19 f h0 nextStep)

private theorem z21 : f 18 = 2 ∨ f 18 = 3 := by
  rewrite [nextStep 18 (by decide) 0 1 (z8 f h0 nextStep) (z10 f h0 nextStep)]
  exact tm_15_0_1 (f 17) True.intro

private theorem z22 : f 19 = 0 := by
  rewrite [nextStep 19 (by decide) 3 3 rfl rfl]
  exact tm_12_3_3 (f 18) (z21 f h0 nextStep)

private theorem z23 : f 20 = 2 := by
  rewrite [nextStep 20 (by decide) 1 3 (z11 f h0 nextStep) rfl]
  exact tm_1_1_3 (f 19) (z22 f h0 nextStep)

private theorem z24 : f 60 = 1 ∨ f 60 = 3 := by
  rewrite [nextStep 60 (by decide) 0 2 (z20 f h0 nextStep) (z23 f h0 nextStep)]
  exact tm_15_0_2 (f 59) True.intro

private theorem z25 : f 61 = 0 := by
  rewrite [nextStep 61 (by decide) 3 3 rfl rfl]
  exact tm_10_3_3 (f 60) (z24 f h0 nextStep)

private theorem z26 : f 39 = 1 ∨ f 39 = 2 := by
  rewrite [nextStep 39 (by decide) 3 0 rfl (z14 f h0 nextStep)]
  exact tm_15_3_0 (f 38) True.intro

private theorem z27 : f 40 = 0 := by
  rewrite [nextStep 40 (by decide) 2 3 (z23 f h0 nextStep) rfl]
  exact tm_6_2_3 (f 39) (z26 f h0 nextStep)

private theorem z28 : f 41 = 1 := by
  rewrite [nextStep 41 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 40) (z27 f h0 nextStep)

private theorem z29 : f 122 = 1 ∨ f 122 = 2 := by
  rewrite [nextStep 122 (by decide) 0 3 (z25 f h0 nextStep) rfl]
  exact tm_15_0_3 (f 121) True.intro

private theorem z30 : f 123 = 0 := by
  rewrite [nextStep 123 (by decide) 3 1 rfl (z28 f h0 nextStep)]
  exact tm_6_3_1 (f 122) (z29 f h0 nextStep)

private theorem z31 : f 21 = 1 := by
  rewrite [nextStep 21 (by decide) 3 0 rfl (z6 f h0 nextStep)]
  exact tm_4_3_0 (f 20) (z23 f h0 nextStep)

private theorem z32 : f 22 = 2 := by
  rewrite [nextStep 22 (by decide) 0 3 (z12 f h0 nextStep) rfl]
  exact tm_2_0_3 (f 21) (z31 f h0 nextStep)

private theorem z33 : f 42 = 0 := by
  rewrite [nextStep 42 (by decide) 1 1 (z31 f h0 nextStep) (z15 f h0 nextStep)]
  exact tm_2_1_1 (f 41) (z28 f h0 nextStep)

private theorem z34 : f 43 = 1 := by
  rewrite [nextStep 43 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 42) (z33 f h0 nextStep)

private theorem z35 : f 44 = 0 := by
  rewrite [nextStep 44 (by decide) 2 3 (z32 f h0 nextStep) rfl]
  exact tm_2_2_3 (f 43) (z34 f h0 nextStep)

private theorem z36 : f 45 = 1 := by
  rewrite [nextStep 45 (by decide) 3 2 rfl (z16 f h0 nextStep)]
  exact tm_1_3_2 (f 44) (z35 f h0 nextStep)

private theorem z37 : f 23 = 0 := by
  rewrite [nextStep 23 (by decide) 3 3 rfl rfl]
  exact tm_4_3_3 (f 22) (z32 f h0 nextStep)

private theorem z38 : f 46 = 2 := by
  rewrite [nextStep 46 (by decide) 0 3 (z37 f h0 nextStep) rfl]
  exact tm_2_0_3 (f 45) (z36 f h0 nextStep)

private theorem z39 : f 90 = 2 ∨ f 90 = 3 := by
  rewrite [nextStep 90 (by decide) 1 0 (z36 f h0 nextStep) (z20 f h0 nextStep)]
  exact tm_15_1_0 (f 89) True.intro

private theorem z40 : f 91 = 0 := by
  rewrite [nextStep 91 (by decide) 3 3 rfl rfl]
  exact tm_12_3_3 (f 90) (z39 f h0 nextStep)

private theorem z41 : f 92 = 1 := by
  rewrite [nextStep 92 (by decide) 2 3 (z38 f h0 nextStep) rfl]
  exact tm_1_2_3 (f 91) (z40 f h0 nextStep)

private theorem z42 : f 183 = 1 ∨ f 183 = 2 := by
  rewrite [nextStep 183 (by decide) 3 0 rfl (z25 f h0 nextStep)]
  exact tm_15_3_0 (f 182) True.intro

private theorem z43 : f 184 = 0 := by
  rewrite [nextStep 184 (by decide) 1 3 (z41 f h0 nextStep) rfl]
  exact tm_6_1_3 (f 183) (z42 f h0 nextStep)

private theorem z44 : f 185 = 1 := by
  rewrite [nextStep 185 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 184) (z43 f h0 nextStep)

private theorem z45 : f 31 = 1 := by
  rewrite [nextStep 31 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 30) (z20 f h0 nextStep)

private theorem z46 : f 93 = 0 := by
  rewrite [nextStep 93 (by decide) 3 1 rfl (z45 f h0 nextStep)]
  exact tm_2_3_1 (f 92) (z41 f h0 nextStep)

private theorem z47 : f 62 = 2 := by
  rewrite [nextStep 62 (by decide) 1 3 (z45 f h0 nextStep) rfl]
  exact tm_1_1_3 (f 61) (z25 f h0 nextStep)

private theorem z48 : f 186 = 3 := by
  rewrite [nextStep 186 (by decide) 0 2 (z46 f h0 nextStep) (z47 f h0 nextStep)]
  exact tm_2_0_2 (f 185) (z44 f h0 nextStep)

private theorem z49 : f 124 = 1 := by
  rewrite [nextStep 124 (by decide) 2 3 (z47 f h0 nextStep) rfl]
  exact tm_1_2_3 (f 123) (z30 f h0 nextStep)

private theorem z50 : f 369 = 1 ∨ f 369 = 2 := by
  rewrite [nextStep 369 (by decide) 3 0 rfl (z30 f h0 nextStep)]
  exact tm_15_3_0 (f 368) True.intro

private theorem z51 : f 370 = 0 := by
  rewrite [nextStep 370 (by decide) 1 3 (z44 f h0 nextStep) rfl]
  exact tm_6_1_3 (f 369) (z50 f h0 nextStep)

private theorem z52 : f 371 = 1 := by
  rewrite [nextStep 371 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 370) (z51 f h0 nextStep)

private theorem z53 : f 372 = 0 := by
  rewrite [nextStep 372 (by decide) 3 1 (z48 f h0 nextStep) (z49 f h0 nextStep)]
  exact tm_2_3_1 (f 371) (z52 f h0 nextStep)

private theorem z54 : f 24 = 1 := by
  rewrite [nextStep 24 (by decide) 2 2 (z13 f h0 nextStep) (z7 f h0 nextStep)]
  exact tm_1_2_2 (f 23) (z37 f h0 nextStep)

private theorem z55 : f 25 = 0 := by
  rewrite [nextStep 25 (by decide) 3 3 rfl rfl]
  exact tm_2_3_3 (f 24) (z54 f h0 nextStep)

private theorem z56 : f 26 = 1 := by
  rewrite [nextStep 26 (by decide) 0 3 (z14 f h0 nextStep) rfl]
  exact tm_1_0_3 (f 25) (z55 f h0 nextStep)

private theorem z57 : f 27 = 2 := by
  rewrite [nextStep 27 (by decide) 3 0 rfl (z8 f h0 nextStep)]
  exact tm_2_3_0 (f 26) (z56 f h0 nextStep)

private theorem z58 : f 80 = 1 ∨ f 80 = 2 := by
  rewrite [nextStep 80 (by decide) 0 3 (z27 f h0 nextStep) rfl]
  exact tm_15_0_3 (f 79) True.intro

private theorem z59 : f 81 = 0 := by
  rewrite [nextStep 81 (by decide) 3 2 rfl (z57 f h0 nextStep)]
  exact tm_6_3_2 (f 80) (z58 f h0 nextStep)

private theorem z60 : f 82 = 2 := by
  rewrite [nextStep 82 (by decide) 1 3 (z28 f h0 nextStep) rfl]
  exact tm_1_1_3 (f 81) (z59 f h0 nextStep)

private theorem z61 : f 246 = 1 ∨ f 246 = 3 := by
  rewrite [nextStep 246 (by decide) 0 2 (z30 f h0 nextStep) (z60 f h0 nextStep)]
  exact tm_15_0_2 (f 245) True.intro

private theorem z62 : f 247 = 0 := by
  rewrite [nextStep 247 (by decide) 3 3 rfl rfl]
  exact tm_10_3_3 (f 246) (z61 f h0 nextStep)

private theorem z63 : f 248 = 2 := by
  rewrite [nextStep 248 (by decide) 1 3 (z49 f h0 nextStep) rfl]
  exact tm_1_1_3 (f 247) (z62 f h0 nextStep)

private theorem z64 : f 373 = 1 := by
  rewrite [nextStep 373 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 372) (z53 f h0 nextStep)

private theorem z65 : f 83 = 0 := by
  rewrite [nextStep 83 (by decide) 3 3 rfl rfl]
  exact tm_4_3_3 (f 82) (z60 f h0 nextStep)

private theorem z66 : f 249 = 1 := by
  rewrite [nextStep 249 (by decide) 3 0 rfl (z65 f h0 nextStep)]
  exact tm_4_3_0 (f 248) (z63 f h0 nextStep)

private theorem z67 : f 187 = 0 := by
  rewrite [nextStep 187 (by decide) 3 3 rfl rfl]
  exact tm_8_3_3 (f 186) (z48 f h0 nextStep)

private theorem z68 : f 374 = 2 := by
  rewrite [nextStep 374 (by decide) 0 3 (z67 f h0 nextStep) rfl]
  exact tm_2_0_3 (f 373) (z64 f h0 nextStep)

private theorem z69 : f 744 = 1 ∨ f 744 = 3 := by
  rewrite [nextStep 744 (by decide) 0 2 (z53 f h0 nextStep) (z63 f h0 nextStep)]
  exact tm_15_0_2 (f 743) True.intro

private theorem z70 : f 745 = 0 := by
  rewrite [nextStep 745 (by decide) 3 3 rfl rfl]
  exact tm_10_3_3 (f 744) (z69 f h0 nextStep)

private theorem z71 : f 746 = 2 := by
  rewrite [nextStep 746 (by decide) 1 3 (z64 f h0 nextStep) rfl]
  exact tm_1_1_3 (f 745) (z70 f h0 nextStep)

private theorem z72 : f 747 = 0 := by
  rewrite [nextStep 747 (by decide) 3 1 rfl (z66 f h0 nextStep)]
  exact tm_4_3_1 (f 746) (z71 f h0 nextStep)

private theorem z73 : f 748 = 1 := by
  rewrite [nextStep 748 (by decide) 2 3 (z68 f h0 nextStep) rfl]
  exact tm_1_2_3 (f 747) (z72 f h0 nextStep)

private theorem z74 : f 749 = 0 := by
  rewrite [nextStep 749 (by decide) 3 3 rfl rfl]
  exact tm_2_3_3 (f 748) (z73 f h0 nextStep)

private theorem z75 : f 1498 = 1 ∨ f 1498 = 2 := by
  rewrite [nextStep 1498 (by decide) 0 3 (z74 f h0 nextStep) rfl]
  exact tm_15_0_3 (f 1497) True.intro

private theorem z76 : f 1499 = 0 := by
  rewrite [nextStep 1499 (by decide) 3 3 rfl rfl]
  exact tm_6_3_3 (f 1498) (z75 f h0 nextStep)

private theorem z77 : f 125 = 0 := by
  rewrite [nextStep 125 (by decide) 3 3 rfl rfl]
  exact tm_2_3_3 (f 124) (z49 f h0 nextStep)

private theorem z78 : f 375 = 1 := by
  rewrite [nextStep 375 (by decide) 3 0 rfl (z77 f h0 nextStep)]
  exact tm_4_3_0 (f 374) (z68 f h0 nextStep)

private theorem z79 : f 250 = 2 := by
  rewrite [nextStep 250 (by decide) 0 3 (z77 f h0 nextStep) rfl]
  exact tm_2_0_3 (f 249) (z66 f h0 nextStep)

private theorem z80 : f 750 = 3 := by
  rewrite [nextStep 750 (by decide) 1 2 (z78 f h0 nextStep) (z79 f h0 nextStep)]
  exact tm_1_1_2 (f 749) (z74 f h0 nextStep)

private theorem z81 : f 16 = 0 := by
  rewrite [nextStep 16 (by decide) 2 3 (z7 f h0 nextStep) rfl]
  exact tm_4_2_3 (f 15) (z16 f h0 nextStep)

private theorem z82 : f 17 = 1 := by
  rewrite [nextStep 17 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 16) (z81 f h0 nextStep)

private theorem z83 : f 18 = 2 := by
  rewrite [nextStep 18 (by decide) 0 1 (z8 f h0 nextStep) (z10 f h0 nextStep)]
  exact tm_2_0_1 (f 17) (z82 f h0 nextStep)

private theorem z84 : f 50 = 1 ∨ f 50 = 2 := by
  rewrite [nextStep 50 (by decide) 0 3 (z55 f h0 nextStep) rfl]
  exact tm_15_0_3 (f 49) True.intro

private theorem z85 : f 51 = 0 := by
  rewrite [nextStep 51 (by decide) 3 1 rfl (z82 f h0 nextStep)]
  exact tm_6_3_1 (f 50) (z84 f h0 nextStep)

private theorem z86 : f 52 = 2 := by
  rewrite [nextStep 52 (by decide) 1 3 (z56 f h0 nextStep) rfl]
  exact tm_1_1_3 (f 51) (z85 f h0 nextStep)

private theorem z87 : f 53 = 0 := by
  rewrite [nextStep 53 (by decide) 3 3 rfl rfl]
  exact tm_4_3_3 (f 52) (z86 f h0 nextStep)

private theorem z88 : f 54 = 1 := by
  rewrite [nextStep 54 (by decide) 2 2 (z57 f h0 nextStep) (z83 f h0 nextStep)]
  exact tm_1_2_2 (f 53) (z87 f h0 nextStep)

private theorem z89 : f 55 = 0 := by
  rewrite [nextStep 55 (by decide) 3 3 rfl rfl]
  exact tm_2_3_3 (f 54) (z88 f h0 nextStep)

private theorem z90 : f 162 = 2 ∨ f 162 = 3 := by
  rewrite [nextStep 162 (by decide) 0 1 (z59 f h0 nextStep) (z88 f h0 nextStep)]
  exact tm_15_0_1 (f 161) True.intro

private theorem z91 : f 163 = 0 := by
  rewrite [nextStep 163 (by decide) 3 3 rfl rfl]
  exact tm_12_3_3 (f 162) (z90 f h0 nextStep)

private theorem z92 : f 164 = 1 := by
  rewrite [nextStep 164 (by decide) 2 3 (z60 f h0 nextStep) rfl]
  exact tm_1_2_3 (f 163) (z91 f h0 nextStep)

private theorem z93 : f 165 = 2 := by
  rewrite [nextStep 165 (by decide) 3 0 rfl (z89 f h0 nextStep)]
  exact tm_2_3_0 (f 164) (z92 f h0 nextStep)

private theorem z94 : f 166 = 1 := by
  rewrite [nextStep 166 (by decide) 0 3 (z65 f h0 nextStep) rfl]
  exact tm_4_0_3 (f 165) (z93 f h0 nextStep)

private theorem z95 : f 494 = 1 ∨ f 494 = 2 := by
  rewrite [nextStep 494 (by decide) 0 3 (z62 f h0 nextStep) rfl]
  exact tm_15_0_3 (f 493) True.intro

private theorem z96 : f 495 = 0 := by
  rewrite [nextStep 495 (by decide) 3 2 rfl (z93 f h0 nextStep)]
  exact tm_6_3_2 (f 494) (z95 f h0 nextStep)

private theorem z97 : f 496 = 1 := by
  rewrite [nextStep 496 (by decide) 2 3 (z63 f h0 nextStep) rfl]
  exact tm_1_2_3 (f 495) (z96 f h0 nextStep)

private theorem z98 : f 497 = 0 := by
  rewrite [nextStep 497 (by decide) 3 3 rfl rfl]
  exact tm_2_3_3 (f 496) (z97 f h0 nextStep)

private theorem z99 : f 498 = 2 := by
  rewrite [nextStep 498 (by decide) 1 1 (z66 f h0 nextStep) (z94 f h0 nextStep)]
  exact tm_1_1_1 (f 497) (z98 f h0 nextStep)

private theorem z100 : f 499 = 0 := by
  rewrite [nextStep 499 (by decide) 3 3 rfl rfl]
  exact tm_4_3_3 (f 498) (z99 f h0 nextStep)

private theorem z101 : f 500 = 1 := by
  rewrite [nextStep 500 (by decide) 2 3 (z79 f h0 nextStep) rfl]
  exact tm_1_2_3 (f 499) (z100 f h0 nextStep)

private theorem z102 : f 1500 = 2 := by
  rewrite [nextStep 1500 (by decide) 3 1 (z80 f h0 nextStep) (z101 f h0 nextStep)]
  exact tm_1_3_1 (f 1499) (z76 f h0 nextStep)

private theorem z103 : f 33 = 1 ∨ f 33 = 2 := by
  rewrite [nextStep 33 (by decide) 3 0 rfl (z12 f h0 nextStep)]
  exact tm_15_3_0 (f 32) True.intro

private theorem z104 : f 34 = 0 := by
  rewrite [nextStep 34 (by decide) 1 3 (z82 f h0 nextStep) rfl]
  exact tm_6_1_3 (f 33) (z103 f h0 nextStep)

private theorem z105 : f 35 = 1 := by
  rewrite [nextStep 35 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 34) (z104 f h0 nextStep)

private theorem z106 : f 36 = 0 := by
  rewrite [nextStep 36 (by decide) 2 2 (z83 f h0 nextStep) (z13 f h0 nextStep)]
  exact tm_2_2_2 (f 35) (z105 f h0 nextStep)

private theorem z107 : f 37 = 1 := by
  rewrite [nextStep 37 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 36) (z106 f h0 nextStep)

private theorem z108 : f 110 = 1 ∨ f 110 = 2 := by
  rewrite [nextStep 110 (by decide) 0 3 (z89 f h0 nextStep) rfl]
  exact tm_15_0_3 (f 109) True.intro

private theorem z109 : f 111 = 0 := by
  rewrite [nextStep 111 (by decide) 3 1 rfl (z107 f h0 nextStep)]
  exact tm_6_3_1 (f 110) (z108 f h0 nextStep)

private theorem z110 : f 332 = 0 ∨ f 332 = 2 := by
  rewrite [nextStep 332 (by decide) 1 3 (z94 f h0 nextStep) rfl]
  exact tm_15_1_3 (f 331) True.intro

private theorem z111 : f 333 = 1 := by
  rewrite [nextStep 333 (by decide) 3 0 rfl (z109 f h0 nextStep)]
  exact tm_5_3_0 (f 332) (z110 f h0 nextStep)

private theorem z112 : f 998 = 1 ∨ f 998 = 2 := by
  rewrite [nextStep 998 (by decide) 0 3 (z100 f h0 nextStep) rfl]
  exact tm_15_0_3 (f 997) True.intro

private theorem z113 : f 999 = 0 := by
  rewrite [nextStep 999 (by decide) 3 1 rfl (z111 f h0 nextStep)]
  exact tm_6_3_1 (f 998) (z112 f h0 nextStep)

private theorem z114 : f 1000 = 2 := by
  rewrite [nextStep 1000 (by decide) 1 3 (z101 f h0 nextStep) rfl]
  exact tm_1_1_3 (f 999) (z113 f h0 nextStep)

private theorem z115 : f 2998 = 1 ∨ f 2998 = 2 := by
  rewrite [nextStep 2998 (by decide) 0 3 (z76 f h0 nextStep) rfl]
  exact tm_15_0_3 (f 2997) True.intro

private theorem z116 : f 2999 = 0 := by
  rewrite [nextStep 2999 (by decide) 3 3 rfl rfl]
  exact tm_6_3_3 (f 2998) (z115 f h0 nextStep)

private theorem z117 : f 3000 = 1 := by
  rewrite [nextStep 3000 (by decide) 2 2 (z102 f h0 nextStep) (z114 f h0 nextStep)]
  exact tm_1_2_2 (f 2999) (z116 f h0 nextStep)

private theorem z118 : f 3001 = 0 := by
  rewrite [nextStep 3001 (by decide) 3 3 rfl rfl]
  exact tm_2_3_3 (f 3000) (z117 f h0 nextStep)

private theorem z119 : f 108 = 2 ∨ f 108 = 3 := by
  rewrite [nextStep 108 (by decide) 1 0 (z88 f h0 nextStep) (z106 f h0 nextStep)]
  exact tm_15_1_0 (f 107) True.intro

private theorem z120 : f 109 = 0 := by
  rewrite [nextStep 109 (by decide) 3 3 rfl rfl]
  exact tm_12_3_3 (f 108) (z119 f h0 nextStep)

private theorem z121 : f 110 = 1 := by
  rewrite [nextStep 110 (by decide) 0 3 (z89 f h0 nextStep) rfl]
  exact tm_1_0_3 (f 109) (z120 f h0 nextStep)

private theorem z122 : f 327 = 1 ∨ f 327 = 2 := by
  rewrite [nextStep 327 (by decide) 3 0 rfl (z120 f h0 nextStep)]
  exact tm_15_3_0 (f 326) True.intro

private theorem z123 : f 328 = 0 := by
  rewrite [nextStep 328 (by decide) 1 3 (z92 f h0 nextStep) rfl]
  exact tm_6_1_3 (f 327) (z122 f h0 nextStep)

private theorem z124 : f 329 = 1 := by
  rewrite [nextStep 329 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 328) (z123 f h0 nextStep)

private theorem z125 : f 330 = 0 := by
  rewrite [nextStep 330 (by decide) 2 1 (z93 f h0 nextStep) (z121 f h0 nextStep)]
  exact tm_2_2_1 (f 329) (z124 f h0 nextStep)

private theorem z126 : f 331 = 1 := by
  rewrite [nextStep 331 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 330) (z125 f h0 nextStep)

private theorem z127 : f 332 = 0 := by
  rewrite [nextStep 332 (by decide) 1 3 (z94 f h0 nextStep) rfl]
  exact tm_2_1_3 (f 331) (z126 f h0 nextStep)

private theorem z128 : f 72 = 2 ∨ f 72 = 3 := by
  rewrite [nextStep 72 (by decide) 0 1 (z106 f h0 nextStep) (z54 f h0 nextStep)]
  exact tm_15_0_1 (f 71) True.intro

private theorem z129 : f 73 = 0 := by
  rewrite [nextStep 73 (by decide) 3 3 rfl rfl]
  exact tm_12_3_3 (f 72) (z128 f h0 nextStep)

private theorem z130 : f 74 = 2 := by
  rewrite [nextStep 74 (by decide) 1 3 (z107 f h0 nextStep) rfl]
  exact tm_1_1_3 (f 73) (z129 f h0 nextStep)

private theorem z131 : f 219 = 1 ∨ f 219 = 2 := by
  rewrite [nextStep 219 (by decide) 3 0 rfl (z129 f h0 nextStep)]
  exact tm_15_3_0 (f 218) True.intro

private theorem z132 : f 220 = 0 := by
  rewrite [nextStep 220 (by decide) 1 3 (z121 f h0 nextStep) rfl]
  exact tm_6_1_3 (f 219) (z131 f h0 nextStep)

private theorem z133 : f 221 = 1 := by
  rewrite [nextStep 221 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 220) (z132 f h0 nextStep)

private theorem z134 : f 222 = 3 := by
  rewrite [nextStep 222 (by decide) 0 2 (z109 f h0 nextStep) (z130 f h0 nextStep)]
  exact tm_2_0_2 (f 221) (z133 f h0 nextStep)

private theorem z135 : f 664 = 1 ∨ f 664 = 2 := by
  rewrite [nextStep 664 (by decide) 0 3 (z127 f h0 nextStep) rfl]
  exact tm_15_0_3 (f 663) True.intro

private theorem z136 : f 665 = 0 := by
  rewrite [nextStep 665 (by decide) 3 3 rfl rfl]
  exact tm_6_3_3 (f 664) (z135 f h0 nextStep)

private theorem z137 : f 666 = 2 := by
  rewrite [nextStep 666 (by decide) 1 3 (z111 f h0 nextStep) (z134 f h0 nextStep)]
  exact tm_1_1_3 (f 665) (z136 f h0 nextStep)

private theorem z138 : f 667 = 0 := by
  rewrite [nextStep 667 (by decide) 3 3 rfl rfl]
  exact tm_4_3_3 (f 666) (z137 f h0 nextStep)

private theorem z139 : f 1998 = 1 ∨ f 1998 = 3 := by
  rewrite [nextStep 1998 (by decide) 0 2 (z113 f h0 nextStep) (z137 f h0 nextStep)]
  exact tm_15_0_2 (f 1997) True.intro

private theorem z140 : f 1999 = 0 := by
  rewrite [nextStep 1999 (by decide) 3 3 rfl rfl]
  exact tm_10_3_3 (f 1998) (z139 f h0 nextStep)

private theorem z141 : f 2000 = 1 := by
  rewrite [nextStep 2000 (by decide) 2 3 (z114 f h0 nextStep) rfl]
  exact tm_1_2_3 (f 1999) (z140 f h0 nextStep)

private theorem z142 : f 2001 = 2 := by
  rewrite [nextStep 2001 (by decide) 3 0 rfl (z138 f h0 nextStep)]
  exact tm_2_3_0 (f 2000) (z141 f h0 nextStep)

private theorem z143 : f 1501 = 0 := by
  rewrite [nextStep 1501 (by decide) 3 3 rfl rfl]
  exact tm_4_3_3 (f 1500) (z102 f h0 nextStep)

private theorem z144 : f 3002 = 1 := by
  rewrite [nextStep 3002 (by decide) 0 3 (z143 f h0 nextStep) rfl]
  exact tm_1_0_3 (f 3001) (z118 f h0 nextStep)

private theorem z145 : f 1001 = 0 := by
  rewrite [nextStep 1001 (by decide) 3 3 rfl rfl]
  exact tm_4_3_3 (f 1000) (z114 f h0 nextStep)

private theorem z146 : f 3003 = 2 := by
  rewrite [nextStep 3003 (by decide) 3 0 rfl (z145 f h0 nextStep)]
  exact tm_2_3_0 (f 3002) (z144 f h0 nextStep)

private theorem z147 : f 2002 = 1 := by
  rewrite [nextStep 2002 (by decide) 0 3 (z145 f h0 nextStep) rfl]
  exact tm_4_0_3 (f 2001) (z142 f h0 nextStep)

private theorem z148 : f 6002 = 1 ∨ f 6002 = 2 := by
  rewrite [nextStep 6002 (by decide) 0 3 (z118 f h0 nextStep) rfl]
  exact tm_15_0_3 (f 6001) True.intro

private theorem z149 : f 6003 = 0 := by
  rewrite [nextStep 6003 (by decide) 3 2 rfl (z142 f h0 nextStep)]
  exact tm_6_3_2 (f 6002) (z148 f h0 nextStep)

private theorem z150 : f 6004 = 2 := by
  rewrite [nextStep 6004 (by decide) 1 3 (z144 f h0 nextStep) rfl]
  exact tm_1_1_3 (f 6003) (z149 f h0 nextStep)

private theorem z151 : f 6005 = 0 := by
  rewrite [nextStep 6005 (by decide) 3 3 rfl rfl]
  exact tm_4_3_3 (f 6004) (z150 f h0 nextStep)

private theorem z152 : f 6006 = 3 := by
  rewrite [nextStep 6006 (by decide) 2 1 (z146 f h0 nextStep) (z147 f h0 nextStep)]
  exact tm_1_2_1 (f 6005) (z151 f h0 nextStep)

private theorem z153 : f 6007 = 0 := by
  rewrite [nextStep 6007 (by decide) 3 3 rfl rfl]
  exact tm_8_3_3 (f 6006) (z152 f h0 nextStep)

private theorem z154 : f 47 = 0 := by
  rewrite [nextStep 47 (by decide) 3 3 rfl rfl]
  exact tm_4_3_3 (f 46) (z38 f h0 nextStep)

private theorem z155 : f 69 = 1 ∨ f 69 = 2 := by
  rewrite [nextStep 69 (by decide) 3 0 rfl (z37 f h0 nextStep)]
  exact tm_15_3_0 (f 68) True.intro

private theorem z156 : f 70 = 0 := by
  rewrite [nextStep 70 (by decide) 1 3 (z105 f h0 nextStep) rfl]
  exact tm_6_1_3 (f 69) (z155 f h0 nextStep)

private theorem z157 : f 71 = 1 := by
  rewrite [nextStep 71 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 70) (z156 f h0 nextStep)

private theorem z158 : f 72 = 2 := by
  rewrite [nextStep 72 (by decide) 0 1 (z106 f h0 nextStep) (z54 f h0 nextStep)]
  exact tm_2_0_1 (f 71) (z157 f h0 nextStep)

private theorem z159 : f 48 = 2 := by
  rewrite [nextStep 48 (by decide) 1 0 (z54 f h0 nextStep) (z81 f h0 nextStep)]
  exact tm_1_1_0 (f 47) (z154 f h0 nextStep)

private theorem z160 : f 49 = 0 := by
  rewrite [nextStep 49 (by decide) 3 3 rfl rfl]
  exact tm_4_3_3 (f 48) (z159 f h0 nextStep)

private theorem z161 : f 141 = 1 ∨ f 141 = 2 := by
  rewrite [nextStep 141 (by decide) 3 0 rfl (z154 f h0 nextStep)]
  exact tm_15_3_0 (f 140) True.intro

private theorem z162 : f 142 = 0 := by
  rewrite [nextStep 142 (by decide) 1 3 (z157 f h0 nextStep) rfl]
  exact tm_6_1_3 (f 141) (z161 f h0 nextStep)

private theorem z163 : f 143 = 1 := by
  rewrite [nextStep 143 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 142) (z162 f h0 nextStep)

private theorem z164 : f 144 = 0 := by
  rewrite [nextStep 144 (by decide) 2 2 (z158 f h0 nextStep) (z159 f h0 nextStep)]
  exact tm_2_2_2 (f 143) (z163 f h0 nextStep)

private theorem z165 : f 145 = 1 := by
  rewrite [nextStep 145 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 144) (z164 f h0 nextStep)

private theorem z166 : f 146 = 2 := by
  rewrite [nextStep 146 (by decide) 0 3 (z129 f h0 nextStep) rfl]
  exact tm_2_0_3 (f 145) (z165 f h0 nextStep)

private theorem z167 : f 147 = 1 := by
  rewrite [nextStep 147 (by decide) 3 0 rfl (z160 f h0 nextStep)]
  exact tm_4_3_0 (f 146) (z166 f h0 nextStep)

private theorem z168 : f 148 = 0 := by
  rewrite [nextStep 148 (by decide) 2 3 (z130 f h0 nextStep) rfl]
  exact tm_2_2_3 (f 147) (z167 f h0 nextStep)

private theorem z169 : f 440 = 1 ∨ f 440 = 2 := by
  rewrite [nextStep 440 (by decide) 0 3 (z132 f h0 nextStep) rfl]
  exact tm_15_0_3 (f 439) True.intro

private theorem z170 : f 441 = 0 := by
  rewrite [nextStep 441 (by decide) 3 1 rfl (z167 f h0 nextStep)]
  exact tm_6_3_1 (f 440) (z169 f h0 nextStep)

private theorem z171 : f 442 = 2 := by
  rewrite [nextStep 442 (by decide) 1 3 (z133 f h0 nextStep) rfl]
  exact tm_1_1_3 (f 441) (z170 f h0 nextStep)

private theorem z172 : f 443 = 0 := by
  rewrite [nextStep 443 (by decide) 3 3 rfl rfl]
  exact tm_4_3_3 (f 442) (z171 f h0 nextStep)

private theorem z173 : f 444 = 1 := by
  rewrite [nextStep 444 (by decide) 3 0 (z134 f h0 nextStep) (z168 f h0 nextStep)]
  exact tm_1_3_0 (f 443) (z172 f h0 nextStep)

private theorem z174 : f 1330 = 1 ∨ f 1330 = 2 := by
  rewrite [nextStep 1330 (by decide) 0 3 (z136 f h0 nextStep) rfl]
  exact tm_15_0_3 (f 1329) True.intro

private theorem z175 : f 1331 = 0 := by
  rewrite [nextStep 1331 (by decide) 3 3 rfl rfl]
  exact tm_6_3_3 (f 1330) (z174 f h0 nextStep)

private theorem z176 : f 1332 = 3 := by
  rewrite [nextStep 1332 (by decide) 2 1 (z137 f h0 nextStep) (z173 f h0 nextStep)]
  exact tm_1_2_1 (f 1331) (z175 f h0 nextStep)

private theorem z177 : f 1333 = 0 := by
  rewrite [nextStep 1333 (by decide) 3 3 rfl rfl]
  exact tm_8_3_3 (f 1332) (z176 f h0 nextStep)

private theorem z178 : f 1334 = 1 := by
  rewrite [nextStep 1334 (by decide) 0 3 (z138 f h0 nextStep) rfl]
  exact tm_1_0_3 (f 1333) (z177 f h0 nextStep)

private theorem z179 : f 445 = 0 := by
  rewrite [nextStep 445 (by decide) 3 3 rfl rfl]
  exact tm_2_3_3 (f 444) (z173 f h0 nextStep)

private theorem z180 : f 1335 = 2 := by
  rewrite [nextStep 1335 (by decide) 3 0 rfl (z179 f h0 nextStep)]
  exact tm_2_3_0 (f 1334) (z178 f h0 nextStep)

private theorem z181 : f 3999 = 1 ∨ f 3999 = 2 := by
  rewrite [nextStep 3999 (by decide) 3 0 rfl (z177 f h0 nextStep)]
  exact tm_15_3_0 (f 3998) True.intro

private theorem z182 : f 4000 = 0 := by
  rewrite [nextStep 4000 (by decide) 1 3 (z141 f h0 nextStep) rfl]
  exact tm_6_1_3 (f 3999) (z181 f h0 nextStep)

private theorem z183 : f 4001 = 1 := by
  rewrite [nextStep 4001 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 4000) (z182 f h0 nextStep)

private theorem z184 : f 4002 = 0 := by
  rewrite [nextStep 4002 (by decide) 2 1 (z142 f h0 nextStep) (z178 f h0 nextStep)]
  exact tm_2_2_1 (f 4001) (z183 f h0 nextStep)

private theorem z185 : f 4003 = 1 := by
  rewrite [nextStep 4003 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 4002) (z184 f h0 nextStep)

private theorem z186 : f 4004 = 0 := by
  rewrite [nextStep 4004 (by decide) 1 3 (z147 f h0 nextStep) rfl]
  exact tm_2_1_3 (f 4003) (z185 f h0 nextStep)

private theorem z187 : f 4005 = 1 := by
  rewrite [nextStep 4005 (by decide) 3 2 rfl (z180 f h0 nextStep)]
  exact tm_1_3_2 (f 4004) (z186 f h0 nextStep)

private theorem z188 : f 751 = 0 := by
  rewrite [nextStep 751 (by decide) 3 3 rfl rfl]
  exact tm_8_3_3 (f 750) (z80 f h0 nextStep)

private theorem z189 : f 1502 = 1 := by
  rewrite [nextStep 1502 (by decide) 0 3 (z188 f h0 nextStep) rfl]
  exact tm_1_0_3 (f 1501) (z143 f h0 nextStep)

private theorem z190 : f 3004 = 0 := by
  rewrite [nextStep 3004 (by decide) 1 3 (z189 f h0 nextStep) rfl]
  exact tm_4_1_3 (f 3003) (z146 f h0 nextStep)

private theorem z191 : f 6008 = 1 := by
  rewrite [nextStep 6008 (by decide) 0 3 (z190 f h0 nextStep) rfl]
  exact tm_1_0_3 (f 6007) (z153 f h0 nextStep)

private theorem z192 : f 12014 = 1 ∨ f 12014 = 2 := by
  rewrite [nextStep 12014 (by decide) 0 3 (z153 f h0 nextStep) rfl]
  exact tm_15_0_3 (f 12013) True.intro

private theorem z193 : f 12015 = 0 := by
  rewrite [nextStep 12015 (by decide) 3 1 rfl (z187 f h0 nextStep)]
  exact tm_6_3_1 (f 12014) (z192 f h0 nextStep)

private theorem z194 : f 12016 = 2 := by
  rewrite [nextStep 12016 (by decide) 1 3 (z191 f h0 nextStep) rfl]
  exact tm_1_1_3 (f 12015) (z193 f h0 nextStep)

private theorem z195 : f 12017 = 0 := by
  rewrite [nextStep 12017 (by decide) 3 3 rfl rfl]
  exact tm_4_3_3 (f 12016) (z194 f h0 nextStep)

private theorem z196 : f 2003 = 0 := by
  rewrite [nextStep 2003 (by decide) 3 3 rfl rfl]
  exact tm_2_3_3 (f 2002) (z147 f h0 nextStep)

private theorem z197 : f 6009 = 2 := by
  rewrite [nextStep 6009 (by decide) 3 0 rfl (z196 f h0 nextStep)]
  exact tm_2_3_0 (f 6008) (z191 f h0 nextStep)

private theorem z198 : f 4006 = 2 := by
  rewrite [nextStep 4006 (by decide) 0 3 (z196 f h0 nextStep) rfl]
  exact tm_2_0_3 (f 4005) (z187 f h0 nextStep)

private theorem z199 : f 12018 = 1 := by
  rewrite [nextStep 12018 (by decide) 2 2 (z197 f h0 nextStep) (z198 f h0 nextStep)]
  exact tm_1_2_2 (f 12017) (z195 f h0 nextStep)

private theorem z200 : f 32 = 2 := by
  rewrite [nextStep 32 (by decide) 0 3 (z81 f h0 nextStep) rfl]
  exact tm_2_0_3 (f 31) (z45 f h0 nextStep)

private theorem z201 : f 94 = 1 := by
  rewrite [nextStep 94 (by decide) 0 3 (z154 f h0 nextStep) rfl]
  exact tm_1_0_3 (f 93) (z46 f h0 nextStep)

private theorem z202 : f 95 = 0 := by
  rewrite [nextStep 95 (by decide) 3 3 rfl rfl]
  exact tm_2_3_3 (f 94) (z201 f h0 nextStep)

private theorem z203 : f 96 = 1 := by
  rewrite [nextStep 96 (by decide) 2 2 (z159 f h0 nextStep) (z200 f h0 nextStep)]
  exact tm_1_2_2 (f 95) (z202 f h0 nextStep)

private theorem z204 : f 97 = 0 := by
  rewrite [nextStep 97 (by decide) 3 3 rfl rfl]
  exact tm_2_3_3 (f 96) (z203 f h0 nextStep)

private theorem z205 : f 98 = 1 := by
  rewrite [nextStep 98 (by decide) 0 3 (z160 f h0 nextStep) rfl]
  exact tm_1_0_3 (f 97) (z204 f h0 nextStep)

private theorem z206 : f 291 = 1 ∨ f 291 = 2 := by
  rewrite [nextStep 291 (by decide) 3 0 rfl (z204 f h0 nextStep)]
  exact tm_15_3_0 (f 290) True.intro

private theorem z207 : f 292 = 0 := by
  rewrite [nextStep 292 (by decide) 2 3 (z166 f h0 nextStep) rfl]
  exact tm_6_2_3 (f 291) (z206 f h0 nextStep)

private theorem z208 : f 293 = 1 := by
  rewrite [nextStep 293 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 292) (z207 f h0 nextStep)

private theorem z209 : f 294 = 0 := by
  rewrite [nextStep 294 (by decide) 1 1 (z167 f h0 nextStep) (z205 f h0 nextStep)]
  exact tm_2_1_1 (f 293) (z208 f h0 nextStep)

private theorem z210 : f 295 = 1 := by
  rewrite [nextStep 295 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 294) (z209 f h0 nextStep)

private theorem z211 : f 296 = 2 := by
  rewrite [nextStep 296 (by decide) 0 3 (z168 f h0 nextStep) rfl]
  exact tm_2_0_3 (f 295) (z210 f h0 nextStep)

private theorem z212 : f 886 = 1 ∨ f 886 = 2 := by
  rewrite [nextStep 886 (by decide) 0 3 (z172 f h0 nextStep) rfl]
  exact tm_15_0_3 (f 885) True.intro

private theorem z213 : f 887 = 0 := by
  rewrite [nextStep 887 (by decide) 3 3 rfl rfl]
  exact tm_6_3_3 (f 886) (z212 f h0 nextStep)

private theorem z214 : f 888 = 3 := by
  rewrite [nextStep 888 (by decide) 1 2 (z173 f h0 nextStep) (z211 f h0 nextStep)]
  exact tm_1_1_2 (f 887) (z213 f h0 nextStep)

private theorem z215 : f 889 = 0 := by
  rewrite [nextStep 889 (by decide) 3 3 rfl rfl]
  exact tm_8_3_3 (f 888) (z214 f h0 nextStep)

private theorem z216 : f 890 = 1 := by
  rewrite [nextStep 890 (by decide) 0 3 (z179 f h0 nextStep) rfl]
  exact tm_1_0_3 (f 889) (z215 f h0 nextStep)

private theorem z217 : f 2667 = 1 ∨ f 2667 = 2 := by
  rewrite [nextStep 2667 (by decide) 3 0 rfl (z215 f h0 nextStep)]
  exact tm_15_3_0 (f 2666) True.intro

private theorem z218 : f 2668 = 0 := by
  rewrite [nextStep 2668 (by decide) 1 3 (z178 f h0 nextStep) rfl]
  exact tm_6_1_3 (f 2667) (z217 f h0 nextStep)

private theorem z219 : f 2669 = 1 := by
  rewrite [nextStep 2669 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 2668) (z218 f h0 nextStep)

private theorem z220 : f 2670 = 0 := by
  rewrite [nextStep 2670 (by decide) 2 1 (z180 f h0 nextStep) (z216 f h0 nextStep)]
  exact tm_2_2_1 (f 2669) (z219 f h0 nextStep)

private theorem z221 : f 8010 = 2 ∨ f 8010 = 3 := by
  rewrite [nextStep 8010 (by decide) 1 0 (z187 f h0 nextStep) (z220 f h0 nextStep)]
  exact tm_15_1_0 (f 8009) True.intro

private theorem z222 : f 8011 = 0 := by
  rewrite [nextStep 8011 (by decide) 3 3 rfl rfl]
  exact tm_12_3_3 (f 8010) (z221 f h0 nextStep)

private theorem z223 : f 8012 = 1 := by
  rewrite [nextStep 8012 (by decide) 2 3 (z198 f h0 nextStep) rfl]
  exact tm_1_2_3 (f 8011) (z222 f h0 nextStep)

private theorem z224 : f 24034 = 1 ∨ f 24034 = 2 := by
  rewrite [nextStep 24034 (by decide) 0 3 (z195 f h0 nextStep) rfl]
  exact tm_15_0_3 (f 24033) True.intro

private theorem z225 : f 24035 = 0 := by
  rewrite [nextStep 24035 (by decide) 3 3 rfl rfl]
  exact tm_6_3_3 (f 24034) (z224 f h0 nextStep)

private theorem z226 : f 24036 = 2 := by
  rewrite [nextStep 24036 (by decide) 1 1 (z199 f h0 nextStep) (z223 f h0 nextStep)]
  exact tm_1_1_1 (f 24035) (z225 f h0 nextStep)

private theorem z227 : f 24037 = 0 := by
  rewrite [nextStep 24037 (by decide) 3 3 rfl rfl]
  exact tm_4_3_3 (f 24036) (z226 f h0 nextStep)

private theorem z228 : f 63 = 0 := by
  rewrite [nextStep 63 (by decide) 3 1 rfl (z31 f h0 nextStep)]
  exact tm_4_3_1 (f 62) (z47 f h0 nextStep)

private theorem z229 : f 64 = 1 := by
  rewrite [nextStep 64 (by decide) 2 3 (z200 f h0 nextStep) rfl]
  exact tm_1_2_3 (f 63) (z228 f h0 nextStep)

private theorem z230 : f 65 = 0 := by
  rewrite [nextStep 65 (by decide) 3 3 rfl rfl]
  exact tm_2_3_3 (f 64) (z229 f h0 nextStep)

private theorem z231 : f 195 = 1 ∨ f 195 = 2 := by
  rewrite [nextStep 195 (by decide) 3 0 rfl (z230 f h0 nextStep)]
  exact tm_15_3_0 (f 194) True.intro

private theorem z232 : f 196 = 0 := by
  rewrite [nextStep 196 (by decide) 1 3 (z205 f h0 nextStep) rfl]
  exact tm_6_1_3 (f 195) (z231 f h0 nextStep)

private theorem z233 : f 197 = 1 := by
  rewrite [nextStep 197 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 196) (z232 f h0 nextStep)

private theorem z234 : f 588 = 1 ∨ f 588 = 2 := by
  rewrite [nextStep 588 (by decide) 0 0 (z209 f h0 nextStep) (z232 f h0 nextStep)]
  exact tm_15_0_0 (f 587) True.intro

private theorem z235 : f 589 = 0 := by
  rewrite [nextStep 589 (by decide) 3 3 rfl rfl]
  exact tm_6_3_3 (f 588) (z234 f h0 nextStep)

private theorem z236 : f 590 = 2 := by
  rewrite [nextStep 590 (by decide) 1 3 (z210 f h0 nextStep) rfl]
  exact tm_1_1_3 (f 589) (z235 f h0 nextStep)

private theorem z237 : f 591 = 0 := by
  rewrite [nextStep 591 (by decide) 3 1 rfl (z233 f h0 nextStep)]
  exact tm_4_3_1 (f 590) (z236 f h0 nextStep)

private theorem z238 : f 592 = 1 := by
  rewrite [nextStep 592 (by decide) 2 3 (z211 f h0 nextStep) rfl]
  exact tm_1_2_3 (f 591) (z237 f h0 nextStep)

private theorem z239 : f 593 = 0 := by
  rewrite [nextStep 593 (by decide) 3 3 rfl rfl]
  exact tm_2_3_3 (f 592) (z238 f h0 nextStep)

private theorem z240 : f 1779 = 1 ∨ f 1779 = 2 := by
  rewrite [nextStep 1779 (by decide) 3 0 rfl (z239 f h0 nextStep)]
  exact tm_15_3_0 (f 1778) True.intro

private theorem z241 : f 1780 = 0 := by
  rewrite [nextStep 1780 (by decide) 1 3 (z216 f h0 nextStep) rfl]
  exact tm_6_1_3 (f 1779) (z240 f h0 nextStep)

private theorem z242 : f 5340 = 1 ∨ f 5340 = 2 := by
  rewrite [nextStep 5340 (by decide) 0 0 (z220 f h0 nextStep) (z241 f h0 nextStep)]
  exact tm_15_0_0 (f 5339) True.intro

private theorem z243 : f 5341 = 0 := by
  rewrite [nextStep 5341 (by decide) 3 3 rfl rfl]
  exact tm_6_3_3 (f 5340) (z242 f h0 nextStep)

private theorem z244 : f 16023 = 1 ∨ f 16023 = 2 := by
  rewrite [nextStep 16023 (by decide) 3 0 rfl (z243 f h0 nextStep)]
  exact tm_15_3_0 (f 16022) True.intro

private theorem z245 : f 16024 = 0 := by
  rewrite [nextStep 16024 (by decide) 1 3 (z223 f h0 nextStep) rfl]
  exact tm_6_1_3 (f 16023) (z244 f h0 nextStep)

private theorem z246 : f 16025 = 1 := by
  rewrite [nextStep 16025 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 16024) (z245 f h0 nextStep)

private theorem z247 : f 12019 = 0 := by
  rewrite [nextStep 12019 (by decide) 3 3 rfl rfl]
  exact tm_2_3_3 (f 12018) (z199 f h0 nextStep)

private theorem z248 : f 24038 = 1 := by
  rewrite [nextStep 24038 (by decide) 0 3 (z247 f h0 nextStep) rfl]
  exact tm_1_0_3 (f 24037) (z227 f h0 nextStep)

private theorem z249 : f 2671 = 1 := by
  rewrite [nextStep 2671 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 2670) (z220 f h0 nextStep)

private theorem z250 : f 8013 = 0 := by
  rewrite [nextStep 8013 (by decide) 3 1 rfl (z249 f h0 nextStep)]
  exact tm_2_3_1 (f 8012) (z223 f h0 nextStep)

private theorem z251 : f 24039 = 2 := by
  rewrite [nextStep 24039 (by decide) 3 0 rfl (z250 f h0 nextStep)]
  exact tm_2_3_0 (f 24038) (z248 f h0 nextStep)

private theorem z252 : f 5342 = 2 := by
  rewrite [nextStep 5342 (by decide) 1 3 (z249 f h0 nextStep) rfl]
  exact tm_1_1_3 (f 5341) (z243 f h0 nextStep)

private theorem z253 : f 16026 = 3 := by
  rewrite [nextStep 16026 (by decide) 0 2 (z250 f h0 nextStep) (z252 f h0 nextStep)]
  exact tm_2_0_2 (f 16025) (z246 f h0 nextStep)

private theorem z254 : f 48074 = 1 ∨ f 48074 = 2 := by
  rewrite [nextStep 48074 (by decide) 0 3 (z227 f h0 nextStep) rfl]
  exact tm_15_0_3 (f 48073) True.intro

private theorem z255 : f 48075 = 0 := by
  rewrite [nextStep 48075 (by decide) 3 1 rfl (z246 f h0 nextStep)]
  exact tm_6_3_1 (f 48074) (z254 f h0 nextStep)

private theorem z256 : f 48076 = 2 := by
  rewrite [nextStep 48076 (by decide) 1 3 (z248 f h0 nextStep) rfl]
  exact tm_1_1_3 (f 48075) (z255 f h0 nextStep)

private theorem z257 : f 48077 = 0 := by
  rewrite [nextStep 48077 (by decide) 3 3 rfl rfl]
  exact tm_4_3_3 (f 48076) (z256 f h0 nextStep)

private theorem z258 : f 48078 = 1 := by
  rewrite [nextStep 48078 (by decide) 2 3 (z251 f h0 nextStep) (z253 f h0 nextStep)]
  exact tm_1_2_3 (f 48077) (z257 f h0 nextStep)

private theorem z259 : f 48079 = 0 := by
  rewrite [nextStep 48079 (by decide) 3 3 rfl rfl]
  exact tm_2_3_3 (f 48078) (z258 f h0 nextStep)

private theorem z260 : f 130 = 1 ∨ f 130 = 2 := by
  rewrite [nextStep 130 (by decide) 0 3 (z230 f h0 nextStep) rfl]
  exact tm_15_0_3 (f 129) True.intro

private theorem z261 : f 131 = 0 := by
  rewrite [nextStep 131 (by decide) 3 3 rfl rfl]
  exact tm_6_3_3 (f 130) (z260 f h0 nextStep)

private theorem z262 : f 393 = 1 ∨ f 393 = 2 := by
  rewrite [nextStep 393 (by decide) 3 0 rfl (z261 f h0 nextStep)]
  exact tm_15_3_0 (f 392) True.intro

private theorem z263 : f 394 = 0 := by
  rewrite [nextStep 394 (by decide) 1 3 (z233 f h0 nextStep) rfl]
  exact tm_6_1_3 (f 393) (z262 f h0 nextStep)

private theorem z264 : f 395 = 1 := by
  rewrite [nextStep 395 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 394) (z263 f h0 nextStep)

private theorem z265 : f 1182 = 1 ∨ f 1182 = 2 := by
  rewrite [nextStep 1182 (by decide) 0 0 (z237 f h0 nextStep) (z263 f h0 nextStep)]
  exact tm_15_0_0 (f 1181) True.intro

private theorem z266 : f 1183 = 0 := by
  rewrite [nextStep 1183 (by decide) 3 3 rfl rfl]
  exact tm_6_3_3 (f 1182) (z265 f h0 nextStep)

private theorem z267 : f 1184 = 2 := by
  rewrite [nextStep 1184 (by decide) 1 3 (z238 f h0 nextStep) rfl]
  exact tm_1_1_3 (f 1183) (z266 f h0 nextStep)

private theorem z268 : f 1185 = 0 := by
  rewrite [nextStep 1185 (by decide) 3 1 rfl (z264 f h0 nextStep)]
  exact tm_4_3_1 (f 1184) (z267 f h0 nextStep)

private theorem z269 : f 1774 = 1 ∨ f 1774 = 2 := by
  rewrite [nextStep 1774 (by decide) 0 3 (z213 f h0 nextStep) rfl]
  exact tm_15_0_3 (f 1773) True.intro

private theorem z270 : f 1775 = 0 := by
  rewrite [nextStep 1775 (by decide) 3 3 rfl rfl]
  exact tm_6_3_3 (f 1774) (z269 f h0 nextStep)

private theorem z271 : f 1776 = 2 := by
  rewrite [nextStep 1776 (by decide) 3 1 (z214 f h0 nextStep) (z238 f h0 nextStep)]
  exact tm_1_3_1 (f 1775) (z270 f h0 nextStep)

private theorem z272 : f 1777 = 0 := by
  rewrite [nextStep 1777 (by decide) 3 3 rfl rfl]
  exact tm_4_3_3 (f 1776) (z271 f h0 nextStep)

private theorem z273 : f 1778 = 1 := by
  rewrite [nextStep 1778 (by decide) 0 3 (z215 f h0 nextStep) rfl]
  exact tm_1_0_3 (f 1777) (z272 f h0 nextStep)

private theorem z274 : f 1779 = 2 := by
  rewrite [nextStep 1779 (by decide) 3 0 rfl (z239 f h0 nextStep)]
  exact tm_2_3_0 (f 1778) (z273 f h0 nextStep)

private theorem z275 : f 1186 = 1 := by
  rewrite [nextStep 1186 (by decide) 0 3 (z239 f h0 nextStep) rfl]
  exact tm_1_0_3 (f 1185) (z268 f h0 nextStep)

private theorem z276 : f 1187 = 0 := by
  rewrite [nextStep 1187 (by decide) 3 3 rfl rfl]
  exact tm_2_3_3 (f 1186) (z275 f h0 nextStep)

private theorem z277 : f 3555 = 1 ∨ f 3555 = 2 := by
  rewrite [nextStep 3555 (by decide) 3 0 rfl (z268 f h0 nextStep)]
  exact tm_15_3_0 (f 3554) True.intro

private theorem z278 : f 3556 = 0 := by
  rewrite [nextStep 3556 (by decide) 1 3 (z273 f h0 nextStep) rfl]
  exact tm_6_1_3 (f 3555) (z277 f h0 nextStep)

private theorem z279 : f 3557 = 1 := by
  rewrite [nextStep 3557 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 3556) (z278 f h0 nextStep)

private theorem z280 : f 3558 = 0 := by
  rewrite [nextStep 3558 (by decide) 2 1 (z274 f h0 nextStep) (z275 f h0 nextStep)]
  exact tm_2_2_1 (f 3557) (z279 f h0 nextStep)

private theorem z281 : f 3559 = 1 := by
  rewrite [nextStep 3559 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 3558) (z280 f h0 nextStep)

private theorem z282 : f 3560 = 2 := by
  rewrite [nextStep 3560 (by decide) 0 3 (z241 f h0 nextStep) rfl]
  exact tm_2_0_3 (f 3559) (z281 f h0 nextStep)

private theorem z283 : f 3561 = 1 := by
  rewrite [nextStep 3561 (by decide) 3 0 rfl (z276 f h0 nextStep)]
  exact tm_4_3_0 (f 3560) (z282 f h0 nextStep)

private theorem z284 : f 10682 = 1 ∨ f 10682 = 2 := by
  rewrite [nextStep 10682 (by decide) 0 3 (z243 f h0 nextStep) rfl]
  exact tm_15_0_3 (f 10681) True.intro

private theorem z285 : f 10683 = 0 := by
  rewrite [nextStep 10683 (by decide) 3 1 rfl (z283 f h0 nextStep)]
  exact tm_6_3_1 (f 10682) (z284 f h0 nextStep)

private theorem z286 : f 10684 = 1 := by
  rewrite [nextStep 10684 (by decide) 2 3 (z252 f h0 nextStep) rfl]
  exact tm_1_2_3 (f 10683) (z285 f h0 nextStep)

private theorem z287 : f 32049 = 1 ∨ f 32049 = 2 := by
  rewrite [nextStep 32049 (by decide) 3 0 rfl (z285 f h0 nextStep)]
  exact tm_15_3_0 (f 32048) True.intro

private theorem z288 : f 32050 = 0 := by
  rewrite [nextStep 32050 (by decide) 1 3 (z246 f h0 nextStep) rfl]
  exact tm_6_1_3 (f 32049) (z287 f h0 nextStep)

private theorem z289 : f 32051 = 1 := by
  rewrite [nextStep 32051 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 32050) (z288 f h0 nextStep)

private theorem z290 : f 32052 = 0 := by
  rewrite [nextStep 32052 (by decide) 3 1 (z253 f h0 nextStep) (z286 f h0 nextStep)]
  exact tm_2_3_1 (f 32051) (z289 f h0 nextStep)

private theorem z291 : f 32053 = 1 := by
  rewrite [nextStep 32053 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 32052) (z290 f h0 nextStep)

private theorem z292 : f 3005 = 1 := by
  rewrite [nextStep 3005 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 3004) (z190 f h0 nextStep)

private theorem z293 : f 6010 = 0 := by
  rewrite [nextStep 6010 (by decide) 1 3 (z292 f h0 nextStep) rfl]
  exact tm_4_1_3 (f 6009) (z197 f h0 nextStep)

private theorem z294 : f 12020 = 1 := by
  rewrite [nextStep 12020 (by decide) 0 3 (z293 f h0 nextStep) rfl]
  exact tm_1_0_3 (f 12019) (z247 f h0 nextStep)

private theorem z295 : f 24040 = 0 := by
  rewrite [nextStep 24040 (by decide) 1 3 (z294 f h0 nextStep) rfl]
  exact tm_4_1_3 (f 24039) (z251 f h0 nextStep)

private theorem z296 : f 48080 = 1 := by
  rewrite [nextStep 48080 (by decide) 0 3 (z295 f h0 nextStep) rfl]
  exact tm_1_0_3 (f 48079) (z259 f h0 nextStep)

private theorem z297 : f 16027 = 0 := by
  rewrite [nextStep 16027 (by decide) 3 3 rfl rfl]
  exact tm_8_3_3 (f 16026) (z253 f h0 nextStep)

private theorem z298 : f 48081 = 2 := by
  rewrite [nextStep 48081 (by decide) 3 0 rfl (z297 f h0 nextStep)]
  exact tm_2_3_0 (f 48080) (z296 f h0 nextStep)

private theorem z299 : f 32054 = 2 := by
  rewrite [nextStep 32054 (by decide) 0 3 (z297 f h0 nextStep) rfl]
  exact tm_2_0_3 (f 32053) (z291 f h0 nextStep)

private theorem z300 : f 96158 = 1 ∨ f 96158 = 2 := by
  rewrite [nextStep 96158 (by decide) 0 3 (z259 f h0 nextStep) rfl]
  exact tm_15_0_3 (f 96157) True.intro

private theorem z301 : f 96159 = 0 := by
  rewrite [nextStep 96159 (by decide) 3 1 rfl (z291 f h0 nextStep)]
  exact tm_6_3_1 (f 96158) (z300 f h0 nextStep)

private theorem z302 : f 96160 = 2 := by
  rewrite [nextStep 96160 (by decide) 1 3 (z296 f h0 nextStep) rfl]
  exact tm_1_1_3 (f 96159) (z301 f h0 nextStep)

private theorem z303 : f 96161 = 0 := by
  rewrite [nextStep 96161 (by decide) 3 3 rfl rfl]
  exact tm_4_3_3 (f 96160) (z302 f h0 nextStep)

private theorem z304 : f 96162 = 1 := by
  rewrite [nextStep 96162 (by decide) 2 2 (z298 f h0 nextStep) (z299 f h0 nextStep)]
  exact tm_1_2_2 (f 96161) (z303 f h0 nextStep)

private theorem z305 : f 262 = 1 ∨ f 262 = 2 := by
  rewrite [nextStep 262 (by decide) 0 3 (z261 f h0 nextStep) rfl]
  exact tm_15_0_3 (f 261) True.intro

private theorem z306 : f 263 = 0 := by
  rewrite [nextStep 263 (by decide) 3 3 rfl rfl]
  exact tm_6_3_3 (f 262) (z305 f h0 nextStep)

private theorem z307 : f 789 = 1 ∨ f 789 = 2 := by
  rewrite [nextStep 789 (by decide) 3 0 rfl (z306 f h0 nextStep)]
  exact tm_15_3_0 (f 788) True.intro

private theorem z308 : f 790 = 0 := by
  rewrite [nextStep 790 (by decide) 1 3 (z264 f h0 nextStep) rfl]
  exact tm_6_1_3 (f 789) (z307 f h0 nextStep)

private theorem z309 : f 791 = 1 := by
  rewrite [nextStep 791 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 790) (z308 f h0 nextStep)

private theorem z310 : f 2370 = 1 ∨ f 2370 = 2 := by
  rewrite [nextStep 2370 (by decide) 0 0 (z268 f h0 nextStep) (z308 f h0 nextStep)]
  exact tm_15_0_0 (f 2369) True.intro

private theorem z311 : f 2371 = 0 := by
  rewrite [nextStep 2371 (by decide) 3 3 rfl rfl]
  exact tm_6_3_3 (f 2370) (z310 f h0 nextStep)

private theorem z312 : f 2372 = 2 := by
  rewrite [nextStep 2372 (by decide) 1 3 (z275 f h0 nextStep) rfl]
  exact tm_1_1_3 (f 2371) (z311 f h0 nextStep)

private theorem z313 : f 2373 = 0 := by
  rewrite [nextStep 2373 (by decide) 3 1 rfl (z309 f h0 nextStep)]
  exact tm_4_3_1 (f 2372) (z312 f h0 nextStep)

private theorem z314 : f 2374 = 1 := by
  rewrite [nextStep 2374 (by decide) 0 3 (z276 f h0 nextStep) rfl]
  exact tm_1_0_3 (f 2373) (z313 f h0 nextStep)

private theorem z315 : f 7119 = 1 ∨ f 7119 = 2 := by
  rewrite [nextStep 7119 (by decide) 3 0 rfl (z313 f h0 nextStep)]
  exact tm_15_3_0 (f 7118) True.intro

private theorem z316 : f 7120 = 0 := by
  rewrite [nextStep 7120 (by decide) 2 3 (z282 f h0 nextStep) rfl]
  exact tm_6_2_3 (f 7119) (z315 f h0 nextStep)

private theorem z317 : f 7121 = 1 := by
  rewrite [nextStep 7121 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 7120) (z316 f h0 nextStep)

private theorem z318 : f 7122 = 0 := by
  rewrite [nextStep 7122 (by decide) 1 1 (z283 f h0 nextStep) (z314 f h0 nextStep)]
  exact tm_2_1_1 (f 7121) (z317 f h0 nextStep)

private theorem z319 : f 7123 = 1 := by
  rewrite [nextStep 7123 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 7122) (z318 f h0 nextStep)

private theorem z320 : f 21366 = 1 ∨ f 21366 = 2 := by
  rewrite [nextStep 21366 (by decide) 0 0 (z285 f h0 nextStep) (z318 f h0 nextStep)]
  exact tm_15_0_0 (f 21365) True.intro

private theorem z321 : f 21367 = 0 := by
  rewrite [nextStep 21367 (by decide) 3 3 rfl rfl]
  exact tm_6_3_3 (f 21366) (z320 f h0 nextStep)

private theorem z322 : f 21368 = 2 := by
  rewrite [nextStep 21368 (by decide) 1 3 (z286 f h0 nextStep) rfl]
  exact tm_1_1_3 (f 21367) (z321 f h0 nextStep)

private theorem z323 : f 21369 = 0 := by
  rewrite [nextStep 21369 (by decide) 3 1 rfl (z319 f h0 nextStep)]
  exact tm_4_3_1 (f 21368) (z322 f h0 nextStep)

private theorem z324 : f 64107 = 1 ∨ f 64107 = 2 := by
  rewrite [nextStep 64107 (by decide) 3 0 rfl (z323 f h0 nextStep)]
  exact tm_15_3_0 (f 64106) True.intro

private theorem z325 : f 64108 = 0 := by
  rewrite [nextStep 64108 (by decide) 2 3 (z299 f h0 nextStep) rfl]
  exact tm_6_2_3 (f 64107) (z324 f h0 nextStep)

private theorem z326 : f 192324 = 2 ∨ f 192324 = 3 := by
  rewrite [nextStep 192324 (by decide) 1 0 (z304 f h0 nextStep) (z325 f h0 nextStep)]
  exact tm_15_1_0 (f 192323) True.intro

private theorem z327 : f 192325 = 0 := by
  rewrite [nextStep 192325 (by decide) 3 3 rfl rfl]
  exact tm_12_3_3 (f 192324) (z326 f h0 nextStep)

private theorem z328 : f 64104 = 1 ∨ f 64104 = 3 := by
  rewrite [nextStep 64104 (by decide) 0 2 (z290 f h0 nextStep) (z322 f h0 nextStep)]
  exact tm_15_0_2 (f 64103) True.intro

private theorem z329 : f 64105 = 0 := by
  rewrite [nextStep 64105 (by decide) 3 3 rfl rfl]
  exact tm_10_3_3 (f 64104) (z328 f h0 nextStep)

private theorem z330 : f 526 = 1 ∨ f 526 = 2 := by
  rewrite [nextStep 526 (by decide) 0 3 (z306 f h0 nextStep) rfl]
  exact tm_15_0_3 (f 525) True.intro

private theorem z331 : f 527 = 0 := by
  rewrite [nextStep 527 (by decide) 3 3 rfl rfl]
  exact tm_6_3_3 (f 526) (z330 f h0 nextStep)

private theorem z332 : f 1581 = 1 ∨ f 1581 = 2 := by
  rewrite [nextStep 1581 (by decide) 3 0 rfl (z331 f h0 nextStep)]
  exact tm_15_3_0 (f 1580) True.intro

private theorem z333 : f 1582 = 0 := by
  rewrite [nextStep 1582 (by decide) 1 3 (z309 f h0 nextStep) rfl]
  exact tm_6_1_3 (f 1581) (z332 f h0 nextStep)

private theorem z334 : f 4746 = 1 ∨ f 4746 = 2 := by
  rewrite [nextStep 4746 (by decide) 0 0 (z313 f h0 nextStep) (z333 f h0 nextStep)]
  exact tm_15_0_0 (f 4745) True.intro

private theorem z335 : f 4747 = 0 := by
  rewrite [nextStep 4747 (by decide) 3 3 rfl rfl]
  exact tm_6_3_3 (f 4746) (z334 f h0 nextStep)

private theorem z336 : f 4748 = 2 := by
  rewrite [nextStep 4748 (by decide) 1 3 (z314 f h0 nextStep) rfl]
  exact tm_1_1_3 (f 4747) (z335 f h0 nextStep)

private theorem z337 : f 14244 = 1 ∨ f 14244 = 3 := by
  rewrite [nextStep 14244 (by decide) 0 2 (z318 f h0 nextStep) (z336 f h0 nextStep)]
  exact tm_15_0_2 (f 14243) True.intro

private theorem z338 : f 14245 = 0 := by
  rewrite [nextStep 14245 (by decide) 3 3 rfl rfl]
  exact tm_10_3_3 (f 14244) (z337 f h0 nextStep)

private theorem z339 : f 42735 = 1 ∨ f 42735 = 2 := by
  rewrite [nextStep 42735 (by decide) 3 0 rfl (z338 f h0 nextStep)]
  exact tm_15_3_0 (f 42734) True.intro

private theorem z340 : f 42736 = 0 := by
  rewrite [nextStep 42736 (by decide) 2 3 (z322 f h0 nextStep) rfl]
  exact tm_6_2_3 (f 42735) (z339 f h0 nextStep)

private theorem z341 : f 42737 = 1 := by
  rewrite [nextStep 42737 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 42736) (z340 f h0 nextStep)

private theorem z342 : f 64106 = 2 := by
  rewrite [nextStep 64106 (by decide) 1 3 (z291 f h0 nextStep) rfl]
  exact tm_1_1_3 (f 64105) (z329 f h0 nextStep)

private theorem z343 : f 64107 = 1 := by
  rewrite [nextStep 64107 (by decide) 3 0 rfl (z323 f h0 nextStep)]
  exact tm_4_3_0 (f 64106) (z342 f h0 nextStep)

private theorem z344 : f 14246 = 2 := by
  rewrite [nextStep 14246 (by decide) 1 3 (z319 f h0 nextStep) rfl]
  exact tm_1_1_3 (f 14245) (z338 f h0 nextStep)

private theorem z345 : f 42738 = 3 := by
  rewrite [nextStep 42738 (by decide) 0 2 (z323 f h0 nextStep) (z344 f h0 nextStep)]
  exact tm_2_0_2 (f 42737) (z341 f h0 nextStep)

private theorem z346 : f 42739 = 0 := by
  rewrite [nextStep 42739 (by decide) 3 3 rfl rfl]
  exact tm_8_3_3 (f 42738) (z345 f h0 nextStep)

private theorem z347 : f 128210 = 1 ∨ f 128210 = 2 := by
  rewrite [nextStep 128210 (by decide) 0 3 (z329 f h0 nextStep) rfl]
  exact tm_15_0_3 (f 128209) True.intro

private theorem z348 : f 128211 = 0 := by
  rewrite [nextStep 128211 (by decide) 3 1 rfl (z341 f h0 nextStep)]
  exact tm_6_3_1 (f 128210) (z347 f h0 nextStep)

private theorem z349 : f 128212 = 1 := by
  rewrite [nextStep 128212 (by decide) 2 3 (z342 f h0 nextStep) rfl]
  exact tm_1_2_3 (f 128211) (z348 f h0 nextStep)

private theorem z350 : f 128213 = 0 := by
  rewrite [nextStep 128213 (by decide) 3 3 rfl rfl]
  exact tm_2_3_3 (f 128212) (z349 f h0 nextStep)

private theorem z351 : f 128214 = 2 := by
  rewrite [nextStep 128214 (by decide) 1 3 (z343 f h0 nextStep) (z345 f h0 nextStep)]
  exact tm_1_1_3 (f 128213) (z350 f h0 nextStep)

private theorem z352 : f 128215 = 0 := by
  rewrite [nextStep 128215 (by decide) 3 3 rfl rfl]
  exact tm_4_3_3 (f 128214) (z351 f h0 nextStep)

private theorem z353 : f 128216 = 1 := by
  rewrite [nextStep 128216 (by decide) 0 3 (z325 f h0 nextStep) rfl]
  exact tm_1_0_3 (f 128215) (z352 f h0 nextStep)

private theorem z354 : f 128217 = 2 := by
  rewrite [nextStep 128217 (by decide) 3 0 rfl (z346 f h0 nextStep)]
  exact tm_2_3_0 (f 128216) (z353 f h0 nextStep)

private theorem z355 : f 96163 = 0 := by
  rewrite [nextStep 96163 (by decide) 3 3 rfl rfl]
  exact tm_2_3_3 (f 96162) (z304 f h0 nextStep)

private theorem z356 : f 192326 = 1 := by
  rewrite [nextStep 192326 (by decide) 0 3 (z355 f h0 nextStep) rfl]
  exact tm_1_0_3 (f 192325) (z327 f h0 nextStep)

private theorem z357 : f 384650 = 1 ∨ f 384650 = 2 := by
  rewrite [nextStep 384650 (by decide) 0 3 (z327 f h0 nextStep) rfl]
  exact tm_15_0_3 (f 384649) True.intro

private theorem z358 : f 384651 = 0 := by
  rewrite [nextStep 384651 (by decide) 3 2 rfl (z354 f h0 nextStep)]
  exact tm_6_3_2 (f 384650) (z357 f h0 nextStep)

private theorem z359 : f 384652 = 2 := by
  rewrite [nextStep 384652 (by decide) 1 3 (z356 f h0 nextStep) rfl]
  exact tm_1_1_3 (f 384651) (z358 f h0 nextStep)

private theorem z360 : f 384653 = 0 := by
  rewrite [nextStep 384653 (by decide) 3 3 rfl rfl]
  exact tm_4_3_3 (f 384652) (z359 f h0 nextStep)

private theorem z361 : f 64109 = 1 := by
  rewrite [nextStep 64109 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 64108) (z325 f h0 nextStep)

private theorem z362 : f 192327 = 0 := by
  rewrite [nextStep 192327 (by decide) 3 1 rfl (z361 f h0 nextStep)]
  exact tm_2_3_1 (f 192326) (z356 f h0 nextStep)

private theorem z363 : f 128218 = 0 := by
  rewrite [nextStep 128218 (by decide) 1 3 (z361 f h0 nextStep) rfl]
  exact tm_4_1_3 (f 128217) (z354 f h0 nextStep)

private theorem z364 : f 384654 = 1 := by
  rewrite [nextStep 384654 (by decide) 0 0 (z362 f h0 nextStep) (z363 f h0 nextStep)]
  exact tm_1_0_0 (f 384653) (z360 f h0 nextStep)

private theorem z365 : f 84 = 1 := by
  rewrite [nextStep 84 (by decide) 0 0 (z33 f h0 nextStep) (z18 f h0 nextStep)]
  exact tm_1_0_0 (f 83) (z65 f h0 nextStep)

private theorem z366 : f 85 = 0 := by
  rewrite [nextStep 85 (by decide) 3 3 rfl rfl]
  exact tm_2_3_3 (f 84) (z365 f h0 nextStep)

private theorem z367 : f 56 = 1 := by
  rewrite [nextStep 56 (by decide) 0 3 (z18 f h0 nextStep) rfl]
  exact tm_1_0_3 (f 55) (z89 f h0 nextStep)

private theorem z368 : f 57 = 2 := by
  rewrite [nextStep 57 (by decide) 3 0 rfl (z22 f h0 nextStep)]
  exact tm_2_3_0 (f 56) (z367 f h0 nextStep)

private theorem z369 : f 86 = 2 := by
  rewrite [nextStep 86 (by decide) 1 3 (z34 f h0 nextStep) rfl]
  exact tm_1_1_3 (f 85) (z366 f h0 nextStep)

private theorem z370 : f 170 = 1 ∨ f 170 = 2 := by
  rewrite [nextStep 170 (by decide) 0 3 (z366 f h0 nextStep) rfl]
  exact tm_15_0_3 (f 169) True.intro

private theorem z371 : f 171 = 0 := by
  rewrite [nextStep 171 (by decide) 3 2 rfl (z368 f h0 nextStep)]
  exact tm_6_3_2 (f 170) (z370 f h0 nextStep)

private theorem z372 : f 172 = 1 := by
  rewrite [nextStep 172 (by decide) 2 3 (z369 f h0 nextStep) rfl]
  exact tm_1_2_3 (f 171) (z371 f h0 nextStep)

private theorem z373 : f 173 = 0 := by
  rewrite [nextStep 173 (by decide) 3 3 rfl rfl]
  exact tm_2_3_3 (f 172) (z372 f h0 nextStep)

private theorem z374 : f 126 = 1 := by
  rewrite [nextStep 126 (by decide) 0 0 (z228 f h0 nextStep) (z33 f h0 nextStep)]
  exact tm_1_0_0 (f 125) (z77 f h0 nextStep)

private theorem z375 : f 127 = 0 := by
  rewrite [nextStep 127 (by decide) 3 3 rfl rfl]
  exact tm_2_3_3 (f 126) (z374 f h0 nextStep)

private theorem z376 : f 128 = 2 := by
  rewrite [nextStep 128 (by decide) 1 3 (z229 f h0 nextStep) rfl]
  exact tm_1_1_3 (f 127) (z375 f h0 nextStep)

private theorem z377 : f 129 = 0 := by
  rewrite [nextStep 129 (by decide) 3 1 rfl (z34 f h0 nextStep)]
  exact tm_4_3_1 (f 128) (z376 f h0 nextStep)

private theorem z378 : f 130 = 1 := by
  rewrite [nextStep 130 (by decide) 0 3 (z230 f h0 nextStep) rfl]
  exact tm_1_0_3 (f 129) (z377 f h0 nextStep)

private theorem z379 : f 258 = 1 ∨ f 258 = 3 := by
  rewrite [nextStep 258 (by decide) 0 2 (z377 f h0 nextStep) (z369 f h0 nextStep)]
  exact tm_15_0_2 (f 257) True.intro

private theorem z380 : f 259 = 0 := by
  rewrite [nextStep 259 (by decide) 3 3 rfl rfl]
  exact tm_10_3_3 (f 258) (z379 f h0 nextStep)

private theorem z381 : f 260 = 2 := by
  rewrite [nextStep 260 (by decide) 1 3 (z378 f h0 nextStep) rfl]
  exact tm_1_1_3 (f 259) (z380 f h0 nextStep)

private theorem z382 : f 87 = 0 := by
  rewrite [nextStep 87 (by decide) 3 1 rfl (z19 f h0 nextStep)]
  exact tm_4_3_1 (f 86) (z369 f h0 nextStep)

private theorem z383 : f 261 = 1 := by
  rewrite [nextStep 261 (by decide) 3 0 rfl (z382 f h0 nextStep)]
  exact tm_4_3_0 (f 260) (z381 f h0 nextStep)

private theorem z384 : f 58 = 0 := by
  rewrite [nextStep 58 (by decide) 1 3 (z19 f h0 nextStep) rfl]
  exact tm_4_1_3 (f 57) (z368 f h0 nextStep)

private theorem z385 : f 174 = 1 := by
  rewrite [nextStep 174 (by decide) 0 0 (z382 f h0 nextStep) (z384 f h0 nextStep)]
  exact tm_1_0_0 (f 173) (z373 f h0 nextStep)

private theorem z386 : f 262 = 2 := by
  rewrite [nextStep 262 (by decide) 0 3 (z261 f h0 nextStep) rfl]
  exact tm_2_0_3 (f 261) (z383 f h0 nextStep)

private theorem z387 : f 519 = 1 ∨ f 519 = 2 := by
  rewrite [nextStep 519 (by decide) 3 0 rfl (z373 f h0 nextStep)]
  exact tm_15_3_0 (f 518) True.intro

private theorem z388 : f 520 = 0 := by
  rewrite [nextStep 520 (by decide) 2 3 (z381 f h0 nextStep) rfl]
  exact tm_6_2_3 (f 519) (z387 f h0 nextStep)

private theorem z389 : f 521 = 1 := by
  rewrite [nextStep 521 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 520) (z388 f h0 nextStep)

private theorem z390 : f 522 = 0 := by
  rewrite [nextStep 522 (by decide) 1 1 (z383 f h0 nextStep) (z385 f h0 nextStep)]
  exact tm_2_1_1 (f 521) (z389 f h0 nextStep)

private theorem z391 : f 523 = 1 := by
  rewrite [nextStep 523 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 522) (z390 f h0 nextStep)

private theorem z392 : f 524 = 0 := by
  rewrite [nextStep 524 (by decide) 2 3 (z386 f h0 nextStep) rfl]
  exact tm_2_2_3 (f 523) (z391 f h0 nextStep)

private theorem z393 : f 175 = 0 := by
  rewrite [nextStep 175 (by decide) 3 3 rfl rfl]
  exact tm_2_3_3 (f 174) (z385 f h0 nextStep)

private theorem z394 : f 525 = 1 := by
  rewrite [nextStep 525 (by decide) 3 0 rfl (z393 f h0 nextStep)]
  exact tm_1_3_0 (f 524) (z392 f h0 nextStep)

private theorem z395 : f 38 = 2 := by
  rewrite [nextStep 38 (by decide) 0 3 (z22 f h0 nextStep) rfl]
  exact tm_2_0_3 (f 37) (z107 f h0 nextStep)

private theorem z396 : f 112 = 2 := by
  rewrite [nextStep 112 (by decide) 1 3 (z367 f h0 nextStep) rfl]
  exact tm_1_1_3 (f 111) (z109 f h0 nextStep)

private theorem z397 : f 113 = 0 := by
  rewrite [nextStep 113 (by decide) 3 3 rfl rfl]
  exact tm_4_3_3 (f 112) (z396 f h0 nextStep)

private theorem z398 : f 114 = 1 := by
  rewrite [nextStep 114 (by decide) 2 2 (z368 f h0 nextStep) (z395 f h0 nextStep)]
  exact tm_1_2_2 (f 113) (z397 f h0 nextStep)

private theorem z399 : f 115 = 0 := by
  rewrite [nextStep 115 (by decide) 3 3 rfl rfl]
  exact tm_2_3_3 (f 114) (z398 f h0 nextStep)

private theorem z400 : f 116 = 1 := by
  rewrite [nextStep 116 (by decide) 0 3 (z384 f h0 nextStep) rfl]
  exact tm_1_0_3 (f 115) (z399 f h0 nextStep)

private theorem z401 : f 346 = 1 ∨ f 346 = 2 := by
  rewrite [nextStep 346 (by decide) 0 3 (z373 f h0 nextStep) rfl]
  exact tm_15_0_3 (f 345) True.intro

private theorem z402 : f 347 = 0 := by
  rewrite [nextStep 347 (by decide) 3 3 rfl rfl]
  exact tm_6_3_3 (f 346) (z401 f h0 nextStep)

private theorem z403 : f 348 = 2 := by
  rewrite [nextStep 348 (by decide) 1 1 (z385 f h0 nextStep) (z400 f h0 nextStep)]
  exact tm_1_1_1 (f 347) (z402 f h0 nextStep)

private theorem z404 : f 349 = 0 := by
  rewrite [nextStep 349 (by decide) 3 3 rfl rfl]
  exact tm_4_3_3 (f 348) (z403 f h0 nextStep)

private theorem z405 : f 350 = 1 := by
  rewrite [nextStep 350 (by decide) 0 3 (z393 f h0 nextStep) rfl]
  exact tm_1_0_3 (f 349) (z404 f h0 nextStep)

private theorem z406 : f 526 = 2 := by
  rewrite [nextStep 526 (by decide) 0 3 (z306 f h0 nextStep) rfl]
  exact tm_2_0_3 (f 525) (z394 f h0 nextStep)

private theorem z407 : f 39 = 1 := by
  rewrite [nextStep 39 (by decide) 3 0 rfl (z14 f h0 nextStep)]
  exact tm_4_3_0 (f 38) (z395 f h0 nextStep)

private theorem z408 : f 117 = 0 := by
  rewrite [nextStep 117 (by decide) 3 1 rfl (z407 f h0 nextStep)]
  exact tm_2_3_1 (f 116) (z400 f h0 nextStep)

private theorem z409 : f 351 = 2 := by
  rewrite [nextStep 351 (by decide) 3 0 rfl (z408 f h0 nextStep)]
  exact tm_2_3_0 (f 350) (z405 f h0 nextStep)

private theorem z410 : f 1048 = 1 ∨ f 1048 = 2 := by
  rewrite [nextStep 1048 (by decide) 0 3 (z392 f h0 nextStep) rfl]
  exact tm_15_0_3 (f 1047) True.intro

private theorem z411 : f 1049 = 0 := by
  rewrite [nextStep 1049 (by decide) 3 3 rfl rfl]
  exact tm_6_3_3 (f 1048) (z410 f h0 nextStep)

private theorem z412 : f 1050 = 2 := by
  rewrite [nextStep 1050 (by decide) 1 1 (z394 f h0 nextStep) (z405 f h0 nextStep)]
  exact tm_1_1_1 (f 1049) (z411 f h0 nextStep)

private theorem z413 : f 1051 = 0 := by
  rewrite [nextStep 1051 (by decide) 3 3 rfl rfl]
  exact tm_4_3_3 (f 1050) (z412 f h0 nextStep)

private theorem z414 : f 1052 = 1 := by
  rewrite [nextStep 1052 (by decide) 2 3 (z406 f h0 nextStep) rfl]
  exact tm_1_2_3 (f 1051) (z413 f h0 nextStep)

private theorem z415 : f 1053 = 0 := by
  rewrite [nextStep 1053 (by decide) 3 2 rfl (z409 f h0 nextStep)]
  exact tm_2_3_2 (f 1052) (z414 f h0 nextStep)

private theorem z416 : f 190 = 1 ∨ f 190 = 2 := by
  rewrite [nextStep 190 (by decide) 0 3 (z202 f h0 nextStep) rfl]
  exact tm_15_0_3 (f 189) True.intro

private theorem z417 : f 191 = 0 := by
  rewrite [nextStep 191 (by decide) 3 3 rfl rfl]
  exact tm_6_3_3 (f 190) (z416 f h0 nextStep)

private theorem z418 : f 192 = 2 := by
  rewrite [nextStep 192 (by decide) 1 1 (z203 f h0 nextStep) (z229 f h0 nextStep)]
  exact tm_1_1_1 (f 191) (z417 f h0 nextStep)

private theorem z419 : f 193 = 0 := by
  rewrite [nextStep 193 (by decide) 3 3 rfl rfl]
  exact tm_4_3_3 (f 192) (z418 f h0 nextStep)

private theorem z420 : f 194 = 1 := by
  rewrite [nextStep 194 (by decide) 0 3 (z204 f h0 nextStep) rfl]
  exact tm_1_0_3 (f 193) (z419 f h0 nextStep)

private theorem z421 : f 195 = 2 := by
  rewrite [nextStep 195 (by decide) 3 0 rfl (z230 f h0 nextStep)]
  exact tm_2_3_0 (f 194) (z420 f h0 nextStep)

private theorem z422 : f 387 = 1 ∨ f 387 = 2 := by
  rewrite [nextStep 387 (by decide) 3 0 rfl (z377 f h0 nextStep)]
  exact tm_15_3_0 (f 386) True.intro

private theorem z423 : f 388 = 0 := by
  rewrite [nextStep 388 (by decide) 1 3 (z420 f h0 nextStep) rfl]
  exact tm_6_1_3 (f 387) (z422 f h0 nextStep)

private theorem z424 : f 389 = 1 := by
  rewrite [nextStep 389 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 388) (z423 f h0 nextStep)

private theorem z425 : f 390 = 0 := by
  rewrite [nextStep 390 (by decide) 2 1 (z421 f h0 nextStep) (z378 f h0 nextStep)]
  exact tm_2_2_1 (f 389) (z424 f h0 nextStep)

private theorem z426 : f 391 = 1 := by
  rewrite [nextStep 391 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 390) (z425 f h0 nextStep)

private theorem z427 : f 392 = 2 := by
  rewrite [nextStep 392 (by decide) 0 3 (z232 f h0 nextStep) rfl]
  exact tm_2_0_3 (f 391) (z426 f h0 nextStep)

private theorem z428 : f 393 = 1 := by
  rewrite [nextStep 393 (by decide) 3 0 rfl (z261 f h0 nextStep)]
  exact tm_4_3_0 (f 392) (z427 f h0 nextStep)

private theorem z429 : f 780 = 1 ∨ f 780 = 3 := by
  rewrite [nextStep 780 (by decide) 0 2 (z425 f h0 nextStep) (z381 f h0 nextStep)]
  exact tm_15_0_2 (f 779) True.intro

private theorem z430 : f 781 = 0 := by
  rewrite [nextStep 781 (by decide) 3 3 rfl rfl]
  exact tm_10_3_3 (f 780) (z429 f h0 nextStep)

private theorem z431 : f 782 = 2 := by
  rewrite [nextStep 782 (by decide) 1 3 (z426 f h0 nextStep) rfl]
  exact tm_1_1_3 (f 781) (z430 f h0 nextStep)

private theorem z432 : f 783 = 0 := by
  rewrite [nextStep 783 (by decide) 3 1 rfl (z383 f h0 nextStep)]
  exact tm_4_3_1 (f 782) (z431 f h0 nextStep)

private theorem z433 : f 784 = 1 := by
  rewrite [nextStep 784 (by decide) 2 3 (z427 f h0 nextStep) rfl]
  exact tm_1_2_3 (f 783) (z432 f h0 nextStep)

private theorem z434 : f 785 = 0 := by
  rewrite [nextStep 785 (by decide) 3 3 rfl rfl]
  exact tm_2_3_3 (f 784) (z433 f h0 nextStep)

private theorem z435 : f 786 = 3 := by
  rewrite [nextStep 786 (by decide) 1 2 (z428 f h0 nextStep) (z386 f h0 nextStep)]
  exact tm_1_1_2 (f 785) (z434 f h0 nextStep)

private theorem z436 : f 787 = 0 := by
  rewrite [nextStep 787 (by decide) 3 3 rfl rfl]
  exact tm_8_3_3 (f 786) (z435 f h0 nextStep)

private theorem z437 : f 788 = 1 := by
  rewrite [nextStep 788 (by decide) 0 3 (z263 f h0 nextStep) rfl]
  exact tm_1_0_3 (f 787) (z436 f h0 nextStep)

private theorem z438 : f 789 = 2 := by
  rewrite [nextStep 789 (by decide) 3 0 rfl (z306 f h0 nextStep)]
  exact tm_2_3_0 (f 788) (z437 f h0 nextStep)

private theorem z439 : f 1574 = 1 ∨ f 1574 = 2 := by
  rewrite [nextStep 1574 (by decide) 0 3 (z436 f h0 nextStep) rfl]
  exact tm_15_0_3 (f 1573) True.intro

private theorem z440 : f 1575 = 0 := by
  rewrite [nextStep 1575 (by decide) 3 1 rfl (z394 f h0 nextStep)]
  exact tm_6_3_1 (f 1574) (z439 f h0 nextStep)

private theorem z441 : f 1576 = 2 := by
  rewrite [nextStep 1576 (by decide) 1 3 (z437 f h0 nextStep) rfl]
  exact tm_1_1_3 (f 1575) (z440 f h0 nextStep)

private theorem z442 : f 1577 = 0 := by
  rewrite [nextStep 1577 (by decide) 3 3 rfl rfl]
  exact tm_4_3_3 (f 1576) (z441 f h0 nextStep)

private theorem z443 : f 1578 = 1 := by
  rewrite [nextStep 1578 (by decide) 2 2 (z438 f h0 nextStep) (z406 f h0 nextStep)]
  exact tm_1_2_2 (f 1577) (z442 f h0 nextStep)

private theorem z444 : f 1579 = 0 := by
  rewrite [nextStep 1579 (by decide) 3 3 rfl rfl]
  exact tm_2_3_3 (f 1578) (z443 f h0 nextStep)

private theorem z445 : f 1580 = 1 := by
  rewrite [nextStep 1580 (by decide) 0 3 (z308 f h0 nextStep) rfl]
  exact tm_1_0_3 (f 1579) (z444 f h0 nextStep)

private theorem z446 : f 1581 = 2 := by
  rewrite [nextStep 1581 (by decide) 3 0 rfl (z331 f h0 nextStep)]
  exact tm_2_3_0 (f 1580) (z445 f h0 nextStep)

private theorem z447 : f 1054 = 1 := by
  rewrite [nextStep 1054 (by decide) 0 3 (z331 f h0 nextStep) rfl]
  exact tm_1_0_3 (f 1053) (z415 f h0 nextStep)

private theorem z448 : f 1055 = 0 := by
  rewrite [nextStep 1055 (by decide) 3 3 rfl rfl]
  exact tm_2_3_3 (f 1054) (z447 f h0 nextStep)

private theorem z449 : f 3159 = 1 ∨ f 3159 = 2 := by
  rewrite [nextStep 3159 (by decide) 3 0 rfl (z415 f h0 nextStep)]
  exact tm_15_3_0 (f 3158) True.intro

private theorem z450 : f 3160 = 0 := by
  rewrite [nextStep 3160 (by decide) 1 3 (z445 f h0 nextStep) rfl]
  exact tm_6_1_3 (f 3159) (z449 f h0 nextStep)

private theorem z451 : f 3161 = 1 := by
  rewrite [nextStep 3161 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 3160) (z450 f h0 nextStep)

private theorem z452 : f 3162 = 0 := by
  rewrite [nextStep 3162 (by decide) 2 1 (z446 f h0 nextStep) (z447 f h0 nextStep)]
  exact tm_2_2_1 (f 3161) (z451 f h0 nextStep)

private theorem z453 : f 3163 = 1 := by
  rewrite [nextStep 3163 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 3162) (z452 f h0 nextStep)

private theorem z454 : f 3164 = 2 := by
  rewrite [nextStep 3164 (by decide) 0 3 (z333 f h0 nextStep) rfl]
  exact tm_2_0_3 (f 3163) (z453 f h0 nextStep)

private theorem z455 : f 3165 = 1 := by
  rewrite [nextStep 3165 (by decide) 3 0 rfl (z448 f h0 nextStep)]
  exact tm_4_3_0 (f 3164) (z454 f h0 nextStep)

private theorem z456 : f 9494 = 1 ∨ f 9494 = 2 := by
  rewrite [nextStep 9494 (by decide) 0 3 (z335 f h0 nextStep) rfl]
  exact tm_15_0_3 (f 9493) True.intro

private theorem z457 : f 9495 = 0 := by
  rewrite [nextStep 9495 (by decide) 3 1 rfl (z455 f h0 nextStep)]
  exact tm_6_3_1 (f 9494) (z456 f h0 nextStep)

private theorem z458 : f 9496 = 1 := by
  rewrite [nextStep 9496 (by decide) 2 3 (z336 f h0 nextStep) rfl]
  exact tm_1_2_3 (f 9495) (z457 f h0 nextStep)

private theorem z459 : f 9497 = 0 := by
  rewrite [nextStep 9497 (by decide) 3 3 rfl rfl]
  exact tm_2_3_3 (f 9496) (z458 f h0 nextStep)

private theorem z460 : f 28491 = 1 ∨ f 28491 = 2 := by
  rewrite [nextStep 28491 (by decide) 3 0 rfl (z459 f h0 nextStep)]
  exact tm_15_3_0 (f 28490) True.intro

private theorem z461 : f 28492 = 0 := by
  rewrite [nextStep 28492 (by decide) 2 3 (z344 f h0 nextStep) rfl]
  exact tm_6_2_3 (f 28491) (z460 f h0 nextStep)

private theorem z462 : f 85476 = 1 ∨ f 85476 = 2 := by
  rewrite [nextStep 85476 (by decide) 3 0 (z345 f h0 nextStep) (z461 f h0 nextStep)]
  exact tm_15_3_0 (f 85475) True.intro

private theorem z463 : f 85477 = 0 := by
  rewrite [nextStep 85477 (by decide) 3 3 rfl rfl]
  exact tm_6_3_3 (f 85476) (z462 f h0 nextStep)

private theorem z464 : f 85478 = 1 := by
  rewrite [nextStep 85478 (by decide) 0 3 (z346 f h0 nextStep) rfl]
  exact tm_1_0_3 (f 85477) (z463 f h0 nextStep)

private theorem z465 : f 256431 = 1 ∨ f 256431 = 2 := by
  rewrite [nextStep 256431 (by decide) 3 0 rfl (z463 f h0 nextStep)]
  exact tm_15_3_0 (f 256430) True.intro

private theorem z466 : f 256432 = 0 := by
  rewrite [nextStep 256432 (by decide) 1 3 (z353 f h0 nextStep) rfl]
  exact tm_6_1_3 (f 256431) (z465 f h0 nextStep)

private theorem z467 : f 256433 = 1 := by
  rewrite [nextStep 256433 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 256432) (z466 f h0 nextStep)

private theorem z468 : f 256434 = 0 := by
  rewrite [nextStep 256434 (by decide) 2 1 (z354 f h0 nextStep) (z464 f h0 nextStep)]
  exact tm_2_2_1 (f 256433) (z467 f h0 nextStep)

private theorem z469 : f 256435 = 1 := by
  rewrite [nextStep 256435 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 256434) (z468 f h0 nextStep)

private theorem z470 : f 256436 = 2 := by
  rewrite [nextStep 256436 (by decide) 0 3 (z363 f h0 nextStep) rfl]
  exact tm_2_0_3 (f 256435) (z469 f h0 nextStep)

private theorem z471 : f 769306 = 1 ∨ f 769306 = 2 := by
  rewrite [nextStep 769306 (by decide) 0 3 (z360 f h0 nextStep) rfl]
  exact tm_15_0_3 (f 769305) True.intro

private theorem z472 : f 769307 = 0 := by
  rewrite [nextStep 769307 (by decide) 3 3 rfl rfl]
  exact tm_6_3_3 (f 769306) (z471 f h0 nextStep)

private theorem z473 : f 769308 = 3 := by
  rewrite [nextStep 769308 (by decide) 1 2 (z364 f h0 nextStep) (z470 f h0 nextStep)]
  exact tm_1_1_2 (f 769307) (z472 f h0 nextStep)

private theorem z474 : f 769309 = 0 := by
  rewrite [nextStep 769309 (by decide) 3 3 rfl rfl]
  exact tm_8_3_3 (f 769308) (z473 f h0 nextStep)

private theorem z475 : f 75 = 1 := by
  rewrite [nextStep 75 (by decide) 3 0 rfl (z55 f h0 nextStep)]
  exact tm_4_3_0 (f 74) (z130 f h0 nextStep)

private theorem z476 : f 76 = 0 := by
  rewrite [nextStep 76 (by decide) 2 3 (z395 f h0 nextStep) rfl]
  exact tm_2_2_3 (f 75) (z475 f h0 nextStep)

private theorem z477 : f 77 = 1 := by
  rewrite [nextStep 77 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 76) (z476 f h0 nextStep)

private theorem z478 : f 230 = 1 ∨ f 230 = 2 := by
  rewrite [nextStep 230 (by decide) 0 3 (z399 f h0 nextStep) rfl]
  exact tm_15_0_3 (f 229) True.intro

private theorem z479 : f 231 = 0 := by
  rewrite [nextStep 231 (by decide) 3 1 rfl (z477 f h0 nextStep)]
  exact tm_6_3_1 (f 230) (z478 f h0 nextStep)

private theorem z480 : f 232 = 2 := by
  rewrite [nextStep 232 (by decide) 1 3 (z400 f h0 nextStep) rfl]
  exact tm_1_1_3 (f 231) (z479 f h0 nextStep)

private theorem z481 : f 233 = 0 := by
  rewrite [nextStep 233 (by decide) 3 3 rfl rfl]
  exact tm_4_3_3 (f 232) (z480 f h0 nextStep)

private theorem z482 : f 78 = 0 := by
  rewrite [nextStep 78 (by decide) 1 1 (z407 f h0 nextStep) (z56 f h0 nextStep)]
  exact tm_2_1_1 (f 77) (z477 f h0 nextStep)

private theorem z483 : f 234 = 1 := by
  rewrite [nextStep 234 (by decide) 0 0 (z408 f h0 nextStep) (z482 f h0 nextStep)]
  exact tm_1_0_0 (f 233) (z481 f h0 nextStep)

private theorem z484 : f 699 = 1 ∨ f 699 = 2 := by
  rewrite [nextStep 699 (by decide) 3 0 rfl (z481 f h0 nextStep)]
  exact tm_15_3_0 (f 698) True.intro

private theorem z485 : f 700 = 0 := by
  rewrite [nextStep 700 (by decide) 1 3 (z405 f h0 nextStep) rfl]
  exact tm_6_1_3 (f 699) (z484 f h0 nextStep)

private theorem z486 : f 701 = 1 := by
  rewrite [nextStep 701 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 700) (z485 f h0 nextStep)

private theorem z487 : f 702 = 0 := by
  rewrite [nextStep 702 (by decide) 2 1 (z409 f h0 nextStep) (z483 f h0 nextStep)]
  exact tm_2_2_1 (f 701) (z486 f h0 nextStep)

private theorem z488 : f 703 = 1 := by
  rewrite [nextStep 703 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 702) (z487 f h0 nextStep)

private theorem z489 : f 2106 = 1 ∨ f 2106 = 2 := by
  rewrite [nextStep 2106 (by decide) 0 0 (z415 f h0 nextStep) (z487 f h0 nextStep)]
  exact tm_15_0_0 (f 2105) True.intro

private theorem z490 : f 2107 = 0 := by
  rewrite [nextStep 2107 (by decide) 3 3 rfl rfl]
  exact tm_6_3_3 (f 2106) (z489 f h0 nextStep)

private theorem z491 : f 2108 = 2 := by
  rewrite [nextStep 2108 (by decide) 1 3 (z447 f h0 nextStep) rfl]
  exact tm_1_1_3 (f 2107) (z490 f h0 nextStep)

private theorem z492 : f 2109 = 0 := by
  rewrite [nextStep 2109 (by decide) 3 1 rfl (z488 f h0 nextStep)]
  exact tm_4_3_1 (f 2108) (z491 f h0 nextStep)

private theorem z493 : f 2110 = 1 := by
  rewrite [nextStep 2110 (by decide) 0 3 (z448 f h0 nextStep) rfl]
  exact tm_1_0_3 (f 2109) (z492 f h0 nextStep)

private theorem z494 : f 6327 = 1 ∨ f 6327 = 2 := by
  rewrite [nextStep 6327 (by decide) 3 0 rfl (z492 f h0 nextStep)]
  exact tm_15_3_0 (f 6326) True.intro

private theorem z495 : f 6328 = 0 := by
  rewrite [nextStep 6328 (by decide) 2 3 (z454 f h0 nextStep) rfl]
  exact tm_6_2_3 (f 6327) (z494 f h0 nextStep)

private theorem z496 : f 6329 = 1 := by
  rewrite [nextStep 6329 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 6328) (z495 f h0 nextStep)

private theorem z497 : f 6330 = 0 := by
  rewrite [nextStep 6330 (by decide) 1 1 (z455 f h0 nextStep) (z493 f h0 nextStep)]
  exact tm_2_1_1 (f 6329) (z496 f h0 nextStep)

private theorem z498 : f 6331 = 1 := by
  rewrite [nextStep 6331 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 6330) (z497 f h0 nextStep)

private theorem z499 : f 18990 = 1 ∨ f 18990 = 2 := by
  rewrite [nextStep 18990 (by decide) 0 0 (z457 f h0 nextStep) (z497 f h0 nextStep)]
  exact tm_15_0_0 (f 18989) True.intro

private theorem z500 : f 18991 = 0 := by
  rewrite [nextStep 18991 (by decide) 3 3 rfl rfl]
  exact tm_6_3_3 (f 18990) (z499 f h0 nextStep)

private theorem z501 : f 18992 = 2 := by
  rewrite [nextStep 18992 (by decide) 1 3 (z458 f h0 nextStep) rfl]
  exact tm_1_1_3 (f 18991) (z500 f h0 nextStep)

private theorem z502 : f 18993 = 0 := by
  rewrite [nextStep 18993 (by decide) 3 1 rfl (z498 f h0 nextStep)]
  exact tm_4_3_1 (f 18992) (z501 f h0 nextStep)

private theorem z503 : f 14241 = 1 ∨ f 14241 = 2 := by
  rewrite [nextStep 14241 (by decide) 3 0 rfl (z335 f h0 nextStep)]
  exact tm_15_3_0 (f 14240) True.intro

private theorem z504 : f 14242 = 0 := by
  rewrite [nextStep 14242 (by decide) 1 3 (z317 f h0 nextStep) rfl]
  exact tm_6_1_3 (f 14241) (z503 f h0 nextStep)

private theorem z505 : f 14243 = 1 := by
  rewrite [nextStep 14243 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 14242) (z504 f h0 nextStep)

private theorem z506 : f 14244 = 3 := by
  rewrite [nextStep 14244 (by decide) 0 2 (z318 f h0 nextStep) (z336 f h0 nextStep)]
  exact tm_2_0_2 (f 14243) (z505 f h0 nextStep)

private theorem z507 : f 28485 = 1 ∨ f 28485 = 2 := by
  rewrite [nextStep 28485 (by decide) 3 0 rfl (z457 f h0 nextStep)]
  exact tm_15_3_0 (f 28484) True.intro

private theorem z508 : f 28486 = 0 := by
  rewrite [nextStep 28486 (by decide) 1 3 (z505 f h0 nextStep) rfl]
  exact tm_6_1_3 (f 28485) (z507 f h0 nextStep)

private theorem z509 : f 28487 = 1 := by
  rewrite [nextStep 28487 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 28486) (z508 f h0 nextStep)

private theorem z510 : f 28488 = 0 := by
  rewrite [nextStep 28488 (by decide) 3 1 (z506 f h0 nextStep) (z458 f h0 nextStep)]
  exact tm_2_3_1 (f 28487) (z509 f h0 nextStep)

private theorem z511 : f 28489 = 1 := by
  rewrite [nextStep 28489 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 28488) (z510 f h0 nextStep)

private theorem z512 : f 28490 = 2 := by
  rewrite [nextStep 28490 (by decide) 0 3 (z338 f h0 nextStep) rfl]
  exact tm_2_0_3 (f 28489) (z511 f h0 nextStep)

private theorem z513 : f 28491 = 1 := by
  rewrite [nextStep 28491 (by decide) 3 0 rfl (z459 f h0 nextStep)]
  exact tm_4_3_0 (f 28490) (z512 f h0 nextStep)

private theorem z514 : f 18994 = 1 := by
  rewrite [nextStep 18994 (by decide) 0 3 (z459 f h0 nextStep) rfl]
  exact tm_1_0_3 (f 18993) (z502 f h0 nextStep)

private theorem z515 : f 18995 = 0 := by
  rewrite [nextStep 18995 (by decide) 3 3 rfl rfl]
  exact tm_2_3_3 (f 18994) (z514 f h0 nextStep)

private theorem z516 : f 56979 = 1 ∨ f 56979 = 2 := by
  rewrite [nextStep 56979 (by decide) 3 0 rfl (z502 f h0 nextStep)]
  exact tm_15_3_0 (f 56978) True.intro

private theorem z517 : f 56980 = 0 := by
  rewrite [nextStep 56980 (by decide) 2 3 (z512 f h0 nextStep) rfl]
  exact tm_6_2_3 (f 56979) (z516 f h0 nextStep)

private theorem z518 : f 56981 = 1 := by
  rewrite [nextStep 56981 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 56980) (z517 f h0 nextStep)

private theorem z519 : f 56982 = 0 := by
  rewrite [nextStep 56982 (by decide) 1 1 (z513 f h0 nextStep) (z514 f h0 nextStep)]
  exact tm_2_1_1 (f 56981) (z518 f h0 nextStep)

private theorem z520 : f 56983 = 1 := by
  rewrite [nextStep 56983 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 56982) (z519 f h0 nextStep)

private theorem z521 : f 56984 = 2 := by
  rewrite [nextStep 56984 (by decide) 0 3 (z461 f h0 nextStep) rfl]
  exact tm_2_0_3 (f 56983) (z520 f h0 nextStep)

private theorem z522 : f 56985 = 1 := by
  rewrite [nextStep 56985 (by decide) 3 0 rfl (z515 f h0 nextStep)]
  exact tm_4_3_0 (f 56984) (z521 f h0 nextStep)

private theorem z523 : f 170954 = 1 ∨ f 170954 = 2 := by
  rewrite [nextStep 170954 (by decide) 0 3 (z463 f h0 nextStep) rfl]
  exact tm_15_0_3 (f 170953) True.intro

private theorem z524 : f 170955 = 0 := by
  rewrite [nextStep 170955 (by decide) 3 1 rfl (z522 f h0 nextStep)]
  exact tm_6_3_1 (f 170954) (z523 f h0 nextStep)

private theorem z525 : f 170956 = 2 := by
  rewrite [nextStep 170956 (by decide) 1 3 (z464 f h0 nextStep) rfl]
  exact tm_1_1_3 (f 170955) (z524 f h0 nextStep)

private theorem z526 : f 170957 = 0 := by
  rewrite [nextStep 170957 (by decide) 3 3 rfl rfl]
  exact tm_4_3_3 (f 170956) (z525 f h0 nextStep)

private theorem z527 : f 512871 = 1 ∨ f 512871 = 2 := by
  rewrite [nextStep 512871 (by decide) 3 0 rfl (z526 f h0 nextStep)]
  exact tm_15_3_0 (f 512870) True.intro

private theorem z528 : f 512872 = 0 := by
  rewrite [nextStep 512872 (by decide) 2 3 (z470 f h0 nextStep) rfl]
  exact tm_6_2_3 (f 512871) (z527 f h0 nextStep)

private theorem z529 : f 512873 = 1 := by
  rewrite [nextStep 512873 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 512872) (z528 f h0 nextStep)

private theorem z530 : f 1538618 = 1 ∨ f 1538618 = 2 := by
  rewrite [nextStep 1538618 (by decide) 0 3 (z474 f h0 nextStep) rfl]
  exact tm_15_0_3 (f 1538617) True.intro

private theorem z531 : f 1538619 = 0 := by
  rewrite [nextStep 1538619 (by decide) 3 1 rfl (z529 f h0 nextStep)]
  exact tm_6_3_1 (f 1538618) (z530 f h0 nextStep)

private theorem z532 : f 341914 = 1 ∨ f 341914 = 2 := by
  rewrite [nextStep 341914 (by decide) 0 3 (z526 f h0 nextStep) rfl]
  exact tm_15_0_3 (f 341913) True.intro

private theorem z533 : f 341915 = 0 := by
  rewrite [nextStep 341915 (by decide) 3 3 rfl rfl]
  exact tm_6_3_3 (f 341914) (z532 f h0 nextStep)

private theorem z534 : f 1025745 = 1 ∨ f 1025745 = 2 := by
  rewrite [nextStep 1025745 (by decide) 3 0 rfl (z533 f h0 nextStep)]
  exact tm_15_3_0 (f 1025744) True.intro

private theorem z535 : f 1025746 = 0 := by
  rewrite [nextStep 1025746 (by decide) 1 3 (z529 f h0 nextStep) rfl]
  exact tm_6_1_3 (f 1025745) (z534 f h0 nextStep)

private theorem z536 : f 3077238 = 1 ∨ f 3077238 = 2 := by
  rewrite [nextStep 3077238 (by decide) 0 0 (z531 f h0 nextStep) (z535 f h0 nextStep)]
  exact tm_15_0_0 (f 3077237) True.intro

private theorem z537 : f 3077239 = 0 := by
  rewrite [nextStep 3077239 (by decide) 3 3 rfl rfl]
  exact tm_6_3_3 (f 3077238) (z536 f h0 nextStep)

private theorem z538 : f 153 = 1 ∨ f 153 = 2 := by
  rewrite [nextStep 153 (by decide) 3 0 rfl (z85 f h0 nextStep)]
  exact tm_15_3_0 (f 152) True.intro

private theorem z539 : f 154 = 0 := by
  rewrite [nextStep 154 (by decide) 1 3 (z477 f h0 nextStep) rfl]
  exact tm_6_1_3 (f 153) (z538 f h0 nextStep)

private theorem z540 : f 155 = 1 := by
  rewrite [nextStep 155 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 154) (z539 f h0 nextStep)

private theorem z541 : f 156 = 3 := by
  rewrite [nextStep 156 (by decide) 0 2 (z482 f h0 nextStep) (z86 f h0 nextStep)]
  exact tm_2_0_2 (f 155) (z540 f h0 nextStep)

private theorem z542 : f 466 = 1 ∨ f 466 = 2 := by
  rewrite [nextStep 466 (by decide) 0 3 (z481 f h0 nextStep) rfl]
  exact tm_15_0_3 (f 465) True.intro

private theorem z543 : f 467 = 0 := by
  rewrite [nextStep 467 (by decide) 3 3 rfl rfl]
  exact tm_6_3_3 (f 466) (z542 f h0 nextStep)

private theorem z544 : f 468 = 2 := by
  rewrite [nextStep 468 (by decide) 1 3 (z483 f h0 nextStep) (z541 f h0 nextStep)]
  exact tm_1_1_3 (f 467) (z543 f h0 nextStep)

private theorem z545 : f 1404 = 1 ∨ f 1404 = 3 := by
  rewrite [nextStep 1404 (by decide) 0 2 (z487 f h0 nextStep) (z544 f h0 nextStep)]
  exact tm_15_0_2 (f 1403) True.intro

private theorem z546 : f 1405 = 0 := by
  rewrite [nextStep 1405 (by decide) 3 3 rfl rfl]
  exact tm_10_3_3 (f 1404) (z545 f h0 nextStep)

private theorem z547 : f 1406 = 2 := by
  rewrite [nextStep 1406 (by decide) 1 3 (z488 f h0 nextStep) rfl]
  exact tm_1_1_3 (f 1405) (z546 f h0 nextStep)

private theorem z548 : f 4218 = 1 ∨ f 4218 = 3 := by
  rewrite [nextStep 4218 (by decide) 0 2 (z492 f h0 nextStep) (z547 f h0 nextStep)]
  exact tm_15_0_2 (f 4217) True.intro

private theorem z549 : f 4219 = 0 := by
  rewrite [nextStep 4219 (by decide) 3 3 rfl rfl]
  exact tm_10_3_3 (f 4218) (z548 f h0 nextStep)

private theorem z550 : f 4220 = 2 := by
  rewrite [nextStep 4220 (by decide) 1 3 (z493 f h0 nextStep) rfl]
  exact tm_1_1_3 (f 4219) (z549 f h0 nextStep)

private theorem z551 : f 12660 = 1 ∨ f 12660 = 3 := by
  rewrite [nextStep 12660 (by decide) 0 2 (z497 f h0 nextStep) (z550 f h0 nextStep)]
  exact tm_15_0_2 (f 12659) True.intro

private theorem z552 : f 12661 = 0 := by
  rewrite [nextStep 12661 (by decide) 3 3 rfl rfl]
  exact tm_10_3_3 (f 12660) (z551 f h0 nextStep)

private theorem z553 : f 12662 = 2 := by
  rewrite [nextStep 12662 (by decide) 1 3 (z498 f h0 nextStep) rfl]
  exact tm_1_1_3 (f 12661) (z552 f h0 nextStep)

private theorem z554 : f 469 = 0 := by
  rewrite [nextStep 469 (by decide) 3 3 rfl rfl]
  exact tm_4_3_3 (f 468) (z544 f h0 nextStep)

private theorem z555 : f 1407 = 1 := by
  rewrite [nextStep 1407 (by decide) 3 0 rfl (z554 f h0 nextStep)]
  exact tm_4_3_0 (f 1406) (z547 f h0 nextStep)

private theorem z556 : f 4221 = 0 := by
  rewrite [nextStep 4221 (by decide) 3 1 rfl (z555 f h0 nextStep)]
  exact tm_4_3_1 (f 4220) (z550 f h0 nextStep)

private theorem z557 : f 12663 = 1 := by
  rewrite [nextStep 12663 (by decide) 3 0 rfl (z556 f h0 nextStep)]
  exact tm_4_3_0 (f 12662) (z553 f h0 nextStep)

private theorem z558 : f 37986 = 1 ∨ f 37986 = 3 := by
  rewrite [nextStep 37986 (by decide) 0 2 (z502 f h0 nextStep) (z553 f h0 nextStep)]
  exact tm_15_0_2 (f 37985) True.intro

private theorem z559 : f 37987 = 0 := by
  rewrite [nextStep 37987 (by decide) 3 3 rfl rfl]
  exact tm_10_3_3 (f 37986) (z558 f h0 nextStep)

private theorem z560 : f 37988 = 2 := by
  rewrite [nextStep 37988 (by decide) 1 3 (z514 f h0 nextStep) rfl]
  exact tm_1_1_3 (f 37987) (z559 f h0 nextStep)

private theorem z561 : f 37989 = 0 := by
  rewrite [nextStep 37989 (by decide) 3 1 rfl (z557 f h0 nextStep)]
  exact tm_4_3_1 (f 37988) (z560 f h0 nextStep)

private theorem z562 : f 37990 = 1 := by
  rewrite [nextStep 37990 (by decide) 0 3 (z515 f h0 nextStep) rfl]
  exact tm_1_0_3 (f 37989) (z561 f h0 nextStep)

private theorem z563 : f 113967 = 1 ∨ f 113967 = 2 := by
  rewrite [nextStep 113967 (by decide) 3 0 rfl (z561 f h0 nextStep)]
  exact tm_15_3_0 (f 113966) True.intro

private theorem z564 : f 113968 = 0 := by
  rewrite [nextStep 113968 (by decide) 2 3 (z521 f h0 nextStep) rfl]
  exact tm_6_2_3 (f 113967) (z563 f h0 nextStep)

private theorem z565 : f 113969 = 1 := by
  rewrite [nextStep 113969 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 113968) (z564 f h0 nextStep)

private theorem z566 : f 113970 = 0 := by
  rewrite [nextStep 113970 (by decide) 1 1 (z522 f h0 nextStep) (z562 f h0 nextStep)]
  exact tm_2_1_1 (f 113969) (z565 f h0 nextStep)

private theorem z567 : f 113971 = 1 := by
  rewrite [nextStep 113971 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 113970) (z566 f h0 nextStep)

private theorem z568 : f 341910 = 1 ∨ f 341910 = 2 := by
  rewrite [nextStep 341910 (by decide) 0 0 (z524 f h0 nextStep) (z566 f h0 nextStep)]
  exact tm_15_0_0 (f 341909) True.intro

private theorem z569 : f 341911 = 0 := by
  rewrite [nextStep 341911 (by decide) 3 3 rfl rfl]
  exact tm_6_3_3 (f 341910) (z568 f h0 nextStep)

private theorem z570 : f 341912 = 1 := by
  rewrite [nextStep 341912 (by decide) 2 3 (z525 f h0 nextStep) rfl]
  exact tm_1_2_3 (f 341911) (z569 f h0 nextStep)

private theorem z571 : f 341913 = 0 := by
  rewrite [nextStep 341913 (by decide) 3 1 rfl (z567 f h0 nextStep)]
  exact tm_2_3_1 (f 341912) (z570 f h0 nextStep)

private theorem z572 : f 102 = 1 ∨ f 102 = 2 := by
  rewrite [nextStep 102 (by decide) 0 0 (z85 f h0 nextStep) (z104 f h0 nextStep)]
  exact tm_15_0_0 (f 101) True.intro

private theorem z573 : f 103 = 0 := by
  rewrite [nextStep 103 (by decide) 3 3 rfl rfl]
  exact tm_6_3_3 (f 102) (z572 f h0 nextStep)

private theorem z574 : f 104 = 1 := by
  rewrite [nextStep 104 (by decide) 2 3 (z86 f h0 nextStep) rfl]
  exact tm_1_2_3 (f 103) (z573 f h0 nextStep)

private theorem z575 : f 309 = 1 ∨ f 309 = 2 := by
  rewrite [nextStep 309 (by decide) 3 0 rfl (z573 f h0 nextStep)]
  exact tm_15_3_0 (f 308) True.intro

private theorem z576 : f 310 = 0 := by
  rewrite [nextStep 310 (by decide) 1 3 (z540 f h0 nextStep) rfl]
  exact tm_6_1_3 (f 309) (z575 f h0 nextStep)

private theorem z577 : f 311 = 1 := by
  rewrite [nextStep 311 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 310) (z576 f h0 nextStep)

private theorem z578 : f 312 = 0 := by
  rewrite [nextStep 312 (by decide) 3 1 (z541 f h0 nextStep) (z574 f h0 nextStep)]
  exact tm_2_3_1 (f 311) (z577 f h0 nextStep)

private theorem z579 : f 936 = 1 ∨ f 936 = 3 := by
  rewrite [nextStep 936 (by decide) 2 0 (z544 f h0 nextStep) (z578 f h0 nextStep)]
  exact tm_15_2_0 (f 935) True.intro

private theorem z580 : f 937 = 0 := by
  rewrite [nextStep 937 (by decide) 3 3 rfl rfl]
  exact tm_10_3_3 (f 936) (z579 f h0 nextStep)

private theorem z581 : f 2811 = 1 ∨ f 2811 = 2 := by
  rewrite [nextStep 2811 (by decide) 3 0 rfl (z580 f h0 nextStep)]
  exact tm_15_3_0 (f 2810) True.intro

private theorem z582 : f 2812 = 0 := by
  rewrite [nextStep 2812 (by decide) 2 3 (z547 f h0 nextStep) rfl]
  exact tm_6_2_3 (f 2811) (z581 f h0 nextStep)

private theorem z583 : f 2813 = 1 := by
  rewrite [nextStep 2813 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 2812) (z582 f h0 nextStep)

private theorem z584 : f 8438 = 1 ∨ f 8438 = 2 := by
  rewrite [nextStep 8438 (by decide) 0 3 (z549 f h0 nextStep) rfl]
  exact tm_15_0_3 (f 8437) True.intro

private theorem z585 : f 8439 = 0 := by
  rewrite [nextStep 8439 (by decide) 3 1 rfl (z583 f h0 nextStep)]
  exact tm_6_3_1 (f 8438) (z584 f h0 nextStep)

private theorem z586 : f 8440 = 1 := by
  rewrite [nextStep 8440 (by decide) 2 3 (z550 f h0 nextStep) rfl]
  exact tm_1_2_3 (f 8439) (z585 f h0 nextStep)

private theorem z587 : f 8441 = 0 := by
  rewrite [nextStep 8441 (by decide) 3 3 rfl rfl]
  exact tm_2_3_3 (f 8440) (z586 f h0 nextStep)

private theorem z588 : f 938 = 1 := by
  rewrite [nextStep 938 (by decide) 0 3 (z554 f h0 nextStep) rfl]
  exact tm_1_0_3 (f 937) (z580 f h0 nextStep)

private theorem z589 : f 2814 = 0 := by
  rewrite [nextStep 2814 (by decide) 1 1 (z555 f h0 nextStep) (z588 f h0 nextStep)]
  exact tm_2_1_1 (f 2813) (z583 f h0 nextStep)

private theorem z590 : f 8442 = 1 := by
  rewrite [nextStep 8442 (by decide) 0 0 (z556 f h0 nextStep) (z589 f h0 nextStep)]
  exact tm_1_0_0 (f 8441) (z587 f h0 nextStep)

private theorem z591 : f 25323 = 1 ∨ f 25323 = 2 := by
  rewrite [nextStep 25323 (by decide) 3 0 rfl (z587 f h0 nextStep)]
  exact tm_15_3_0 (f 25322) True.intro

private theorem z592 : f 25324 = 0 := by
  rewrite [nextStep 25324 (by decide) 2 3 (z553 f h0 nextStep) rfl]
  exact tm_6_2_3 (f 25323) (z591 f h0 nextStep)

private theorem z593 : f 25325 = 1 := by
  rewrite [nextStep 25325 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 25324) (z592 f h0 nextStep)

private theorem z594 : f 25326 = 0 := by
  rewrite [nextStep 25326 (by decide) 1 1 (z557 f h0 nextStep) (z590 f h0 nextStep)]
  exact tm_2_1_1 (f 25325) (z593 f h0 nextStep)

private theorem z595 : f 75978 = 1 ∨ f 75978 = 2 := by
  rewrite [nextStep 75978 (by decide) 0 0 (z561 f h0 nextStep) (z594 f h0 nextStep)]
  exact tm_15_0_0 (f 75977) True.intro

private theorem z596 : f 75979 = 0 := by
  rewrite [nextStep 75979 (by decide) 3 3 rfl rfl]
  exact tm_6_3_3 (f 75978) (z595 f h0 nextStep)

private theorem z597 : f 75980 = 2 := by
  rewrite [nextStep 75980 (by decide) 1 3 (z562 f h0 nextStep) rfl]
  exact tm_1_1_3 (f 75979) (z596 f h0 nextStep)

private theorem z598 : f 227940 = 1 ∨ f 227940 = 3 := by
  rewrite [nextStep 227940 (by decide) 0 2 (z566 f h0 nextStep) (z597 f h0 nextStep)]
  exact tm_15_0_2 (f 227939) True.intro

private theorem z599 : f 227941 = 0 := by
  rewrite [nextStep 227941 (by decide) 3 3 rfl rfl]
  exact tm_10_3_3 (f 227940) (z598 f h0 nextStep)

private theorem z600 : f 227942 = 2 := by
  rewrite [nextStep 227942 (by decide) 1 3 (z567 f h0 nextStep) rfl]
  exact tm_1_1_3 (f 227941) (z599 f h0 nextStep)

private theorem z601 : f 341914 = 1 := by
  rewrite [nextStep 341914 (by decide) 0 3 (z526 f h0 nextStep) rfl]
  exact tm_1_0_3 (f 341913) (z571 f h0 nextStep)

private theorem z602 : f 25327 = 1 := by
  rewrite [nextStep 25327 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 25326) (z594 f h0 nextStep)

private theorem z603 : f 75981 = 0 := by
  rewrite [nextStep 75981 (by decide) 3 1 rfl (z602 f h0 nextStep)]
  exact tm_4_3_1 (f 75980) (z597 f h0 nextStep)

private theorem z604 : f 227943 = 1 := by
  rewrite [nextStep 227943 (by decide) 3 0 rfl (z603 f h0 nextStep)]
  exact tm_4_3_0 (f 227942) (z600 f h0 nextStep)

private theorem z605 : f 683826 = 1 ∨ f 683826 = 3 := by
  rewrite [nextStep 683826 (by decide) 0 2 (z571 f h0 nextStep) (z600 f h0 nextStep)]
  exact tm_15_0_2 (f 683825) True.intro

private theorem z606 : f 683827 = 0 := by
  rewrite [nextStep 683827 (by decide) 3 3 rfl rfl]
  exact tm_10_3_3 (f 683826) (z605 f h0 nextStep)

private theorem z607 : f 683828 = 2 := by
  rewrite [nextStep 683828 (by decide) 1 3 (z601 f h0 nextStep) rfl]
  exact tm_1_1_3 (f 683827) (z606 f h0 nextStep)

private theorem z608 : f 683829 = 0 := by
  rewrite [nextStep 683829 (by decide) 3 1 rfl (z604 f h0 nextStep)]
  exact tm_4_3_1 (f 683828) (z607 f h0 nextStep)

private theorem z609 : f 512868 = 1 ∨ f 512868 = 3 := by
  rewrite [nextStep 512868 (by decide) 0 2 (z468 f h0 nextStep) (z525 f h0 nextStep)]
  exact tm_15_0_2 (f 512867) True.intro

private theorem z610 : f 512869 = 0 := by
  rewrite [nextStep 512869 (by decide) 3 3 rfl rfl]
  exact tm_10_3_3 (f 512868) (z609 f h0 nextStep)

private theorem z611 : f 512870 = 2 := by
  rewrite [nextStep 512870 (by decide) 1 3 (z469 f h0 nextStep) rfl]
  exact tm_1_1_3 (f 512869) (z610 f h0 nextStep)

private theorem z612 : f 512871 = 1 := by
  rewrite [nextStep 512871 (by decide) 3 0 rfl (z526 f h0 nextStep)]
  exact tm_4_3_0 (f 512870) (z611 f h0 nextStep)

private theorem z613 : f 1025739 = 1 ∨ f 1025739 = 2 := by
  rewrite [nextStep 1025739 (by decide) 3 0 rfl (z571 f h0 nextStep)]
  exact tm_15_3_0 (f 1025738) True.intro

private theorem z614 : f 1025740 = 0 := by
  rewrite [nextStep 1025740 (by decide) 2 3 (z611 f h0 nextStep) rfl]
  exact tm_6_2_3 (f 1025739) (z613 f h0 nextStep)

private theorem z615 : f 1025741 = 1 := by
  rewrite [nextStep 1025741 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 1025740) (z614 f h0 nextStep)

private theorem z616 : f 1025742 = 0 := by
  rewrite [nextStep 1025742 (by decide) 1 1 (z612 f h0 nextStep) (z601 f h0 nextStep)]
  exact tm_2_1_1 (f 1025741) (z615 f h0 nextStep)

private theorem z617 : f 1025743 = 1 := by
  rewrite [nextStep 1025743 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 1025742) (z616 f h0 nextStep)

private theorem z618 : f 1025744 = 2 := by
  rewrite [nextStep 1025744 (by decide) 0 3 (z528 f h0 nextStep) rfl]
  exact tm_2_0_3 (f 1025743) (z617 f h0 nextStep)

private theorem z619 : f 1025745 = 1 := by
  rewrite [nextStep 1025745 (by decide) 3 0 rfl (z533 f h0 nextStep)]
  exact tm_4_3_0 (f 1025744) (z618 f h0 nextStep)

private theorem z620 : f 683830 = 1 := by
  rewrite [nextStep 683830 (by decide) 0 3 (z533 f h0 nextStep) rfl]
  exact tm_1_0_3 (f 683829) (z608 f h0 nextStep)

private theorem z621 : f 683831 = 0 := by
  rewrite [nextStep 683831 (by decide) 3 3 rfl rfl]
  exact tm_2_3_3 (f 683830) (z620 f h0 nextStep)

private theorem z622 : f 2051487 = 1 ∨ f 2051487 = 2 := by
  rewrite [nextStep 2051487 (by decide) 3 0 rfl (z608 f h0 nextStep)]
  exact tm_15_3_0 (f 2051486) True.intro

private theorem z623 : f 2051488 = 0 := by
  rewrite [nextStep 2051488 (by decide) 2 3 (z618 f h0 nextStep) rfl]
  exact tm_6_2_3 (f 2051487) (z622 f h0 nextStep)

private theorem z624 : f 2051489 = 1 := by
  rewrite [nextStep 2051489 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 2051488) (z623 f h0 nextStep)

private theorem z625 : f 2051490 = 0 := by
  rewrite [nextStep 2051490 (by decide) 1 1 (z619 f h0 nextStep) (z620 f h0 nextStep)]
  exact tm_2_1_1 (f 2051489) (z624 f h0 nextStep)

private theorem z626 : f 2051491 = 1 := by
  rewrite [nextStep 2051491 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 2051490) (z625 f h0 nextStep)

private theorem z627 : f 2051492 = 2 := by
  rewrite [nextStep 2051492 (by decide) 0 3 (z535 f h0 nextStep) rfl]
  exact tm_2_0_3 (f 2051491) (z626 f h0 nextStep)

private theorem z628 : f 2051493 = 1 := by
  rewrite [nextStep 2051493 (by decide) 3 0 rfl (z621 f h0 nextStep)]
  exact tm_4_3_0 (f 2051492) (z627 f h0 nextStep)

private theorem z629 : f 384655 = 0 := by
  rewrite [nextStep 384655 (by decide) 3 3 rfl rfl]
  exact tm_2_3_3 (f 384654) (z364 f h0 nextStep)

private theorem z630 : f 769310 = 1 := by
  rewrite [nextStep 769310 (by decide) 0 3 (z629 f h0 nextStep) rfl]
  exact tm_1_0_3 (f 769309) (z474 f h0 nextStep)

private theorem z631 : f 1538620 = 2 := by
  rewrite [nextStep 1538620 (by decide) 1 3 (z630 f h0 nextStep) rfl]
  exact tm_1_1_3 (f 1538619) (z531 f h0 nextStep)

private theorem z632 : f 3077240 = 1 := by
  rewrite [nextStep 3077240 (by decide) 2 3 (z631 f h0 nextStep) rfl]
  exact tm_1_2_3 (f 3077239) (z537 f h0 nextStep)

private theorem z633 : f 6154478 = 1 ∨ f 6154478 = 2 := by
  rewrite [nextStep 6154478 (by decide) 0 3 (z537 f h0 nextStep) rfl]
  exact tm_15_0_3 (f 6154477) True.intro

private theorem z634 : f 6154479 = 0 := by
  rewrite [nextStep 6154479 (by decide) 3 1 rfl (z628 f h0 nextStep)]
  exact tm_6_3_1 (f 6154478) (z633 f h0 nextStep)

private theorem z635 : f 6154480 = 2 := by
  rewrite [nextStep 6154480 (by decide) 1 3 (z632 f h0 nextStep) rfl]
  exact tm_1_1_3 (f 6154479) (z634 f h0 nextStep)

private theorem z636 : f 6154481 = 0 := by
  rewrite [nextStep 6154481 (by decide) 3 3 rfl rfl]
  exact tm_4_3_3 (f 6154480) (z635 f h0 nextStep)

private theorem z637 : f 12308962 = 1 ∨ f 12308962 = 2 := by
  rewrite [nextStep 12308962 (by decide) 0 3 (z636 f h0 nextStep) rfl]
  exact tm_15_0_3 (f 12308961) True.intro

private theorem z638 : f 12308963 = 0 := by
  rewrite [nextStep 12308963 (by decide) 3 3 rfl rfl]
  exact tm_6_3_3 (f 12308962) (z637 f h0 nextStep)

private theorem z639 : f 1025747 = 1 := by
  rewrite [nextStep 1025747 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 1025746) (z535 f h0 nextStep)

private theorem z640 : f 3077241 = 0 := by
  rewrite [nextStep 3077241 (by decide) 3 1 rfl (z639 f h0 nextStep)]
  exact tm_2_3_1 (f 3077240) (z632 f h0 nextStep)

private theorem z641 : f 2051494 = 0 := by
  rewrite [nextStep 2051494 (by decide) 1 3 (z639 f h0 nextStep) rfl]
  exact tm_2_1_3 (f 2051493) (z628 f h0 nextStep)

private theorem z642 : f 6154482 = 1 := by
  rewrite [nextStep 6154482 (by decide) 0 0 (z640 f h0 nextStep) (z641 f h0 nextStep)]
  exact tm_1_0_0 (f 6154481) (z636 f h0 nextStep)

private theorem z643 : f 934 = 1 ∨ f 934 = 2 := by
  rewrite [nextStep 934 (by decide) 0 3 (z543 f h0 nextStep) rfl]
  exact tm_15_0_3 (f 933) True.intro

private theorem z644 : f 935 = 0 := by
  rewrite [nextStep 935 (by decide) 3 3 rfl rfl]
  exact tm_6_3_3 (f 934) (z643 f h0 nextStep)

private theorem z645 : f 936 = 1 := by
  rewrite [nextStep 936 (by decide) 2 0 (z544 f h0 nextStep) (z578 f h0 nextStep)]
  exact tm_1_2_0 (f 935) (z644 f h0 nextStep)

private theorem z646 : f 33 = 1 := by
  rewrite [nextStep 33 (by decide) 3 0 rfl (z12 f h0 nextStep)]
  exact tm_4_3_0 (f 32) (z200 f h0 nextStep)

private theorem z647 : f 66 = 3 := by
  rewrite [nextStep 66 (by decide) 1 2 (z646 f h0 nextStep) (z32 f h0 nextStep)]
  exact tm_1_1_2 (f 65) (z230 f h0 nextStep)

private theorem z648 : f 67 = 0 := by
  rewrite [nextStep 67 (by decide) 3 3 rfl rfl]
  exact tm_8_3_3 (f 66) (z647 f h0 nextStep)

private theorem z649 : f 68 = 1 := by
  rewrite [nextStep 68 (by decide) 0 3 (z104 f h0 nextStep) rfl]
  exact tm_1_0_3 (f 67) (z648 f h0 nextStep)

private theorem z650 : f 69 = 2 := by
  rewrite [nextStep 69 (by decide) 3 0 rfl (z37 f h0 nextStep)]
  exact tm_2_3_0 (f 68) (z649 f h0 nextStep)

private theorem z651 : f 206 = 1 ∨ f 206 = 2 := by
  rewrite [nextStep 206 (by decide) 0 3 (z573 f h0 nextStep) rfl]
  exact tm_15_0_3 (f 205) True.intro

private theorem z652 : f 207 = 0 := by
  rewrite [nextStep 207 (by decide) 3 2 rfl (z650 f h0 nextStep)]
  exact tm_6_3_2 (f 206) (z651 f h0 nextStep)

private theorem z653 : f 208 = 2 := by
  rewrite [nextStep 208 (by decide) 1 3 (z574 f h0 nextStep) rfl]
  exact tm_1_1_3 (f 207) (z652 f h0 nextStep)

private theorem z654 : f 621 = 1 ∨ f 621 = 2 := by
  rewrite [nextStep 621 (by decide) 3 0 rfl (z652 f h0 nextStep)]
  exact tm_15_3_0 (f 620) True.intro

private theorem z655 : f 622 = 0 := by
  rewrite [nextStep 622 (by decide) 1 3 (z577 f h0 nextStep) rfl]
  exact tm_6_1_3 (f 621) (z654 f h0 nextStep)

private theorem z656 : f 623 = 1 := by
  rewrite [nextStep 623 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 622) (z655 f h0 nextStep)

private theorem z657 : f 624 = 3 := by
  rewrite [nextStep 624 (by decide) 0 2 (z578 f h0 nextStep) (z653 f h0 nextStep)]
  exact tm_2_0_2 (f 623) (z656 f h0 nextStep)

private theorem z658 : f 625 = 0 := by
  rewrite [nextStep 625 (by decide) 3 3 rfl rfl]
  exact tm_8_3_3 (f 624) (z657 f h0 nextStep)

private theorem z659 : f 1870 = 1 ∨ f 1870 = 2 := by
  rewrite [nextStep 1870 (by decide) 0 3 (z644 f h0 nextStep) rfl]
  exact tm_15_0_3 (f 1869) True.intro

private theorem z660 : f 1871 = 0 := by
  rewrite [nextStep 1871 (by decide) 3 3 rfl rfl]
  exact tm_6_3_3 (f 1870) (z659 f h0 nextStep)

private theorem z661 : f 1872 = 2 := by
  rewrite [nextStep 1872 (by decide) 1 3 (z645 f h0 nextStep) (z657 f h0 nextStep)]
  exact tm_1_1_3 (f 1871) (z660 f h0 nextStep)

private theorem z662 : f 1873 = 0 := by
  rewrite [nextStep 1873 (by decide) 3 3 rfl rfl]
  exact tm_4_3_3 (f 1872) (z661 f h0 nextStep)

private theorem z663 : f 1874 = 1 := by
  rewrite [nextStep 1874 (by decide) 0 3 (z580 f h0 nextStep) rfl]
  exact tm_1_0_3 (f 1873) (z662 f h0 nextStep)

private theorem z664 : f 1875 = 2 := by
  rewrite [nextStep 1875 (by decide) 3 0 rfl (z658 f h0 nextStep)]
  exact tm_2_3_0 (f 1874) (z663 f h0 nextStep)

private theorem z665 : f 1876 = 0 := by
  rewrite [nextStep 1876 (by decide) 1 3 (z588 f h0 nextStep) rfl]
  exact tm_4_1_3 (f 1875) (z664 f h0 nextStep)

private theorem z666 : f 5624 = 1 ∨ f 5624 = 2 := by
  rewrite [nextStep 5624 (by decide) 0 3 (z582 f h0 nextStep) rfl]
  exact tm_15_0_3 (f 5623) True.intro

private theorem z667 : f 5625 = 0 := by
  rewrite [nextStep 5625 (by decide) 3 2 rfl (z664 f h0 nextStep)]
  exact tm_6_3_2 (f 5624) (z666 f h0 nextStep)

private theorem z668 : f 5626 = 2 := by
  rewrite [nextStep 5626 (by decide) 1 3 (z583 f h0 nextStep) rfl]
  exact tm_1_1_3 (f 5625) (z667 f h0 nextStep)

private theorem z669 : f 5627 = 0 := by
  rewrite [nextStep 5627 (by decide) 3 3 rfl rfl]
  exact tm_4_3_3 (f 5626) (z668 f h0 nextStep)

private theorem z670 : f 5628 = 1 := by
  rewrite [nextStep 5628 (by decide) 0 0 (z589 f h0 nextStep) (z665 f h0 nextStep)]
  exact tm_1_0_0 (f 5627) (z669 f h0 nextStep)

private theorem z671 : f 16882 = 1 ∨ f 16882 = 2 := by
  rewrite [nextStep 16882 (by decide) 0 3 (z587 f h0 nextStep) rfl]
  exact tm_15_0_3 (f 16881) True.intro

private theorem z672 : f 16883 = 0 := by
  rewrite [nextStep 16883 (by decide) 3 3 rfl rfl]
  exact tm_6_3_3 (f 16882) (z671 f h0 nextStep)

private theorem z673 : f 16884 = 2 := by
  rewrite [nextStep 16884 (by decide) 1 1 (z590 f h0 nextStep) (z670 f h0 nextStep)]
  exact tm_1_1_1 (f 16883) (z672 f h0 nextStep)

private theorem z674 : f 50652 = 1 ∨ f 50652 = 3 := by
  rewrite [nextStep 50652 (by decide) 0 2 (z594 f h0 nextStep) (z673 f h0 nextStep)]
  exact tm_15_0_2 (f 50651) True.intro

private theorem z675 : f 50653 = 0 := by
  rewrite [nextStep 50653 (by decide) 3 3 rfl rfl]
  exact tm_10_3_3 (f 50652) (z674 f h0 nextStep)

private theorem z676 : f 151959 = 1 ∨ f 151959 = 2 := by
  rewrite [nextStep 151959 (by decide) 3 0 rfl (z675 f h0 nextStep)]
  exact tm_15_3_0 (f 151958) True.intro

private theorem z677 : f 151960 = 0 := by
  rewrite [nextStep 151960 (by decide) 2 3 (z597 f h0 nextStep) rfl]
  exact tm_6_2_3 (f 151959) (z676 f h0 nextStep)

private theorem z678 : f 151961 = 1 := by
  rewrite [nextStep 151961 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 151960) (z677 f h0 nextStep)

private theorem z679 : f 50654 = 2 := by
  rewrite [nextStep 50654 (by decide) 1 3 (z602 f h0 nextStep) rfl]
  exact tm_1_1_3 (f 50653) (z675 f h0 nextStep)

private theorem z680 : f 151962 = 3 := by
  rewrite [nextStep 151962 (by decide) 0 2 (z603 f h0 nextStep) (z679 f h0 nextStep)]
  exact tm_2_0_2 (f 151961) (z678 f h0 nextStep)

private theorem z681 : f 455882 = 1 ∨ f 455882 = 2 := by
  rewrite [nextStep 455882 (by decide) 0 3 (z599 f h0 nextStep) rfl]
  exact tm_15_0_3 (f 455881) True.intro

private theorem z682 : f 455883 = 0 := by
  rewrite [nextStep 455883 (by decide) 3 1 rfl (z678 f h0 nextStep)]
  exact tm_6_3_1 (f 455882) (z681 f h0 nextStep)

private theorem z683 : f 455884 = 1 := by
  rewrite [nextStep 455884 (by decide) 2 3 (z600 f h0 nextStep) rfl]
  exact tm_1_2_3 (f 455883) (z682 f h0 nextStep)

private theorem z684 : f 455885 = 0 := by
  rewrite [nextStep 455885 (by decide) 3 3 rfl rfl]
  exact tm_2_3_3 (f 455884) (z683 f h0 nextStep)

private theorem z685 : f 455886 = 2 := by
  rewrite [nextStep 455886 (by decide) 1 3 (z604 f h0 nextStep) (z680 f h0 nextStep)]
  exact tm_1_1_3 (f 455885) (z684 f h0 nextStep)

private theorem z686 : f 1367658 = 1 ∨ f 1367658 = 3 := by
  rewrite [nextStep 1367658 (by decide) 0 2 (z608 f h0 nextStep) (z685 f h0 nextStep)]
  exact tm_15_0_2 (f 1367657) True.intro

private theorem z687 : f 1367659 = 0 := by
  rewrite [nextStep 1367659 (by decide) 3 3 rfl rfl]
  exact tm_10_3_3 (f 1367658) (z686 f h0 nextStep)

private theorem z688 : f 1367660 = 2 := by
  rewrite [nextStep 1367660 (by decide) 1 3 (z620 f h0 nextStep) rfl]
  exact tm_1_1_3 (f 1367659) (z687 f h0 nextStep)

private theorem z689 : f 455887 = 0 := by
  rewrite [nextStep 455887 (by decide) 3 3 rfl rfl]
  exact tm_4_3_3 (f 455886) (z685 f h0 nextStep)

private theorem z690 : f 1367661 = 1 := by
  rewrite [nextStep 1367661 (by decide) 3 0 rfl (z689 f h0 nextStep)]
  exact tm_4_3_0 (f 1367660) (z688 f h0 nextStep)

private theorem z691 : f 1367662 = 2 := by
  rewrite [nextStep 1367662 (by decide) 0 3 (z621 f h0 nextStep) rfl]
  exact tm_2_0_3 (f 1367661) (z690 f h0 nextStep)

private theorem z692 : f 4102980 = 1 ∨ f 4102980 = 3 := by
  rewrite [nextStep 4102980 (by decide) 0 2 (z625 f h0 nextStep) (z688 f h0 nextStep)]
  exact tm_15_0_2 (f 4102979) True.intro

private theorem z693 : f 4102981 = 0 := by
  rewrite [nextStep 4102981 (by decide) 3 3 rfl rfl]
  exact tm_10_3_3 (f 4102980) (z692 f h0 nextStep)

private theorem z694 : f 4102982 = 2 := by
  rewrite [nextStep 4102982 (by decide) 1 3 (z626 f h0 nextStep) rfl]
  exact tm_1_1_3 (f 4102981) (z693 f h0 nextStep)

private theorem z695 : f 4102983 = 0 := by
  rewrite [nextStep 4102983 (by decide) 3 1 rfl (z690 f h0 nextStep)]
  exact tm_4_3_1 (f 4102982) (z694 f h0 nextStep)

private theorem z696 : f 4102984 = 1 := by
  rewrite [nextStep 4102984 (by decide) 2 3 (z627 f h0 nextStep) rfl]
  exact tm_1_2_3 (f 4102983) (z695 f h0 nextStep)

private theorem z697 : f 4102985 = 0 := by
  rewrite [nextStep 4102985 (by decide) 3 3 rfl rfl]
  exact tm_2_3_3 (f 4102984) (z696 f h0 nextStep)

private theorem z698 : f 4102986 = 3 := by
  rewrite [nextStep 4102986 (by decide) 1 2 (z628 f h0 nextStep) (z691 f h0 nextStep)]
  exact tm_1_1_2 (f 4102985) (z697 f h0 nextStep)

private theorem z699 : f 4102987 = 0 := by
  rewrite [nextStep 4102987 (by decide) 3 3 rfl rfl]
  exact tm_8_3_3 (f 4102986) (z698 f h0 nextStep)

private theorem z700 : f 4102988 = 1 := by
  rewrite [nextStep 4102988 (by decide) 0 3 (z641 f h0 nextStep) rfl]
  exact tm_1_0_3 (f 4102987) (z699 f h0 nextStep)

private theorem z701 : f 12308964 = 2 := by
  rewrite [nextStep 12308964 (by decide) 1 1 (z642 f h0 nextStep) (z700 f h0 nextStep)]
  exact tm_1_1_1 (f 12308963) (z638 f h0 nextStep)

private theorem z702 : f 33766 = 1 ∨ f 33766 = 2 := by
  rewrite [nextStep 33766 (by decide) 0 3 (z672 f h0 nextStep) rfl]
  exact tm_15_0_3 (f 33765) True.intro

private theorem z703 : f 33767 = 0 := by
  rewrite [nextStep 33767 (by decide) 3 3 rfl rfl]
  exact tm_6_3_3 (f 33766) (z702 f h0 nextStep)

private theorem z704 : f 50649 = 1 ∨ f 50649 = 2 := by
  rewrite [nextStep 50649 (by decide) 3 0 rfl (z672 f h0 nextStep)]
  exact tm_15_3_0 (f 50648) True.intro

private theorem z705 : f 50650 = 0 := by
  rewrite [nextStep 50650 (by decide) 1 3 (z593 f h0 nextStep) rfl]
  exact tm_6_1_3 (f 50649) (z704 f h0 nextStep)

private theorem z706 : f 50651 = 1 := by
  rewrite [nextStep 50651 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 50650) (z705 f h0 nextStep)

private theorem z707 : f 50652 = 3 := by
  rewrite [nextStep 50652 (by decide) 0 2 (z594 f h0 nextStep) (z673 f h0 nextStep)]
  exact tm_2_0_2 (f 50651) (z706 f h0 nextStep)

private theorem z708 : f 134 = 1 ∨ f 134 = 2 := by
  rewrite [nextStep 134 (by decide) 0 3 (z648 f h0 nextStep) rfl]
  exact tm_15_0_3 (f 133) True.intro

private theorem z709 : f 135 = 0 := by
  rewrite [nextStep 135 (by decide) 3 1 rfl (z36 f h0 nextStep)]
  exact tm_6_3_1 (f 134) (z708 f h0 nextStep)

private theorem z710 : f 136 = 2 := by
  rewrite [nextStep 136 (by decide) 1 3 (z649 f h0 nextStep) rfl]
  exact tm_1_1_3 (f 135) (z709 f h0 nextStep)

private theorem z711 : f 137 = 0 := by
  rewrite [nextStep 137 (by decide) 3 3 rfl rfl]
  exact tm_4_3_3 (f 136) (z710 f h0 nextStep)

private theorem z712 : f 138 = 1 := by
  rewrite [nextStep 138 (by decide) 2 2 (z650 f h0 nextStep) (z38 f h0 nextStep)]
  exact tm_1_2_2 (f 137) (z711 f h0 nextStep)

private theorem z713 : f 414 = 2 ∨ f 414 = 3 := by
  rewrite [nextStep 414 (by decide) 0 1 (z652 f h0 nextStep) (z712 f h0 nextStep)]
  exact tm_15_0_1 (f 413) True.intro

private theorem z714 : f 415 = 0 := by
  rewrite [nextStep 415 (by decide) 3 3 rfl rfl]
  exact tm_12_3_3 (f 414) (z713 f h0 nextStep)

private theorem z715 : f 416 = 1 := by
  rewrite [nextStep 416 (by decide) 2 3 (z653 f h0 nextStep) rfl]
  exact tm_1_2_3 (f 415) (z714 f h0 nextStep)

private theorem z716 : f 1245 = 1 ∨ f 1245 = 2 := by
  rewrite [nextStep 1245 (by decide) 3 0 rfl (z714 f h0 nextStep)]
  exact tm_15_3_0 (f 1244) True.intro

private theorem z717 : f 1246 = 0 := by
  rewrite [nextStep 1246 (by decide) 1 3 (z656 f h0 nextStep) rfl]
  exact tm_6_1_3 (f 1245) (z716 f h0 nextStep)

private theorem z718 : f 1247 = 1 := by
  rewrite [nextStep 1247 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 1246) (z717 f h0 nextStep)

private theorem z719 : f 1248 = 0 := by
  rewrite [nextStep 1248 (by decide) 3 1 (z657 f h0 nextStep) (z715 f h0 nextStep)]
  exact tm_2_3_1 (f 1247) (z718 f h0 nextStep)

private theorem z720 : f 1249 = 1 := by
  rewrite [nextStep 1249 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 1248) (z719 f h0 nextStep)

private theorem z721 : f 1250 = 2 := by
  rewrite [nextStep 1250 (by decide) 0 3 (z658 f h0 nextStep) rfl]
  exact tm_2_0_3 (f 1249) (z720 f h0 nextStep)

private theorem z722 : f 3746 = 1 ∨ f 3746 = 2 := by
  rewrite [nextStep 3746 (by decide) 0 3 (z662 f h0 nextStep) rfl]
  exact tm_15_0_3 (f 3745) True.intro

private theorem z723 : f 3747 = 0 := by
  rewrite [nextStep 3747 (by decide) 3 1 rfl (z720 f h0 nextStep)]
  exact tm_6_3_1 (f 3746) (z722 f h0 nextStep)

private theorem z724 : f 3748 = 2 := by
  rewrite [nextStep 3748 (by decide) 1 3 (z663 f h0 nextStep) rfl]
  exact tm_1_1_3 (f 3747) (z723 f h0 nextStep)

private theorem z725 : f 3749 = 0 := by
  rewrite [nextStep 3749 (by decide) 3 3 rfl rfl]
  exact tm_4_3_3 (f 3748) (z724 f h0 nextStep)

private theorem z726 : f 3750 = 1 := by
  rewrite [nextStep 3750 (by decide) 2 2 (z664 f h0 nextStep) (z721 f h0 nextStep)]
  exact tm_1_2_2 (f 3749) (z725 f h0 nextStep)

private theorem z727 : f 3751 = 0 := by
  rewrite [nextStep 3751 (by decide) 3 3 rfl rfl]
  exact tm_2_3_3 (f 3750) (z726 f h0 nextStep)

private theorem z728 : f 3752 = 1 := by
  rewrite [nextStep 3752 (by decide) 0 3 (z665 f h0 nextStep) rfl]
  exact tm_1_0_3 (f 3751) (z727 f h0 nextStep)

private theorem z729 : f 11254 = 1 ∨ f 11254 = 2 := by
  rewrite [nextStep 11254 (by decide) 0 3 (z669 f h0 nextStep) rfl]
  exact tm_15_0_3 (f 11253) True.intro

private theorem z730 : f 11255 = 0 := by
  rewrite [nextStep 11255 (by decide) 3 3 rfl rfl]
  exact tm_6_3_3 (f 11254) (z729 f h0 nextStep)

private theorem z731 : f 11256 = 2 := by
  rewrite [nextStep 11256 (by decide) 1 1 (z670 f h0 nextStep) (z728 f h0 nextStep)]
  exact tm_1_1_1 (f 11255) (z730 f h0 nextStep)

private theorem z732 : f 33768 = 1 := by
  rewrite [nextStep 33768 (by decide) 2 2 (z673 f h0 nextStep) (z731 f h0 nextStep)]
  exact tm_1_2_2 (f 33767) (z703 f h0 nextStep)

private theorem z733 : f 33769 = 0 := by
  rewrite [nextStep 33769 (by decide) 3 3 rfl rfl]
  exact tm_2_3_3 (f 33768) (z732 f h0 nextStep)

private theorem z734 : f 101301 = 1 ∨ f 101301 = 2 := by
  rewrite [nextStep 101301 (by decide) 3 0 rfl (z703 f h0 nextStep)]
  exact tm_15_3_0 (f 101300) True.intro

private theorem z735 : f 101302 = 0 := by
  rewrite [nextStep 101302 (by decide) 1 3 (z706 f h0 nextStep) rfl]
  exact tm_6_1_3 (f 101301) (z734 f h0 nextStep)

private theorem z736 : f 101303 = 1 := by
  rewrite [nextStep 101303 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 101302) (z735 f h0 nextStep)

private theorem z737 : f 101304 = 0 := by
  rewrite [nextStep 101304 (by decide) 3 1 (z707 f h0 nextStep) (z732 f h0 nextStep)]
  exact tm_2_3_1 (f 101303) (z736 f h0 nextStep)

private theorem z738 : f 101305 = 1 := by
  rewrite [nextStep 101305 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 101304) (z737 f h0 nextStep)

private theorem z739 : f 101306 = 2 := by
  rewrite [nextStep 101306 (by decide) 0 3 (z675 f h0 nextStep) rfl]
  exact tm_2_0_3 (f 101305) (z738 f h0 nextStep)

private theorem z740 : f 101307 = 1 := by
  rewrite [nextStep 101307 (by decide) 3 0 rfl (z733 f h0 nextStep)]
  exact tm_4_3_0 (f 101306) (z739 f h0 nextStep)

private theorem z741 : f 101308 = 0 := by
  rewrite [nextStep 101308 (by decide) 2 3 (z679 f h0 nextStep) rfl]
  exact tm_2_2_3 (f 101307) (z740 f h0 nextStep)

private theorem z742 : f 303920 = 1 ∨ f 303920 = 2 := by
  rewrite [nextStep 303920 (by decide) 0 3 (z677 f h0 nextStep) rfl]
  exact tm_15_0_3 (f 303919) True.intro

private theorem z743 : f 303921 = 0 := by
  rewrite [nextStep 303921 (by decide) 3 1 rfl (z740 f h0 nextStep)]
  exact tm_6_3_1 (f 303920) (z742 f h0 nextStep)

private theorem z744 : f 303922 = 2 := by
  rewrite [nextStep 303922 (by decide) 1 3 (z678 f h0 nextStep) rfl]
  exact tm_1_1_3 (f 303921) (z743 f h0 nextStep)

private theorem z745 : f 303923 = 0 := by
  rewrite [nextStep 303923 (by decide) 3 3 rfl rfl]
  exact tm_4_3_3 (f 303922) (z744 f h0 nextStep)

private theorem z746 : f 303924 = 1 := by
  rewrite [nextStep 303924 (by decide) 3 0 (z680 f h0 nextStep) (z741 f h0 nextStep)]
  exact tm_1_3_0 (f 303923) (z745 f h0 nextStep)

private theorem z747 : f 911770 = 1 ∨ f 911770 = 2 := by
  rewrite [nextStep 911770 (by decide) 0 3 (z684 f h0 nextStep) rfl]
  exact tm_15_0_3 (f 911769) True.intro

private theorem z748 : f 911771 = 0 := by
  rewrite [nextStep 911771 (by decide) 3 3 rfl rfl]
  exact tm_6_3_3 (f 911770) (z747 f h0 nextStep)

private theorem z749 : f 911772 = 3 := by
  rewrite [nextStep 911772 (by decide) 2 1 (z685 f h0 nextStep) (z746 f h0 nextStep)]
  exact tm_1_2_1 (f 911771) (z748 f h0 nextStep)

private theorem z750 : f 911773 = 0 := by
  rewrite [nextStep 911773 (by decide) 3 3 rfl rfl]
  exact tm_8_3_3 (f 911772) (z749 f h0 nextStep)

private theorem z751 : f 911774 = 1 := by
  rewrite [nextStep 911774 (by decide) 0 3 (z689 f h0 nextStep) rfl]
  exact tm_1_0_3 (f 911773) (z750 f h0 nextStep)

private theorem z752 : f 303925 = 0 := by
  rewrite [nextStep 303925 (by decide) 3 3 rfl rfl]
  exact tm_2_3_3 (f 303924) (z746 f h0 nextStep)

private theorem z753 : f 911775 = 2 := by
  rewrite [nextStep 911775 (by decide) 3 0 rfl (z752 f h0 nextStep)]
  exact tm_2_3_0 (f 911774) (z751 f h0 nextStep)

private theorem z754 : f 2735319 = 1 ∨ f 2735319 = 2 := by
  rewrite [nextStep 2735319 (by decide) 3 0 rfl (z750 f h0 nextStep)]
  exact tm_15_3_0 (f 2735318) True.intro

private theorem z755 : f 2735320 = 0 := by
  rewrite [nextStep 2735320 (by decide) 2 3 (z688 f h0 nextStep) rfl]
  exact tm_6_2_3 (f 2735319) (z754 f h0 nextStep)

private theorem z756 : f 2735321 = 1 := by
  rewrite [nextStep 2735321 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 2735320) (z755 f h0 nextStep)

private theorem z757 : f 2735322 = 0 := by
  rewrite [nextStep 2735322 (by decide) 1 1 (z690 f h0 nextStep) (z751 f h0 nextStep)]
  exact tm_2_1_1 (f 2735321) (z756 f h0 nextStep)

private theorem z758 : f 2735323 = 1 := by
  rewrite [nextStep 2735323 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 2735322) (z757 f h0 nextStep)

private theorem z759 : f 2735324 = 0 := by
  rewrite [nextStep 2735324 (by decide) 2 3 (z691 f h0 nextStep) rfl]
  exact tm_2_2_3 (f 2735323) (z758 f h0 nextStep)

private theorem z760 : f 2735325 = 1 := by
  rewrite [nextStep 2735325 (by decide) 3 2 rfl (z753 f h0 nextStep)]
  exact tm_1_3_2 (f 2735324) (z759 f h0 nextStep)

private theorem z761 : f 8205974 = 1 ∨ f 8205974 = 2 := by
  rewrite [nextStep 8205974 (by decide) 0 3 (z699 f h0 nextStep) rfl]
  exact tm_15_0_3 (f 8205973) True.intro

private theorem z762 : f 8205975 = 0 := by
  rewrite [nextStep 8205975 (by decide) 3 1 rfl (z760 f h0 nextStep)]
  exact tm_6_3_1 (f 8205974) (z761 f h0 nextStep)

private theorem z763 : f 8205976 = 2 := by
  rewrite [nextStep 8205976 (by decide) 1 3 (z700 f h0 nextStep) rfl]
  exact tm_1_1_3 (f 8205975) (z762 f h0 nextStep)

private theorem z764 : f 24617926 = 1 ∨ f 24617926 = 2 := by
  rewrite [nextStep 24617926 (by decide) 0 3 (z638 f h0 nextStep) rfl]
  exact tm_15_0_3 (f 24617925) True.intro

private theorem z765 : f 24617927 = 0 := by
  rewrite [nextStep 24617927 (by decide) 3 3 rfl rfl]
  exact tm_6_3_3 (f 24617926) (z764 f h0 nextStep)

private theorem z766 : f 24617928 = 1 := by
  rewrite [nextStep 24617928 (by decide) 2 2 (z701 f h0 nextStep) (z763 f h0 nextStep)]
  exact tm_1_2_2 (f 24617927) (z765 f h0 nextStep)

private theorem z767 : f 24617929 = 0 := by
  rewrite [nextStep 24617929 (by decide) 3 3 rfl rfl]
  exact tm_2_3_3 (f 24617928) (z766 f h0 nextStep)

private theorem z768 : f 274 = 1 ∨ f 274 = 2 := by
  rewrite [nextStep 274 (by decide) 0 3 (z711 f h0 nextStep) rfl]
  exact tm_15_0_3 (f 273) True.intro

private theorem z769 : f 275 = 0 := by
  rewrite [nextStep 275 (by decide) 3 3 rfl rfl]
  exact tm_6_3_3 (f 274) (z768 f h0 nextStep)

private theorem z770 : f 276 = 2 := by
  rewrite [nextStep 276 (by decide) 1 1 (z712 f h0 nextStep) (z41 f h0 nextStep)]
  exact tm_1_1_1 (f 275) (z769 f h0 nextStep)

private theorem z771 : f 277 = 0 := by
  rewrite [nextStep 277 (by decide) 3 3 rfl rfl]
  exact tm_4_3_3 (f 276) (z770 f h0 nextStep)

private theorem z772 : f 831 = 1 ∨ f 831 = 2 := by
  rewrite [nextStep 831 (by decide) 3 0 rfl (z771 f h0 nextStep)]
  exact tm_15_3_0 (f 830) True.intro

private theorem z773 : f 832 = 0 := by
  rewrite [nextStep 832 (by decide) 1 3 (z715 f h0 nextStep) rfl]
  exact tm_6_1_3 (f 831) (z772 f h0 nextStep)

private theorem z774 : f 833 = 1 := by
  rewrite [nextStep 833 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 832) (z773 f h0 nextStep)

private theorem z775 : f 2496 = 1 ∨ f 2496 = 2 := by
  rewrite [nextStep 2496 (by decide) 0 0 (z719 f h0 nextStep) (z773 f h0 nextStep)]
  exact tm_15_0_0 (f 2495) True.intro

private theorem z776 : f 2497 = 0 := by
  rewrite [nextStep 2497 (by decide) 3 3 rfl rfl]
  exact tm_6_3_3 (f 2496) (z775 f h0 nextStep)

private theorem z777 : f 2498 = 2 := by
  rewrite [nextStep 2498 (by decide) 1 3 (z720 f h0 nextStep) rfl]
  exact tm_1_1_3 (f 2497) (z776 f h0 nextStep)

private theorem z778 : f 2499 = 0 := by
  rewrite [nextStep 2499 (by decide) 3 1 rfl (z774 f h0 nextStep)]
  exact tm_4_3_1 (f 2498) (z777 f h0 nextStep)

private theorem z779 : f 2500 = 1 := by
  rewrite [nextStep 2500 (by decide) 2 3 (z721 f h0 nextStep) rfl]
  exact tm_1_2_3 (f 2499) (z778 f h0 nextStep)

private theorem z780 : f 2501 = 0 := by
  rewrite [nextStep 2501 (by decide) 3 3 rfl rfl]
  exact tm_2_3_3 (f 2500) (z779 f h0 nextStep)

private theorem z781 : f 7503 = 1 ∨ f 7503 = 2 := by
  rewrite [nextStep 7503 (by decide) 3 0 rfl (z780 f h0 nextStep)]
  exact tm_15_3_0 (f 7502) True.intro

private theorem z782 : f 7504 = 0 := by
  rewrite [nextStep 7504 (by decide) 1 3 (z728 f h0 nextStep) rfl]
  exact tm_6_1_3 (f 7503) (z781 f h0 nextStep)

private theorem z783 : f 22510 = 1 ∨ f 22510 = 2 := by
  rewrite [nextStep 22510 (by decide) 0 3 (z730 f h0 nextStep) rfl]
  exact tm_15_0_3 (f 22509) True.intro

private theorem z784 : f 22511 = 0 := by
  rewrite [nextStep 22511 (by decide) 3 3 rfl rfl]
  exact tm_6_3_3 (f 22510) (z783 f h0 nextStep)

private theorem z785 : f 22512 = 1 := by
  rewrite [nextStep 22512 (by decide) 2 0 (z731 f h0 nextStep) (z782 f h0 nextStep)]
  exact tm_1_2_0 (f 22511) (z784 f h0 nextStep)

private theorem z786 : f 67534 = 1 ∨ f 67534 = 2 := by
  rewrite [nextStep 67534 (by decide) 0 3 (z703 f h0 nextStep) rfl]
  exact tm_15_0_3 (f 67533) True.intro

private theorem z787 : f 67535 = 0 := by
  rewrite [nextStep 67535 (by decide) 3 3 rfl rfl]
  exact tm_6_3_3 (f 67534) (z786 f h0 nextStep)

private theorem z788 : f 67536 = 2 := by
  rewrite [nextStep 67536 (by decide) 1 1 (z732 f h0 nextStep) (z785 f h0 nextStep)]
  exact tm_1_1_1 (f 67535) (z787 f h0 nextStep)

private theorem z789 : f 67537 = 0 := by
  rewrite [nextStep 67537 (by decide) 3 3 rfl rfl]
  exact tm_4_3_3 (f 67536) (z788 f h0 nextStep)

private theorem z790 : f 67538 = 1 := by
  rewrite [nextStep 67538 (by decide) 0 3 (z733 f h0 nextStep) rfl]
  exact tm_1_0_3 (f 67537) (z789 f h0 nextStep)

private theorem z791 : f 202611 = 1 ∨ f 202611 = 2 := by
  rewrite [nextStep 202611 (by decide) 3 0 rfl (z789 f h0 nextStep)]
  exact tm_15_3_0 (f 202610) True.intro

private theorem z792 : f 202612 = 0 := by
  rewrite [nextStep 202612 (by decide) 2 3 (z739 f h0 nextStep) rfl]
  exact tm_6_2_3 (f 202611) (z791 f h0 nextStep)

private theorem z793 : f 202613 = 1 := by
  rewrite [nextStep 202613 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 202612) (z792 f h0 nextStep)

private theorem z794 : f 202614 = 0 := by
  rewrite [nextStep 202614 (by decide) 1 1 (z740 f h0 nextStep) (z790 f h0 nextStep)]
  exact tm_2_1_1 (f 202613) (z793 f h0 nextStep)

private theorem z795 : f 202615 = 1 := by
  rewrite [nextStep 202615 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 202614) (z794 f h0 nextStep)

private theorem z796 : f 202616 = 2 := by
  rewrite [nextStep 202616 (by decide) 0 3 (z741 f h0 nextStep) rfl]
  exact tm_2_0_3 (f 202615) (z795 f h0 nextStep)

private theorem z797 : f 607846 = 1 ∨ f 607846 = 2 := by
  rewrite [nextStep 607846 (by decide) 0 3 (z745 f h0 nextStep) rfl]
  exact tm_15_0_3 (f 607845) True.intro

private theorem z798 : f 607847 = 0 := by
  rewrite [nextStep 607847 (by decide) 3 3 rfl rfl]
  exact tm_6_3_3 (f 607846) (z797 f h0 nextStep)

private theorem z799 : f 607848 = 3 := by
  rewrite [nextStep 607848 (by decide) 1 2 (z746 f h0 nextStep) (z796 f h0 nextStep)]
  exact tm_1_1_2 (f 607847) (z798 f h0 nextStep)

private theorem z800 : f 607849 = 0 := by
  rewrite [nextStep 607849 (by decide) 3 3 rfl rfl]
  exact tm_8_3_3 (f 607848) (z799 f h0 nextStep)

private theorem z801 : f 607850 = 1 := by
  rewrite [nextStep 607850 (by decide) 0 3 (z752 f h0 nextStep) rfl]
  exact tm_1_0_3 (f 607849) (z800 f h0 nextStep)

private theorem z802 : f 1823547 = 1 ∨ f 1823547 = 2 := by
  rewrite [nextStep 1823547 (by decide) 3 0 rfl (z800 f h0 nextStep)]
  exact tm_15_3_0 (f 1823546) True.intro

private theorem z803 : f 1823548 = 0 := by
  rewrite [nextStep 1823548 (by decide) 1 3 (z751 f h0 nextStep) rfl]
  exact tm_6_1_3 (f 1823547) (z802 f h0 nextStep)

private theorem z804 : f 1823549 = 1 := by
  rewrite [nextStep 1823549 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 1823548) (z803 f h0 nextStep)

private theorem z805 : f 1823550 = 0 := by
  rewrite [nextStep 1823550 (by decide) 2 1 (z753 f h0 nextStep) (z801 f h0 nextStep)]
  exact tm_2_2_1 (f 1823549) (z804 f h0 nextStep)

omit h0 in
private theorem z806 : f 5470649 = 0 ∨ f 5470649 = 1 := by
  rewrite [nextStep 5470649 (by decide) 3 3 rfl rfl]
  exact tm_15_3_3 (f 5470648) True.intro

private theorem z807 : f 5470650 = 2 := by
  rewrite [nextStep 5470650 (by decide) 1 0 (z760 f h0 nextStep) (z805 f h0 nextStep)]
  exact tm_3_1_0 (f 5470649) (z806 f nextStep)

private theorem z808 : f 5470651 = 0 := by
  rewrite [nextStep 5470651 (by decide) 3 3 rfl rfl]
  exact tm_4_3_3 (f 5470650) (z807 f h0 nextStep)

private theorem z809 : f 16411950 = 1 ∨ f 16411950 = 3 := by
  rewrite [nextStep 16411950 (by decide) 0 2 (z762 f h0 nextStep) (z807 f h0 nextStep)]
  exact tm_15_0_2 (f 16411949) True.intro

private theorem z810 : f 16411951 = 0 := by
  rewrite [nextStep 16411951 (by decide) 3 3 rfl rfl]
  exact tm_10_3_3 (f 16411950) (z809 f h0 nextStep)

private theorem z811 : f 16411952 = 1 := by
  rewrite [nextStep 16411952 (by decide) 2 3 (z763 f h0 nextStep) rfl]
  exact tm_1_2_3 (f 16411951) (z810 f h0 nextStep)

private theorem z812 : f 16411953 = 2 := by
  rewrite [nextStep 16411953 (by decide) 3 0 rfl (z808 f h0 nextStep)]
  exact tm_2_3_0 (f 16411952) (z811 f h0 nextStep)

private theorem z813 : f 49235858 = 1 ∨ f 49235858 = 2 := by
  rewrite [nextStep 49235858 (by decide) 0 3 (z767 f h0 nextStep) rfl]
  exact tm_15_0_3 (f 49235857) True.intro

private theorem z814 : f 49235859 = 0 := by
  rewrite [nextStep 49235859 (by decide) 3 2 rfl (z812 f h0 nextStep)]
  exact tm_6_3_2 (f 49235858) (z813 f h0 nextStep)

private theorem z815 : f 139 = 0 := by
  rewrite [nextStep 139 (by decide) 3 3 rfl rfl]
  exact tm_2_3_3 (f 138) (z712 f h0 nextStep)

private theorem z816 : f 140 = 1 := by
  rewrite [nextStep 140 (by decide) 0 3 (z156 f h0 nextStep) rfl]
  exact tm_1_0_3 (f 139) (z815 f h0 nextStep)

private theorem z817 : f 279 = 1 ∨ f 279 = 2 := by
  rewrite [nextStep 279 (by decide) 3 0 rfl (z46 f h0 nextStep)]
  exact tm_15_3_0 (f 278) True.intro

private theorem z818 : f 280 = 0 := by
  rewrite [nextStep 280 (by decide) 1 3 (z816 f h0 nextStep) rfl]
  exact tm_6_1_3 (f 279) (z817 f h0 nextStep)

private theorem z819 : f 281 = 1 := by
  rewrite [nextStep 281 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 280) (z818 f h0 nextStep)

private theorem z820 : f 561 = 1 ∨ f 561 = 2 := by
  rewrite [nextStep 561 (by decide) 3 0 rfl (z67 f h0 nextStep)]
  exact tm_15_3_0 (f 560) True.intro

private theorem z821 : f 562 = 0 := by
  rewrite [nextStep 562 (by decide) 1 3 (z819 f h0 nextStep) rfl]
  exact tm_6_1_3 (f 561) (z820 f h0 nextStep)

private theorem z822 : f 1124 = 1 ∨ f 1124 = 2 := by
  rewrite [nextStep 1124 (by decide) 0 3 (z821 f h0 nextStep) rfl]
  exact tm_15_0_3 (f 1123) True.intro

private theorem z823 : f 1125 = 0 := by
  rewrite [nextStep 1125 (by decide) 3 1 rfl (z78 f h0 nextStep)]
  exact tm_6_3_1 (f 1124) (z822 f h0 nextStep)

private theorem z824 : f 563 = 1 := by
  rewrite [nextStep 563 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 562) (z821 f h0 nextStep)

private theorem z825 : f 1126 = 2 := by
  rewrite [nextStep 1126 (by decide) 1 3 (z824 f h0 nextStep) rfl]
  exact tm_1_1_3 (f 1125) (z823 f h0 nextStep)

private theorem z826 : f 2250 = 1 ∨ f 2250 = 2 := by
  rewrite [nextStep 2250 (by decide) 0 3 (z823 f h0 nextStep) (z80 f h0 nextStep)]
  exact tm_15_0_3 (f 2249) True.intro

private theorem z827 : f 2251 = 0 := by
  rewrite [nextStep 2251 (by decide) 3 3 rfl rfl]
  exact tm_6_3_3 (f 2250) (z826 f h0 nextStep)

private theorem z828 : f 2252 = 1 := by
  rewrite [nextStep 2252 (by decide) 2 3 (z825 f h0 nextStep) rfl]
  exact tm_1_2_3 (f 2251) (z827 f h0 nextStep)

private theorem z829 : f 2253 = 2 := by
  rewrite [nextStep 2253 (by decide) 3 0 rfl (z188 f h0 nextStep)]
  exact tm_2_3_0 (f 2252) (z828 f h0 nextStep)

private theorem z830 : f 4503 = 1 ∨ f 4503 = 2 := by
  rewrite [nextStep 4503 (by decide) 3 0 rfl (z143 f h0 nextStep)]
  exact tm_15_3_0 (f 4502) True.intro

private theorem z831 : f 4504 = 0 := by
  rewrite [nextStep 4504 (by decide) 1 3 (z828 f h0 nextStep) rfl]
  exact tm_6_1_3 (f 4503) (z830 f h0 nextStep)

private theorem z832 : f 4505 = 1 := by
  rewrite [nextStep 4505 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 4504) (z831 f h0 nextStep)

private theorem z833 : f 4506 = 0 := by
  rewrite [nextStep 4506 (by decide) 2 1 (z829 f h0 nextStep) (z189 f h0 nextStep)]
  exact tm_2_2_1 (f 4505) (z832 f h0 nextStep)

private theorem z834 : f 9012 = 1 ∨ f 9012 = 2 := by
  rewrite [nextStep 9012 (by decide) 0 0 (z833 f h0 nextStep) (z190 f h0 nextStep)]
  exact tm_15_0_0 (f 9011) True.intro

private theorem z835 : f 9013 = 0 := by
  rewrite [nextStep 9013 (by decide) 3 3 rfl rfl]
  exact tm_6_3_3 (f 9012) (z834 f h0 nextStep)

private theorem z836 : f 4507 = 1 := by
  rewrite [nextStep 4507 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 4506) (z833 f h0 nextStep)

private theorem z837 : f 9014 = 2 := by
  rewrite [nextStep 9014 (by decide) 1 3 (z836 f h0 nextStep) rfl]
  exact tm_1_1_3 (f 9013) (z835 f h0 nextStep)

private theorem z838 : f 18026 = 1 ∨ f 18026 = 2 := by
  rewrite [nextStep 18026 (by decide) 0 3 (z835 f h0 nextStep) rfl]
  exact tm_15_0_3 (f 18025) True.intro

private theorem z839 : f 18027 = 0 := by
  rewrite [nextStep 18027 (by decide) 3 2 rfl (z197 f h0 nextStep)]
  exact tm_6_3_2 (f 18026) (z838 f h0 nextStep)

private theorem z840 : f 18028 = 1 := by
  rewrite [nextStep 18028 (by decide) 2 3 (z837 f h0 nextStep) rfl]
  exact tm_1_2_3 (f 18027) (z839 f h0 nextStep)

private theorem z841 : f 18029 = 0 := by
  rewrite [nextStep 18029 (by decide) 3 3 rfl rfl]
  exact tm_2_3_3 (f 18028) (z840 f h0 nextStep)

private theorem z842 : f 9015 = 0 := by
  rewrite [nextStep 9015 (by decide) 3 1 rfl (z292 f h0 nextStep)]
  exact tm_4_3_1 (f 9014) (z837 f h0 nextStep)

private theorem z843 : f 18030 = 1 := by
  rewrite [nextStep 18030 (by decide) 0 0 (z842 f h0 nextStep) (z293 f h0 nextStep)]
  exact tm_1_0_0 (f 18029) (z841 f h0 nextStep)

private theorem z844 : f 36058 = 1 ∨ f 36058 = 2 := by
  rewrite [nextStep 36058 (by decide) 0 3 (z841 f h0 nextStep) rfl]
  exact tm_15_0_3 (f 36057) True.intro

private theorem z845 : f 36059 = 0 := by
  rewrite [nextStep 36059 (by decide) 3 3 rfl rfl]
  exact tm_6_3_3 (f 36058) (z844 f h0 nextStep)

private theorem z846 : f 36060 = 2 := by
  rewrite [nextStep 36060 (by decide) 1 1 (z843 f h0 nextStep) (z294 f h0 nextStep)]
  exact tm_1_1_1 (f 36059) (z845 f h0 nextStep)

private theorem z847 : f 72120 = 1 ∨ f 72120 = 3 := by
  rewrite [nextStep 72120 (by decide) 2 0 (z846 f h0 nextStep) (z295 f h0 nextStep)]
  exact tm_15_2_0 (f 72119) True.intro

private theorem z848 : f 72121 = 0 := by
  rewrite [nextStep 72121 (by decide) 3 3 rfl rfl]
  exact tm_10_3_3 (f 72120) (z847 f h0 nextStep)

private theorem z849 : f 144242 = 1 ∨ f 144242 = 2 := by
  rewrite [nextStep 144242 (by decide) 0 3 (z848 f h0 nextStep) rfl]
  exact tm_15_0_3 (f 144241) True.intro

private theorem z850 : f 144243 = 0 := by
  rewrite [nextStep 144243 (by decide) 3 2 rfl (z298 f h0 nextStep)]
  exact tm_6_3_2 (f 144242) (z849 f h0 nextStep)

private theorem z851 : f 36061 = 0 := by
  rewrite [nextStep 36061 (by decide) 3 3 rfl rfl]
  exact tm_4_3_3 (f 36060) (z846 f h0 nextStep)

private theorem z852 : f 72122 = 1 := by
  rewrite [nextStep 72122 (by decide) 0 3 (z851 f h0 nextStep) rfl]
  exact tm_1_0_3 (f 72121) (z848 f h0 nextStep)

private theorem z853 : f 144244 = 2 := by
  rewrite [nextStep 144244 (by decide) 1 3 (z852 f h0 nextStep) rfl]
  exact tm_1_1_3 (f 144243) (z850 f h0 nextStep)

private theorem z854 : f 288486 = 2 ∨ f 288486 = 3 := by
  rewrite [nextStep 288486 (by decide) 0 1 (z850 f h0 nextStep) (z304 f h0 nextStep)]
  exact tm_15_0_1 (f 288485) True.intro

private theorem z855 : f 288487 = 0 := by
  rewrite [nextStep 288487 (by decide) 3 3 rfl rfl]
  exact tm_12_3_3 (f 288486) (z854 f h0 nextStep)

private theorem z856 : f 288488 = 1 := by
  rewrite [nextStep 288488 (by decide) 2 3 (z853 f h0 nextStep) rfl]
  exact tm_1_2_3 (f 288487) (z855 f h0 nextStep)

private theorem z857 : f 288489 = 2 := by
  rewrite [nextStep 288489 (by decide) 3 0 rfl (z355 f h0 nextStep)]
  exact tm_2_3_0 (f 288488) (z856 f h0 nextStep)

private theorem z858 : f 144245 = 0 := by
  rewrite [nextStep 144245 (by decide) 3 3 rfl rfl]
  exact tm_4_3_3 (f 144244) (z853 f h0 nextStep)

private theorem z859 : f 288490 = 1 := by
  rewrite [nextStep 288490 (by decide) 0 3 (z858 f h0 nextStep) rfl]
  exact tm_4_0_3 (f 288489) (z857 f h0 nextStep)

private theorem z860 : f 576975 = 1 ∨ f 576975 = 2 := by
  rewrite [nextStep 576975 (by decide) 3 0 rfl (z327 f h0 nextStep)]
  exact tm_15_3_0 (f 576974) True.intro

private theorem z861 : f 576976 = 0 := by
  rewrite [nextStep 576976 (by decide) 1 3 (z856 f h0 nextStep) rfl]
  exact tm_6_1_3 (f 576975) (z860 f h0 nextStep)

private theorem z862 : f 576977 = 1 := by
  rewrite [nextStep 576977 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 576976) (z861 f h0 nextStep)

private theorem z863 : f 576978 = 0 := by
  rewrite [nextStep 576978 (by decide) 2 1 (z857 f h0 nextStep) (z356 f h0 nextStep)]
  exact tm_2_2_1 (f 576977) (z862 f h0 nextStep)

private theorem z864 : f 576979 = 1 := by
  rewrite [nextStep 576979 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 576978) (z863 f h0 nextStep)

private theorem z865 : f 576980 = 0 := by
  rewrite [nextStep 576980 (by decide) 1 3 (z859 f h0 nextStep) rfl]
  exact tm_2_1_3 (f 576979) (z864 f h0 nextStep)

private theorem z866 : f 576981 = 1 := by
  rewrite [nextStep 576981 (by decide) 3 0 rfl (z362 f h0 nextStep)]
  exact tm_1_3_0 (f 576980) (z865 f h0 nextStep)

private theorem z867 : f 288491 = 0 := by
  rewrite [nextStep 288491 (by decide) 3 3 rfl rfl]
  exact tm_2_3_3 (f 288490) (z859 f h0 nextStep)

private theorem z868 : f 576982 = 2 := by
  rewrite [nextStep 576982 (by decide) 0 3 (z867 f h0 nextStep) rfl]
  exact tm_2_0_3 (f 576981) (z866 f h0 nextStep)

private theorem z869 : f 1153960 = 1 ∨ f 1153960 = 2 := by
  rewrite [nextStep 1153960 (by decide) 0 3 (z865 f h0 nextStep) rfl]
  exact tm_15_0_3 (f 1153959) True.intro

private theorem z870 : f 1153961 = 0 := by
  rewrite [nextStep 1153961 (by decide) 3 3 rfl rfl]
  exact tm_6_3_3 (f 1153960) (z869 f h0 nextStep)

private theorem z871 : f 1153962 = 2 := by
  rewrite [nextStep 1153962 (by decide) 1 1 (z866 f h0 nextStep) (z364 f h0 nextStep)]
  exact tm_1_1_1 (f 1153961) (z870 f h0 nextStep)

private theorem z872 : f 1153963 = 0 := by
  rewrite [nextStep 1153963 (by decide) 3 3 rfl rfl]
  exact tm_4_3_3 (f 1153962) (z871 f h0 nextStep)

private theorem z873 : f 1153964 = 1 := by
  rewrite [nextStep 1153964 (by decide) 2 3 (z868 f h0 nextStep) rfl]
  exact tm_1_2_3 (f 1153963) (z872 f h0 nextStep)

private theorem z874 : f 2307927 = 1 ∨ f 2307927 = 2 := by
  rewrite [nextStep 2307927 (by decide) 3 0 rfl (z474 f h0 nextStep)]
  exact tm_15_3_0 (f 2307926) True.intro

private theorem z875 : f 2307928 = 0 := by
  rewrite [nextStep 2307928 (by decide) 1 3 (z873 f h0 nextStep) rfl]
  exact tm_6_1_3 (f 2307927) (z874 f h0 nextStep)

private theorem z876 : f 2307929 = 1 := by
  rewrite [nextStep 2307929 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 2307928) (z875 f h0 nextStep)

private theorem z877 : f 4615857 = 1 ∨ f 4615857 = 2 := by
  rewrite [nextStep 4615857 (by decide) 3 0 rfl (z531 f h0 nextStep)]
  exact tm_15_3_0 (f 4615856) True.intro

private theorem z878 : f 4615858 = 0 := by
  rewrite [nextStep 4615858 (by decide) 1 3 (z876 f h0 nextStep) rfl]
  exact tm_6_1_3 (f 4615857) (z877 f h0 nextStep)

private theorem z879 : f 4615859 = 1 := by
  rewrite [nextStep 4615859 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 4615858) (z878 f h0 nextStep)

private theorem z880 : f 1153965 = 2 := by
  rewrite [nextStep 1153965 (by decide) 3 0 rfl (z629 f h0 nextStep)]
  exact tm_2_3_0 (f 1153964) (z873 f h0 nextStep)

private theorem z881 : f 2307930 = 0 := by
  rewrite [nextStep 2307930 (by decide) 2 1 (z880 f h0 nextStep) (z630 f h0 nextStep)]
  exact tm_2_2_1 (f 2307929) (z876 f h0 nextStep)

private theorem z882 : f 4615860 = 3 := by
  rewrite [nextStep 4615860 (by decide) 0 2 (z881 f h0 nextStep) (z631 f h0 nextStep)]
  exact tm_2_0_2 (f 4615859) (z879 f h0 nextStep)

private theorem z883 : f 4615861 = 0 := by
  rewrite [nextStep 4615861 (by decide) 3 3 rfl rfl]
  exact tm_8_3_3 (f 4615860) (z882 f h0 nextStep)

private theorem z884 : f 9231717 = 1 ∨ f 9231717 = 2 := by
  rewrite [nextStep 9231717 (by decide) 3 0 rfl (z537 f h0 nextStep)]
  exact tm_15_3_0 (f 9231716) True.intro

private theorem z885 : f 9231718 = 0 := by
  rewrite [nextStep 9231718 (by decide) 1 3 (z879 f h0 nextStep) rfl]
  exact tm_6_1_3 (f 9231717) (z884 f h0 nextStep)

private theorem z886 : f 9231719 = 1 := by
  rewrite [nextStep 9231719 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 9231718) (z885 f h0 nextStep)

private theorem z887 : f 9231720 = 0 := by
  rewrite [nextStep 9231720 (by decide) 3 1 (z882 f h0 nextStep) (z632 f h0 nextStep)]
  exact tm_2_3_1 (f 9231719) (z886 f h0 nextStep)

private theorem z888 : f 9231721 = 1 := by
  rewrite [nextStep 9231721 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 9231720) (z887 f h0 nextStep)

private theorem z889 : f 9231722 = 2 := by
  rewrite [nextStep 9231722 (by decide) 0 3 (z883 f h0 nextStep) rfl]
  exact tm_2_0_3 (f 9231721) (z888 f h0 nextStep)

private theorem z890 : f 9231723 = 1 := by
  rewrite [nextStep 9231723 (by decide) 3 0 rfl (z640 f h0 nextStep)]
  exact tm_4_3_0 (f 9231722) (z889 f h0 nextStep)

private theorem z891 : f 18463443 = 1 ∨ f 18463443 = 2 := by
  rewrite [nextStep 18463443 (by decide) 3 0 rfl (z636 f h0 nextStep)]
  exact tm_15_3_0 (f 18463442) True.intro

private theorem z892 : f 18463444 = 0 := by
  rewrite [nextStep 18463444 (by decide) 2 3 (z889 f h0 nextStep) rfl]
  exact tm_6_2_3 (f 18463443) (z891 f h0 nextStep)

private theorem z893 : f 18463445 = 1 := by
  rewrite [nextStep 18463445 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 18463444) (z892 f h0 nextStep)

private theorem z894 : f 18463446 = 0 := by
  rewrite [nextStep 18463446 (by decide) 1 1 (z890 f h0 nextStep) (z642 f h0 nextStep)]
  exact tm_2_1_1 (f 18463445) (z893 f h0 nextStep)

private theorem z895 : f 18463447 = 1 := by
  rewrite [nextStep 18463447 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 18463446) (z894 f h0 nextStep)

private theorem z896 : f 36926892 = 1 ∨ f 36926892 = 3 := by
  rewrite [nextStep 36926892 (by decide) 0 2 (z894 f h0 nextStep) (z701 f h0 nextStep)]
  exact tm_15_0_2 (f 36926891) True.intro

private theorem z897 : f 36926893 = 0 := by
  rewrite [nextStep 36926893 (by decide) 3 3 rfl rfl]
  exact tm_10_3_3 (f 36926892) (z896 f h0 nextStep)

private theorem z898 : f 36926894 = 2 := by
  rewrite [nextStep 36926894 (by decide) 1 3 (z895 f h0 nextStep) rfl]
  exact tm_1_1_3 (f 36926893) (z897 f h0 nextStep)

private theorem z899 : f 73853787 = 1 ∨ f 73853787 = 2 := by
  rewrite [nextStep 73853787 (by decide) 3 0 rfl (z767 f h0 nextStep)]
  exact tm_15_3_0 (f 73853786) True.intro

private theorem z900 : f 73853788 = 0 := by
  rewrite [nextStep 73853788 (by decide) 2 3 (z898 f h0 nextStep) rfl]
  exact tm_6_2_3 (f 73853787) (z899 f h0 nextStep)

private theorem z901 : f 73853789 = 1 := by
  rewrite [nextStep 73853789 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 73853788) (z900 f h0 nextStep)

private theorem z902 : f 12308965 = 0 := by
  rewrite [nextStep 12308965 (by decide) 3 3 rfl rfl]
  exact tm_4_3_3 (f 12308964) (z701 f h0 nextStep)

private theorem z903 : f 36926895 = 1 := by
  rewrite [nextStep 36926895 (by decide) 3 0 rfl (z902 f h0 nextStep)]
  exact tm_4_3_0 (f 36926894) (z898 f h0 nextStep)

private theorem z904 : f 24617930 = 1 := by
  rewrite [nextStep 24617930 (by decide) 0 3 (z902 f h0 nextStep) rfl]
  exact tm_1_0_3 (f 24617929) (z767 f h0 nextStep)

private theorem z905 : f 73853790 = 0 := by
  rewrite [nextStep 73853790 (by decide) 1 1 (z903 f h0 nextStep) (z904 f h0 nextStep)]
  exact tm_2_1_1 (f 73853789) (z901 f h0 nextStep)

private theorem z906 : f 49235860 = 2 := by
  rewrite [nextStep 49235860 (by decide) 1 3 (z904 f h0 nextStep) rfl]
  exact tm_1_1_3 (f 49235859) (z814 f h0 nextStep)

private theorem z907 : f 147707577 = 1 ∨ f 147707577 = 2 := by
  rewrite [nextStep 147707577 (by decide) 3 0 rfl (z814 f h0 nextStep)]
  exact tm_15_3_0 (f 147707576) True.intro

private theorem z908 : f 147707578 = 0 := by
  rewrite [nextStep 147707578 (by decide) 1 3 (z901 f h0 nextStep) rfl]
  exact tm_6_1_3 (f 147707577) (z907 f h0 nextStep)

private theorem z909 : f 147707579 = 1 := by
  rewrite [nextStep 147707579 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 147707578) (z908 f h0 nextStep)

private theorem z910 : f 147707580 = 3 := by
  rewrite [nextStep 147707580 (by decide) 0 2 (z905 f h0 nextStep) (z906 f h0 nextStep)]
  exact tm_2_0_2 (f 147707579) (z909 f h0 nextStep)

private theorem z911 : f 147707581 = 0 := by
  rewrite [nextStep 147707581 (by decide) 3 3 rfl rfl]
  exact tm_8_3_3 (f 147707580) (z910 f h0 nextStep)

private theorem z912 : f 73853791 = 1 := by
  rewrite [nextStep 73853791 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 73853790) (z905 f h0 nextStep)

private theorem z913 : f 147707582 = 2 := by
  rewrite [nextStep 147707582 (by decide) 1 3 (z912 f h0 nextStep) rfl]
  exact tm_1_1_3 (f 147707581) (z911 f h0 nextStep)

private theorem z914 : f 49235861 = 0 := by
  rewrite [nextStep 49235861 (by decide) 3 3 rfl rfl]
  exact tm_4_3_3 (f 49235860) (z906 f h0 nextStep)

private theorem z915 : f 147707583 = 1 := by
  rewrite [nextStep 147707583 (by decide) 3 0 rfl (z914 f h0 nextStep)]
  exact tm_4_3_0 (f 147707582) (z913 f h0 nextStep)

private theorem z916 : f 2307931 = 1 := by
  rewrite [nextStep 2307931 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 2307930) (z881 f h0 nextStep)

private theorem z917 : f 4615862 = 2 := by
  rewrite [nextStep 4615862 (by decide) 1 3 (z916 f h0 nextStep) rfl]
  exact tm_1_1_3 (f 4615861) (z883 f h0 nextStep)

private theorem z918 : f 9231724 = 0 := by
  rewrite [nextStep 9231724 (by decide) 2 3 (z917 f h0 nextStep) rfl]
  exact tm_2_2_3 (f 9231723) (z890 f h0 nextStep)

private theorem z919 : f 18463448 = 2 := by
  rewrite [nextStep 18463448 (by decide) 0 3 (z918 f h0 nextStep) rfl]
  exact tm_2_0_3 (f 18463447) (z895 f h0 nextStep)

private theorem z920 : f 36926896 = 0 := by
  rewrite [nextStep 36926896 (by decide) 2 3 (z919 f h0 nextStep) rfl]
  exact tm_2_2_3 (f 36926895) (z903 f h0 nextStep)

private theorem z921 : f 73853792 = 2 := by
  rewrite [nextStep 73853792 (by decide) 0 3 (z920 f h0 nextStep) rfl]
  exact tm_2_0_3 (f 73853791) (z912 f h0 nextStep)

private theorem z922 : f 147707584 = 0 := by
  rewrite [nextStep 147707584 (by decide) 2 3 (z921 f h0 nextStep) rfl]
  exact tm_2_2_3 (f 147707583) (z915 f h0 nextStep)

private theorem z923 : f 147707585 = 1 := by
  rewrite [nextStep 147707585 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 147707584) (z922 f h0 nextStep)

private theorem z924 : f 8205977 = 0 := by
  rewrite [nextStep 8205977 (by decide) 3 3 rfl rfl]
  exact tm_4_3_3 (f 8205976) (z763 f h0 nextStep)

private theorem z925 : f 24617931 = 2 := by
  rewrite [nextStep 24617931 (by decide) 3 0 rfl (z924 f h0 nextStep)]
  exact tm_2_3_0 (f 24617930) (z904 f h0 nextStep)

private theorem z926 : f 73853793 = 0 := by
  rewrite [nextStep 73853793 (by decide) 3 2 rfl (z925 f h0 nextStep)]
  exact tm_4_3_2 (f 73853792) (z921 f h0 nextStep)

private theorem z927 : f 16411954 = 1 := by
  rewrite [nextStep 16411954 (by decide) 0 3 (z924 f h0 nextStep) rfl]
  exact tm_4_0_3 (f 16411953) (z812 f h0 nextStep)

private theorem z928 : f 49235862 = 3 := by
  rewrite [nextStep 49235862 (by decide) 2 1 (z925 f h0 nextStep) (z927 f h0 nextStep)]
  exact tm_1_2_1 (f 49235861) (z914 f h0 nextStep)

private theorem z929 : f 147707586 = 2 := by
  rewrite [nextStep 147707586 (by decide) 0 3 (z926 f h0 nextStep) (z928 f h0 nextStep)]
  exact tm_2_0_3 (f 147707585) (z923 f h0 nextStep)

private theorem z930 : f 147707587 = 0 := by
  rewrite [nextStep 147707587 (by decide) 3 3 rfl rfl]
  exact tm_4_3_3 (f 147707586) (z929 f h0 nextStep)

private theorem z931 : f 36926897 = 1 := by
  rewrite [nextStep 36926897 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 36926896) (z920 f h0 nextStep)

private theorem z932 : f 73853794 = 2 := by
  rewrite [nextStep 73853794 (by decide) 1 3 (z931 f h0 nextStep) rfl]
  exact tm_1_1_3 (f 73853793) (z926 f h0 nextStep)

private theorem z933 : f 147707588 = 1 := by
  rewrite [nextStep 147707588 (by decide) 2 3 (z932 f h0 nextStep) rfl]
  exact tm_1_2_3 (f 147707587) (z930 f h0 nextStep)

private theorem z934 : f 49235863 = 0 := by
  rewrite [nextStep 49235863 (by decide) 3 3 rfl rfl]
  exact tm_8_3_3 (f 49235862) (z928 f h0 nextStep)

private theorem z935 : f 147707589 = 2 := by
  rewrite [nextStep 147707589 (by decide) 3 0 rfl (z934 f h0 nextStep)]
  exact tm_2_3_0 (f 147707588) (z933 f h0 nextStep)

private theorem z936 : f 73853795 = 0 := by
  rewrite [nextStep 73853795 (by decide) 3 3 rfl rfl]
  exact tm_4_3_3 (f 73853794) (z932 f h0 nextStep)

private theorem z937 : f 147707590 = 1 := by
  rewrite [nextStep 147707590 (by decide) 0 3 (z936 f h0 nextStep) rfl]
  exact tm_4_0_3 (f 147707589) (z935 f h0 nextStep)

private theorem z938 : f 147707591 = 0 := by
  rewrite [nextStep 147707591 (by decide) 3 3 rfl rfl]
  exact tm_2_3_3 (f 147707590) (z937 f h0 nextStep)

private theorem z939 : f 6154483 = 0 := by
  rewrite [nextStep 6154483 (by decide) 3 3 rfl rfl]
  exact tm_2_3_3 (f 6154482) (z642 f h0 nextStep)

private theorem z940 : f 18463449 = 1 := by
  rewrite [nextStep 18463449 (by decide) 3 0 rfl (z939 f h0 nextStep)]
  exact tm_4_3_0 (f 18463448) (z919 f h0 nextStep)

private theorem z941 : f 12308966 = 1 := by
  rewrite [nextStep 12308966 (by decide) 0 3 (z939 f h0 nextStep) rfl]
  exact tm_1_0_3 (f 12308965) (z902 f h0 nextStep)

private theorem z942 : f 36926898 = 0 := by
  rewrite [nextStep 36926898 (by decide) 1 1 (z940 f h0 nextStep) (z941 f h0 nextStep)]
  exact tm_2_1_1 (f 36926897) (z931 f h0 nextStep)

private theorem z943 : f 24617932 = 0 := by
  rewrite [nextStep 24617932 (by decide) 1 3 (z941 f h0 nextStep) rfl]
  exact tm_4_1_3 (f 24617931) (z925 f h0 nextStep)

private theorem z944 : f 73853796 = 1 := by
  rewrite [nextStep 73853796 (by decide) 0 0 (z942 f h0 nextStep) (z943 f h0 nextStep)]
  exact tm_1_0_0 (f 73853795) (z936 f h0 nextStep)

private theorem z945 : f 49235864 = 1 := by
  rewrite [nextStep 49235864 (by decide) 0 3 (z943 f h0 nextStep) rfl]
  exact tm_1_0_3 (f 49235863) (z934 f h0 nextStep)

private theorem z946 : f 147707592 = 2 := by
  rewrite [nextStep 147707592 (by decide) 1 1 (z944 f h0 nextStep) (z945 f h0 nextStep)]
  exact tm_1_1_1 (f 147707591) (z938 f h0 nextStep)

private theorem z947 : f 147707593 = 0 := by
  rewrite [nextStep 147707593 (by decide) 3 3 rfl rfl]
  exact tm_4_3_3 (f 147707592) (z946 f h0 nextStep)

private theorem z948 : f 73853797 = 0 := by
  rewrite [nextStep 73853797 (by decide) 3 3 rfl rfl]
  exact tm_2_3_3 (f 73853796) (z944 f h0 nextStep)

private theorem z949 : f 147707594 = 1 := by
  rewrite [nextStep 147707594 (by decide) 0 3 (z948 f h0 nextStep) rfl]
  exact tm_1_0_3 (f 147707593) (z947 f h0 nextStep)

private theorem z950 : f 16411955 = 0 := by
  rewrite [nextStep 16411955 (by decide) 3 3 rfl rfl]
  exact tm_2_3_3 (f 16411954) (z927 f h0 nextStep)

private theorem z951 : f 49235865 = 2 := by
  rewrite [nextStep 49235865 (by decide) 3 0 rfl (z950 f h0 nextStep)]
  exact tm_2_3_0 (f 49235864) (z945 f h0 nextStep)

private theorem z952 : f 147707595 = 0 := by
  rewrite [nextStep 147707595 (by decide) 3 2 rfl (z951 f h0 nextStep)]
  exact tm_2_3_2 (f 147707594) (z949 f h0 nextStep)

private theorem z953 : f 36926899 = 1 := by
  rewrite [nextStep 36926899 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 36926898) (z942 f h0 nextStep)

private theorem z954 : f 73853798 = 2 := by
  rewrite [nextStep 73853798 (by decide) 1 3 (z953 f h0 nextStep) rfl]
  exact tm_1_1_3 (f 73853797) (z948 f h0 nextStep)

private theorem z955 : f 147707596 = 1 := by
  rewrite [nextStep 147707596 (by decide) 2 3 (z954 f h0 nextStep) rfl]
  exact tm_1_2_3 (f 147707595) (z952 f h0 nextStep)

private theorem z956 : f 147707597 = 0 := by
  rewrite [nextStep 147707597 (by decide) 3 3 rfl rfl]
  exact tm_2_3_3 (f 147707596) (z955 f h0 nextStep)

private theorem z957 : f 24617933 = 1 := by
  rewrite [nextStep 24617933 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 24617932) (z943 f h0 nextStep)

private theorem z958 : f 73853799 = 0 := by
  rewrite [nextStep 73853799 (by decide) 3 1 rfl (z957 f h0 nextStep)]
  exact tm_4_3_1 (f 73853798) (z954 f h0 nextStep)

private theorem z959 : f 49235866 = 0 := by
  rewrite [nextStep 49235866 (by decide) 1 3 (z957 f h0 nextStep) rfl]
  exact tm_4_1_3 (f 49235865) (z951 f h0 nextStep)

private theorem z960 : f 147707598 = 1 := by
  rewrite [nextStep 147707598 (by decide) 0 0 (z958 f h0 nextStep) (z959 f h0 nextStep)]
  exact tm_1_0_0 (f 147707597) (z956 f h0 nextStep)

private theorem z961 : f 147707599 = 0 := by
  rewrite [nextStep 147707599 (by decide) 3 3 rfl rfl]
  exact tm_2_3_3 (f 147707598) (z960 f h0 nextStep)

private theorem z962 : f 9231725 = 1 := by
  rewrite [nextStep 9231725 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 9231724) (z918 f h0 nextStep)

private theorem z963 : f 18463450 = 0 := by
  rewrite [nextStep 18463450 (by decide) 1 3 (z962 f h0 nextStep) rfl]
  exact tm_2_1_3 (f 18463449) (z940 f h0 nextStep)

private theorem z964 : f 36926900 = 2 := by
  rewrite [nextStep 36926900 (by decide) 0 3 (z963 f h0 nextStep) rfl]
  exact tm_2_0_3 (f 36926899) (z953 f h0 nextStep)

private theorem z965 : f 73853800 = 1 := by
  rewrite [nextStep 73853800 (by decide) 2 3 (z964 f h0 nextStep) rfl]
  exact tm_1_2_3 (f 73853799) (z958 f h0 nextStep)

private theorem z966 : f 147707600 = 2 := by
  rewrite [nextStep 147707600 (by decide) 1 3 (z965 f h0 nextStep) rfl]
  exact tm_1_1_3 (f 147707599) (z961 f h0 nextStep)

private theorem z967 : f 49235867 = 1 := by
  rewrite [nextStep 49235867 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 49235866) (z959 f h0 nextStep)

private theorem z968 : f 147707601 = 0 := by
  rewrite [nextStep 147707601 (by decide) 3 1 rfl (z967 f h0 nextStep)]
  exact tm_4_3_1 (f 147707600) (z966 f h0 nextStep)

private theorem z969 : f 73853801 = 0 := by
  rewrite [nextStep 73853801 (by decide) 3 3 rfl rfl]
  exact tm_2_3_3 (f 73853800) (z965 f h0 nextStep)

private theorem z970 : f 147707602 = 1 := by
  rewrite [nextStep 147707602 (by decide) 0 3 (z969 f h0 nextStep) rfl]
  exact tm_1_0_3 (f 147707601) (z968 f h0 nextStep)

private theorem z971 : f 147707603 = 0 := by
  rewrite [nextStep 147707603 (by decide) 3 3 rfl rfl]
  exact tm_2_3_3 (f 147707602) (z970 f h0 nextStep)

private theorem z972 : f 1367663 = 0 := by
  rewrite [nextStep 1367663 (by decide) 3 3 rfl rfl]
  exact tm_4_3_3 (f 1367662) (z691 f h0 nextStep)

private theorem z973 : f 4102989 = 2 := by
  rewrite [nextStep 4102989 (by decide) 3 0 rfl (z972 f h0 nextStep)]
  exact tm_2_3_0 (f 4102988) (z700 f h0 nextStep)

private theorem z974 : f 12308967 = 0 := by
  rewrite [nextStep 12308967 (by decide) 3 2 rfl (z973 f h0 nextStep)]
  exact tm_2_3_2 (f 12308966) (z941 f h0 nextStep)

private theorem z975 : f 36926901 = 1 := by
  rewrite [nextStep 36926901 (by decide) 3 0 rfl (z974 f h0 nextStep)]
  exact tm_4_3_0 (f 36926900) (z964 f h0 nextStep)

private theorem z976 : f 2735326 = 2 := by
  rewrite [nextStep 2735326 (by decide) 0 3 (z972 f h0 nextStep) rfl]
  exact tm_2_0_3 (f 2735325) (z760 f h0 nextStep)

private theorem z977 : f 8205978 = 1 := by
  rewrite [nextStep 8205978 (by decide) 2 2 (z973 f h0 nextStep) (z976 f h0 nextStep)]
  exact tm_1_2_2 (f 8205977) (z924 f h0 nextStep)

private theorem z978 : f 24617934 = 2 := by
  rewrite [nextStep 24617934 (by decide) 0 1 (z974 f h0 nextStep) (z977 f h0 nextStep)]
  exact tm_2_0_1 (f 24617933) (z957 f h0 nextStep)

private theorem z979 : f 73853802 = 3 := by
  rewrite [nextStep 73853802 (by decide) 1 2 (z975 f h0 nextStep) (z978 f h0 nextStep)]
  exact tm_1_1_2 (f 73853801) (z969 f h0 nextStep)

private theorem z980 : f 5470652 = 1 := by
  rewrite [nextStep 5470652 (by decide) 2 3 (z976 f h0 nextStep) rfl]
  exact tm_1_2_3 (f 5470651) (z808 f h0 nextStep)

private theorem z981 : f 16411956 = 2 := by
  rewrite [nextStep 16411956 (by decide) 1 1 (z977 f h0 nextStep) (z980 f h0 nextStep)]
  exact tm_1_1_1 (f 16411955) (z950 f h0 nextStep)

private theorem z982 : f 49235868 = 0 := by
  rewrite [nextStep 49235868 (by decide) 2 2 (z978 f h0 nextStep) (z981 f h0 nextStep)]
  exact tm_2_2_2 (f 49235867) (z967 f h0 nextStep)

private theorem z983 : f 147707604 = 1 := by
  rewrite [nextStep 147707604 (by decide) 3 0 (z979 f h0 nextStep) (z982 f h0 nextStep)]
  exact tm_1_3_0 (f 147707603) (z971 f h0 nextStep)

private theorem z984 : f 147707605 = 0 := by
  rewrite [nextStep 147707605 (by decide) 3 3 rfl rfl]
  exact tm_2_3_3 (f 147707604) (z983 f h0 nextStep)

private theorem z985 : f 73853803 = 0 := by
  rewrite [nextStep 73853803 (by decide) 3 3 rfl rfl]
  exact tm_8_3_3 (f 73853802) (z979 f h0 nextStep)

private theorem z986 : f 147707606 = 1 := by
  rewrite [nextStep 147707606 (by decide) 0 3 (z985 f h0 nextStep) rfl]
  exact tm_1_0_3 (f 147707605) (z984 f h0 nextStep)

private theorem z987 : f 49235869 = 1 := by
  rewrite [nextStep 49235869 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 49235868) (z982 f h0 nextStep)

private theorem z988 : f 147707607 = 0 := by
  rewrite [nextStep 147707607 (by decide) 3 1 rfl (z987 f h0 nextStep)]
  exact tm_2_3_1 (f 147707606) (z986 f h0 nextStep)

private theorem z989 : f 18463451 = 1 := by
  rewrite [nextStep 18463451 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 18463450) (z963 f h0 nextStep)

private theorem z990 : f 36926902 = 0 := by
  rewrite [nextStep 36926902 (by decide) 1 3 (z989 f h0 nextStep) rfl]
  exact tm_2_1_3 (f 36926901) (z975 f h0 nextStep)

private theorem z991 : f 73853804 = 1 := by
  rewrite [nextStep 73853804 (by decide) 0 3 (z990 f h0 nextStep) rfl]
  exact tm_1_0_3 (f 73853803) (z985 f h0 nextStep)

private theorem z992 : f 147707608 = 2 := by
  rewrite [nextStep 147707608 (by decide) 1 3 (z991 f h0 nextStep) rfl]
  exact tm_1_1_3 (f 147707607) (z988 f h0 nextStep)

private theorem z993 : f 147707609 = 0 := by
  rewrite [nextStep 147707609 (by decide) 3 3 rfl rfl]
  exact tm_4_3_3 (f 147707608) (z992 f h0 nextStep)

private theorem z994 : f 24617935 = 0 := by
  rewrite [nextStep 24617935 (by decide) 3 3 rfl rfl]
  exact tm_4_3_3 (f 24617934) (z978 f h0 nextStep)

private theorem z995 : f 73853805 = 2 := by
  rewrite [nextStep 73853805 (by decide) 3 0 rfl (z994 f h0 nextStep)]
  exact tm_2_3_0 (f 73853804) (z991 f h0 nextStep)

private theorem z996 : f 49235870 = 2 := by
  rewrite [nextStep 49235870 (by decide) 0 3 (z994 f h0 nextStep) rfl]
  exact tm_2_0_3 (f 49235869) (z987 f h0 nextStep)

private theorem z997 : f 147707610 = 1 := by
  rewrite [nextStep 147707610 (by decide) 2 2 (z995 f h0 nextStep) (z996 f h0 nextStep)]
  exact tm_1_2_2 (f 147707609) (z993 f h0 nextStep)

private theorem z998 : f 147707611 = 0 := by
  rewrite [nextStep 147707611 (by decide) 3 3 rfl rfl]
  exact tm_2_3_3 (f 147707610) (z997 f h0 nextStep)

private theorem z999 : f 36926903 = 1 := by
  rewrite [nextStep 36926903 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 36926902) (z990 f h0 nextStep)

private theorem z1000 : f 73853806 = 0 := by
  rewrite [nextStep 73853806 (by decide) 1 3 (z999 f h0 nextStep) rfl]
  exact tm_4_1_3 (f 73853805) (z995 f h0 nextStep)

private theorem z1001 : f 147707612 = 1 := by
  rewrite [nextStep 147707612 (by decide) 0 3 (z1000 f h0 nextStep) rfl]
  exact tm_1_0_3 (f 147707611) (z998 f h0 nextStep)

private theorem z1002 : f 16411957 = 0 := by
  rewrite [nextStep 16411957 (by decide) 3 3 rfl rfl]
  exact tm_4_3_3 (f 16411956) (z981 f h0 nextStep)

private theorem z1003 : f 49235871 = 1 := by
  rewrite [nextStep 49235871 (by decide) 3 0 rfl (z1002 f h0 nextStep)]
  exact tm_4_3_0 (f 49235870) (z996 f h0 nextStep)

private theorem z1004 : f 147707613 = 0 := by
  rewrite [nextStep 147707613 (by decide) 3 1 rfl (z1003 f h0 nextStep)]
  exact tm_2_3_1 (f 147707612) (z1001 f h0 nextStep)

private theorem z1005 : f 73853807 = 1 := by
  rewrite [nextStep 73853807 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 73853806) (z1000 f h0 nextStep)

private theorem z1006 : f 147707614 = 2 := by
  rewrite [nextStep 147707614 (by decide) 1 3 (z1005 f h0 nextStep) rfl]
  exact tm_1_1_3 (f 147707613) (z1004 f h0 nextStep)

private theorem z1007 : f 147707615 = 0 := by
  rewrite [nextStep 147707615 (by decide) 3 3 rfl rfl]
  exact tm_4_3_3 (f 147707614) (z1006 f h0 nextStep)

private theorem z1008 : f 1538621 = 0 := by
  rewrite [nextStep 1538621 (by decide) 3 3 rfl rfl]
  exact tm_4_3_3 (f 1538620) (z631 f h0 nextStep)

private theorem z1009 : f 4615863 = 1 := by
  rewrite [nextStep 4615863 (by decide) 3 0 rfl (z1008 f h0 nextStep)]
  exact tm_4_3_0 (f 4615862) (z917 f h0 nextStep)

private theorem z1010 : f 3077242 = 1 := by
  rewrite [nextStep 3077242 (by decide) 0 3 (z1008 f h0 nextStep) rfl]
  exact tm_1_0_3 (f 3077241) (z640 f h0 nextStep)

private theorem z1011 : f 9231726 = 0 := by
  rewrite [nextStep 9231726 (by decide) 1 1 (z1009 f h0 nextStep) (z1010 f h0 nextStep)]
  exact tm_2_1_1 (f 9231725) (z962 f h0 nextStep)

private theorem z1012 : f 6154484 = 2 := by
  rewrite [nextStep 6154484 (by decide) 1 3 (z1010 f h0 nextStep) rfl]
  exact tm_1_1_3 (f 6154483) (z939 f h0 nextStep)

private theorem z1013 : f 18463452 = 3 := by
  rewrite [nextStep 18463452 (by decide) 0 2 (z1011 f h0 nextStep) (z1012 f h0 nextStep)]
  exact tm_2_0_2 (f 18463451) (z989 f h0 nextStep)

private theorem z1014 : f 12308968 = 1 := by
  rewrite [nextStep 12308968 (by decide) 2 3 (z1012 f h0 nextStep) rfl]
  exact tm_1_2_3 (f 12308967) (z974 f h0 nextStep)

private theorem z1015 : f 36926904 = 0 := by
  rewrite [nextStep 36926904 (by decide) 3 1 (z1013 f h0 nextStep) (z1014 f h0 nextStep)]
  exact tm_2_3_1 (f 36926903) (z999 f h0 nextStep)

private theorem z1016 : f 24617936 = 2 := by
  rewrite [nextStep 24617936 (by decide) 1 3 (z1014 f h0 nextStep) rfl]
  exact tm_1_1_3 (f 24617935) (z994 f h0 nextStep)

private theorem z1017 : f 73853808 = 3 := by
  rewrite [nextStep 73853808 (by decide) 0 2 (z1015 f h0 nextStep) (z1016 f h0 nextStep)]
  exact tm_2_0_2 (f 73853807) (z1005 f h0 nextStep)

private theorem z1018 : f 49235872 = 0 := by
  rewrite [nextStep 49235872 (by decide) 2 3 (z1016 f h0 nextStep) rfl]
  exact tm_2_2_3 (f 49235871) (z1003 f h0 nextStep)

private theorem z1019 : f 147707616 = 1 := by
  rewrite [nextStep 147707616 (by decide) 3 0 (z1017 f h0 nextStep) (z1018 f h0 nextStep)]
  exact tm_1_3_0 (f 147707615) (z1007 f h0 nextStep)

private theorem z1020 : f 147707617 = 0 := by
  rewrite [nextStep 147707617 (by decide) 3 3 rfl rfl]
  exact tm_2_3_3 (f 147707616) (z1019 f h0 nextStep)

private theorem z1021 : f 73853809 = 0 := by
  rewrite [nextStep 73853809 (by decide) 3 3 rfl rfl]
  exact tm_8_3_3 (f 73853808) (z1017 f h0 nextStep)

private theorem z1022 : f 147707618 = 1 := by
  rewrite [nextStep 147707618 (by decide) 0 3 (z1021 f h0 nextStep) rfl]
  exact tm_1_0_3 (f 147707617) (z1020 f h0 nextStep)

private theorem z1023 : f 49235873 = 1 := by
  rewrite [nextStep 49235873 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 49235872) (z1018 f h0 nextStep)

private theorem z1024 : f 147707619 = 0 := by
  rewrite [nextStep 147707619 (by decide) 3 1 rfl (z1023 f h0 nextStep)]
  exact tm_2_3_1 (f 147707618) (z1022 f h0 nextStep)

private theorem z1025 : f 36926905 = 1 := by
  rewrite [nextStep 36926905 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 36926904) (z1015 f h0 nextStep)

private theorem z1026 : f 73853810 = 2 := by
  rewrite [nextStep 73853810 (by decide) 1 3 (z1025 f h0 nextStep) rfl]
  exact tm_1_1_3 (f 73853809) (z1021 f h0 nextStep)

private theorem z1027 : f 147707620 = 1 := by
  rewrite [nextStep 147707620 (by decide) 2 3 (z1026 f h0 nextStep) rfl]
  exact tm_1_2_3 (f 147707619) (z1024 f h0 nextStep)

private theorem z1028 : f 147707621 = 0 := by
  rewrite [nextStep 147707621 (by decide) 3 3 rfl rfl]
  exact tm_2_3_3 (f 147707620) (z1027 f h0 nextStep)

private theorem z1029 : f 8205979 = 0 := by
  rewrite [nextStep 8205979 (by decide) 3 3 rfl rfl]
  exact tm_2_3_3 (f 8205978) (z977 f h0 nextStep)

private theorem z1030 : f 24617937 = 1 := by
  rewrite [nextStep 24617937 (by decide) 3 0 rfl (z1029 f h0 nextStep)]
  exact tm_4_3_0 (f 24617936) (z1016 f h0 nextStep)

private theorem z1031 : f 73853811 = 0 := by
  rewrite [nextStep 73853811 (by decide) 3 1 rfl (z1030 f h0 nextStep)]
  exact tm_4_3_1 (f 73853810) (z1026 f h0 nextStep)

private theorem z1032 : f 16411958 = 1 := by
  rewrite [nextStep 16411958 (by decide) 0 3 (z1029 f h0 nextStep) rfl]
  exact tm_1_0_3 (f 16411957) (z1002 f h0 nextStep)

private theorem z1033 : f 49235874 = 0 := by
  rewrite [nextStep 49235874 (by decide) 1 1 (z1030 f h0 nextStep) (z1032 f h0 nextStep)]
  exact tm_2_1_1 (f 49235873) (z1023 f h0 nextStep)

private theorem z1034 : f 147707622 = 1 := by
  rewrite [nextStep 147707622 (by decide) 0 0 (z1031 f h0 nextStep) (z1033 f h0 nextStep)]
  exact tm_1_0_0 (f 147707621) (z1028 f h0 nextStep)

private theorem z1035 : f 147707623 = 0 := by
  rewrite [nextStep 147707623 (by decide) 3 3 rfl rfl]
  exact tm_2_3_3 (f 147707622) (z1034 f h0 nextStep)

private theorem z1036 : f 18463453 = 0 := by
  rewrite [nextStep 18463453 (by decide) 3 3 rfl rfl]
  exact tm_8_3_3 (f 18463452) (z1013 f h0 nextStep)

private theorem z1037 : f 36926906 = 2 := by
  rewrite [nextStep 36926906 (by decide) 0 3 (z1036 f h0 nextStep) rfl]
  exact tm_2_0_3 (f 36926905) (z1025 f h0 nextStep)

private theorem z1038 : f 73853812 = 1 := by
  rewrite [nextStep 73853812 (by decide) 2 3 (z1037 f h0 nextStep) rfl]
  exact tm_1_2_3 (f 73853811) (z1031 f h0 nextStep)

private theorem z1039 : f 147707624 = 2 := by
  rewrite [nextStep 147707624 (by decide) 1 3 (z1038 f h0 nextStep) rfl]
  exact tm_1_1_3 (f 147707623) (z1035 f h0 nextStep)

private theorem z1040 : f 49235875 = 1 := by
  rewrite [nextStep 49235875 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 49235874) (z1033 f h0 nextStep)

private theorem z1041 : f 147707625 = 0 := by
  rewrite [nextStep 147707625 (by decide) 3 1 rfl (z1040 f h0 nextStep)]
  exact tm_4_3_1 (f 147707624) (z1039 f h0 nextStep)

private theorem z1042 : f 73853813 = 0 := by
  rewrite [nextStep 73853813 (by decide) 3 3 rfl rfl]
  exact tm_2_3_3 (f 73853812) (z1038 f h0 nextStep)

private theorem z1043 : f 147707626 = 1 := by
  rewrite [nextStep 147707626 (by decide) 0 3 (z1042 f h0 nextStep) rfl]
  exact tm_1_0_3 (f 147707625) (z1041 f h0 nextStep)

private theorem z1044 : f 147707627 = 0 := by
  rewrite [nextStep 147707627 (by decide) 3 3 rfl rfl]
  exact tm_2_3_3 (f 147707626) (z1043 f h0 nextStep)

private theorem z1045 : f 12308969 = 0 := by
  rewrite [nextStep 12308969 (by decide) 3 3 rfl rfl]
  exact tm_2_3_3 (f 12308968) (z1014 f h0 nextStep)

private theorem z1046 : f 36926907 = 1 := by
  rewrite [nextStep 36926907 (by decide) 3 0 rfl (z1045 f h0 nextStep)]
  exact tm_4_3_0 (f 36926906) (z1037 f h0 nextStep)

private theorem z1047 : f 24617938 = 2 := by
  rewrite [nextStep 24617938 (by decide) 0 3 (z1045 f h0 nextStep) rfl]
  exact tm_2_0_3 (f 24617937) (z1030 f h0 nextStep)

private theorem z1048 : f 73853814 = 3 := by
  rewrite [nextStep 73853814 (by decide) 1 2 (z1046 f h0 nextStep) (z1047 f h0 nextStep)]
  exact tm_1_1_2 (f 73853813) (z1042 f h0 nextStep)

private theorem z1049 : f 49235876 = 0 := by
  rewrite [nextStep 49235876 (by decide) 2 3 (z1047 f h0 nextStep) rfl]
  exact tm_2_2_3 (f 49235875) (z1040 f h0 nextStep)

private theorem z1050 : f 147707628 = 1 := by
  rewrite [nextStep 147707628 (by decide) 3 0 (z1048 f h0 nextStep) (z1049 f h0 nextStep)]
  exact tm_1_3_0 (f 147707627) (z1044 f h0 nextStep)

private theorem z1051 : f 147707629 = 0 := by
  rewrite [nextStep 147707629 (by decide) 3 3 rfl rfl]
  exact tm_2_3_3 (f 147707628) (z1050 f h0 nextStep)

private theorem z1052 : f 73853815 = 0 := by
  rewrite [nextStep 73853815 (by decide) 3 3 rfl rfl]
  exact tm_8_3_3 (f 73853814) (z1048 f h0 nextStep)

private theorem z1053 : f 147707630 = 1 := by
  rewrite [nextStep 147707630 (by decide) 0 3 (z1052 f h0 nextStep) rfl]
  exact tm_1_0_3 (f 147707629) (z1051 f h0 nextStep)

private theorem z1054 : f 1823551 = 1 := by
  rewrite [nextStep 1823551 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 1823550) (z805 f h0 nextStep)

private theorem z1055 : f 5470653 = 0 := by
  rewrite [nextStep 5470653 (by decide) 3 1 rfl (z1054 f h0 nextStep)]
  exact tm_2_3_1 (f 5470652) (z980 f h0 nextStep)

private theorem z1056 : f 16411959 = 2 := by
  rewrite [nextStep 16411959 (by decide) 3 0 rfl (z1055 f h0 nextStep)]
  exact tm_2_3_0 (f 16411958) (z1032 f h0 nextStep)

private theorem z1057 : f 49235877 = 1 := by
  rewrite [nextStep 49235877 (by decide) 3 2 rfl (z1056 f h0 nextStep)]
  exact tm_1_3_2 (f 49235876) (z1049 f h0 nextStep)

private theorem z1058 : f 147707631 = 0 := by
  rewrite [nextStep 147707631 (by decide) 3 1 rfl (z1057 f h0 nextStep)]
  exact tm_2_3_1 (f 147707630) (z1053 f h0 nextStep)

private theorem z1059 : f 9231727 = 1 := by
  rewrite [nextStep 9231727 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 9231726) (z1011 f h0 nextStep)

private theorem z1060 : f 18463454 = 2 := by
  rewrite [nextStep 18463454 (by decide) 1 3 (z1059 f h0 nextStep) rfl]
  exact tm_1_1_3 (f 18463453) (z1036 f h0 nextStep)

private theorem z1061 : f 36926908 = 0 := by
  rewrite [nextStep 36926908 (by decide) 2 3 (z1060 f h0 nextStep) rfl]
  exact tm_2_2_3 (f 36926907) (z1046 f h0 nextStep)

private theorem z1062 : f 73853816 = 1 := by
  rewrite [nextStep 73853816 (by decide) 0 3 (z1061 f h0 nextStep) rfl]
  exact tm_1_0_3 (f 73853815) (z1052 f h0 nextStep)

private theorem z1063 : f 147707632 = 2 := by
  rewrite [nextStep 147707632 (by decide) 1 3 (z1062 f h0 nextStep) rfl]
  exact tm_1_1_3 (f 147707631) (z1058 f h0 nextStep)

private theorem z1064 : f 147707633 = 0 := by
  rewrite [nextStep 147707633 (by decide) 3 3 rfl rfl]
  exact tm_4_3_3 (f 147707632) (z1063 f h0 nextStep)

private theorem z1065 : f 24617939 = 0 := by
  rewrite [nextStep 24617939 (by decide) 3 3 rfl rfl]
  exact tm_4_3_3 (f 24617938) (z1047 f h0 nextStep)

private theorem z1066 : f 73853817 = 2 := by
  rewrite [nextStep 73853817 (by decide) 3 0 rfl (z1065 f h0 nextStep)]
  exact tm_2_3_0 (f 73853816) (z1062 f h0 nextStep)

private theorem z1067 : f 49235878 = 2 := by
  rewrite [nextStep 49235878 (by decide) 0 3 (z1065 f h0 nextStep) rfl]
  exact tm_2_0_3 (f 49235877) (z1057 f h0 nextStep)

private theorem z1068 : f 147707634 = 1 := by
  rewrite [nextStep 147707634 (by decide) 2 2 (z1066 f h0 nextStep) (z1067 f h0 nextStep)]
  exact tm_1_2_2 (f 147707633) (z1064 f h0 nextStep)

private theorem z1069 : f 147707635 = 0 := by
  rewrite [nextStep 147707635 (by decide) 3 3 rfl rfl]
  exact tm_2_3_3 (f 147707634) (z1068 f h0 nextStep)

private theorem z1070 : f 36926909 = 1 := by
  rewrite [nextStep 36926909 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 36926908) (z1061 f h0 nextStep)

private theorem z1071 : f 73853818 = 0 := by
  rewrite [nextStep 73853818 (by decide) 1 3 (z1070 f h0 nextStep) rfl]
  exact tm_4_1_3 (f 73853817) (z1066 f h0 nextStep)

private theorem z1072 : f 147707636 = 1 := by
  rewrite [nextStep 147707636 (by decide) 0 3 (z1071 f h0 nextStep) rfl]
  exact tm_1_0_3 (f 147707635) (z1069 f h0 nextStep)

private theorem z1073 : f 49235879 = 0 := by
  rewrite [nextStep 49235879 (by decide) 3 3 rfl rfl]
  exact tm_4_3_3 (f 49235878) (z1067 f h0 nextStep)

private theorem z1074 : f 147707637 = 2 := by
  rewrite [nextStep 147707637 (by decide) 3 0 rfl (z1073 f h0 nextStep)]
  exact tm_2_3_0 (f 147707636) (z1072 f h0 nextStep)

private theorem z1075 : f 73853819 = 1 := by
  rewrite [nextStep 73853819 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 73853818) (z1071 f h0 nextStep)

private theorem z1076 : f 147707638 = 0 := by
  rewrite [nextStep 147707638 (by decide) 1 3 (z1075 f h0 nextStep) rfl]
  exact tm_4_1_3 (f 147707637) (z1074 f h0 nextStep)

private theorem z1077 : f 147707639 = 1 := by
  rewrite [nextStep 147707639 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 147707638) (z1076 f h0 nextStep)

private theorem z1078 : f 2051495 = 1 := by
  rewrite [nextStep 2051495 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 2051494) (z641 f h0 nextStep)

private theorem z1079 : f 6154485 = 0 := by
  rewrite [nextStep 6154485 (by decide) 3 1 rfl (z1078 f h0 nextStep)]
  exact tm_4_3_1 (f 6154484) (z1012 f h0 nextStep)

private theorem z1080 : f 18463455 = 1 := by
  rewrite [nextStep 18463455 (by decide) 3 0 rfl (z1079 f h0 nextStep)]
  exact tm_4_3_0 (f 18463454) (z1060 f h0 nextStep)

private theorem z1081 : f 4102990 = 0 := by
  rewrite [nextStep 4102990 (by decide) 1 3 (z1078 f h0 nextStep) rfl]
  exact tm_4_1_3 (f 4102989) (z973 f h0 nextStep)

private theorem z1082 : f 12308970 = 1 := by
  rewrite [nextStep 12308970 (by decide) 0 0 (z1079 f h0 nextStep) (z1081 f h0 nextStep)]
  exact tm_1_0_0 (f 12308969) (z1045 f h0 nextStep)

private theorem z1083 : f 36926910 = 0 := by
  rewrite [nextStep 36926910 (by decide) 1 1 (z1080 f h0 nextStep) (z1082 f h0 nextStep)]
  exact tm_2_1_1 (f 36926909) (z1070 f h0 nextStep)

private theorem z1084 : f 8205980 = 1 := by
  rewrite [nextStep 8205980 (by decide) 0 3 (z1081 f h0 nextStep) rfl]
  exact tm_1_0_3 (f 8205979) (z1029 f h0 nextStep)

private theorem z1085 : f 24617940 = 2 := by
  rewrite [nextStep 24617940 (by decide) 1 1 (z1082 f h0 nextStep) (z1084 f h0 nextStep)]
  exact tm_1_1_1 (f 24617939) (z1065 f h0 nextStep)

private theorem z1086 : f 73853820 = 3 := by
  rewrite [nextStep 73853820 (by decide) 0 2 (z1083 f h0 nextStep) (z1085 f h0 nextStep)]
  exact tm_2_0_2 (f 73853819) (z1075 f h0 nextStep)

private theorem z1087 : f 16411960 = 0 := by
  rewrite [nextStep 16411960 (by decide) 1 3 (z1084 f h0 nextStep) rfl]
  exact tm_4_1_3 (f 16411959) (z1056 f h0 nextStep)

private theorem z1088 : f 49235880 = 1 := by
  rewrite [nextStep 49235880 (by decide) 2 0 (z1085 f h0 nextStep) (z1087 f h0 nextStep)]
  exact tm_1_2_0 (f 49235879) (z1073 f h0 nextStep)

private theorem z1089 : f 147707640 = 0 := by
  rewrite [nextStep 147707640 (by decide) 3 1 (z1086 f h0 nextStep) (z1088 f h0 nextStep)]
  exact tm_2_3_1 (f 147707639) (z1077 f h0 nextStep)

private theorem z1090 : f 147707641 = 1 := by
  rewrite [nextStep 147707641 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 147707640) (z1089 f h0 nextStep)

private theorem z1091 : f 73853821 = 0 := by
  rewrite [nextStep 73853821 (by decide) 3 3 rfl rfl]
  exact tm_8_3_3 (f 73853820) (z1086 f h0 nextStep)

private theorem z1092 : f 147707642 = 2 := by
  rewrite [nextStep 147707642 (by decide) 0 3 (z1091 f h0 nextStep) rfl]
  exact tm_2_0_3 (f 147707641) (z1090 f h0 nextStep)

private theorem z1093 : f 49235881 = 0 := by
  rewrite [nextStep 49235881 (by decide) 3 3 rfl rfl]
  exact tm_2_3_3 (f 49235880) (z1088 f h0 nextStep)

private theorem z1094 : f 147707643 = 1 := by
  rewrite [nextStep 147707643 (by decide) 3 0 rfl (z1093 f h0 nextStep)]
  exact tm_4_3_0 (f 147707642) (z1092 f h0 nextStep)

private theorem z1095 : f 36926911 = 1 := by
  rewrite [nextStep 36926911 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 36926910) (z1083 f h0 nextStep)

private theorem z1096 : f 73853822 = 2 := by
  rewrite [nextStep 73853822 (by decide) 1 3 (z1095 f h0 nextStep) rfl]
  exact tm_1_1_3 (f 73853821) (z1091 f h0 nextStep)

private theorem z1097 : f 147707644 = 0 := by
  rewrite [nextStep 147707644 (by decide) 2 3 (z1096 f h0 nextStep) rfl]
  exact tm_2_2_3 (f 147707643) (z1094 f h0 nextStep)

private theorem z1098 : f 147707645 = 1 := by
  rewrite [nextStep 147707645 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 147707644) (z1097 f h0 nextStep)

private theorem z1099 : f 24617941 = 0 := by
  rewrite [nextStep 24617941 (by decide) 3 3 rfl rfl]
  exact tm_4_3_3 (f 24617940) (z1085 f h0 nextStep)

private theorem z1100 : f 73853823 = 1 := by
  rewrite [nextStep 73853823 (by decide) 3 0 rfl (z1099 f h0 nextStep)]
  exact tm_4_3_0 (f 73853822) (z1096 f h0 nextStep)

private theorem z1101 : f 49235882 = 1 := by
  rewrite [nextStep 49235882 (by decide) 0 3 (z1099 f h0 nextStep) rfl]
  exact tm_1_0_3 (f 49235881) (z1093 f h0 nextStep)

private theorem z1102 : f 147707646 = 0 := by
  rewrite [nextStep 147707646 (by decide) 1 1 (z1100 f h0 nextStep) (z1101 f h0 nextStep)]
  exact tm_2_1_1 (f 147707645) (z1098 f h0 nextStep)

private theorem z1103 : f 147707647 = 1 := by
  rewrite [nextStep 147707647 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 147707646) (z1102 f h0 nextStep)

private theorem z1104 : f 576983 = 0 := by
  rewrite [nextStep 576983 (by decide) 3 3 rfl rfl]
  exact tm_4_3_3 (f 576982) (z868 f h0 nextStep)

private theorem z1105 : f 1153966 = 1 := by
  rewrite [nextStep 1153966 (by decide) 0 3 (z1104 f h0 nextStep) rfl]
  exact tm_4_0_3 (f 1153965) (z880 f h0 nextStep)

private theorem z1106 : f 2307932 = 0 := by
  rewrite [nextStep 2307932 (by decide) 1 3 (z1105 f h0 nextStep) rfl]
  exact tm_2_1_3 (f 2307931) (z916 f h0 nextStep)

private theorem z1107 : f 4615864 = 2 := by
  rewrite [nextStep 4615864 (by decide) 0 3 (z1106 f h0 nextStep) rfl]
  exact tm_2_0_3 (f 4615863) (z1009 f h0 nextStep)

private theorem z1108 : f 9231728 = 0 := by
  rewrite [nextStep 9231728 (by decide) 2 3 (z1107 f h0 nextStep) rfl]
  exact tm_2_2_3 (f 9231727) (z1059 f h0 nextStep)

private theorem z1109 : f 18463456 = 2 := by
  rewrite [nextStep 18463456 (by decide) 0 3 (z1108 f h0 nextStep) rfl]
  exact tm_2_0_3 (f 18463455) (z1080 f h0 nextStep)

private theorem z1110 : f 36926912 = 0 := by
  rewrite [nextStep 36926912 (by decide) 2 3 (z1109 f h0 nextStep) rfl]
  exact tm_2_2_3 (f 36926911) (z1095 f h0 nextStep)

private theorem z1111 : f 73853824 = 2 := by
  rewrite [nextStep 73853824 (by decide) 0 3 (z1110 f h0 nextStep) rfl]
  exact tm_2_0_3 (f 73853823) (z1100 f h0 nextStep)

private theorem z1112 : f 147707648 = 0 := by
  rewrite [nextStep 147707648 (by decide) 2 3 (z1111 f h0 nextStep) rfl]
  exact tm_2_2_3 (f 147707647) (z1103 f h0 nextStep)

private theorem z1113 : f 16411961 = 1 := by
  rewrite [nextStep 16411961 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 16411960) (z1087 f h0 nextStep)

private theorem z1114 : f 49235883 = 0 := by
  rewrite [nextStep 49235883 (by decide) 3 1 rfl (z1113 f h0 nextStep)]
  exact tm_2_3_1 (f 49235882) (z1101 f h0 nextStep)

private theorem z1115 : f 147707649 = 1 := by
  rewrite [nextStep 147707649 (by decide) 3 0 rfl (z1114 f h0 nextStep)]
  exact tm_1_3_0 (f 147707648) (z1112 f h0 nextStep)

private theorem z1116 : f 73853825 = 0 := by
  rewrite [nextStep 73853825 (by decide) 3 3 rfl rfl]
  exact tm_4_3_3 (f 73853824) (z1111 f h0 nextStep)

private theorem z1117 : f 147707650 = 2 := by
  rewrite [nextStep 147707650 (by decide) 0 3 (z1116 f h0 nextStep) rfl]
  exact tm_2_0_3 (f 147707649) (z1115 f h0 nextStep)

private theorem z1118 : f 147707651 = 0 := by
  rewrite [nextStep 147707651 (by decide) 3 3 rfl rfl]
  exact tm_4_3_3 (f 147707650) (z1117 f h0 nextStep)

private theorem z1119 : f 12308971 = 0 := by
  rewrite [nextStep 12308971 (by decide) 3 3 rfl rfl]
  exact tm_2_3_3 (f 12308970) (z1082 f h0 nextStep)

private theorem z1120 : f 36926913 = 1 := by
  rewrite [nextStep 36926913 (by decide) 3 0 rfl (z1119 f h0 nextStep)]
  exact tm_1_3_0 (f 36926912) (z1110 f h0 nextStep)

private theorem z1121 : f 24617942 = 1 := by
  rewrite [nextStep 24617942 (by decide) 0 3 (z1119 f h0 nextStep) rfl]
  exact tm_1_0_3 (f 24617941) (z1099 f h0 nextStep)

private theorem z1122 : f 73853826 = 2 := by
  rewrite [nextStep 73853826 (by decide) 1 1 (z1120 f h0 nextStep) (z1121 f h0 nextStep)]
  exact tm_1_1_1 (f 73853825) (z1116 f h0 nextStep)

private theorem z1123 : f 49235884 = 2 := by
  rewrite [nextStep 49235884 (by decide) 1 3 (z1121 f h0 nextStep) rfl]
  exact tm_1_1_3 (f 49235883) (z1114 f h0 nextStep)

private theorem z1124 : f 147707652 = 1 := by
  rewrite [nextStep 147707652 (by decide) 2 2 (z1122 f h0 nextStep) (z1123 f h0 nextStep)]
  exact tm_1_2_2 (f 147707651) (z1118 f h0 nextStep)

private theorem z1125 : f 147707653 = 0 := by
  rewrite [nextStep 147707653 (by decide) 3 3 rfl rfl]
  exact tm_2_3_3 (f 147707652) (z1124 f h0 nextStep)

private theorem z1126 : f 73853827 = 0 := by
  rewrite [nextStep 73853827 (by decide) 3 3 rfl rfl]
  exact tm_4_3_3 (f 73853826) (z1122 f h0 nextStep)

private theorem z1127 : f 147707654 = 1 := by
  rewrite [nextStep 147707654 (by decide) 0 3 (z1126 f h0 nextStep) rfl]
  exact tm_1_0_3 (f 147707653) (z1125 f h0 nextStep)

private theorem z1128 : f 49235885 = 0 := by
  rewrite [nextStep 49235885 (by decide) 3 3 rfl rfl]
  exact tm_4_3_3 (f 49235884) (z1123 f h0 nextStep)

private theorem z1129 : f 147707655 = 2 := by
  rewrite [nextStep 147707655 (by decide) 3 0 rfl (z1128 f h0 nextStep)]
  exact tm_2_3_0 (f 147707654) (z1127 f h0 nextStep)

private theorem z1130 : f 18463457 = 0 := by
  rewrite [nextStep 18463457 (by decide) 3 3 rfl rfl]
  exact tm_4_3_3 (f 18463456) (z1109 f h0 nextStep)

private theorem z1131 : f 36926914 = 2 := by
  rewrite [nextStep 36926914 (by decide) 0 3 (z1130 f h0 nextStep) rfl]
  exact tm_2_0_3 (f 36926913) (z1120 f h0 nextStep)

private theorem z1132 : f 73853828 = 1 := by
  rewrite [nextStep 73853828 (by decide) 2 3 (z1131 f h0 nextStep) rfl]
  exact tm_1_2_3 (f 73853827) (z1126 f h0 nextStep)

private theorem z1133 : f 147707656 = 0 := by
  rewrite [nextStep 147707656 (by decide) 1 3 (z1132 f h0 nextStep) rfl]
  exact tm_4_1_3 (f 147707655) (z1129 f h0 nextStep)

private theorem z1134 : f 147707657 = 1 := by
  rewrite [nextStep 147707657 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 147707656) (z1133 f h0 nextStep)

private theorem z1135 : f 2735327 = 0 := by
  rewrite [nextStep 2735327 (by decide) 3 3 rfl rfl]
  exact tm_4_3_3 (f 2735326) (z976 f h0 nextStep)

private theorem z1136 : f 8205981 = 2 := by
  rewrite [nextStep 8205981 (by decide) 3 0 rfl (z1135 f h0 nextStep)]
  exact tm_2_3_0 (f 8205980) (z1084 f h0 nextStep)

private theorem z1137 : f 24617943 = 0 := by
  rewrite [nextStep 24617943 (by decide) 3 2 rfl (z1136 f h0 nextStep)]
  exact tm_2_3_2 (f 24617942) (z1121 f h0 nextStep)

private theorem z1138 : f 73853829 = 2 := by
  rewrite [nextStep 73853829 (by decide) 3 0 rfl (z1137 f h0 nextStep)]
  exact tm_2_3_0 (f 73853828) (z1132 f h0 nextStep)

private theorem z1139 : f 5470654 = 1 := by
  rewrite [nextStep 5470654 (by decide) 0 3 (z1135 f h0 nextStep) rfl]
  exact tm_1_0_3 (f 5470653) (z1055 f h0 nextStep)

private theorem z1140 : f 16411962 = 0 := by
  rewrite [nextStep 16411962 (by decide) 2 1 (z1136 f h0 nextStep) (z1139 f h0 nextStep)]
  exact tm_2_2_1 (f 16411961) (z1113 f h0 nextStep)

private theorem z1141 : f 49235886 = 1 := by
  rewrite [nextStep 49235886 (by decide) 0 0 (z1137 f h0 nextStep) (z1140 f h0 nextStep)]
  exact tm_1_0_0 (f 49235885) (z1128 f h0 nextStep)

private theorem z1142 : f 147707658 = 0 := by
  rewrite [nextStep 147707658 (by decide) 2 1 (z1138 f h0 nextStep) (z1141 f h0 nextStep)]
  exact tm_2_2_1 (f 147707657) (z1134 f h0 nextStep)

private theorem z1143 : f 147707659 = 1 := by
  rewrite [nextStep 147707659 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 147707658) (z1142 f h0 nextStep)

private theorem z1144 : f 36926915 = 0 := by
  rewrite [nextStep 36926915 (by decide) 3 3 rfl rfl]
  exact tm_4_3_3 (f 36926914) (z1131 f h0 nextStep)

private theorem z1145 : f 73853830 = 1 := by
  rewrite [nextStep 73853830 (by decide) 0 3 (z1144 f h0 nextStep) rfl]
  exact tm_4_0_3 (f 73853829) (z1138 f h0 nextStep)

private theorem z1146 : f 147707660 = 0 := by
  rewrite [nextStep 147707660 (by decide) 1 3 (z1145 f h0 nextStep) rfl]
  exact tm_2_1_3 (f 147707659) (z1143 f h0 nextStep)

private theorem z1147 : f 49235887 = 0 := by
  rewrite [nextStep 49235887 (by decide) 3 3 rfl rfl]
  exact tm_2_3_3 (f 49235886) (z1141 f h0 nextStep)

private theorem z1148 : f 147707661 = 1 := by
  rewrite [nextStep 147707661 (by decide) 3 0 rfl (z1147 f h0 nextStep)]
  exact tm_1_3_0 (f 147707660) (z1146 f h0 nextStep)

private theorem z1149 : f 73853831 = 0 := by
  rewrite [nextStep 73853831 (by decide) 3 3 rfl rfl]
  exact tm_2_3_3 (f 73853830) (z1145 f h0 nextStep)

private theorem z1150 : f 147707662 = 2 := by
  rewrite [nextStep 147707662 (by decide) 0 3 (z1149 f h0 nextStep) rfl]
  exact tm_2_0_3 (f 147707661) (z1148 f h0 nextStep)

private theorem z1151 : f 147707663 = 0 := by
  rewrite [nextStep 147707663 (by decide) 3 3 rfl rfl]
  exact tm_4_3_3 (f 147707662) (z1150 f h0 nextStep)

private theorem z1152 : f 3077243 = 0 := by
  rewrite [nextStep 3077243 (by decide) 3 3 rfl rfl]
  exact tm_2_3_3 (f 3077242) (z1010 f h0 nextStep)

private theorem z1153 : f 9231729 = 1 := by
  rewrite [nextStep 9231729 (by decide) 3 0 rfl (z1152 f h0 nextStep)]
  exact tm_1_3_0 (f 9231728) (z1108 f h0 nextStep)

private theorem z1154 : f 6154486 = 1 := by
  rewrite [nextStep 6154486 (by decide) 0 3 (z1152 f h0 nextStep) rfl]
  exact tm_1_0_3 (f 6154485) (z1079 f h0 nextStep)

private theorem z1155 : f 18463458 = 2 := by
  rewrite [nextStep 18463458 (by decide) 1 1 (z1153 f h0 nextStep) (z1154 f h0 nextStep)]
  exact tm_1_1_1 (f 18463457) (z1130 f h0 nextStep)

private theorem z1156 : f 12308972 = 2 := by
  rewrite [nextStep 12308972 (by decide) 1 3 (z1154 f h0 nextStep) rfl]
  exact tm_1_1_3 (f 12308971) (z1119 f h0 nextStep)

private theorem z1157 : f 36926916 = 1 := by
  rewrite [nextStep 36926916 (by decide) 2 2 (z1155 f h0 nextStep) (z1156 f h0 nextStep)]
  exact tm_1_2_2 (f 36926915) (z1144 f h0 nextStep)

private theorem z1158 : f 24617944 = 1 := by
  rewrite [nextStep 24617944 (by decide) 2 3 (z1156 f h0 nextStep) rfl]
  exact tm_1_2_3 (f 24617943) (z1137 f h0 nextStep)

private theorem z1159 : f 73853832 = 2 := by
  rewrite [nextStep 73853832 (by decide) 1 1 (z1157 f h0 nextStep) (z1158 f h0 nextStep)]
  exact tm_1_1_1 (f 73853831) (z1149 f h0 nextStep)

private theorem z1160 : f 49235888 = 2 := by
  rewrite [nextStep 49235888 (by decide) 1 3 (z1158 f h0 nextStep) rfl]
  exact tm_1_1_3 (f 49235887) (z1147 f h0 nextStep)

private theorem z1161 : f 147707664 = 1 := by
  rewrite [nextStep 147707664 (by decide) 2 2 (z1159 f h0 nextStep) (z1160 f h0 nextStep)]
  exact tm_1_2_2 (f 147707663) (z1151 f h0 nextStep)

private theorem z1162 : f 147707665 = 0 := by
  rewrite [nextStep 147707665 (by decide) 3 3 rfl rfl]
  exact tm_2_3_3 (f 147707664) (z1161 f h0 nextStep)

private theorem z1163 : f 73853833 = 0 := by
  rewrite [nextStep 73853833 (by decide) 3 3 rfl rfl]
  exact tm_4_3_3 (f 73853832) (z1159 f h0 nextStep)

private theorem z1164 : f 147707666 = 1 := by
  rewrite [nextStep 147707666 (by decide) 0 3 (z1163 f h0 nextStep) rfl]
  exact tm_1_0_3 (f 147707665) (z1162 f h0 nextStep)

private theorem z1165 : f 16411963 = 1 := by
  rewrite [nextStep 16411963 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 16411962) (z1140 f h0 nextStep)

private theorem z1166 : f 49235889 = 0 := by
  rewrite [nextStep 49235889 (by decide) 3 1 rfl (z1165 f h0 nextStep)]
  exact tm_4_3_1 (f 49235888) (z1160 f h0 nextStep)

private theorem z1167 : f 147707667 = 2 := by
  rewrite [nextStep 147707667 (by decide) 3 0 rfl (z1166 f h0 nextStep)]
  exact tm_2_3_0 (f 147707666) (z1164 f h0 nextStep)

private theorem z1168 : f 36926917 = 0 := by
  rewrite [nextStep 36926917 (by decide) 3 3 rfl rfl]
  exact tm_2_3_3 (f 36926916) (z1157 f h0 nextStep)

private theorem z1169 : f 73853834 = 1 := by
  rewrite [nextStep 73853834 (by decide) 0 3 (z1168 f h0 nextStep) rfl]
  exact tm_1_0_3 (f 73853833) (z1163 f h0 nextStep)

private theorem z1170 : f 147707668 = 0 := by
  rewrite [nextStep 147707668 (by decide) 1 3 (z1169 f h0 nextStep) rfl]
  exact tm_4_1_3 (f 147707667) (z1167 f h0 nextStep)

private theorem z1171 : f 147707669 = 1 := by
  rewrite [nextStep 147707669 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 147707668) (z1170 f h0 nextStep)

private theorem z1172 : f 24617945 = 0 := by
  rewrite [nextStep 24617945 (by decide) 3 3 rfl rfl]
  exact tm_2_3_3 (f 24617944) (z1158 f h0 nextStep)

private theorem z1173 : f 73853835 = 2 := by
  rewrite [nextStep 73853835 (by decide) 3 0 rfl (z1172 f h0 nextStep)]
  exact tm_2_3_0 (f 73853834) (z1169 f h0 nextStep)

private theorem z1174 : f 49235890 = 1 := by
  rewrite [nextStep 49235890 (by decide) 0 3 (z1172 f h0 nextStep) rfl]
  exact tm_1_0_3 (f 49235889) (z1166 f h0 nextStep)

private theorem z1175 : f 147707670 = 0 := by
  rewrite [nextStep 147707670 (by decide) 2 1 (z1173 f h0 nextStep) (z1174 f h0 nextStep)]
  exact tm_2_2_1 (f 147707669) (z1171 f h0 nextStep)

private theorem z1176 : f 147707671 = 1 := by
  rewrite [nextStep 147707671 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 147707670) (z1175 f h0 nextStep)

private theorem z1177 : f 18463459 = 0 := by
  rewrite [nextStep 18463459 (by decide) 3 3 rfl rfl]
  exact tm_4_3_3 (f 18463458) (z1155 f h0 nextStep)

private theorem z1178 : f 36926918 = 1 := by
  rewrite [nextStep 36926918 (by decide) 0 3 (z1177 f h0 nextStep) rfl]
  exact tm_1_0_3 (f 36926917) (z1168 f h0 nextStep)

private theorem z1179 : f 73853836 = 0 := by
  rewrite [nextStep 73853836 (by decide) 1 3 (z1178 f h0 nextStep) rfl]
  exact tm_4_1_3 (f 73853835) (z1173 f h0 nextStep)

private theorem z1180 : f 147707672 = 2 := by
  rewrite [nextStep 147707672 (by decide) 0 3 (z1179 f h0 nextStep) rfl]
  exact tm_2_0_3 (f 147707671) (z1176 f h0 nextStep)

private theorem z1181 : f 49235891 = 0 := by
  rewrite [nextStep 49235891 (by decide) 3 3 rfl rfl]
  exact tm_2_3_3 (f 49235890) (z1174 f h0 nextStep)

private theorem z1182 : f 147707673 = 1 := by
  rewrite [nextStep 147707673 (by decide) 3 0 rfl (z1181 f h0 nextStep)]
  exact tm_4_3_0 (f 147707672) (z1180 f h0 nextStep)

private theorem z1183 : f 73853837 = 1 := by
  rewrite [nextStep 73853837 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 73853836) (z1179 f h0 nextStep)

private theorem z1184 : f 147707674 = 0 := by
  rewrite [nextStep 147707674 (by decide) 1 3 (z1183 f h0 nextStep) rfl]
  exact tm_2_1_3 (f 147707673) (z1182 f h0 nextStep)

private theorem z1185 : f 147707675 = 1 := by
  rewrite [nextStep 147707675 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 147707674) (z1184 f h0 nextStep)

private theorem z1186 : f 4102991 = 1 := by
  rewrite [nextStep 4102991 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 4102990) (z1081 f h0 nextStep)

private theorem z1187 : f 12308973 = 0 := by
  rewrite [nextStep 12308973 (by decide) 3 1 rfl (z1186 f h0 nextStep)]
  exact tm_4_3_1 (f 12308972) (z1156 f h0 nextStep)

private theorem z1188 : f 36926919 = 2 := by
  rewrite [nextStep 36926919 (by decide) 3 0 rfl (z1187 f h0 nextStep)]
  exact tm_2_3_0 (f 36926918) (z1178 f h0 nextStep)

private theorem z1189 : f 8205982 = 0 := by
  rewrite [nextStep 8205982 (by decide) 1 3 (z1186 f h0 nextStep) rfl]
  exact tm_4_1_3 (f 8205981) (z1136 f h0 nextStep)

private theorem z1190 : f 24617946 = 1 := by
  rewrite [nextStep 24617946 (by decide) 0 0 (z1187 f h0 nextStep) (z1189 f h0 nextStep)]
  exact tm_1_0_0 (f 24617945) (z1172 f h0 nextStep)

private theorem z1191 : f 73853838 = 0 := by
  rewrite [nextStep 73853838 (by decide) 2 1 (z1188 f h0 nextStep) (z1190 f h0 nextStep)]
  exact tm_2_2_1 (f 73853837) (z1183 f h0 nextStep)

private theorem z1192 : f 16411964 = 2 := by
  rewrite [nextStep 16411964 (by decide) 0 3 (z1189 f h0 nextStep) rfl]
  exact tm_2_0_3 (f 16411963) (z1165 f h0 nextStep)

private theorem z1193 : f 49235892 = 3 := by
  rewrite [nextStep 49235892 (by decide) 1 2 (z1190 f h0 nextStep) (z1192 f h0 nextStep)]
  exact tm_1_1_2 (f 49235891) (z1181 f h0 nextStep)

private theorem z1194 : f 147707676 = 2 := by
  rewrite [nextStep 147707676 (by decide) 0 3 (z1191 f h0 nextStep) (z1193 f h0 nextStep)]
  exact tm_2_0_3 (f 147707675) (z1185 f h0 nextStep)

private theorem z1195 : f 147707677 = 0 := by
  rewrite [nextStep 147707677 (by decide) 3 3 rfl rfl]
  exact tm_4_3_3 (f 147707676) (z1194 f h0 nextStep)

private theorem z1196 : f 73853839 = 1 := by
  rewrite [nextStep 73853839 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 73853838) (z1191 f h0 nextStep)

private theorem z1197 : f 147707678 = 2 := by
  rewrite [nextStep 147707678 (by decide) 1 3 (z1196 f h0 nextStep) rfl]
  exact tm_1_1_3 (f 147707677) (z1195 f h0 nextStep)

private theorem z1198 : f 49235893 = 0 := by
  rewrite [nextStep 49235893 (by decide) 3 3 rfl rfl]
  exact tm_8_3_3 (f 49235892) (z1193 f h0 nextStep)

private theorem z1199 : f 147707679 = 1 := by
  rewrite [nextStep 147707679 (by decide) 3 0 rfl (z1198 f h0 nextStep)]
  exact tm_4_3_0 (f 147707678) (z1197 f h0 nextStep)

private theorem z1200 : f 4615865 = 0 := by
  rewrite [nextStep 4615865 (by decide) 3 3 rfl rfl]
  exact tm_4_3_3 (f 4615864) (z1107 f h0 nextStep)

private theorem z1201 : f 9231730 = 2 := by
  rewrite [nextStep 9231730 (by decide) 0 3 (z1200 f h0 nextStep) rfl]
  exact tm_2_0_3 (f 9231729) (z1153 f h0 nextStep)

private theorem z1202 : f 18463460 = 1 := by
  rewrite [nextStep 18463460 (by decide) 2 3 (z1201 f h0 nextStep) rfl]
  exact tm_1_2_3 (f 18463459) (z1177 f h0 nextStep)

private theorem z1203 : f 36926920 = 0 := by
  rewrite [nextStep 36926920 (by decide) 1 3 (z1202 f h0 nextStep) rfl]
  exact tm_4_1_3 (f 36926919) (z1188 f h0 nextStep)

private theorem z1204 : f 73853840 = 2 := by
  rewrite [nextStep 73853840 (by decide) 0 3 (z1203 f h0 nextStep) rfl]
  exact tm_2_0_3 (f 73853839) (z1196 f h0 nextStep)

private theorem z1205 : f 147707680 = 0 := by
  rewrite [nextStep 147707680 (by decide) 2 3 (z1204 f h0 nextStep) rfl]
  exact tm_2_2_3 (f 147707679) (z1199 f h0 nextStep)

private theorem z1206 : f 147707681 = 1 := by
  rewrite [nextStep 147707681 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 147707680) (z1205 f h0 nextStep)

private theorem z1207 : f 24617947 = 0 := by
  rewrite [nextStep 24617947 (by decide) 3 3 rfl rfl]
  exact tm_2_3_3 (f 24617946) (z1190 f h0 nextStep)

private theorem z1208 : f 73853841 = 1 := by
  rewrite [nextStep 73853841 (by decide) 3 0 rfl (z1207 f h0 nextStep)]
  exact tm_4_3_0 (f 73853840) (z1204 f h0 nextStep)

private theorem z1209 : f 49235894 = 1 := by
  rewrite [nextStep 49235894 (by decide) 0 3 (z1207 f h0 nextStep) rfl]
  exact tm_1_0_3 (f 49235893) (z1198 f h0 nextStep)

private theorem z1210 : f 147707682 = 0 := by
  rewrite [nextStep 147707682 (by decide) 1 1 (z1208 f h0 nextStep) (z1209 f h0 nextStep)]
  exact tm_2_1_1 (f 147707681) (z1206 f h0 nextStep)

private theorem z1211 : f 147707683 = 1 := by
  rewrite [nextStep 147707683 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 147707682) (z1210 f h0 nextStep)

private theorem z1212 : f 36926921 = 1 := by
  rewrite [nextStep 36926921 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 36926920) (z1203 f h0 nextStep)

private theorem z1213 : f 73853842 = 0 := by
  rewrite [nextStep 73853842 (by decide) 1 3 (z1212 f h0 nextStep) rfl]
  exact tm_2_1_3 (f 73853841) (z1208 f h0 nextStep)

private theorem z1214 : f 147707684 = 2 := by
  rewrite [nextStep 147707684 (by decide) 0 3 (z1213 f h0 nextStep) rfl]
  exact tm_2_0_3 (f 147707683) (z1211 f h0 nextStep)

private theorem z1215 : f 5470655 = 0 := by
  rewrite [nextStep 5470655 (by decide) 3 3 rfl rfl]
  exact tm_2_3_3 (f 5470654) (z1139 f h0 nextStep)

private theorem z1216 : f 16411965 = 1 := by
  rewrite [nextStep 16411965 (by decide) 3 0 rfl (z1215 f h0 nextStep)]
  exact tm_4_3_0 (f 16411964) (z1192 f h0 nextStep)

private theorem z1217 : f 49235895 = 0 := by
  rewrite [nextStep 49235895 (by decide) 3 1 rfl (z1216 f h0 nextStep)]
  exact tm_2_3_1 (f 49235894) (z1209 f h0 nextStep)

private theorem z1218 : f 147707685 = 1 := by
  rewrite [nextStep 147707685 (by decide) 3 0 rfl (z1217 f h0 nextStep)]
  exact tm_4_3_0 (f 147707684) (z1214 f h0 nextStep)

private theorem z1219 : f 73853843 = 1 := by
  rewrite [nextStep 73853843 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 73853842) (z1213 f h0 nextStep)

private theorem z1220 : f 147707686 = 0 := by
  rewrite [nextStep 147707686 (by decide) 1 3 (z1219 f h0 nextStep) rfl]
  exact tm_2_1_3 (f 147707685) (z1218 f h0 nextStep)

private theorem z1221 : f 147707687 = 1 := by
  rewrite [nextStep 147707687 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 147707686) (z1220 f h0 nextStep)

private theorem z1222 : f 6154487 = 0 := by
  rewrite [nextStep 6154487 (by decide) 3 3 rfl rfl]
  exact tm_2_3_3 (f 6154486) (z1154 f h0 nextStep)

private theorem z1223 : f 18463461 = 2 := by
  rewrite [nextStep 18463461 (by decide) 3 0 rfl (z1222 f h0 nextStep)]
  exact tm_2_3_0 (f 18463460) (z1202 f h0 nextStep)

private theorem z1224 : f 12308974 = 1 := by
  rewrite [nextStep 12308974 (by decide) 0 3 (z1222 f h0 nextStep) rfl]
  exact tm_1_0_3 (f 12308973) (z1187 f h0 nextStep)

private theorem z1225 : f 36926922 = 0 := by
  rewrite [nextStep 36926922 (by decide) 2 1 (z1223 f h0 nextStep) (z1224 f h0 nextStep)]
  exact tm_2_2_1 (f 36926921) (z1212 f h0 nextStep)

private theorem z1226 : f 24617948 = 2 := by
  rewrite [nextStep 24617948 (by decide) 1 3 (z1224 f h0 nextStep) rfl]
  exact tm_1_1_3 (f 24617947) (z1207 f h0 nextStep)

private theorem z1227 : f 73853844 = 3 := by
  rewrite [nextStep 73853844 (by decide) 0 2 (z1225 f h0 nextStep) (z1226 f h0 nextStep)]
  exact tm_2_0_2 (f 73853843) (z1219 f h0 nextStep)

private theorem z1228 : f 49235896 = 1 := by
  rewrite [nextStep 49235896 (by decide) 2 3 (z1226 f h0 nextStep) rfl]
  exact tm_1_2_3 (f 49235895) (z1217 f h0 nextStep)

private theorem z1229 : f 147707688 = 0 := by
  rewrite [nextStep 147707688 (by decide) 3 1 (z1227 f h0 nextStep) (z1228 f h0 nextStep)]
  exact tm_2_3_1 (f 147707687) (z1221 f h0 nextStep)

private theorem z1230 : f 147707689 = 1 := by
  rewrite [nextStep 147707689 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 147707688) (z1229 f h0 nextStep)

private theorem z1231 : f 73853845 = 0 := by
  rewrite [nextStep 73853845 (by decide) 3 3 rfl rfl]
  exact tm_8_3_3 (f 73853844) (z1227 f h0 nextStep)

private theorem z1232 : f 147707690 = 2 := by
  rewrite [nextStep 147707690 (by decide) 0 3 (z1231 f h0 nextStep) rfl]
  exact tm_2_0_3 (f 147707689) (z1230 f h0 nextStep)

private theorem z1233 : f 49235897 = 0 := by
  rewrite [nextStep 49235897 (by decide) 3 3 rfl rfl]
  exact tm_2_3_3 (f 49235896) (z1228 f h0 nextStep)

private theorem z1234 : f 147707691 = 1 := by
  rewrite [nextStep 147707691 (by decide) 3 0 rfl (z1233 f h0 nextStep)]
  exact tm_4_3_0 (f 147707690) (z1232 f h0 nextStep)

private theorem z1235 : f 36926923 = 1 := by
  rewrite [nextStep 36926923 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 36926922) (z1225 f h0 nextStep)

private theorem z1236 : f 73853846 = 2 := by
  rewrite [nextStep 73853846 (by decide) 1 3 (z1235 f h0 nextStep) rfl]
  exact tm_1_1_3 (f 73853845) (z1231 f h0 nextStep)

private theorem z1237 : f 147707692 = 0 := by
  rewrite [nextStep 147707692 (by decide) 2 3 (z1236 f h0 nextStep) rfl]
  exact tm_2_2_3 (f 147707691) (z1234 f h0 nextStep)

private theorem z1238 : f 147707693 = 1 := by
  rewrite [nextStep 147707693 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 147707692) (z1237 f h0 nextStep)

private theorem z1239 : f 8205983 = 1 := by
  rewrite [nextStep 8205983 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 8205982) (z1189 f h0 nextStep)

private theorem z1240 : f 24617949 = 0 := by
  rewrite [nextStep 24617949 (by decide) 3 1 rfl (z1239 f h0 nextStep)]
  exact tm_4_3_1 (f 24617948) (z1226 f h0 nextStep)

private theorem z1241 : f 73853847 = 1 := by
  rewrite [nextStep 73853847 (by decide) 3 0 rfl (z1240 f h0 nextStep)]
  exact tm_4_3_0 (f 73853846) (z1236 f h0 nextStep)

private theorem z1242 : f 16411966 = 0 := by
  rewrite [nextStep 16411966 (by decide) 1 3 (z1239 f h0 nextStep) rfl]
  exact tm_2_1_3 (f 16411965) (z1216 f h0 nextStep)

private theorem z1243 : f 49235898 = 1 := by
  rewrite [nextStep 49235898 (by decide) 0 0 (z1240 f h0 nextStep) (z1242 f h0 nextStep)]
  exact tm_1_0_0 (f 49235897) (z1233 f h0 nextStep)

private theorem z1244 : f 147707694 = 0 := by
  rewrite [nextStep 147707694 (by decide) 1 1 (z1241 f h0 nextStep) (z1243 f h0 nextStep)]
  exact tm_2_1_1 (f 147707693) (z1238 f h0 nextStep)

private theorem z1245 : f 147707695 = 1 := by
  rewrite [nextStep 147707695 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 147707694) (z1244 f h0 nextStep)

private theorem z1246 : f 9231731 = 0 := by
  rewrite [nextStep 9231731 (by decide) 3 3 rfl rfl]
  exact tm_4_3_3 (f 9231730) (z1201 f h0 nextStep)

private theorem z1247 : f 18463462 = 1 := by
  rewrite [nextStep 18463462 (by decide) 0 3 (z1246 f h0 nextStep) rfl]
  exact tm_4_0_3 (f 18463461) (z1223 f h0 nextStep)

private theorem z1248 : f 36926924 = 0 := by
  rewrite [nextStep 36926924 (by decide) 1 3 (z1247 f h0 nextStep) rfl]
  exact tm_2_1_3 (f 36926923) (z1235 f h0 nextStep)

private theorem z1249 : f 73853848 = 2 := by
  rewrite [nextStep 73853848 (by decide) 0 3 (z1248 f h0 nextStep) rfl]
  exact tm_2_0_3 (f 73853847) (z1241 f h0 nextStep)

private theorem z1250 : f 147707696 = 0 := by
  rewrite [nextStep 147707696 (by decide) 2 3 (z1249 f h0 nextStep) rfl]
  exact tm_2_2_3 (f 147707695) (z1245 f h0 nextStep)

private theorem z1251 : f 49235899 = 0 := by
  rewrite [nextStep 49235899 (by decide) 3 3 rfl rfl]
  exact tm_2_3_3 (f 49235898) (z1243 f h0 nextStep)

private theorem z1252 : f 147707697 = 1 := by
  rewrite [nextStep 147707697 (by decide) 3 0 rfl (z1251 f h0 nextStep)]
  exact tm_1_3_0 (f 147707696) (z1250 f h0 nextStep)

private theorem z1253 : f 73853849 = 0 := by
  rewrite [nextStep 73853849 (by decide) 3 3 rfl rfl]
  exact tm_4_3_3 (f 73853848) (z1249 f h0 nextStep)

private theorem z1254 : f 147707698 = 2 := by
  rewrite [nextStep 147707698 (by decide) 0 3 (z1253 f h0 nextStep) rfl]
  exact tm_2_0_3 (f 147707697) (z1252 f h0 nextStep)

private theorem z1255 : f 147707699 = 0 := by
  rewrite [nextStep 147707699 (by decide) 3 3 rfl rfl]
  exact tm_4_3_3 (f 147707698) (z1254 f h0 nextStep)

private theorem z1256 : f 12308975 = 0 := by
  rewrite [nextStep 12308975 (by decide) 3 3 rfl rfl]
  exact tm_2_3_3 (f 12308974) (z1224 f h0 nextStep)

private theorem z1257 : f 36926925 = 1 := by
  rewrite [nextStep 36926925 (by decide) 3 0 rfl (z1256 f h0 nextStep)]
  exact tm_1_3_0 (f 36926924) (z1248 f h0 nextStep)

private theorem z1258 : f 24617950 = 1 := by
  rewrite [nextStep 24617950 (by decide) 0 3 (z1256 f h0 nextStep) rfl]
  exact tm_1_0_3 (f 24617949) (z1240 f h0 nextStep)

private theorem z1259 : f 73853850 = 2 := by
  rewrite [nextStep 73853850 (by decide) 1 1 (z1257 f h0 nextStep) (z1258 f h0 nextStep)]
  exact tm_1_1_1 (f 73853849) (z1253 f h0 nextStep)

private theorem z1260 : f 49235900 = 2 := by
  rewrite [nextStep 49235900 (by decide) 1 3 (z1258 f h0 nextStep) rfl]
  exact tm_1_1_3 (f 49235899) (z1251 f h0 nextStep)

private theorem z1261 : f 147707700 = 1 := by
  rewrite [nextStep 147707700 (by decide) 2 2 (z1259 f h0 nextStep) (z1260 f h0 nextStep)]
  exact tm_1_2_2 (f 147707699) (z1255 f h0 nextStep)

private theorem z1262 : f 147707701 = 0 := by
  rewrite [nextStep 147707701 (by decide) 3 3 rfl rfl]
  exact tm_2_3_3 (f 147707700) (z1261 f h0 nextStep)

private theorem z1263 : f 73853851 = 0 := by
  rewrite [nextStep 73853851 (by decide) 3 3 rfl rfl]
  exact tm_4_3_3 (f 73853850) (z1259 f h0 nextStep)

private theorem z1264 : f 147707702 = 1 := by
  rewrite [nextStep 147707702 (by decide) 0 3 (z1263 f h0 nextStep) rfl]
  exact tm_1_0_3 (f 147707701) (z1262 f h0 nextStep)

private theorem z1265 : f 16411967 = 1 := by
  rewrite [nextStep 16411967 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 16411966) (z1242 f h0 nextStep)

private theorem z1266 : f 49235901 = 0 := by
  rewrite [nextStep 49235901 (by decide) 3 1 rfl (z1265 f h0 nextStep)]
  exact tm_4_3_1 (f 49235900) (z1260 f h0 nextStep)

private theorem z1267 : f 147707703 = 2 := by
  rewrite [nextStep 147707703 (by decide) 3 0 rfl (z1266 f h0 nextStep)]
  exact tm_2_3_0 (f 147707702) (z1264 f h0 nextStep)

private theorem z1268 : f 18463463 = 0 := by
  rewrite [nextStep 18463463 (by decide) 3 3 rfl rfl]
  exact tm_2_3_3 (f 18463462) (z1247 f h0 nextStep)

private theorem z1269 : f 36926926 = 2 := by
  rewrite [nextStep 36926926 (by decide) 0 3 (z1268 f h0 nextStep) rfl]
  exact tm_2_0_3 (f 36926925) (z1257 f h0 nextStep)

private theorem z1270 : f 73853852 = 1 := by
  rewrite [nextStep 73853852 (by decide) 2 3 (z1269 f h0 nextStep) rfl]
  exact tm_1_2_3 (f 73853851) (z1263 f h0 nextStep)

private theorem z1271 : f 147707704 = 0 := by
  rewrite [nextStep 147707704 (by decide) 1 3 (z1270 f h0 nextStep) rfl]
  exact tm_4_1_3 (f 147707703) (z1267 f h0 nextStep)

private theorem z1272 : f 147707705 = 1 := by
  rewrite [nextStep 147707705 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 147707704) (z1271 f h0 nextStep)

private theorem z1273 : f 24617951 = 0 := by
  rewrite [nextStep 24617951 (by decide) 3 3 rfl rfl]
  exact tm_2_3_3 (f 24617950) (z1258 f h0 nextStep)

private theorem z1274 : f 73853853 = 2 := by
  rewrite [nextStep 73853853 (by decide) 3 0 rfl (z1273 f h0 nextStep)]
  exact tm_2_3_0 (f 73853852) (z1270 f h0 nextStep)

private theorem z1275 : f 49235902 = 1 := by
  rewrite [nextStep 49235902 (by decide) 0 3 (z1273 f h0 nextStep) rfl]
  exact tm_1_0_3 (f 49235901) (z1266 f h0 nextStep)

private theorem z1276 : f 147707706 = 0 := by
  rewrite [nextStep 147707706 (by decide) 2 1 (z1274 f h0 nextStep) (z1275 f h0 nextStep)]
  exact tm_2_2_1 (f 147707705) (z1272 f h0 nextStep)

private theorem z1277 : f 147707707 = 1 := by
  rewrite [nextStep 147707707 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 147707706) (z1276 f h0 nextStep)

private theorem z1278 : f 36926927 = 0 := by
  rewrite [nextStep 36926927 (by decide) 3 3 rfl rfl]
  exact tm_4_3_3 (f 36926926) (z1269 f h0 nextStep)

private theorem z1279 : f 73853854 = 1 := by
  rewrite [nextStep 73853854 (by decide) 0 3 (z1278 f h0 nextStep) rfl]
  exact tm_4_0_3 (f 73853853) (z1274 f h0 nextStep)

private theorem z1280 : f 147707708 = 0 := by
  rewrite [nextStep 147707708 (by decide) 1 3 (z1279 f h0 nextStep) rfl]
  exact tm_2_1_3 (f 147707707) (z1277 f h0 nextStep)

private theorem z1281 : f 49235903 = 0 := by
  rewrite [nextStep 49235903 (by decide) 3 3 rfl rfl]
  exact tm_2_3_3 (f 49235902) (z1275 f h0 nextStep)

private theorem z1282 : f 147707709 = 1 := by
  rewrite [nextStep 147707709 (by decide) 3 0 rfl (z1281 f h0 nextStep)]
  exact tm_1_3_0 (f 147707708) (z1280 f h0 nextStep)

private theorem z1283 : f 73853855 = 0 := by
  rewrite [nextStep 73853855 (by decide) 3 3 rfl rfl]
  exact tm_2_3_3 (f 73853854) (z1279 f h0 nextStep)

private theorem z1284 : f 147707710 = 2 := by
  rewrite [nextStep 147707710 (by decide) 0 3 (z1283 f h0 nextStep) rfl]
  exact tm_2_0_3 (f 147707709) (z1282 f h0 nextStep)

private theorem z1285 : f 147707711 = 0 := by
  rewrite [nextStep 147707711 (by decide) 3 3 rfl rfl]
  exact tm_4_3_3 (f 147707710) (z1284 f h0 nextStep)

private theorem z1286 : f 28493 = 1 := by
  rewrite [nextStep 28493 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 28492) (z461 f h0 nextStep)

private theorem z1287 : f 85479 = 0 := by
  rewrite [nextStep 85479 (by decide) 3 1 rfl (z1286 f h0 nextStep)]
  exact tm_2_3_1 (f 85478) (z464 f h0 nextStep)

private theorem z1288 : f 256437 = 1 := by
  rewrite [nextStep 256437 (by decide) 3 0 rfl (z1287 f h0 nextStep)]
  exact tm_4_3_0 (f 256436) (z470 f h0 nextStep)

private theorem z1289 : f 769311 = 0 := by
  rewrite [nextStep 769311 (by decide) 3 1 rfl (z1288 f h0 nextStep)]
  exact tm_2_3_1 (f 769310) (z630 f h0 nextStep)

private theorem z1290 : f 2307933 = 1 := by
  rewrite [nextStep 2307933 (by decide) 3 0 rfl (z1289 f h0 nextStep)]
  exact tm_1_3_0 (f 2307932) (z1106 f h0 nextStep)

private theorem z1291 : f 56986 = 0 := by
  rewrite [nextStep 56986 (by decide) 1 3 (z1286 f h0 nextStep) rfl]
  exact tm_2_1_3 (f 56985) (z522 f h0 nextStep)

private theorem z1292 : f 170958 = 1 := by
  rewrite [nextStep 170958 (by decide) 0 0 (z1287 f h0 nextStep) (z1291 f h0 nextStep)]
  exact tm_1_0_0 (f 170957) (z526 f h0 nextStep)

private theorem z1293 : f 512874 = 0 := by
  rewrite [nextStep 512874 (by decide) 1 1 (z1288 f h0 nextStep) (z1292 f h0 nextStep)]
  exact tm_2_1_1 (f 512873) (z529 f h0 nextStep)

private theorem z1294 : f 1538622 = 1 := by
  rewrite [nextStep 1538622 (by decide) 0 0 (z1289 f h0 nextStep) (z1293 f h0 nextStep)]
  exact tm_1_0_0 (f 1538621) (z1008 f h0 nextStep)

private theorem z1295 : f 4615866 = 2 := by
  rewrite [nextStep 4615866 (by decide) 1 1 (z1290 f h0 nextStep) (z1294 f h0 nextStep)]
  exact tm_1_1_1 (f 4615865) (z1200 f h0 nextStep)

private theorem z1296 : f 113972 = 2 := by
  rewrite [nextStep 113972 (by decide) 0 3 (z1291 f h0 nextStep) rfl]
  exact tm_2_0_3 (f 113971) (z567 f h0 nextStep)

private theorem z1297 : f 341916 = 3 := by
  rewrite [nextStep 341916 (by decide) 1 2 (z1292 f h0 nextStep) (z1296 f h0 nextStep)]
  exact tm_1_1_2 (f 341915) (z533 f h0 nextStep)

private theorem z1298 : f 1025748 = 2 := by
  rewrite [nextStep 1025748 (by decide) 0 3 (z1293 f h0 nextStep) (z1297 f h0 nextStep)]
  exact tm_2_0_3 (f 1025747) (z639 f h0 nextStep)

private theorem z1299 : f 3077244 = 3 := by
  rewrite [nextStep 3077244 (by decide) 1 2 (z1294 f h0 nextStep) (z1298 f h0 nextStep)]
  exact tm_1_1_2 (f 3077243) (z1152 f h0 nextStep)

private theorem z1300 : f 9231732 = 1 := by
  rewrite [nextStep 9231732 (by decide) 2 3 (z1295 f h0 nextStep) (z1299 f h0 nextStep)]
  exact tm_1_2_3 (f 9231731) (z1246 f h0 nextStep)

private theorem z1301 : f 227944 = 0 := by
  rewrite [nextStep 227944 (by decide) 2 3 (z1296 f h0 nextStep) rfl]
  exact tm_2_2_3 (f 227943) (z604 f h0 nextStep)

private theorem z1302 : f 683832 = 1 := by
  rewrite [nextStep 683832 (by decide) 3 0 (z1297 f h0 nextStep) (z1301 f h0 nextStep)]
  exact tm_1_3_0 (f 683831) (z621 f h0 nextStep)

private theorem z1303 : f 2051496 = 0 := by
  rewrite [nextStep 2051496 (by decide) 2 1 (z1298 f h0 nextStep) (z1302 f h0 nextStep)]
  exact tm_2_2_1 (f 2051495) (z1078 f h0 nextStep)

private theorem z1304 : f 6154488 = 1 := by
  rewrite [nextStep 6154488 (by decide) 3 0 (z1299 f h0 nextStep) (z1303 f h0 nextStep)]
  exact tm_1_3_0 (f 6154487) (z1222 f h0 nextStep)

private theorem z1305 : f 18463464 = 2 := by
  rewrite [nextStep 18463464 (by decide) 1 1 (z1300 f h0 nextStep) (z1304 f h0 nextStep)]
  exact tm_1_1_1 (f 18463463) (z1268 f h0 nextStep)

private theorem z1306 : f 455888 = 1 := by
  rewrite [nextStep 455888 (by decide) 0 3 (z1301 f h0 nextStep) rfl]
  exact tm_1_0_3 (f 455887) (z689 f h0 nextStep)

private theorem z1307 : f 1367664 = 2 := by
  rewrite [nextStep 1367664 (by decide) 1 1 (z1302 f h0 nextStep) (z1306 f h0 nextStep)]
  exact tm_1_1_1 (f 1367663) (z972 f h0 nextStep)

private theorem z1308 : f 4102992 = 3 := by
  rewrite [nextStep 4102992 (by decide) 0 2 (z1303 f h0 nextStep) (z1307 f h0 nextStep)]
  exact tm_2_0_2 (f 4102991) (z1186 f h0 nextStep)

private theorem z1309 : f 12308976 = 2 := by
  rewrite [nextStep 12308976 (by decide) 1 3 (z1304 f h0 nextStep) (z1308 f h0 nextStep)]
  exact tm_1_1_3 (f 12308975) (z1256 f h0 nextStep)

private theorem z1310 : f 36926928 = 1 := by
  rewrite [nextStep 36926928 (by decide) 2 2 (z1305 f h0 nextStep) (z1309 f h0 nextStep)]
  exact tm_1_2_2 (f 36926927) (z1278 f h0 nextStep)

private theorem z1311 : f 911776 = 0 := by
  rewrite [nextStep 911776 (by decide) 1 3 (z1306 f h0 nextStep) rfl]
  exact tm_4_1_3 (f 911775) (z753 f h0 nextStep)

private theorem z1312 : f 2735328 = 1 := by
  rewrite [nextStep 2735328 (by decide) 2 0 (z1307 f h0 nextStep) (z1311 f h0 nextStep)]
  exact tm_1_2_0 (f 2735327) (z1135 f h0 nextStep)

private theorem z1313 : f 8205984 = 0 := by
  rewrite [nextStep 8205984 (by decide) 3 1 (z1308 f h0 nextStep) (z1312 f h0 nextStep)]
  exact tm_2_3_1 (f 8205983) (z1239 f h0 nextStep)

private theorem z1314 : f 24617952 = 1 := by
  rewrite [nextStep 24617952 (by decide) 2 0 (z1309 f h0 nextStep) (z1313 f h0 nextStep)]
  exact tm_1_2_0 (f 24617951) (z1273 f h0 nextStep)

private theorem z1315 : f 73853856 = 2 := by
  rewrite [nextStep 73853856 (by decide) 1 1 (z1310 f h0 nextStep) (z1314 f h0 nextStep)]
  exact tm_1_1_1 (f 73853855) (z1283 f h0 nextStep)

private theorem z1316 : f 1823552 = 2 := by
  rewrite [nextStep 1823552 (by decide) 0 3 (z1311 f h0 nextStep) rfl]
  exact tm_2_0_3 (f 1823551) (z1054 f h0 nextStep)

private theorem z1317 : f 5470656 = 3 := by
  rewrite [nextStep 5470656 (by decide) 1 2 (z1312 f h0 nextStep) (z1316 f h0 nextStep)]
  exact tm_1_1_2 (f 5470655) (z1215 f h0 nextStep)

private theorem z1318 : f 16411968 = 2 := by
  rewrite [nextStep 16411968 (by decide) 0 3 (z1313 f h0 nextStep) (z1317 f h0 nextStep)]
  exact tm_2_0_3 (f 16411967) (z1265 f h0 nextStep)

private theorem z1319 : f 49235904 = 3 := by
  rewrite [nextStep 49235904 (by decide) 1 2 (z1314 f h0 nextStep) (z1318 f h0 nextStep)]
  exact tm_1_1_2 (f 49235903) (z1281 f h0 nextStep)

private theorem z1320 : f 147707712 = 1 := by
  rewrite [nextStep 147707712 (by decide) 2 3 (z1315 f h0 nextStep) (z1319 f h0 nextStep)]
  exact tm_1_2_3 (f 147707711) (z1285 f h0 nextStep)

private theorem z1321 : f 147707713 = 0 := by
  rewrite [nextStep 147707713 (by decide) 3 3 rfl rfl]
  exact tm_2_3_3 (f 147707712) (z1320 f h0 nextStep)

private theorem z1322 : f 73853857 = 0 := by
  rewrite [nextStep 73853857 (by decide) 3 3 rfl rfl]
  exact tm_4_3_3 (f 73853856) (z1315 f h0 nextStep)

private theorem z1323 : f 147707714 = 1 := by
  rewrite [nextStep 147707714 (by decide) 0 3 (z1322 f h0 nextStep) rfl]
  exact tm_1_0_3 (f 147707713) (z1321 f h0 nextStep)

private theorem z1324 : f 49235905 = 0 := by
  rewrite [nextStep 49235905 (by decide) 3 3 rfl rfl]
  exact tm_8_3_3 (f 49235904) (z1319 f h0 nextStep)

private theorem z1325 : f 147707715 = 2 := by
  rewrite [nextStep 147707715 (by decide) 3 0 rfl (z1324 f h0 nextStep)]
  exact tm_2_3_0 (f 147707714) (z1323 f h0 nextStep)

private theorem z1326 : f 36926929 = 0 := by
  rewrite [nextStep 36926929 (by decide) 3 3 rfl rfl]
  exact tm_2_3_3 (f 36926928) (z1310 f h0 nextStep)

private theorem z1327 : f 73853858 = 1 := by
  rewrite [nextStep 73853858 (by decide) 0 3 (z1326 f h0 nextStep) rfl]
  exact tm_1_0_3 (f 73853857) (z1322 f h0 nextStep)

private theorem z1328 : f 147707716 = 0 := by
  rewrite [nextStep 147707716 (by decide) 1 3 (z1327 f h0 nextStep) rfl]
  exact tm_4_1_3 (f 147707715) (z1325 f h0 nextStep)

private theorem z1329 : f 147707717 = 1 := by
  rewrite [nextStep 147707717 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 147707716) (z1328 f h0 nextStep)

private theorem z1330 : f 24617953 = 0 := by
  rewrite [nextStep 24617953 (by decide) 3 3 rfl rfl]
  exact tm_2_3_3 (f 24617952) (z1314 f h0 nextStep)

private theorem z1331 : f 73853859 = 2 := by
  rewrite [nextStep 73853859 (by decide) 3 0 rfl (z1330 f h0 nextStep)]
  exact tm_2_3_0 (f 73853858) (z1327 f h0 nextStep)

private theorem z1332 : f 49235906 = 1 := by
  rewrite [nextStep 49235906 (by decide) 0 3 (z1330 f h0 nextStep) rfl]
  exact tm_1_0_3 (f 49235905) (z1324 f h0 nextStep)

private theorem z1333 : f 147707718 = 0 := by
  rewrite [nextStep 147707718 (by decide) 2 1 (z1331 f h0 nextStep) (z1332 f h0 nextStep)]
  exact tm_2_2_1 (f 147707717) (z1329 f h0 nextStep)

private theorem z1334 : f 147707719 = 1 := by
  rewrite [nextStep 147707719 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 147707718) (z1333 f h0 nextStep)

private theorem z1335 : f 18463465 = 0 := by
  rewrite [nextStep 18463465 (by decide) 3 3 rfl rfl]
  exact tm_4_3_3 (f 18463464) (z1305 f h0 nextStep)

private theorem z1336 : f 36926930 = 1 := by
  rewrite [nextStep 36926930 (by decide) 0 3 (z1335 f h0 nextStep) rfl]
  exact tm_1_0_3 (f 36926929) (z1326 f h0 nextStep)

private theorem z1337 : f 73853860 = 0 := by
  rewrite [nextStep 73853860 (by decide) 1 3 (z1336 f h0 nextStep) rfl]
  exact tm_4_1_3 (f 73853859) (z1331 f h0 nextStep)

private theorem z1338 : f 147707720 = 2 := by
  rewrite [nextStep 147707720 (by decide) 0 3 (z1337 f h0 nextStep) rfl]
  exact tm_2_0_3 (f 147707719) (z1334 f h0 nextStep)

private theorem z1339 : f 16411969 = 0 := by
  rewrite [nextStep 16411969 (by decide) 3 3 rfl rfl]
  exact tm_4_3_3 (f 16411968) (z1318 f h0 nextStep)

private theorem z1340 : f 49235907 = 2 := by
  rewrite [nextStep 49235907 (by decide) 3 0 rfl (z1339 f h0 nextStep)]
  exact tm_2_3_0 (f 49235906) (z1332 f h0 nextStep)

private theorem z1341 : f 147707721 = 0 := by
  rewrite [nextStep 147707721 (by decide) 3 2 rfl (z1340 f h0 nextStep)]
  exact tm_4_3_2 (f 147707720) (z1338 f h0 nextStep)

private theorem z1342 : f 73853861 = 1 := by
  rewrite [nextStep 73853861 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 73853860) (z1337 f h0 nextStep)

private theorem z1343 : f 147707722 = 2 := by
  rewrite [nextStep 147707722 (by decide) 1 3 (z1342 f h0 nextStep) rfl]
  exact tm_1_1_3 (f 147707721) (z1341 f h0 nextStep)

private theorem z1344 : f 147707723 = 0 := by
  rewrite [nextStep 147707723 (by decide) 3 3 rfl rfl]
  exact tm_4_3_3 (f 147707722) (z1343 f h0 nextStep)

private theorem z1345 : f 12308977 = 0 := by
  rewrite [nextStep 12308977 (by decide) 3 3 rfl rfl]
  exact tm_4_3_3 (f 12308976) (z1309 f h0 nextStep)

private theorem z1346 : f 36926931 = 2 := by
  rewrite [nextStep 36926931 (by decide) 3 0 rfl (z1345 f h0 nextStep)]
  exact tm_2_3_0 (f 36926930) (z1336 f h0 nextStep)

private theorem z1347 : f 24617954 = 1 := by
  rewrite [nextStep 24617954 (by decide) 0 3 (z1345 f h0 nextStep) rfl]
  exact tm_1_0_3 (f 24617953) (z1330 f h0 nextStep)

private theorem z1348 : f 73853862 = 0 := by
  rewrite [nextStep 73853862 (by decide) 2 1 (z1346 f h0 nextStep) (z1347 f h0 nextStep)]
  exact tm_2_2_1 (f 73853861) (z1342 f h0 nextStep)

private theorem z1349 : f 49235908 = 0 := by
  rewrite [nextStep 49235908 (by decide) 1 3 (z1347 f h0 nextStep) rfl]
  exact tm_4_1_3 (f 49235907) (z1340 f h0 nextStep)

private theorem z1350 : f 147707724 = 1 := by
  rewrite [nextStep 147707724 (by decide) 0 0 (z1348 f h0 nextStep) (z1349 f h0 nextStep)]
  exact tm_1_0_0 (f 147707723) (z1344 f h0 nextStep)

private theorem z1351 : f 147707725 = 0 := by
  rewrite [nextStep 147707725 (by decide) 3 3 rfl rfl]
  exact tm_2_3_3 (f 147707724) (z1350 f h0 nextStep)

private theorem z1352 : f 73853863 = 1 := by
  rewrite [nextStep 73853863 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 73853862) (z1348 f h0 nextStep)

private theorem z1353 : f 147707726 = 2 := by
  rewrite [nextStep 147707726 (by decide) 1 3 (z1352 f h0 nextStep) rfl]
  exact tm_1_1_3 (f 147707725) (z1351 f h0 nextStep)

private theorem z1354 : f 49235909 = 1 := by
  rewrite [nextStep 49235909 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 49235908) (z1349 f h0 nextStep)

private theorem z1355 : f 147707727 = 0 := by
  rewrite [nextStep 147707727 (by decide) 3 1 rfl (z1354 f h0 nextStep)]
  exact tm_4_3_1 (f 147707726) (z1353 f h0 nextStep)

private theorem z1356 : f 9231733 = 0 := by
  rewrite [nextStep 9231733 (by decide) 3 3 rfl rfl]
  exact tm_2_3_3 (f 9231732) (z1300 f h0 nextStep)

private theorem z1357 : f 18463466 = 1 := by
  rewrite [nextStep 18463466 (by decide) 0 3 (z1356 f h0 nextStep) rfl]
  exact tm_1_0_3 (f 18463465) (z1335 f h0 nextStep)

private theorem z1358 : f 36926932 = 0 := by
  rewrite [nextStep 36926932 (by decide) 1 3 (z1357 f h0 nextStep) rfl]
  exact tm_4_1_3 (f 36926931) (z1346 f h0 nextStep)

private theorem z1359 : f 73853864 = 2 := by
  rewrite [nextStep 73853864 (by decide) 0 3 (z1358 f h0 nextStep) rfl]
  exact tm_2_0_3 (f 73853863) (z1352 f h0 nextStep)

private theorem z1360 : f 147707728 = 1 := by
  rewrite [nextStep 147707728 (by decide) 2 3 (z1359 f h0 nextStep) rfl]
  exact tm_1_2_3 (f 147707727) (z1355 f h0 nextStep)

private theorem z1361 : f 147707729 = 0 := by
  rewrite [nextStep 147707729 (by decide) 3 3 rfl rfl]
  exact tm_2_3_3 (f 147707728) (z1360 f h0 nextStep)

private theorem z1362 : f 8205985 = 1 := by
  rewrite [nextStep 8205985 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 8205984) (z1313 f h0 nextStep)

private theorem z1363 : f 24617955 = 0 := by
  rewrite [nextStep 24617955 (by decide) 3 1 rfl (z1362 f h0 nextStep)]
  exact tm_2_3_1 (f 24617954) (z1347 f h0 nextStep)

private theorem z1364 : f 73853865 = 1 := by
  rewrite [nextStep 73853865 (by decide) 3 0 rfl (z1363 f h0 nextStep)]
  exact tm_4_3_0 (f 73853864) (z1359 f h0 nextStep)

private theorem z1365 : f 16411970 = 2 := by
  rewrite [nextStep 16411970 (by decide) 1 3 (z1362 f h0 nextStep) rfl]
  exact tm_1_1_3 (f 16411969) (z1339 f h0 nextStep)

private theorem z1366 : f 49235910 = 3 := by
  rewrite [nextStep 49235910 (by decide) 0 2 (z1363 f h0 nextStep) (z1365 f h0 nextStep)]
  exact tm_2_0_2 (f 49235909) (z1354 f h0 nextStep)

private theorem z1367 : f 147707730 = 2 := by
  rewrite [nextStep 147707730 (by decide) 1 3 (z1364 f h0 nextStep) (z1366 f h0 nextStep)]
  exact tm_1_1_3 (f 147707729) (z1361 f h0 nextStep)

private theorem z1368 : f 147707731 = 0 := by
  rewrite [nextStep 147707731 (by decide) 3 3 rfl rfl]
  exact tm_4_3_3 (f 147707730) (z1367 f h0 nextStep)

private theorem z1369 : f 36926933 = 1 := by
  rewrite [nextStep 36926933 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 36926932) (z1358 f h0 nextStep)

private theorem z1370 : f 73853866 = 0 := by
  rewrite [nextStep 73853866 (by decide) 1 3 (z1369 f h0 nextStep) rfl]
  exact tm_2_1_3 (f 73853865) (z1364 f h0 nextStep)

private theorem z1371 : f 147707732 = 1 := by
  rewrite [nextStep 147707732 (by decide) 0 3 (z1370 f h0 nextStep) rfl]
  exact tm_1_0_3 (f 147707731) (z1368 f h0 nextStep)

private theorem z1372 : f 49235911 = 0 := by
  rewrite [nextStep 49235911 (by decide) 3 3 rfl rfl]
  exact tm_8_3_3 (f 49235910) (z1366 f h0 nextStep)

private theorem z1373 : f 147707733 = 2 := by
  rewrite [nextStep 147707733 (by decide) 3 0 rfl (z1372 f h0 nextStep)]
  exact tm_2_3_0 (f 147707732) (z1371 f h0 nextStep)

private theorem z1374 : f 73853867 = 1 := by
  rewrite [nextStep 73853867 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 73853866) (z1370 f h0 nextStep)

private theorem z1375 : f 147707734 = 0 := by
  rewrite [nextStep 147707734 (by decide) 1 3 (z1374 f h0 nextStep) rfl]
  exact tm_4_1_3 (f 147707733) (z1373 f h0 nextStep)

private theorem z1376 : f 147707735 = 1 := by
  rewrite [nextStep 147707735 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 147707734) (z1375 f h0 nextStep)

private theorem z1377 : f 6154489 = 0 := by
  rewrite [nextStep 6154489 (by decide) 3 3 rfl rfl]
  exact tm_2_3_3 (f 6154488) (z1304 f h0 nextStep)

private theorem z1378 : f 18463467 = 2 := by
  rewrite [nextStep 18463467 (by decide) 3 0 rfl (z1377 f h0 nextStep)]
  exact tm_2_3_0 (f 18463466) (z1357 f h0 nextStep)

private theorem z1379 : f 12308978 = 1 := by
  rewrite [nextStep 12308978 (by decide) 0 3 (z1377 f h0 nextStep) rfl]
  exact tm_1_0_3 (f 12308977) (z1345 f h0 nextStep)

private theorem z1380 : f 36926934 = 0 := by
  rewrite [nextStep 36926934 (by decide) 2 1 (z1378 f h0 nextStep) (z1379 f h0 nextStep)]
  exact tm_2_2_1 (f 36926933) (z1369 f h0 nextStep)

private theorem z1381 : f 24617956 = 2 := by
  rewrite [nextStep 24617956 (by decide) 1 3 (z1379 f h0 nextStep) rfl]
  exact tm_1_1_3 (f 24617955) (z1363 f h0 nextStep)

private theorem z1382 : f 73853868 = 3 := by
  rewrite [nextStep 73853868 (by decide) 0 2 (z1380 f h0 nextStep) (z1381 f h0 nextStep)]
  exact tm_2_0_2 (f 73853867) (z1374 f h0 nextStep)

private theorem z1383 : f 49235912 = 1 := by
  rewrite [nextStep 49235912 (by decide) 2 3 (z1381 f h0 nextStep) rfl]
  exact tm_1_2_3 (f 49235911) (z1372 f h0 nextStep)

private theorem z1384 : f 147707736 = 0 := by
  rewrite [nextStep 147707736 (by decide) 3 1 (z1382 f h0 nextStep) (z1383 f h0 nextStep)]
  exact tm_2_3_1 (f 147707735) (z1376 f h0 nextStep)

private theorem z1385 : f 147707737 = 1 := by
  rewrite [nextStep 147707737 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 147707736) (z1384 f h0 nextStep)

private theorem z1386 : f 73853869 = 0 := by
  rewrite [nextStep 73853869 (by decide) 3 3 rfl rfl]
  exact tm_8_3_3 (f 73853868) (z1382 f h0 nextStep)

private theorem z1387 : f 147707738 = 2 := by
  rewrite [nextStep 147707738 (by decide) 0 3 (z1386 f h0 nextStep) rfl]
  exact tm_2_0_3 (f 147707737) (z1385 f h0 nextStep)

private theorem z1388 : f 5470657 = 0 := by
  rewrite [nextStep 5470657 (by decide) 3 3 rfl rfl]
  exact tm_8_3_3 (f 5470656) (z1317 f h0 nextStep)

private theorem z1389 : f 16411971 = 1 := by
  rewrite [nextStep 16411971 (by decide) 3 0 rfl (z1388 f h0 nextStep)]
  exact tm_4_3_0 (f 16411970) (z1365 f h0 nextStep)

private theorem z1390 : f 49235913 = 0 := by
  rewrite [nextStep 49235913 (by decide) 3 1 rfl (z1389 f h0 nextStep)]
  exact tm_2_3_1 (f 49235912) (z1383 f h0 nextStep)

private theorem z1391 : f 147707739 = 1 := by
  rewrite [nextStep 147707739 (by decide) 3 0 rfl (z1390 f h0 nextStep)]
  exact tm_4_3_0 (f 147707738) (z1387 f h0 nextStep)

private theorem z1392 : f 36926935 = 1 := by
  rewrite [nextStep 36926935 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 36926934) (z1380 f h0 nextStep)

private theorem z1393 : f 73853870 = 2 := by
  rewrite [nextStep 73853870 (by decide) 1 3 (z1392 f h0 nextStep) rfl]
  exact tm_1_1_3 (f 73853869) (z1386 f h0 nextStep)

private theorem z1394 : f 147707740 = 0 := by
  rewrite [nextStep 147707740 (by decide) 2 3 (z1393 f h0 nextStep) rfl]
  exact tm_2_2_3 (f 147707739) (z1391 f h0 nextStep)

private theorem z1395 : f 147707741 = 1 := by
  rewrite [nextStep 147707741 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 147707740) (z1394 f h0 nextStep)

private theorem z1396 : f 24617957 = 0 := by
  rewrite [nextStep 24617957 (by decide) 3 3 rfl rfl]
  exact tm_4_3_3 (f 24617956) (z1381 f h0 nextStep)

private theorem z1397 : f 73853871 = 1 := by
  rewrite [nextStep 73853871 (by decide) 3 0 rfl (z1396 f h0 nextStep)]
  exact tm_4_3_0 (f 73853870) (z1393 f h0 nextStep)

private theorem z1398 : f 49235914 = 1 := by
  rewrite [nextStep 49235914 (by decide) 0 3 (z1396 f h0 nextStep) rfl]
  exact tm_1_0_3 (f 49235913) (z1390 f h0 nextStep)

private theorem z1399 : f 147707742 = 0 := by
  rewrite [nextStep 147707742 (by decide) 1 1 (z1397 f h0 nextStep) (z1398 f h0 nextStep)]
  exact tm_2_1_1 (f 147707741) (z1395 f h0 nextStep)

private theorem z1400 : f 147707743 = 1 := by
  rewrite [nextStep 147707743 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 147707742) (z1399 f h0 nextStep)

private theorem z1401 : f 4615867 = 0 := by
  rewrite [nextStep 4615867 (by decide) 3 3 rfl rfl]
  exact tm_4_3_3 (f 4615866) (z1295 f h0 nextStep)

private theorem z1402 : f 9231734 = 1 := by
  rewrite [nextStep 9231734 (by decide) 0 3 (z1401 f h0 nextStep) rfl]
  exact tm_1_0_3 (f 9231733) (z1356 f h0 nextStep)

private theorem z1403 : f 18463468 = 0 := by
  rewrite [nextStep 18463468 (by decide) 1 3 (z1402 f h0 nextStep) rfl]
  exact tm_4_1_3 (f 18463467) (z1378 f h0 nextStep)

private theorem z1404 : f 36926936 = 2 := by
  rewrite [nextStep 36926936 (by decide) 0 3 (z1403 f h0 nextStep) rfl]
  exact tm_2_0_3 (f 36926935) (z1392 f h0 nextStep)

private theorem z1405 : f 73853872 = 0 := by
  rewrite [nextStep 73853872 (by decide) 2 3 (z1404 f h0 nextStep) rfl]
  exact tm_2_2_3 (f 73853871) (z1397 f h0 nextStep)

private theorem z1406 : f 147707744 = 2 := by
  rewrite [nextStep 147707744 (by decide) 0 3 (z1405 f h0 nextStep) rfl]
  exact tm_2_0_3 (f 147707743) (z1400 f h0 nextStep)

private theorem z1407 : f 49235915 = 0 := by
  rewrite [nextStep 49235915 (by decide) 3 3 rfl rfl]
  exact tm_2_3_3 (f 49235914) (z1398 f h0 nextStep)

private theorem z1408 : f 147707745 = 1 := by
  rewrite [nextStep 147707745 (by decide) 3 0 rfl (z1407 f h0 nextStep)]
  exact tm_4_3_0 (f 147707744) (z1406 f h0 nextStep)

private theorem z1409 : f 73853873 = 1 := by
  rewrite [nextStep 73853873 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 73853872) (z1405 f h0 nextStep)

private theorem z1410 : f 147707746 = 0 := by
  rewrite [nextStep 147707746 (by decide) 1 3 (z1409 f h0 nextStep) rfl]
  exact tm_2_1_3 (f 147707745) (z1408 f h0 nextStep)

private theorem z1411 : f 147707747 = 1 := by
  rewrite [nextStep 147707747 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 147707746) (z1410 f h0 nextStep)

private theorem z1412 : f 4102993 = 0 := by
  rewrite [nextStep 4102993 (by decide) 3 3 rfl rfl]
  exact tm_8_3_3 (f 4102992) (z1308 f h0 nextStep)

private theorem z1413 : f 12308979 = 2 := by
  rewrite [nextStep 12308979 (by decide) 3 0 rfl (z1412 f h0 nextStep)]
  exact tm_2_3_0 (f 12308978) (z1379 f h0 nextStep)

private theorem z1414 : f 36926937 = 0 := by
  rewrite [nextStep 36926937 (by decide) 3 2 rfl (z1413 f h0 nextStep)]
  exact tm_4_3_2 (f 36926936) (z1404 f h0 nextStep)

private theorem z1415 : f 8205986 = 2 := by
  rewrite [nextStep 8205986 (by decide) 0 3 (z1412 f h0 nextStep) rfl]
  exact tm_2_0_3 (f 8205985) (z1362 f h0 nextStep)

private theorem z1416 : f 24617958 = 1 := by
  rewrite [nextStep 24617958 (by decide) 2 2 (z1413 f h0 nextStep) (z1415 f h0 nextStep)]
  exact tm_1_2_2 (f 24617957) (z1396 f h0 nextStep)

private theorem z1417 : f 73853874 = 2 := by
  rewrite [nextStep 73853874 (by decide) 0 1 (z1414 f h0 nextStep) (z1416 f h0 nextStep)]
  exact tm_2_0_1 (f 73853873) (z1409 f h0 nextStep)

private theorem z1418 : f 16411972 = 0 := by
  rewrite [nextStep 16411972 (by decide) 2 3 (z1415 f h0 nextStep) rfl]
  exact tm_2_2_3 (f 16411971) (z1389 f h0 nextStep)

private theorem z1419 : f 49235916 = 2 := by
  rewrite [nextStep 49235916 (by decide) 1 0 (z1416 f h0 nextStep) (z1418 f h0 nextStep)]
  exact tm_1_1_0 (f 49235915) (z1407 f h0 nextStep)

private theorem z1420 : f 147707748 = 0 := by
  rewrite [nextStep 147707748 (by decide) 2 2 (z1417 f h0 nextStep) (z1419 f h0 nextStep)]
  exact tm_2_2_2 (f 147707747) (z1411 f h0 nextStep)

private theorem z1421 : f 147707749 = 1 := by
  rewrite [nextStep 147707749 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 147707748) (z1420 f h0 nextStep)

private theorem z1422 : f 73853875 = 0 := by
  rewrite [nextStep 73853875 (by decide) 3 3 rfl rfl]
  exact tm_4_3_3 (f 73853874) (z1417 f h0 nextStep)

private theorem z1423 : f 147707750 = 2 := by
  rewrite [nextStep 147707750 (by decide) 0 3 (z1422 f h0 nextStep) rfl]
  exact tm_2_0_3 (f 147707749) (z1421 f h0 nextStep)

private theorem z1424 : f 49235917 = 0 := by
  rewrite [nextStep 49235917 (by decide) 3 3 rfl rfl]
  exact tm_4_3_3 (f 49235916) (z1419 f h0 nextStep)

private theorem z1425 : f 147707751 = 1 := by
  rewrite [nextStep 147707751 (by decide) 3 0 rfl (z1424 f h0 nextStep)]
  exact tm_4_3_0 (f 147707750) (z1423 f h0 nextStep)

private theorem z1426 : f 18463469 = 1 := by
  rewrite [nextStep 18463469 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 18463468) (z1403 f h0 nextStep)

private theorem z1427 : f 36926938 = 2 := by
  rewrite [nextStep 36926938 (by decide) 1 3 (z1426 f h0 nextStep) rfl]
  exact tm_1_1_3 (f 36926937) (z1414 f h0 nextStep)

private theorem z1428 : f 73853876 = 1 := by
  rewrite [nextStep 73853876 (by decide) 2 3 (z1427 f h0 nextStep) rfl]
  exact tm_1_2_3 (f 73853875) (z1422 f h0 nextStep)

private theorem z1429 : f 147707752 = 0 := by
  rewrite [nextStep 147707752 (by decide) 1 3 (z1428 f h0 nextStep) rfl]
  exact tm_2_1_3 (f 147707751) (z1425 f h0 nextStep)

private theorem z1430 : f 147707753 = 1 := by
  rewrite [nextStep 147707753 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 147707752) (z1429 f h0 nextStep)

private theorem z1431 : f 24617959 = 0 := by
  rewrite [nextStep 24617959 (by decide) 3 3 rfl rfl]
  exact tm_2_3_3 (f 24617958) (z1416 f h0 nextStep)

private theorem z1432 : f 73853877 = 2 := by
  rewrite [nextStep 73853877 (by decide) 3 0 rfl (z1431 f h0 nextStep)]
  exact tm_2_3_0 (f 73853876) (z1428 f h0 nextStep)

private theorem z1433 : f 49235918 = 1 := by
  rewrite [nextStep 49235918 (by decide) 0 3 (z1431 f h0 nextStep) rfl]
  exact tm_1_0_3 (f 49235917) (z1424 f h0 nextStep)

private theorem z1434 : f 147707754 = 0 := by
  rewrite [nextStep 147707754 (by decide) 2 1 (z1432 f h0 nextStep) (z1433 f h0 nextStep)]
  exact tm_2_2_1 (f 147707753) (z1430 f h0 nextStep)

private theorem z1435 : f 147707755 = 1 := by
  rewrite [nextStep 147707755 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 147707754) (z1434 f h0 nextStep)

private theorem z1436 : f 36926939 = 0 := by
  rewrite [nextStep 36926939 (by decide) 3 3 rfl rfl]
  exact tm_4_3_3 (f 36926938) (z1427 f h0 nextStep)

private theorem z1437 : f 73853878 = 1 := by
  rewrite [nextStep 73853878 (by decide) 0 3 (z1436 f h0 nextStep) rfl]
  exact tm_4_0_3 (f 73853877) (z1432 f h0 nextStep)

private theorem z1438 : f 147707756 = 0 := by
  rewrite [nextStep 147707756 (by decide) 1 3 (z1437 f h0 nextStep) rfl]
  exact tm_2_1_3 (f 147707755) (z1435 f h0 nextStep)

private theorem z1439 : f 16411973 = 1 := by
  rewrite [nextStep 16411973 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 16411972) (z1418 f h0 nextStep)

private theorem z1440 : f 49235919 = 0 := by
  rewrite [nextStep 49235919 (by decide) 3 1 rfl (z1439 f h0 nextStep)]
  exact tm_2_3_1 (f 49235918) (z1433 f h0 nextStep)

private theorem z1441 : f 147707757 = 1 := by
  rewrite [nextStep 147707757 (by decide) 3 0 rfl (z1440 f h0 nextStep)]
  exact tm_1_3_0 (f 147707756) (z1438 f h0 nextStep)

private theorem z1442 : f 73853879 = 0 := by
  rewrite [nextStep 73853879 (by decide) 3 3 rfl rfl]
  exact tm_2_3_3 (f 73853878) (z1437 f h0 nextStep)

private theorem z1443 : f 147707758 = 2 := by
  rewrite [nextStep 147707758 (by decide) 0 3 (z1442 f h0 nextStep) rfl]
  exact tm_2_0_3 (f 147707757) (z1441 f h0 nextStep)

private theorem z1444 : f 147707759 = 0 := by
  rewrite [nextStep 147707759 (by decide) 3 3 rfl rfl]
  exact tm_4_3_3 (f 147707758) (z1443 f h0 nextStep)

private theorem z1445 : f 3077245 = 0 := by
  rewrite [nextStep 3077245 (by decide) 3 3 rfl rfl]
  exact tm_8_3_3 (f 3077244) (z1299 f h0 nextStep)

private theorem z1446 : f 9231735 = 2 := by
  rewrite [nextStep 9231735 (by decide) 3 0 rfl (z1445 f h0 nextStep)]
  exact tm_2_3_0 (f 9231734) (z1402 f h0 nextStep)

private theorem z1447 : f 6154490 = 1 := by
  rewrite [nextStep 6154490 (by decide) 0 3 (z1445 f h0 nextStep) rfl]
  exact tm_1_0_3 (f 6154489) (z1377 f h0 nextStep)

private theorem z1448 : f 18463470 = 0 := by
  rewrite [nextStep 18463470 (by decide) 2 1 (z1446 f h0 nextStep) (z1447 f h0 nextStep)]
  exact tm_2_2_1 (f 18463469) (z1426 f h0 nextStep)

private theorem z1449 : f 12308980 = 0 := by
  rewrite [nextStep 12308980 (by decide) 1 3 (z1447 f h0 nextStep) rfl]
  exact tm_4_1_3 (f 12308979) (z1413 f h0 nextStep)

private theorem z1450 : f 36926940 = 1 := by
  rewrite [nextStep 36926940 (by decide) 0 0 (z1448 f h0 nextStep) (z1449 f h0 nextStep)]
  exact tm_1_0_0 (f 36926939) (z1436 f h0 nextStep)

private theorem z1451 : f 24617960 = 1 := by
  rewrite [nextStep 24617960 (by decide) 0 3 (z1449 f h0 nextStep) rfl]
  exact tm_1_0_3 (f 24617959) (z1431 f h0 nextStep)

private theorem z1452 : f 73853880 = 2 := by
  rewrite [nextStep 73853880 (by decide) 1 1 (z1450 f h0 nextStep) (z1451 f h0 nextStep)]
  exact tm_1_1_1 (f 73853879) (z1442 f h0 nextStep)

private theorem z1453 : f 49235920 = 2 := by
  rewrite [nextStep 49235920 (by decide) 1 3 (z1451 f h0 nextStep) rfl]
  exact tm_1_1_3 (f 49235919) (z1440 f h0 nextStep)

private theorem z1454 : f 147707760 = 1 := by
  rewrite [nextStep 147707760 (by decide) 2 2 (z1452 f h0 nextStep) (z1453 f h0 nextStep)]
  exact tm_1_2_2 (f 147707759) (z1444 f h0 nextStep)

private theorem z1455 : f 147707761 = 0 := by
  rewrite [nextStep 147707761 (by decide) 3 3 rfl rfl]
  exact tm_2_3_3 (f 147707760) (z1454 f h0 nextStep)

private theorem z1456 : f 73853881 = 0 := by
  rewrite [nextStep 73853881 (by decide) 3 3 rfl rfl]
  exact tm_4_3_3 (f 73853880) (z1452 f h0 nextStep)

private theorem z1457 : f 147707762 = 1 := by
  rewrite [nextStep 147707762 (by decide) 0 3 (z1456 f h0 nextStep) rfl]
  exact tm_1_0_3 (f 147707761) (z1455 f h0 nextStep)

private theorem z1458 : f 49235921 = 0 := by
  rewrite [nextStep 49235921 (by decide) 3 3 rfl rfl]
  exact tm_4_3_3 (f 49235920) (z1453 f h0 nextStep)

private theorem z1459 : f 147707763 = 2 := by
  rewrite [nextStep 147707763 (by decide) 3 0 rfl (z1458 f h0 nextStep)]
  exact tm_2_3_0 (f 147707762) (z1457 f h0 nextStep)

private theorem z1460 : f 36926941 = 0 := by
  rewrite [nextStep 36926941 (by decide) 3 3 rfl rfl]
  exact tm_2_3_3 (f 36926940) (z1450 f h0 nextStep)

private theorem z1461 : f 73853882 = 1 := by
  rewrite [nextStep 73853882 (by decide) 0 3 (z1460 f h0 nextStep) rfl]
  exact tm_1_0_3 (f 73853881) (z1456 f h0 nextStep)

private theorem z1462 : f 147707764 = 0 := by
  rewrite [nextStep 147707764 (by decide) 1 3 (z1461 f h0 nextStep) rfl]
  exact tm_4_1_3 (f 147707763) (z1459 f h0 nextStep)

private theorem z1463 : f 147707765 = 1 := by
  rewrite [nextStep 147707765 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 147707764) (z1462 f h0 nextStep)

private theorem z1464 : f 2735329 = 0 := by
  rewrite [nextStep 2735329 (by decide) 3 3 rfl rfl]
  exact tm_2_3_3 (f 2735328) (z1312 f h0 nextStep)

private theorem z1465 : f 8205987 = 1 := by
  rewrite [nextStep 8205987 (by decide) 3 0 rfl (z1464 f h0 nextStep)]
  exact tm_4_3_0 (f 8205986) (z1415 f h0 nextStep)

private theorem z1466 : f 24617961 = 0 := by
  rewrite [nextStep 24617961 (by decide) 3 1 rfl (z1465 f h0 nextStep)]
  exact tm_2_3_1 (f 24617960) (z1451 f h0 nextStep)

private theorem z1467 : f 73853883 = 2 := by
  rewrite [nextStep 73853883 (by decide) 3 0 rfl (z1466 f h0 nextStep)]
  exact tm_2_3_0 (f 73853882) (z1461 f h0 nextStep)

private theorem z1468 : f 5470658 = 1 := by
  rewrite [nextStep 5470658 (by decide) 0 3 (z1464 f h0 nextStep) rfl]
  exact tm_1_0_3 (f 5470657) (z1388 f h0 nextStep)

private theorem z1469 : f 16411974 = 0 := by
  rewrite [nextStep 16411974 (by decide) 1 1 (z1465 f h0 nextStep) (z1468 f h0 nextStep)]
  exact tm_2_1_1 (f 16411973) (z1439 f h0 nextStep)

private theorem z1470 : f 49235922 = 1 := by
  rewrite [nextStep 49235922 (by decide) 0 0 (z1466 f h0 nextStep) (z1469 f h0 nextStep)]
  exact tm_1_0_0 (f 49235921) (z1458 f h0 nextStep)

private theorem z1471 : f 147707766 = 0 := by
  rewrite [nextStep 147707766 (by decide) 2 1 (z1467 f h0 nextStep) (z1470 f h0 nextStep)]
  exact tm_2_2_1 (f 147707765) (z1463 f h0 nextStep)

private theorem z1472 : f 147707767 = 1 := by
  rewrite [nextStep 147707767 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 147707766) (z1471 f h0 nextStep)

private theorem z1473 : f 18463471 = 1 := by
  rewrite [nextStep 18463471 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 18463470) (z1448 f h0 nextStep)

private theorem z1474 : f 36926942 = 2 := by
  rewrite [nextStep 36926942 (by decide) 1 3 (z1473 f h0 nextStep) rfl]
  exact tm_1_1_3 (f 36926941) (z1460 f h0 nextStep)

private theorem z1475 : f 73853884 = 0 := by
  rewrite [nextStep 73853884 (by decide) 2 3 (z1474 f h0 nextStep) rfl]
  exact tm_4_2_3 (f 73853883) (z1467 f h0 nextStep)

private theorem z1476 : f 147707768 = 2 := by
  rewrite [nextStep 147707768 (by decide) 0 3 (z1475 f h0 nextStep) rfl]
  exact tm_2_0_3 (f 147707767) (z1472 f h0 nextStep)

private theorem z1477 : f 49235923 = 0 := by
  rewrite [nextStep 49235923 (by decide) 3 3 rfl rfl]
  exact tm_2_3_3 (f 49235922) (z1470 f h0 nextStep)

private theorem z1478 : f 147707769 = 1 := by
  rewrite [nextStep 147707769 (by decide) 3 0 rfl (z1477 f h0 nextStep)]
  exact tm_4_3_0 (f 147707768) (z1476 f h0 nextStep)

private theorem z1479 : f 73853885 = 1 := by
  rewrite [nextStep 73853885 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 73853884) (z1475 f h0 nextStep)

private theorem z1480 : f 147707770 = 0 := by
  rewrite [nextStep 147707770 (by decide) 1 3 (z1479 f h0 nextStep) rfl]
  exact tm_2_1_3 (f 147707769) (z1478 f h0 nextStep)

private theorem z1481 : f 147707771 = 1 := by
  rewrite [nextStep 147707771 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 147707770) (z1480 f h0 nextStep)

private theorem z1482 : f 12308981 = 1 := by
  rewrite [nextStep 12308981 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 12308980) (z1449 f h0 nextStep)

private theorem z1483 : f 36926943 = 0 := by
  rewrite [nextStep 36926943 (by decide) 3 1 rfl (z1482 f h0 nextStep)]
  exact tm_4_3_1 (f 36926942) (z1474 f h0 nextStep)

private theorem z1484 : f 24617962 = 2 := by
  rewrite [nextStep 24617962 (by decide) 1 3 (z1482 f h0 nextStep) rfl]
  exact tm_1_1_3 (f 24617961) (z1466 f h0 nextStep)

private theorem z1485 : f 73853886 = 3 := by
  rewrite [nextStep 73853886 (by decide) 0 2 (z1483 f h0 nextStep) (z1484 f h0 nextStep)]
  exact tm_2_0_2 (f 73853885) (z1479 f h0 nextStep)

private theorem z1486 : f 49235924 = 1 := by
  rewrite [nextStep 49235924 (by decide) 2 3 (z1484 f h0 nextStep) rfl]
  exact tm_1_2_3 (f 49235923) (z1477 f h0 nextStep)

private theorem z1487 : f 147707772 = 0 := by
  rewrite [nextStep 147707772 (by decide) 3 1 (z1485 f h0 nextStep) (z1486 f h0 nextStep)]
  exact tm_2_3_1 (f 147707771) (z1481 f h0 nextStep)

private theorem z1488 : f 147707773 = 1 := by
  rewrite [nextStep 147707773 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 147707772) (z1487 f h0 nextStep)

private theorem z1489 : f 73853887 = 0 := by
  rewrite [nextStep 73853887 (by decide) 3 3 rfl rfl]
  exact tm_8_3_3 (f 73853886) (z1485 f h0 nextStep)

private theorem z1490 : f 147707774 = 2 := by
  rewrite [nextStep 147707774 (by decide) 0 3 (z1489 f h0 nextStep) rfl]
  exact tm_2_0_3 (f 147707773) (z1488 f h0 nextStep)

private theorem z1491 : f 16411975 = 1 := by
  rewrite [nextStep 16411975 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 16411974) (z1469 f h0 nextStep)

private theorem z1492 : f 49235925 = 0 := by
  rewrite [nextStep 49235925 (by decide) 3 1 rfl (z1491 f h0 nextStep)]
  exact tm_2_3_1 (f 49235924) (z1486 f h0 nextStep)

private theorem z1493 : f 147707775 = 1 := by
  rewrite [nextStep 147707775 (by decide) 3 0 rfl (z1492 f h0 nextStep)]
  exact tm_4_3_0 (f 147707774) (z1490 f h0 nextStep)

private theorem z1494 : f 1153967 = 0 := by
  rewrite [nextStep 1153967 (by decide) 3 3 rfl rfl]
  exact tm_2_3_3 (f 1153966) (z1105 f h0 nextStep)

private theorem z1495 : f 2307934 = 2 := by
  rewrite [nextStep 2307934 (by decide) 0 3 (z1494 f h0 nextStep) rfl]
  exact tm_2_0_3 (f 2307933) (z1290 f h0 nextStep)

private theorem z1496 : f 4615868 = 1 := by
  rewrite [nextStep 4615868 (by decide) 2 3 (z1495 f h0 nextStep) rfl]
  exact tm_1_2_3 (f 4615867) (z1401 f h0 nextStep)

private theorem z1497 : f 9231736 = 0 := by
  rewrite [nextStep 9231736 (by decide) 1 3 (z1496 f h0 nextStep) rfl]
  exact tm_4_1_3 (f 9231735) (z1446 f h0 nextStep)

private theorem z1498 : f 18463472 = 2 := by
  rewrite [nextStep 18463472 (by decide) 0 3 (z1497 f h0 nextStep) rfl]
  exact tm_2_0_3 (f 18463471) (z1473 f h0 nextStep)

private theorem z1499 : f 36926944 = 1 := by
  rewrite [nextStep 36926944 (by decide) 2 3 (z1498 f h0 nextStep) rfl]
  exact tm_1_2_3 (f 36926943) (z1483 f h0 nextStep)

private theorem z1500 : f 73853888 = 2 := by
  rewrite [nextStep 73853888 (by decide) 1 3 (z1499 f h0 nextStep) rfl]
  exact tm_1_1_3 (f 73853887) (z1489 f h0 nextStep)

private theorem z1501 : f 147707776 = 0 := by
  rewrite [nextStep 147707776 (by decide) 2 3 (z1500 f h0 nextStep) rfl]
  exact tm_2_2_3 (f 147707775) (z1493 f h0 nextStep)

private theorem z1502 : f 147707777 = 1 := by
  rewrite [nextStep 147707777 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 147707776) (z1501 f h0 nextStep)

private theorem z1503 : f 24617963 = 0 := by
  rewrite [nextStep 24617963 (by decide) 3 3 rfl rfl]
  exact tm_4_3_3 (f 24617962) (z1484 f h0 nextStep)

private theorem z1504 : f 73853889 = 1 := by
  rewrite [nextStep 73853889 (by decide) 3 0 rfl (z1503 f h0 nextStep)]
  exact tm_4_3_0 (f 73853888) (z1500 f h0 nextStep)

private theorem z1505 : f 49235926 = 1 := by
  rewrite [nextStep 49235926 (by decide) 0 3 (z1503 f h0 nextStep) rfl]
  exact tm_1_0_3 (f 49235925) (z1492 f h0 nextStep)

private theorem z1506 : f 147707778 = 0 := by
  rewrite [nextStep 147707778 (by decide) 1 1 (z1504 f h0 nextStep) (z1505 f h0 nextStep)]
  exact tm_2_1_1 (f 147707777) (z1502 f h0 nextStep)

private theorem z1507 : f 147707779 = 1 := by
  rewrite [nextStep 147707779 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 147707778) (z1506 f h0 nextStep)

private theorem z1508 : f 36926945 = 0 := by
  rewrite [nextStep 36926945 (by decide) 3 3 rfl rfl]
  exact tm_2_3_3 (f 36926944) (z1499 f h0 nextStep)

private theorem z1509 : f 73853890 = 2 := by
  rewrite [nextStep 73853890 (by decide) 0 3 (z1508 f h0 nextStep) rfl]
  exact tm_2_0_3 (f 73853889) (z1504 f h0 nextStep)

private theorem z1510 : f 147707780 = 0 := by
  rewrite [nextStep 147707780 (by decide) 2 3 (z1509 f h0 nextStep) rfl]
  exact tm_2_2_3 (f 147707779) (z1507 f h0 nextStep)

private theorem z1511 : f 49235927 = 0 := by
  rewrite [nextStep 49235927 (by decide) 3 3 rfl rfl]
  exact tm_2_3_3 (f 49235926) (z1505 f h0 nextStep)

private theorem z1512 : f 147707781 = 1 := by
  rewrite [nextStep 147707781 (by decide) 3 0 rfl (z1511 f h0 nextStep)]
  exact tm_1_3_0 (f 147707780) (z1510 f h0 nextStep)

private theorem z1513 : f 73853891 = 0 := by
  rewrite [nextStep 73853891 (by decide) 3 3 rfl rfl]
  exact tm_4_3_3 (f 73853890) (z1509 f h0 nextStep)

private theorem z1514 : f 147707782 = 2 := by
  rewrite [nextStep 147707782 (by decide) 0 3 (z1513 f h0 nextStep) rfl]
  exact tm_2_0_3 (f 147707781) (z1512 f h0 nextStep)

private theorem z1515 : f 147707783 = 0 := by
  rewrite [nextStep 147707783 (by decide) 3 3 rfl rfl]
  exact tm_4_3_3 (f 147707782) (z1514 f h0 nextStep)

private theorem z1516 : f 2051497 = 1 := by
  rewrite [nextStep 2051497 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 2051496) (z1303 f h0 nextStep)

private theorem z1517 : f 6154491 = 0 := by
  rewrite [nextStep 6154491 (by decide) 3 1 rfl (z1516 f h0 nextStep)]
  exact tm_2_3_1 (f 6154490) (z1447 f h0 nextStep)

private theorem z1518 : f 18463473 = 1 := by
  rewrite [nextStep 18463473 (by decide) 3 0 rfl (z1517 f h0 nextStep)]
  exact tm_4_3_0 (f 18463472) (z1498 f h0 nextStep)

private theorem z1519 : f 4102994 = 2 := by
  rewrite [nextStep 4102994 (by decide) 1 3 (z1516 f h0 nextStep) rfl]
  exact tm_1_1_3 (f 4102993) (z1412 f h0 nextStep)

private theorem z1520 : f 12308982 = 3 := by
  rewrite [nextStep 12308982 (by decide) 0 2 (z1517 f h0 nextStep) (z1519 f h0 nextStep)]
  exact tm_2_0_2 (f 12308981) (z1482 f h0 nextStep)

private theorem z1521 : f 36926946 = 2 := by
  rewrite [nextStep 36926946 (by decide) 1 3 (z1518 f h0 nextStep) (z1520 f h0 nextStep)]
  exact tm_1_1_3 (f 36926945) (z1508 f h0 nextStep)

private theorem z1522 : f 8205988 = 0 := by
  rewrite [nextStep 8205988 (by decide) 2 3 (z1519 f h0 nextStep) rfl]
  exact tm_2_2_3 (f 8205987) (z1465 f h0 nextStep)

private theorem z1523 : f 24617964 = 1 := by
  rewrite [nextStep 24617964 (by decide) 3 0 (z1520 f h0 nextStep) (z1522 f h0 nextStep)]
  exact tm_1_3_0 (f 24617963) (z1503 f h0 nextStep)

private theorem z1524 : f 73853892 = 3 := by
  rewrite [nextStep 73853892 (by decide) 2 1 (z1521 f h0 nextStep) (z1523 f h0 nextStep)]
  exact tm_1_2_1 (f 73853891) (z1513 f h0 nextStep)

private theorem z1525 : f 16411976 = 2 := by
  rewrite [nextStep 16411976 (by decide) 0 3 (z1522 f h0 nextStep) rfl]
  exact tm_2_0_3 (f 16411975) (z1491 f h0 nextStep)

private theorem z1526 : f 49235928 = 3 := by
  rewrite [nextStep 49235928 (by decide) 1 2 (z1523 f h0 nextStep) (z1525 f h0 nextStep)]
  exact tm_1_1_2 (f 49235927) (z1511 f h0 nextStep)

private theorem z1527 : f 147707784 = 1 := by
  rewrite [nextStep 147707784 (by decide) 3 3 (z1524 f h0 nextStep) (z1526 f h0 nextStep)]
  exact tm_1_3_3 (f 147707783) (z1515 f h0 nextStep)

private theorem z1528 : f 147707785 = 0 := by
  rewrite [nextStep 147707785 (by decide) 3 3 rfl rfl]
  exact tm_2_3_3 (f 147707784) (z1527 f h0 nextStep)

private theorem z1529 : f 73853893 = 0 := by
  rewrite [nextStep 73853893 (by decide) 3 3 rfl rfl]
  exact tm_8_3_3 (f 73853892) (z1524 f h0 nextStep)

private theorem z1530 : f 147707786 = 1 := by
  rewrite [nextStep 147707786 (by decide) 0 3 (z1529 f h0 nextStep) rfl]
  exact tm_1_0_3 (f 147707785) (z1528 f h0 nextStep)

private theorem z1531 : f 49235929 = 0 := by
  rewrite [nextStep 49235929 (by decide) 3 3 rfl rfl]
  exact tm_8_3_3 (f 49235928) (z1526 f h0 nextStep)

private theorem z1532 : f 147707787 = 2 := by
  rewrite [nextStep 147707787 (by decide) 3 0 rfl (z1531 f h0 nextStep)]
  exact tm_2_3_0 (f 147707786) (z1530 f h0 nextStep)

private theorem z1533 : f 36926947 = 0 := by
  rewrite [nextStep 36926947 (by decide) 3 3 rfl rfl]
  exact tm_4_3_3 (f 36926946) (z1521 f h0 nextStep)

private theorem z1534 : f 73853894 = 1 := by
  rewrite [nextStep 73853894 (by decide) 0 3 (z1533 f h0 nextStep) rfl]
  exact tm_1_0_3 (f 73853893) (z1529 f h0 nextStep)

private theorem z1535 : f 147707788 = 0 := by
  rewrite [nextStep 147707788 (by decide) 1 3 (z1534 f h0 nextStep) rfl]
  exact tm_4_1_3 (f 147707787) (z1532 f h0 nextStep)

private theorem z1536 : f 147707789 = 1 := by
  rewrite [nextStep 147707789 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 147707788) (z1535 f h0 nextStep)

private theorem z1537 : f 24617965 = 0 := by
  rewrite [nextStep 24617965 (by decide) 3 3 rfl rfl]
  exact tm_2_3_3 (f 24617964) (z1523 f h0 nextStep)

private theorem z1538 : f 73853895 = 2 := by
  rewrite [nextStep 73853895 (by decide) 3 0 rfl (z1537 f h0 nextStep)]
  exact tm_2_3_0 (f 73853894) (z1534 f h0 nextStep)

private theorem z1539 : f 49235930 = 1 := by
  rewrite [nextStep 49235930 (by decide) 0 3 (z1537 f h0 nextStep) rfl]
  exact tm_1_0_3 (f 49235929) (z1531 f h0 nextStep)

private theorem z1540 : f 147707790 = 0 := by
  rewrite [nextStep 147707790 (by decide) 2 1 (z1538 f h0 nextStep) (z1539 f h0 nextStep)]
  exact tm_2_2_1 (f 147707789) (z1536 f h0 nextStep)

private theorem z1541 : f 147707791 = 1 := by
  rewrite [nextStep 147707791 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 147707790) (z1540 f h0 nextStep)

private theorem z1542 : f 9231737 = 1 := by
  rewrite [nextStep 9231737 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 9231736) (z1497 f h0 nextStep)

private theorem z1543 : f 18463474 = 0 := by
  rewrite [nextStep 18463474 (by decide) 1 3 (z1542 f h0 nextStep) rfl]
  exact tm_2_1_3 (f 18463473) (z1518 f h0 nextStep)

private theorem z1544 : f 36926948 = 1 := by
  rewrite [nextStep 36926948 (by decide) 0 3 (z1543 f h0 nextStep) rfl]
  exact tm_1_0_3 (f 36926947) (z1533 f h0 nextStep)

private theorem z1545 : f 73853896 = 0 := by
  rewrite [nextStep 73853896 (by decide) 1 3 (z1544 f h0 nextStep) rfl]
  exact tm_4_1_3 (f 73853895) (z1538 f h0 nextStep)

private theorem z1546 : f 147707792 = 2 := by
  rewrite [nextStep 147707792 (by decide) 0 3 (z1545 f h0 nextStep) rfl]
  exact tm_2_0_3 (f 147707791) (z1541 f h0 nextStep)

private theorem z1547 : f 22513 = 0 := by
  rewrite [nextStep 22513 (by decide) 3 3 rfl rfl]
  exact tm_2_3_3 (f 22512) (z785 f h0 nextStep)

private theorem z1548 : f 67539 = 2 := by
  rewrite [nextStep 67539 (by decide) 3 0 rfl (z1547 f h0 nextStep)]
  exact tm_2_3_0 (f 67538) (z790 f h0 nextStep)

private theorem z1549 : f 202617 = 0 := by
  rewrite [nextStep 202617 (by decide) 3 2 rfl (z1548 f h0 nextStep)]
  exact tm_4_3_2 (f 202616) (z796 f h0 nextStep)

private theorem z1550 : f 607851 = 2 := by
  rewrite [nextStep 607851 (by decide) 3 0 rfl (z1549 f h0 nextStep)]
  exact tm_2_3_0 (f 607850) (z801 f h0 nextStep)

private theorem z1551 : f 1823553 = 0 := by
  rewrite [nextStep 1823553 (by decide) 3 2 rfl (z1550 f h0 nextStep)]
  exact tm_4_3_2 (f 1823552) (z1316 f h0 nextStep)

private theorem z1552 : f 5470659 = 2 := by
  rewrite [nextStep 5470659 (by decide) 3 0 rfl (z1551 f h0 nextStep)]
  exact tm_2_3_0 (f 5470658) (z1468 f h0 nextStep)

private theorem z1553 : f 16411977 = 0 := by
  rewrite [nextStep 16411977 (by decide) 3 2 rfl (z1552 f h0 nextStep)]
  exact tm_4_3_2 (f 16411976) (z1525 f h0 nextStep)

private theorem z1554 : f 49235931 = 2 := by
  rewrite [nextStep 49235931 (by decide) 3 0 rfl (z1553 f h0 nextStep)]
  exact tm_2_3_0 (f 49235930) (z1539 f h0 nextStep)

private theorem z1555 : f 147707793 = 0 := by
  rewrite [nextStep 147707793 (by decide) 3 2 rfl (z1554 f h0 nextStep)]
  exact tm_4_3_2 (f 147707792) (z1546 f h0 nextStep)

private theorem z1556 : f 73853897 = 1 := by
  rewrite [nextStep 73853897 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 73853896) (z1545 f h0 nextStep)

private theorem z1557 : f 147707794 = 2 := by
  rewrite [nextStep 147707794 (by decide) 1 3 (z1556 f h0 nextStep) rfl]
  exact tm_1_1_3 (f 147707793) (z1555 f h0 nextStep)

private theorem z1558 : f 147707795 = 0 := by
  rewrite [nextStep 147707795 (by decide) 3 3 rfl rfl]
  exact tm_4_3_3 (f 147707794) (z1557 f h0 nextStep)

private theorem z1559 : f 12308983 = 0 := by
  rewrite [nextStep 12308983 (by decide) 3 3 rfl rfl]
  exact tm_8_3_3 (f 12308982) (z1520 f h0 nextStep)

private theorem z1560 : f 36926949 = 2 := by
  rewrite [nextStep 36926949 (by decide) 3 0 rfl (z1559 f h0 nextStep)]
  exact tm_2_3_0 (f 36926948) (z1544 f h0 nextStep)

private theorem z1561 : f 24617966 = 1 := by
  rewrite [nextStep 24617966 (by decide) 0 3 (z1559 f h0 nextStep) rfl]
  exact tm_1_0_3 (f 24617965) (z1537 f h0 nextStep)

private theorem z1562 : f 73853898 = 0 := by
  rewrite [nextStep 73853898 (by decide) 2 1 (z1560 f h0 nextStep) (z1561 f h0 nextStep)]
  exact tm_2_2_1 (f 73853897) (z1556 f h0 nextStep)

private theorem z1563 : f 49235932 = 0 := by
  rewrite [nextStep 49235932 (by decide) 1 3 (z1561 f h0 nextStep) rfl]
  exact tm_4_1_3 (f 49235931) (z1554 f h0 nextStep)

private theorem z1564 : f 147707796 = 1 := by
  rewrite [nextStep 147707796 (by decide) 0 0 (z1562 f h0 nextStep) (z1563 f h0 nextStep)]
  exact tm_1_0_0 (f 147707795) (z1558 f h0 nextStep)

private theorem z1565 : f 147707797 = 0 := by
  rewrite [nextStep 147707797 (by decide) 3 3 rfl rfl]
  exact tm_2_3_3 (f 147707796) (z1564 f h0 nextStep)

private theorem z1566 : f 73853899 = 1 := by
  rewrite [nextStep 73853899 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 73853898) (z1562 f h0 nextStep)

private theorem z1567 : f 147707798 = 2 := by
  rewrite [nextStep 147707798 (by decide) 1 3 (z1566 f h0 nextStep) rfl]
  exact tm_1_1_3 (f 147707797) (z1565 f h0 nextStep)

private theorem z1568 : f 49235933 = 1 := by
  rewrite [nextStep 49235933 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 49235932) (z1563 f h0 nextStep)

private theorem z1569 : f 147707799 = 0 := by
  rewrite [nextStep 147707799 (by decide) 3 1 rfl (z1568 f h0 nextStep)]
  exact tm_4_3_1 (f 147707798) (z1567 f h0 nextStep)

private theorem z1570 : f 18463475 = 1 := by
  rewrite [nextStep 18463475 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 18463474) (z1543 f h0 nextStep)

private theorem z1571 : f 36926950 = 0 := by
  rewrite [nextStep 36926950 (by decide) 1 3 (z1570 f h0 nextStep) rfl]
  exact tm_4_1_3 (f 36926949) (z1560 f h0 nextStep)

private theorem z1572 : f 73853900 = 2 := by
  rewrite [nextStep 73853900 (by decide) 0 3 (z1571 f h0 nextStep) rfl]
  exact tm_2_0_3 (f 73853899) (z1566 f h0 nextStep)

private theorem z1573 : f 147707800 = 1 := by
  rewrite [nextStep 147707800 (by decide) 2 3 (z1572 f h0 nextStep) rfl]
  exact tm_1_2_3 (f 147707799) (z1569 f h0 nextStep)

private theorem z1574 : f 147707801 = 0 := by
  rewrite [nextStep 147707801 (by decide) 3 3 rfl rfl]
  exact tm_2_3_3 (f 147707800) (z1573 f h0 nextStep)

private theorem z1575 : f 8205989 = 1 := by
  rewrite [nextStep 8205989 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 8205988) (z1522 f h0 nextStep)

private theorem z1576 : f 24617967 = 0 := by
  rewrite [nextStep 24617967 (by decide) 3 1 rfl (z1575 f h0 nextStep)]
  exact tm_2_3_1 (f 24617966) (z1561 f h0 nextStep)

private theorem z1577 : f 73853901 = 1 := by
  rewrite [nextStep 73853901 (by decide) 3 0 rfl (z1576 f h0 nextStep)]
  exact tm_4_3_0 (f 73853900) (z1572 f h0 nextStep)

private theorem z1578 : f 16411978 = 2 := by
  rewrite [nextStep 16411978 (by decide) 1 3 (z1575 f h0 nextStep) rfl]
  exact tm_1_1_3 (f 16411977) (z1553 f h0 nextStep)

private theorem z1579 : f 49235934 = 3 := by
  rewrite [nextStep 49235934 (by decide) 0 2 (z1576 f h0 nextStep) (z1578 f h0 nextStep)]
  exact tm_2_0_2 (f 49235933) (z1568 f h0 nextStep)

private theorem z1580 : f 147707802 = 2 := by
  rewrite [nextStep 147707802 (by decide) 1 3 (z1577 f h0 nextStep) (z1579 f h0 nextStep)]
  exact tm_1_1_3 (f 147707801) (z1574 f h0 nextStep)

private theorem z1581 : f 147707803 = 0 := by
  rewrite [nextStep 147707803 (by decide) 3 3 rfl rfl]
  exact tm_4_3_3 (f 147707802) (z1580 f h0 nextStep)

private theorem z1582 : f 36926951 = 1 := by
  rewrite [nextStep 36926951 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 36926950) (z1571 f h0 nextStep)

private theorem z1583 : f 73853902 = 0 := by
  rewrite [nextStep 73853902 (by decide) 1 3 (z1582 f h0 nextStep) rfl]
  exact tm_2_1_3 (f 73853901) (z1577 f h0 nextStep)

private theorem z1584 : f 147707804 = 1 := by
  rewrite [nextStep 147707804 (by decide) 0 3 (z1583 f h0 nextStep) rfl]
  exact tm_1_0_3 (f 147707803) (z1581 f h0 nextStep)

private theorem z1585 : f 49235935 = 0 := by
  rewrite [nextStep 49235935 (by decide) 3 3 rfl rfl]
  exact tm_8_3_3 (f 49235934) (z1579 f h0 nextStep)

private theorem z1586 : f 147707805 = 2 := by
  rewrite [nextStep 147707805 (by decide) 3 0 rfl (z1585 f h0 nextStep)]
  exact tm_2_3_0 (f 147707804) (z1584 f h0 nextStep)

private theorem z1587 : f 73853903 = 1 := by
  rewrite [nextStep 73853903 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 73853902) (z1583 f h0 nextStep)

private theorem z1588 : f 147707806 = 0 := by
  rewrite [nextStep 147707806 (by decide) 1 3 (z1587 f h0 nextStep) rfl]
  exact tm_4_1_3 (f 147707805) (z1586 f h0 nextStep)

private theorem z1589 : f 147707807 = 1 := by
  rewrite [nextStep 147707807 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 147707806) (z1588 f h0 nextStep)

private theorem z1590 : f 1538623 = 0 := by
  rewrite [nextStep 1538623 (by decide) 3 3 rfl rfl]
  exact tm_2_3_3 (f 1538622) (z1294 f h0 nextStep)

private theorem z1591 : f 4615869 = 2 := by
  rewrite [nextStep 4615869 (by decide) 3 0 rfl (z1590 f h0 nextStep)]
  exact tm_2_3_0 (f 4615868) (z1496 f h0 nextStep)

private theorem z1592 : f 3077246 = 1 := by
  rewrite [nextStep 3077246 (by decide) 0 3 (z1590 f h0 nextStep) rfl]
  exact tm_1_0_3 (f 3077245) (z1445 f h0 nextStep)

private theorem z1593 : f 9231738 = 0 := by
  rewrite [nextStep 9231738 (by decide) 2 1 (z1591 f h0 nextStep) (z1592 f h0 nextStep)]
  exact tm_2_2_1 (f 9231737) (z1542 f h0 nextStep)

private theorem z1594 : f 6154492 = 2 := by
  rewrite [nextStep 6154492 (by decide) 1 3 (z1592 f h0 nextStep) rfl]
  exact tm_1_1_3 (f 6154491) (z1517 f h0 nextStep)

private theorem z1595 : f 18463476 = 3 := by
  rewrite [nextStep 18463476 (by decide) 0 2 (z1593 f h0 nextStep) (z1594 f h0 nextStep)]
  exact tm_2_0_2 (f 18463475) (z1570 f h0 nextStep)

private theorem z1596 : f 12308984 = 1 := by
  rewrite [nextStep 12308984 (by decide) 2 3 (z1594 f h0 nextStep) rfl]
  exact tm_1_2_3 (f 12308983) (z1559 f h0 nextStep)

private theorem z1597 : f 36926952 = 0 := by
  rewrite [nextStep 36926952 (by decide) 3 1 (z1595 f h0 nextStep) (z1596 f h0 nextStep)]
  exact tm_2_3_1 (f 36926951) (z1582 f h0 nextStep)

private theorem z1598 : f 24617968 = 2 := by
  rewrite [nextStep 24617968 (by decide) 1 3 (z1596 f h0 nextStep) rfl]
  exact tm_1_1_3 (f 24617967) (z1576 f h0 nextStep)

private theorem z1599 : f 73853904 = 3 := by
  rewrite [nextStep 73853904 (by decide) 0 2 (z1597 f h0 nextStep) (z1598 f h0 nextStep)]
  exact tm_2_0_2 (f 73853903) (z1587 f h0 nextStep)

private theorem z1600 : f 49235936 = 1 := by
  rewrite [nextStep 49235936 (by decide) 2 3 (z1598 f h0 nextStep) rfl]
  exact tm_1_2_3 (f 49235935) (z1585 f h0 nextStep)

private theorem z1601 : f 147707808 = 0 := by
  rewrite [nextStep 147707808 (by decide) 3 1 (z1599 f h0 nextStep) (z1600 f h0 nextStep)]
  exact tm_2_3_1 (f 147707807) (z1589 f h0 nextStep)

private theorem z1602 : f 147707809 = 1 := by
  rewrite [nextStep 147707809 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 147707808) (z1601 f h0 nextStep)

private theorem z1603 : f 73853905 = 0 := by
  rewrite [nextStep 73853905 (by decide) 3 3 rfl rfl]
  exact tm_8_3_3 (f 73853904) (z1599 f h0 nextStep)

private theorem z1604 : f 147707810 = 2 := by
  rewrite [nextStep 147707810 (by decide) 0 3 (z1603 f h0 nextStep) rfl]
  exact tm_2_0_3 (f 147707809) (z1602 f h0 nextStep)

private theorem z1605 : f 16411979 = 0 := by
  rewrite [nextStep 16411979 (by decide) 3 3 rfl rfl]
  exact tm_4_3_3 (f 16411978) (z1578 f h0 nextStep)

private theorem z1606 : f 49235937 = 2 := by
  rewrite [nextStep 49235937 (by decide) 3 0 rfl (z1605 f h0 nextStep)]
  exact tm_2_3_0 (f 49235936) (z1600 f h0 nextStep)

private theorem z1607 : f 147707811 = 0 := by
  rewrite [nextStep 147707811 (by decide) 3 2 rfl (z1606 f h0 nextStep)]
  exact tm_4_3_2 (f 147707810) (z1604 f h0 nextStep)

private theorem z1608 : f 36926953 = 1 := by
  rewrite [nextStep 36926953 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 36926952) (z1597 f h0 nextStep)

private theorem z1609 : f 73853906 = 2 := by
  rewrite [nextStep 73853906 (by decide) 1 3 (z1608 f h0 nextStep) rfl]
  exact tm_1_1_3 (f 73853905) (z1603 f h0 nextStep)

private theorem z1610 : f 147707812 = 1 := by
  rewrite [nextStep 147707812 (by decide) 2 3 (z1609 f h0 nextStep) rfl]
  exact tm_1_2_3 (f 147707811) (z1607 f h0 nextStep)

private theorem z1611 : f 147707813 = 0 := by
  rewrite [nextStep 147707813 (by decide) 3 3 rfl rfl]
  exact tm_2_3_3 (f 147707812) (z1610 f h0 nextStep)

private theorem z1612 : f 24617969 = 0 := by
  rewrite [nextStep 24617969 (by decide) 3 3 rfl rfl]
  exact tm_4_3_3 (f 24617968) (z1598 f h0 nextStep)

private theorem z1613 : f 73853907 = 1 := by
  rewrite [nextStep 73853907 (by decide) 3 0 rfl (z1612 f h0 nextStep)]
  exact tm_4_3_0 (f 73853906) (z1609 f h0 nextStep)

private theorem z1614 : f 49235938 = 1 := by
  rewrite [nextStep 49235938 (by decide) 0 3 (z1612 f h0 nextStep) rfl]
  exact tm_4_0_3 (f 49235937) (z1606 f h0 nextStep)

private theorem z1615 : f 147707814 = 2 := by
  rewrite [nextStep 147707814 (by decide) 1 1 (z1613 f h0 nextStep) (z1614 f h0 nextStep)]
  exact tm_1_1_1 (f 147707813) (z1611 f h0 nextStep)

private theorem z1616 : f 147707815 = 0 := by
  rewrite [nextStep 147707815 (by decide) 3 3 rfl rfl]
  exact tm_4_3_3 (f 147707814) (z1615 f h0 nextStep)

private theorem z1617 : f 18463477 = 0 := by
  rewrite [nextStep 18463477 (by decide) 3 3 rfl rfl]
  exact tm_8_3_3 (f 18463476) (z1595 f h0 nextStep)

private theorem z1618 : f 36926954 = 2 := by
  rewrite [nextStep 36926954 (by decide) 0 3 (z1617 f h0 nextStep) rfl]
  exact tm_2_0_3 (f 36926953) (z1608 f h0 nextStep)

private theorem z1619 : f 73853908 = 0 := by
  rewrite [nextStep 73853908 (by decide) 2 3 (z1618 f h0 nextStep) rfl]
  exact tm_2_2_3 (f 73853907) (z1613 f h0 nextStep)

private theorem z1620 : f 147707816 = 1 := by
  rewrite [nextStep 147707816 (by decide) 0 3 (z1619 f h0 nextStep) rfl]
  exact tm_1_0_3 (f 147707815) (z1616 f h0 nextStep)

private theorem z1621 : f 49235939 = 0 := by
  rewrite [nextStep 49235939 (by decide) 3 3 rfl rfl]
  exact tm_2_3_3 (f 49235938) (z1614 f h0 nextStep)

private theorem z1622 : f 147707817 = 2 := by
  rewrite [nextStep 147707817 (by decide) 3 0 rfl (z1621 f h0 nextStep)]
  exact tm_2_3_0 (f 147707816) (z1620 f h0 nextStep)

private theorem z1623 : f 73853909 = 1 := by
  rewrite [nextStep 73853909 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 73853908) (z1619 f h0 nextStep)

private theorem z1624 : f 147707818 = 0 := by
  rewrite [nextStep 147707818 (by decide) 1 3 (z1623 f h0 nextStep) rfl]
  exact tm_4_1_3 (f 147707817) (z1622 f h0 nextStep)

private theorem z1625 : f 147707819 = 1 := by
  rewrite [nextStep 147707819 (by decide) 3 3 rfl rfl]
  exact tm_1_3_3 (f 147707818) (z1624 f h0 nextStep)

private theorem z1626 : f 1367665 = 0 := by
  rewrite [nextStep 1367665 (by decide) 3 3 rfl rfl]
  exact tm_4_3_3 (f 1367664) (z1307 f h0 nextStep)

private theorem z1627 : f 4102995 = 1 := by
  rewrite [nextStep 4102995 (by decide) 3 0 rfl (z1626 f h0 nextStep)]
  exact tm_4_3_0 (f 4102994) (z1519 f h0 nextStep)

private theorem z1628 : f 12308985 = 0 := by
  rewrite [nextStep 12308985 (by decide) 3 1 rfl (z1627 f h0 nextStep)]
  exact tm_2_3_1 (f 12308984) (z1596 f h0 nextStep)

private theorem z1629 : f 36926955 = 1 := by
  rewrite [nextStep 36926955 (by decide) 3 0 rfl (z1628 f h0 nextStep)]
  exact tm_4_3_0 (f 36926954) (z1618 f h0 nextStep)

private theorem z1630 : f 2735330 = 1 := by
  rewrite [nextStep 2735330 (by decide) 0 3 (z1626 f h0 nextStep) rfl]
  exact tm_1_0_3 (f 2735329) (z1464 f h0 nextStep)

private theorem z1631 : f 8205990 = 0 := by
  rewrite [nextStep 8205990 (by decide) 1 1 (z1627 f h0 nextStep) (z1630 f h0 nextStep)]
  exact tm_2_1_1 (f 8205989) (z1575 f h0 nextStep)

private theorem z1632 : f 24617970 = 1 := by
  rewrite [nextStep 24617970 (by decide) 0 0 (z1628 f h0 nextStep) (z1631 f h0 nextStep)]
  exact tm_1_0_0 (f 24617969) (z1612 f h0 nextStep)

private theorem z1633 : f 73853910 = 0 := by
  rewrite [nextStep 73853910 (by decide) 1 1 (z1629 f h0 nextStep) (z1632 f h0 nextStep)]
  exact tm_2_1_1 (f 73853909) (z1623 f h0 nextStep)

private theorem z1634 : f 5470660 = 0 := by
  rewrite [nextStep 5470660 (by decide) 1 3 (z1630 f h0 nextStep) rfl]
  exact tm_4_1_3 (f 5470659) (z1552 f h0 nextStep)

private theorem z1635 : f 16411980 = 1 := by
  rewrite [nextStep 16411980 (by decide) 0 0 (z1631 f h0 nextStep) (z1634 f h0 nextStep)]
  exact tm_1_0_0 (f 16411979) (z1605 f h0 nextStep)

private theorem z1636 : f 49235940 = 2 := by
  rewrite [nextStep 49235940 (by decide) 1 1 (z1632 f h0 nextStep) (z1635 f h0 nextStep)]
  exact tm_1_1_1 (f 49235939) (z1621 f h0 nextStep)

private theorem z1637 : f 147707820 = 3 := by
  rewrite [nextStep 147707820 (by decide) 0 2 (z1633 f h0 nextStep) (z1636 f h0 nextStep)]
  exact tm_2_0_2 (f 147707819) (z1625 f h0 nextStep)

private theorem witness : f 147707580 = 3 ∧
    (∀ n : Nat, 147707580 < n → n < 147707820 → f n ≠ 3) ∧ f 147707820 = 3 := by
  refine ⟨(z910 f h0 nextStep),?_,(z1637 f h0 nextStep)⟩
  intro n hl hu
  by_cases h147707700 : n ≤ 147707700
  · by_cases h147707640 : n ≤ 147707640
    · by_cases h147707610 : n ≤ 147707610
      · by_cases h147707595 : n ≤ 147707595
        · by_cases h147707588 : n ≤ 147707588
          · by_cases h147707584 : n ≤ 147707584
            · by_cases h147707582 : n ≤ 147707582
              · by_cases h147707581 : n ≤ 147707581
                · have e : n = 147707581 := by omega
                  rw [e,(z911 f h0 nextStep)]
                  decide
                · have e : n = 147707582 := by omega
                  rw [e,(z913 f h0 nextStep)]
                  decide
              · by_cases h147707583 : n ≤ 147707583
                · have e : n = 147707583 := by omega
                  rw [e,(z915 f h0 nextStep)]
                  decide
                · have e : n = 147707584 := by omega
                  rw [e,(z922 f h0 nextStep)]
                  decide
            · by_cases h147707586 : n ≤ 147707586
              · by_cases h147707585 : n ≤ 147707585
                · have e : n = 147707585 := by omega
                  rw [e,(z923 f h0 nextStep)]
                  decide
                · have e : n = 147707586 := by omega
                  rw [e,(z929 f h0 nextStep)]
                  decide
              · by_cases h147707587 : n ≤ 147707587
                · have e : n = 147707587 := by omega
                  rw [e,(z930 f h0 nextStep)]
                  decide
                · have e : n = 147707588 := by omega
                  rw [e,(z933 f h0 nextStep)]
                  decide
          · by_cases h147707592 : n ≤ 147707592
            · by_cases h147707590 : n ≤ 147707590
              · by_cases h147707589 : n ≤ 147707589
                · have e : n = 147707589 := by omega
                  rw [e,(z935 f h0 nextStep)]
                  decide
                · have e : n = 147707590 := by omega
                  rw [e,(z937 f h0 nextStep)]
                  decide
              · by_cases h147707591 : n ≤ 147707591
                · have e : n = 147707591 := by omega
                  rw [e,(z938 f h0 nextStep)]
                  decide
                · have e : n = 147707592 := by omega
                  rw [e,(z946 f h0 nextStep)]
                  decide
            · by_cases h147707594 : n ≤ 147707594
              · by_cases h147707593 : n ≤ 147707593
                · have e : n = 147707593 := by omega
                  rw [e,(z947 f h0 nextStep)]
                  decide
                · have e : n = 147707594 := by omega
                  rw [e,(z949 f h0 nextStep)]
                  decide
              · have e : n = 147707595 := by omega
                rw [e,(z952 f h0 nextStep)]
                decide
        · by_cases h147707603 : n ≤ 147707603
          · by_cases h147707599 : n ≤ 147707599
            · by_cases h147707597 : n ≤ 147707597
              · by_cases h147707596 : n ≤ 147707596
                · have e : n = 147707596 := by omega
                  rw [e,(z955 f h0 nextStep)]
                  decide
                · have e : n = 147707597 := by omega
                  rw [e,(z956 f h0 nextStep)]
                  decide
              · by_cases h147707598 : n ≤ 147707598
                · have e : n = 147707598 := by omega
                  rw [e,(z960 f h0 nextStep)]
                  decide
                · have e : n = 147707599 := by omega
                  rw [e,(z961 f h0 nextStep)]
                  decide
            · by_cases h147707601 : n ≤ 147707601
              · by_cases h147707600 : n ≤ 147707600
                · have e : n = 147707600 := by omega
                  rw [e,(z966 f h0 nextStep)]
                  decide
                · have e : n = 147707601 := by omega
                  rw [e,(z968 f h0 nextStep)]
                  decide
              · by_cases h147707602 : n ≤ 147707602
                · have e : n = 147707602 := by omega
                  rw [e,(z970 f h0 nextStep)]
                  decide
                · have e : n = 147707603 := by omega
                  rw [e,(z971 f h0 nextStep)]
                  decide
          · by_cases h147707607 : n ≤ 147707607
            · by_cases h147707605 : n ≤ 147707605
              · by_cases h147707604 : n ≤ 147707604
                · have e : n = 147707604 := by omega
                  rw [e,(z983 f h0 nextStep)]
                  decide
                · have e : n = 147707605 := by omega
                  rw [e,(z984 f h0 nextStep)]
                  decide
              · by_cases h147707606 : n ≤ 147707606
                · have e : n = 147707606 := by omega
                  rw [e,(z986 f h0 nextStep)]
                  decide
                · have e : n = 147707607 := by omega
                  rw [e,(z988 f h0 nextStep)]
                  decide
            · by_cases h147707609 : n ≤ 147707609
              · by_cases h147707608 : n ≤ 147707608
                · have e : n = 147707608 := by omega
                  rw [e,(z992 f h0 nextStep)]
                  decide
                · have e : n = 147707609 := by omega
                  rw [e,(z993 f h0 nextStep)]
                  decide
              · have e : n = 147707610 := by omega
                rw [e,(z997 f h0 nextStep)]
                decide
      · by_cases h147707625 : n ≤ 147707625
        · by_cases h147707618 : n ≤ 147707618
          · by_cases h147707614 : n ≤ 147707614
            · by_cases h147707612 : n ≤ 147707612
              · by_cases h147707611 : n ≤ 147707611
                · have e : n = 147707611 := by omega
                  rw [e,(z998 f h0 nextStep)]
                  decide
                · have e : n = 147707612 := by omega
                  rw [e,(z1001 f h0 nextStep)]
                  decide
              · by_cases h147707613 : n ≤ 147707613
                · have e : n = 147707613 := by omega
                  rw [e,(z1004 f h0 nextStep)]
                  decide
                · have e : n = 147707614 := by omega
                  rw [e,(z1006 f h0 nextStep)]
                  decide
            · by_cases h147707616 : n ≤ 147707616
              · by_cases h147707615 : n ≤ 147707615
                · have e : n = 147707615 := by omega
                  rw [e,(z1007 f h0 nextStep)]
                  decide
                · have e : n = 147707616 := by omega
                  rw [e,(z1019 f h0 nextStep)]
                  decide
              · by_cases h147707617 : n ≤ 147707617
                · have e : n = 147707617 := by omega
                  rw [e,(z1020 f h0 nextStep)]
                  decide
                · have e : n = 147707618 := by omega
                  rw [e,(z1022 f h0 nextStep)]
                  decide
          · by_cases h147707622 : n ≤ 147707622
            · by_cases h147707620 : n ≤ 147707620
              · by_cases h147707619 : n ≤ 147707619
                · have e : n = 147707619 := by omega
                  rw [e,(z1024 f h0 nextStep)]
                  decide
                · have e : n = 147707620 := by omega
                  rw [e,(z1027 f h0 nextStep)]
                  decide
              · by_cases h147707621 : n ≤ 147707621
                · have e : n = 147707621 := by omega
                  rw [e,(z1028 f h0 nextStep)]
                  decide
                · have e : n = 147707622 := by omega
                  rw [e,(z1034 f h0 nextStep)]
                  decide
            · by_cases h147707624 : n ≤ 147707624
              · by_cases h147707623 : n ≤ 147707623
                · have e : n = 147707623 := by omega
                  rw [e,(z1035 f h0 nextStep)]
                  decide
                · have e : n = 147707624 := by omega
                  rw [e,(z1039 f h0 nextStep)]
                  decide
              · have e : n = 147707625 := by omega
                rw [e,(z1041 f h0 nextStep)]
                decide
        · by_cases h147707633 : n ≤ 147707633
          · by_cases h147707629 : n ≤ 147707629
            · by_cases h147707627 : n ≤ 147707627
              · by_cases h147707626 : n ≤ 147707626
                · have e : n = 147707626 := by omega
                  rw [e,(z1043 f h0 nextStep)]
                  decide
                · have e : n = 147707627 := by omega
                  rw [e,(z1044 f h0 nextStep)]
                  decide
              · by_cases h147707628 : n ≤ 147707628
                · have e : n = 147707628 := by omega
                  rw [e,(z1050 f h0 nextStep)]
                  decide
                · have e : n = 147707629 := by omega
                  rw [e,(z1051 f h0 nextStep)]
                  decide
            · by_cases h147707631 : n ≤ 147707631
              · by_cases h147707630 : n ≤ 147707630
                · have e : n = 147707630 := by omega
                  rw [e,(z1053 f h0 nextStep)]
                  decide
                · have e : n = 147707631 := by omega
                  rw [e,(z1058 f h0 nextStep)]
                  decide
              · by_cases h147707632 : n ≤ 147707632
                · have e : n = 147707632 := by omega
                  rw [e,(z1063 f h0 nextStep)]
                  decide
                · have e : n = 147707633 := by omega
                  rw [e,(z1064 f h0 nextStep)]
                  decide
          · by_cases h147707637 : n ≤ 147707637
            · by_cases h147707635 : n ≤ 147707635
              · by_cases h147707634 : n ≤ 147707634
                · have e : n = 147707634 := by omega
                  rw [e,(z1068 f h0 nextStep)]
                  decide
                · have e : n = 147707635 := by omega
                  rw [e,(z1069 f h0 nextStep)]
                  decide
              · by_cases h147707636 : n ≤ 147707636
                · have e : n = 147707636 := by omega
                  rw [e,(z1072 f h0 nextStep)]
                  decide
                · have e : n = 147707637 := by omega
                  rw [e,(z1074 f h0 nextStep)]
                  decide
            · by_cases h147707639 : n ≤ 147707639
              · by_cases h147707638 : n ≤ 147707638
                · have e : n = 147707638 := by omega
                  rw [e,(z1076 f h0 nextStep)]
                  decide
                · have e : n = 147707639 := by omega
                  rw [e,(z1077 f h0 nextStep)]
                  decide
              · have e : n = 147707640 := by omega
                rw [e,(z1089 f h0 nextStep)]
                decide
    · by_cases h147707670 : n ≤ 147707670
      · by_cases h147707655 : n ≤ 147707655
        · by_cases h147707648 : n ≤ 147707648
          · by_cases h147707644 : n ≤ 147707644
            · by_cases h147707642 : n ≤ 147707642
              · by_cases h147707641 : n ≤ 147707641
                · have e : n = 147707641 := by omega
                  rw [e,(z1090 f h0 nextStep)]
                  decide
                · have e : n = 147707642 := by omega
                  rw [e,(z1092 f h0 nextStep)]
                  decide
              · by_cases h147707643 : n ≤ 147707643
                · have e : n = 147707643 := by omega
                  rw [e,(z1094 f h0 nextStep)]
                  decide
                · have e : n = 147707644 := by omega
                  rw [e,(z1097 f h0 nextStep)]
                  decide
            · by_cases h147707646 : n ≤ 147707646
              · by_cases h147707645 : n ≤ 147707645
                · have e : n = 147707645 := by omega
                  rw [e,(z1098 f h0 nextStep)]
                  decide
                · have e : n = 147707646 := by omega
                  rw [e,(z1102 f h0 nextStep)]
                  decide
              · by_cases h147707647 : n ≤ 147707647
                · have e : n = 147707647 := by omega
                  rw [e,(z1103 f h0 nextStep)]
                  decide
                · have e : n = 147707648 := by omega
                  rw [e,(z1112 f h0 nextStep)]
                  decide
          · by_cases h147707652 : n ≤ 147707652
            · by_cases h147707650 : n ≤ 147707650
              · by_cases h147707649 : n ≤ 147707649
                · have e : n = 147707649 := by omega
                  rw [e,(z1115 f h0 nextStep)]
                  decide
                · have e : n = 147707650 := by omega
                  rw [e,(z1117 f h0 nextStep)]
                  decide
              · by_cases h147707651 : n ≤ 147707651
                · have e : n = 147707651 := by omega
                  rw [e,(z1118 f h0 nextStep)]
                  decide
                · have e : n = 147707652 := by omega
                  rw [e,(z1124 f h0 nextStep)]
                  decide
            · by_cases h147707654 : n ≤ 147707654
              · by_cases h147707653 : n ≤ 147707653
                · have e : n = 147707653 := by omega
                  rw [e,(z1125 f h0 nextStep)]
                  decide
                · have e : n = 147707654 := by omega
                  rw [e,(z1127 f h0 nextStep)]
                  decide
              · have e : n = 147707655 := by omega
                rw [e,(z1129 f h0 nextStep)]
                decide
        · by_cases h147707663 : n ≤ 147707663
          · by_cases h147707659 : n ≤ 147707659
            · by_cases h147707657 : n ≤ 147707657
              · by_cases h147707656 : n ≤ 147707656
                · have e : n = 147707656 := by omega
                  rw [e,(z1133 f h0 nextStep)]
                  decide
                · have e : n = 147707657 := by omega
                  rw [e,(z1134 f h0 nextStep)]
                  decide
              · by_cases h147707658 : n ≤ 147707658
                · have e : n = 147707658 := by omega
                  rw [e,(z1142 f h0 nextStep)]
                  decide
                · have e : n = 147707659 := by omega
                  rw [e,(z1143 f h0 nextStep)]
                  decide
            · by_cases h147707661 : n ≤ 147707661
              · by_cases h147707660 : n ≤ 147707660
                · have e : n = 147707660 := by omega
                  rw [e,(z1146 f h0 nextStep)]
                  decide
                · have e : n = 147707661 := by omega
                  rw [e,(z1148 f h0 nextStep)]
                  decide
              · by_cases h147707662 : n ≤ 147707662
                · have e : n = 147707662 := by omega
                  rw [e,(z1150 f h0 nextStep)]
                  decide
                · have e : n = 147707663 := by omega
                  rw [e,(z1151 f h0 nextStep)]
                  decide
          · by_cases h147707667 : n ≤ 147707667
            · by_cases h147707665 : n ≤ 147707665
              · by_cases h147707664 : n ≤ 147707664
                · have e : n = 147707664 := by omega
                  rw [e,(z1161 f h0 nextStep)]
                  decide
                · have e : n = 147707665 := by omega
                  rw [e,(z1162 f h0 nextStep)]
                  decide
              · by_cases h147707666 : n ≤ 147707666
                · have e : n = 147707666 := by omega
                  rw [e,(z1164 f h0 nextStep)]
                  decide
                · have e : n = 147707667 := by omega
                  rw [e,(z1167 f h0 nextStep)]
                  decide
            · by_cases h147707669 : n ≤ 147707669
              · by_cases h147707668 : n ≤ 147707668
                · have e : n = 147707668 := by omega
                  rw [e,(z1170 f h0 nextStep)]
                  decide
                · have e : n = 147707669 := by omega
                  rw [e,(z1171 f h0 nextStep)]
                  decide
              · have e : n = 147707670 := by omega
                rw [e,(z1175 f h0 nextStep)]
                decide
      · by_cases h147707685 : n ≤ 147707685
        · by_cases h147707678 : n ≤ 147707678
          · by_cases h147707674 : n ≤ 147707674
            · by_cases h147707672 : n ≤ 147707672
              · by_cases h147707671 : n ≤ 147707671
                · have e : n = 147707671 := by omega
                  rw [e,(z1176 f h0 nextStep)]
                  decide
                · have e : n = 147707672 := by omega
                  rw [e,(z1180 f h0 nextStep)]
                  decide
              · by_cases h147707673 : n ≤ 147707673
                · have e : n = 147707673 := by omega
                  rw [e,(z1182 f h0 nextStep)]
                  decide
                · have e : n = 147707674 := by omega
                  rw [e,(z1184 f h0 nextStep)]
                  decide
            · by_cases h147707676 : n ≤ 147707676
              · by_cases h147707675 : n ≤ 147707675
                · have e : n = 147707675 := by omega
                  rw [e,(z1185 f h0 nextStep)]
                  decide
                · have e : n = 147707676 := by omega
                  rw [e,(z1194 f h0 nextStep)]
                  decide
              · by_cases h147707677 : n ≤ 147707677
                · have e : n = 147707677 := by omega
                  rw [e,(z1195 f h0 nextStep)]
                  decide
                · have e : n = 147707678 := by omega
                  rw [e,(z1197 f h0 nextStep)]
                  decide
          · by_cases h147707682 : n ≤ 147707682
            · by_cases h147707680 : n ≤ 147707680
              · by_cases h147707679 : n ≤ 147707679
                · have e : n = 147707679 := by omega
                  rw [e,(z1199 f h0 nextStep)]
                  decide
                · have e : n = 147707680 := by omega
                  rw [e,(z1205 f h0 nextStep)]
                  decide
              · by_cases h147707681 : n ≤ 147707681
                · have e : n = 147707681 := by omega
                  rw [e,(z1206 f h0 nextStep)]
                  decide
                · have e : n = 147707682 := by omega
                  rw [e,(z1210 f h0 nextStep)]
                  decide
            · by_cases h147707684 : n ≤ 147707684
              · by_cases h147707683 : n ≤ 147707683
                · have e : n = 147707683 := by omega
                  rw [e,(z1211 f h0 nextStep)]
                  decide
                · have e : n = 147707684 := by omega
                  rw [e,(z1214 f h0 nextStep)]
                  decide
              · have e : n = 147707685 := by omega
                rw [e,(z1218 f h0 nextStep)]
                decide
        · by_cases h147707693 : n ≤ 147707693
          · by_cases h147707689 : n ≤ 147707689
            · by_cases h147707687 : n ≤ 147707687
              · by_cases h147707686 : n ≤ 147707686
                · have e : n = 147707686 := by omega
                  rw [e,(z1220 f h0 nextStep)]
                  decide
                · have e : n = 147707687 := by omega
                  rw [e,(z1221 f h0 nextStep)]
                  decide
              · by_cases h147707688 : n ≤ 147707688
                · have e : n = 147707688 := by omega
                  rw [e,(z1229 f h0 nextStep)]
                  decide
                · have e : n = 147707689 := by omega
                  rw [e,(z1230 f h0 nextStep)]
                  decide
            · by_cases h147707691 : n ≤ 147707691
              · by_cases h147707690 : n ≤ 147707690
                · have e : n = 147707690 := by omega
                  rw [e,(z1232 f h0 nextStep)]
                  decide
                · have e : n = 147707691 := by omega
                  rw [e,(z1234 f h0 nextStep)]
                  decide
              · by_cases h147707692 : n ≤ 147707692
                · have e : n = 147707692 := by omega
                  rw [e,(z1237 f h0 nextStep)]
                  decide
                · have e : n = 147707693 := by omega
                  rw [e,(z1238 f h0 nextStep)]
                  decide
          · by_cases h147707697 : n ≤ 147707697
            · by_cases h147707695 : n ≤ 147707695
              · by_cases h147707694 : n ≤ 147707694
                · have e : n = 147707694 := by omega
                  rw [e,(z1244 f h0 nextStep)]
                  decide
                · have e : n = 147707695 := by omega
                  rw [e,(z1245 f h0 nextStep)]
                  decide
              · by_cases h147707696 : n ≤ 147707696
                · have e : n = 147707696 := by omega
                  rw [e,(z1250 f h0 nextStep)]
                  decide
                · have e : n = 147707697 := by omega
                  rw [e,(z1252 f h0 nextStep)]
                  decide
            · by_cases h147707699 : n ≤ 147707699
              · by_cases h147707698 : n ≤ 147707698
                · have e : n = 147707698 := by omega
                  rw [e,(z1254 f h0 nextStep)]
                  decide
                · have e : n = 147707699 := by omega
                  rw [e,(z1255 f h0 nextStep)]
                  decide
              · have e : n = 147707700 := by omega
                rw [e,(z1261 f h0 nextStep)]
                decide
  · by_cases h147707760 : n ≤ 147707760
    · by_cases h147707730 : n ≤ 147707730
      · by_cases h147707715 : n ≤ 147707715
        · by_cases h147707708 : n ≤ 147707708
          · by_cases h147707704 : n ≤ 147707704
            · by_cases h147707702 : n ≤ 147707702
              · by_cases h147707701 : n ≤ 147707701
                · have e : n = 147707701 := by omega
                  rw [e,(z1262 f h0 nextStep)]
                  decide
                · have e : n = 147707702 := by omega
                  rw [e,(z1264 f h0 nextStep)]
                  decide
              · by_cases h147707703 : n ≤ 147707703
                · have e : n = 147707703 := by omega
                  rw [e,(z1267 f h0 nextStep)]
                  decide
                · have e : n = 147707704 := by omega
                  rw [e,(z1271 f h0 nextStep)]
                  decide
            · by_cases h147707706 : n ≤ 147707706
              · by_cases h147707705 : n ≤ 147707705
                · have e : n = 147707705 := by omega
                  rw [e,(z1272 f h0 nextStep)]
                  decide
                · have e : n = 147707706 := by omega
                  rw [e,(z1276 f h0 nextStep)]
                  decide
              · by_cases h147707707 : n ≤ 147707707
                · have e : n = 147707707 := by omega
                  rw [e,(z1277 f h0 nextStep)]
                  decide
                · have e : n = 147707708 := by omega
                  rw [e,(z1280 f h0 nextStep)]
                  decide
          · by_cases h147707712 : n ≤ 147707712
            · by_cases h147707710 : n ≤ 147707710
              · by_cases h147707709 : n ≤ 147707709
                · have e : n = 147707709 := by omega
                  rw [e,(z1282 f h0 nextStep)]
                  decide
                · have e : n = 147707710 := by omega
                  rw [e,(z1284 f h0 nextStep)]
                  decide
              · by_cases h147707711 : n ≤ 147707711
                · have e : n = 147707711 := by omega
                  rw [e,(z1285 f h0 nextStep)]
                  decide
                · have e : n = 147707712 := by omega
                  rw [e,(z1320 f h0 nextStep)]
                  decide
            · by_cases h147707714 : n ≤ 147707714
              · by_cases h147707713 : n ≤ 147707713
                · have e : n = 147707713 := by omega
                  rw [e,(z1321 f h0 nextStep)]
                  decide
                · have e : n = 147707714 := by omega
                  rw [e,(z1323 f h0 nextStep)]
                  decide
              · have e : n = 147707715 := by omega
                rw [e,(z1325 f h0 nextStep)]
                decide
        · by_cases h147707723 : n ≤ 147707723
          · by_cases h147707719 : n ≤ 147707719
            · by_cases h147707717 : n ≤ 147707717
              · by_cases h147707716 : n ≤ 147707716
                · have e : n = 147707716 := by omega
                  rw [e,(z1328 f h0 nextStep)]
                  decide
                · have e : n = 147707717 := by omega
                  rw [e,(z1329 f h0 nextStep)]
                  decide
              · by_cases h147707718 : n ≤ 147707718
                · have e : n = 147707718 := by omega
                  rw [e,(z1333 f h0 nextStep)]
                  decide
                · have e : n = 147707719 := by omega
                  rw [e,(z1334 f h0 nextStep)]
                  decide
            · by_cases h147707721 : n ≤ 147707721
              · by_cases h147707720 : n ≤ 147707720
                · have e : n = 147707720 := by omega
                  rw [e,(z1338 f h0 nextStep)]
                  decide
                · have e : n = 147707721 := by omega
                  rw [e,(z1341 f h0 nextStep)]
                  decide
              · by_cases h147707722 : n ≤ 147707722
                · have e : n = 147707722 := by omega
                  rw [e,(z1343 f h0 nextStep)]
                  decide
                · have e : n = 147707723 := by omega
                  rw [e,(z1344 f h0 nextStep)]
                  decide
          · by_cases h147707727 : n ≤ 147707727
            · by_cases h147707725 : n ≤ 147707725
              · by_cases h147707724 : n ≤ 147707724
                · have e : n = 147707724 := by omega
                  rw [e,(z1350 f h0 nextStep)]
                  decide
                · have e : n = 147707725 := by omega
                  rw [e,(z1351 f h0 nextStep)]
                  decide
              · by_cases h147707726 : n ≤ 147707726
                · have e : n = 147707726 := by omega
                  rw [e,(z1353 f h0 nextStep)]
                  decide
                · have e : n = 147707727 := by omega
                  rw [e,(z1355 f h0 nextStep)]
                  decide
            · by_cases h147707729 : n ≤ 147707729
              · by_cases h147707728 : n ≤ 147707728
                · have e : n = 147707728 := by omega
                  rw [e,(z1360 f h0 nextStep)]
                  decide
                · have e : n = 147707729 := by omega
                  rw [e,(z1361 f h0 nextStep)]
                  decide
              · have e : n = 147707730 := by omega
                rw [e,(z1367 f h0 nextStep)]
                decide
      · by_cases h147707745 : n ≤ 147707745
        · by_cases h147707738 : n ≤ 147707738
          · by_cases h147707734 : n ≤ 147707734
            · by_cases h147707732 : n ≤ 147707732
              · by_cases h147707731 : n ≤ 147707731
                · have e : n = 147707731 := by omega
                  rw [e,(z1368 f h0 nextStep)]
                  decide
                · have e : n = 147707732 := by omega
                  rw [e,(z1371 f h0 nextStep)]
                  decide
              · by_cases h147707733 : n ≤ 147707733
                · have e : n = 147707733 := by omega
                  rw [e,(z1373 f h0 nextStep)]
                  decide
                · have e : n = 147707734 := by omega
                  rw [e,(z1375 f h0 nextStep)]
                  decide
            · by_cases h147707736 : n ≤ 147707736
              · by_cases h147707735 : n ≤ 147707735
                · have e : n = 147707735 := by omega
                  rw [e,(z1376 f h0 nextStep)]
                  decide
                · have e : n = 147707736 := by omega
                  rw [e,(z1384 f h0 nextStep)]
                  decide
              · by_cases h147707737 : n ≤ 147707737
                · have e : n = 147707737 := by omega
                  rw [e,(z1385 f h0 nextStep)]
                  decide
                · have e : n = 147707738 := by omega
                  rw [e,(z1387 f h0 nextStep)]
                  decide
          · by_cases h147707742 : n ≤ 147707742
            · by_cases h147707740 : n ≤ 147707740
              · by_cases h147707739 : n ≤ 147707739
                · have e : n = 147707739 := by omega
                  rw [e,(z1391 f h0 nextStep)]
                  decide
                · have e : n = 147707740 := by omega
                  rw [e,(z1394 f h0 nextStep)]
                  decide
              · by_cases h147707741 : n ≤ 147707741
                · have e : n = 147707741 := by omega
                  rw [e,(z1395 f h0 nextStep)]
                  decide
                · have e : n = 147707742 := by omega
                  rw [e,(z1399 f h0 nextStep)]
                  decide
            · by_cases h147707744 : n ≤ 147707744
              · by_cases h147707743 : n ≤ 147707743
                · have e : n = 147707743 := by omega
                  rw [e,(z1400 f h0 nextStep)]
                  decide
                · have e : n = 147707744 := by omega
                  rw [e,(z1406 f h0 nextStep)]
                  decide
              · have e : n = 147707745 := by omega
                rw [e,(z1408 f h0 nextStep)]
                decide
        · by_cases h147707753 : n ≤ 147707753
          · by_cases h147707749 : n ≤ 147707749
            · by_cases h147707747 : n ≤ 147707747
              · by_cases h147707746 : n ≤ 147707746
                · have e : n = 147707746 := by omega
                  rw [e,(z1410 f h0 nextStep)]
                  decide
                · have e : n = 147707747 := by omega
                  rw [e,(z1411 f h0 nextStep)]
                  decide
              · by_cases h147707748 : n ≤ 147707748
                · have e : n = 147707748 := by omega
                  rw [e,(z1420 f h0 nextStep)]
                  decide
                · have e : n = 147707749 := by omega
                  rw [e,(z1421 f h0 nextStep)]
                  decide
            · by_cases h147707751 : n ≤ 147707751
              · by_cases h147707750 : n ≤ 147707750
                · have e : n = 147707750 := by omega
                  rw [e,(z1423 f h0 nextStep)]
                  decide
                · have e : n = 147707751 := by omega
                  rw [e,(z1425 f h0 nextStep)]
                  decide
              · by_cases h147707752 : n ≤ 147707752
                · have e : n = 147707752 := by omega
                  rw [e,(z1429 f h0 nextStep)]
                  decide
                · have e : n = 147707753 := by omega
                  rw [e,(z1430 f h0 nextStep)]
                  decide
          · by_cases h147707757 : n ≤ 147707757
            · by_cases h147707755 : n ≤ 147707755
              · by_cases h147707754 : n ≤ 147707754
                · have e : n = 147707754 := by omega
                  rw [e,(z1434 f h0 nextStep)]
                  decide
                · have e : n = 147707755 := by omega
                  rw [e,(z1435 f h0 nextStep)]
                  decide
              · by_cases h147707756 : n ≤ 147707756
                · have e : n = 147707756 := by omega
                  rw [e,(z1438 f h0 nextStep)]
                  decide
                · have e : n = 147707757 := by omega
                  rw [e,(z1441 f h0 nextStep)]
                  decide
            · by_cases h147707759 : n ≤ 147707759
              · by_cases h147707758 : n ≤ 147707758
                · have e : n = 147707758 := by omega
                  rw [e,(z1443 f h0 nextStep)]
                  decide
                · have e : n = 147707759 := by omega
                  rw [e,(z1444 f h0 nextStep)]
                  decide
              · have e : n = 147707760 := by omega
                rw [e,(z1454 f h0 nextStep)]
                decide
    · by_cases h147707790 : n ≤ 147707790
      · by_cases h147707775 : n ≤ 147707775
        · by_cases h147707768 : n ≤ 147707768
          · by_cases h147707764 : n ≤ 147707764
            · by_cases h147707762 : n ≤ 147707762
              · by_cases h147707761 : n ≤ 147707761
                · have e : n = 147707761 := by omega
                  rw [e,(z1455 f h0 nextStep)]
                  decide
                · have e : n = 147707762 := by omega
                  rw [e,(z1457 f h0 nextStep)]
                  decide
              · by_cases h147707763 : n ≤ 147707763
                · have e : n = 147707763 := by omega
                  rw [e,(z1459 f h0 nextStep)]
                  decide
                · have e : n = 147707764 := by omega
                  rw [e,(z1462 f h0 nextStep)]
                  decide
            · by_cases h147707766 : n ≤ 147707766
              · by_cases h147707765 : n ≤ 147707765
                · have e : n = 147707765 := by omega
                  rw [e,(z1463 f h0 nextStep)]
                  decide
                · have e : n = 147707766 := by omega
                  rw [e,(z1471 f h0 nextStep)]
                  decide
              · by_cases h147707767 : n ≤ 147707767
                · have e : n = 147707767 := by omega
                  rw [e,(z1472 f h0 nextStep)]
                  decide
                · have e : n = 147707768 := by omega
                  rw [e,(z1476 f h0 nextStep)]
                  decide
          · by_cases h147707772 : n ≤ 147707772
            · by_cases h147707770 : n ≤ 147707770
              · by_cases h147707769 : n ≤ 147707769
                · have e : n = 147707769 := by omega
                  rw [e,(z1478 f h0 nextStep)]
                  decide
                · have e : n = 147707770 := by omega
                  rw [e,(z1480 f h0 nextStep)]
                  decide
              · by_cases h147707771 : n ≤ 147707771
                · have e : n = 147707771 := by omega
                  rw [e,(z1481 f h0 nextStep)]
                  decide
                · have e : n = 147707772 := by omega
                  rw [e,(z1487 f h0 nextStep)]
                  decide
            · by_cases h147707774 : n ≤ 147707774
              · by_cases h147707773 : n ≤ 147707773
                · have e : n = 147707773 := by omega
                  rw [e,(z1488 f h0 nextStep)]
                  decide
                · have e : n = 147707774 := by omega
                  rw [e,(z1490 f h0 nextStep)]
                  decide
              · have e : n = 147707775 := by omega
                rw [e,(z1493 f h0 nextStep)]
                decide
        · by_cases h147707783 : n ≤ 147707783
          · by_cases h147707779 : n ≤ 147707779
            · by_cases h147707777 : n ≤ 147707777
              · by_cases h147707776 : n ≤ 147707776
                · have e : n = 147707776 := by omega
                  rw [e,(z1501 f h0 nextStep)]
                  decide
                · have e : n = 147707777 := by omega
                  rw [e,(z1502 f h0 nextStep)]
                  decide
              · by_cases h147707778 : n ≤ 147707778
                · have e : n = 147707778 := by omega
                  rw [e,(z1506 f h0 nextStep)]
                  decide
                · have e : n = 147707779 := by omega
                  rw [e,(z1507 f h0 nextStep)]
                  decide
            · by_cases h147707781 : n ≤ 147707781
              · by_cases h147707780 : n ≤ 147707780
                · have e : n = 147707780 := by omega
                  rw [e,(z1510 f h0 nextStep)]
                  decide
                · have e : n = 147707781 := by omega
                  rw [e,(z1512 f h0 nextStep)]
                  decide
              · by_cases h147707782 : n ≤ 147707782
                · have e : n = 147707782 := by omega
                  rw [e,(z1514 f h0 nextStep)]
                  decide
                · have e : n = 147707783 := by omega
                  rw [e,(z1515 f h0 nextStep)]
                  decide
          · by_cases h147707787 : n ≤ 147707787
            · by_cases h147707785 : n ≤ 147707785
              · by_cases h147707784 : n ≤ 147707784
                · have e : n = 147707784 := by omega
                  rw [e,(z1527 f h0 nextStep)]
                  decide
                · have e : n = 147707785 := by omega
                  rw [e,(z1528 f h0 nextStep)]
                  decide
              · by_cases h147707786 : n ≤ 147707786
                · have e : n = 147707786 := by omega
                  rw [e,(z1530 f h0 nextStep)]
                  decide
                · have e : n = 147707787 := by omega
                  rw [e,(z1532 f h0 nextStep)]
                  decide
            · by_cases h147707789 : n ≤ 147707789
              · by_cases h147707788 : n ≤ 147707788
                · have e : n = 147707788 := by omega
                  rw [e,(z1535 f h0 nextStep)]
                  decide
                · have e : n = 147707789 := by omega
                  rw [e,(z1536 f h0 nextStep)]
                  decide
              · have e : n = 147707790 := by omega
                rw [e,(z1540 f h0 nextStep)]
                decide
      · by_cases h147707805 : n ≤ 147707805
        · by_cases h147707798 : n ≤ 147707798
          · by_cases h147707794 : n ≤ 147707794
            · by_cases h147707792 : n ≤ 147707792
              · by_cases h147707791 : n ≤ 147707791
                · have e : n = 147707791 := by omega
                  rw [e,(z1541 f h0 nextStep)]
                  decide
                · have e : n = 147707792 := by omega
                  rw [e,(z1546 f h0 nextStep)]
                  decide
              · by_cases h147707793 : n ≤ 147707793
                · have e : n = 147707793 := by omega
                  rw [e,(z1555 f h0 nextStep)]
                  decide
                · have e : n = 147707794 := by omega
                  rw [e,(z1557 f h0 nextStep)]
                  decide
            · by_cases h147707796 : n ≤ 147707796
              · by_cases h147707795 : n ≤ 147707795
                · have e : n = 147707795 := by omega
                  rw [e,(z1558 f h0 nextStep)]
                  decide
                · have e : n = 147707796 := by omega
                  rw [e,(z1564 f h0 nextStep)]
                  decide
              · by_cases h147707797 : n ≤ 147707797
                · have e : n = 147707797 := by omega
                  rw [e,(z1565 f h0 nextStep)]
                  decide
                · have e : n = 147707798 := by omega
                  rw [e,(z1567 f h0 nextStep)]
                  decide
          · by_cases h147707802 : n ≤ 147707802
            · by_cases h147707800 : n ≤ 147707800
              · by_cases h147707799 : n ≤ 147707799
                · have e : n = 147707799 := by omega
                  rw [e,(z1569 f h0 nextStep)]
                  decide
                · have e : n = 147707800 := by omega
                  rw [e,(z1573 f h0 nextStep)]
                  decide
              · by_cases h147707801 : n ≤ 147707801
                · have e : n = 147707801 := by omega
                  rw [e,(z1574 f h0 nextStep)]
                  decide
                · have e : n = 147707802 := by omega
                  rw [e,(z1580 f h0 nextStep)]
                  decide
            · by_cases h147707804 : n ≤ 147707804
              · by_cases h147707803 : n ≤ 147707803
                · have e : n = 147707803 := by omega
                  rw [e,(z1581 f h0 nextStep)]
                  decide
                · have e : n = 147707804 := by omega
                  rw [e,(z1584 f h0 nextStep)]
                  decide
              · have e : n = 147707805 := by omega
                rw [e,(z1586 f h0 nextStep)]
                decide
        · by_cases h147707812 : n ≤ 147707812
          · by_cases h147707809 : n ≤ 147707809
            · by_cases h147707807 : n ≤ 147707807
              · by_cases h147707806 : n ≤ 147707806
                · have e : n = 147707806 := by omega
                  rw [e,(z1588 f h0 nextStep)]
                  decide
                · have e : n = 147707807 := by omega
                  rw [e,(z1589 f h0 nextStep)]
                  decide
              · by_cases h147707808 : n ≤ 147707808
                · have e : n = 147707808 := by omega
                  rw [e,(z1601 f h0 nextStep)]
                  decide
                · have e : n = 147707809 := by omega
                  rw [e,(z1602 f h0 nextStep)]
                  decide
            · by_cases h147707811 : n ≤ 147707811
              · by_cases h147707810 : n ≤ 147707810
                · have e : n = 147707810 := by omega
                  rw [e,(z1604 f h0 nextStep)]
                  decide
                · have e : n = 147707811 := by omega
                  rw [e,(z1607 f h0 nextStep)]
                  decide
              · have e : n = 147707812 := by omega
                rw [e,(z1610 f h0 nextStep)]
                decide
          · by_cases h147707816 : n ≤ 147707816
            · by_cases h147707814 : n ≤ 147707814
              · by_cases h147707813 : n ≤ 147707813
                · have e : n = 147707813 := by omega
                  rw [e,(z1611 f h0 nextStep)]
                  decide
                · have e : n = 147707814 := by omega
                  rw [e,(z1615 f h0 nextStep)]
                  decide
              · by_cases h147707815 : n ≤ 147707815
                · have e : n = 147707815 := by omega
                  rw [e,(z1616 f h0 nextStep)]
                  decide
                · have e : n = 147707816 := by omega
                  rw [e,(z1620 f h0 nextStep)]
                  decide
            · by_cases h147707818 : n ≤ 147707818
              · by_cases h147707817 : n ≤ 147707817
                · have e : n = 147707817 := by omega
                  rw [e,(z1622 f h0 nextStep)]
                  decide
                · have e : n = 147707818 := by omega
                  rw [e,(z1624 f h0 nextStep)]
                  decide
              · have e : n = 147707819 := by omega
                rw [e,(z1625 f h0 nextStep)]
                decide

end

theorem gap_240_witness : value 147707580 = 3 ∧
    (∀ n : Nat, 147707580 < n → n < 147707820 → value n ≠ 3) ∧ value 147707820 = 3 :=
  witness value (by rw [value]; decide) step

end IMark

end NHLocal
