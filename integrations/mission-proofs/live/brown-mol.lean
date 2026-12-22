import Mathlib
import Definitions.Def_Prove2MeBrownMol

/-
Ported from 1337isnot1337/solved-conjectures, commit 63769c6281f5d47c3a71d7af4c062648b277f25b,
files lean/Conjectures/BrownMol{IntegerCert,RootBound,FiniteRoot,Tree,Counterexample,BasePoint,
RootTargets,Preimages,GeneralRoot,SequenceRoot,Family,Diameter,InfiniteFamily}.lean
(https://github.com/1337isnot1337/solved-conjectures), curated by OpenAI Codex and Cinna Davis
(coordination: issue #210). The root mechanism is the generalized Beraha-Kahane-Weiss argument;
the conjecture is Conjecture 4.2 of Brown and Mol. Used under the MIT License:

MIT License

Copyright (c) 2026 Repository contributors

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

Changes for Prove2Me: the thirteen modules merged into one file in dependency order (imports
removed, each module wrapped in its own `section`); `set_option autoImplicit false` added; one
backport in `family_degree` (`by simp` replaced by `by rw [natDegree_C, zero_add]`). New: the
namespace `BrownMolBridge` (graph distances, diameter and the platform's `subtreePolynomial` are
invariant under graph isomorphism; the source's subtree polynomial, a sum over its own
`connected` vertex sets, equals the platform's), and the final `solution`, which transports the
source's `infinite_tree_counterfamily` along an equivalence `Vertex r ≃ Fin (5r+1)`. The source's
three `decide +kernel` checks are unchanged (no `native_decide`).
-/

set_option autoImplicit false

-- ===== from lean/Conjectures/BrownMolIntegerCert.lean =====
section
/-!
Exact Gaussian-integer certificate for Brown–Mol's finite witness. The
rational center is -574755/1000000 + (339879/1000000)i. Integer repeated
squaring proves the value and derivative inequalities without numerical
or native-computation axioms.
-/
namespace BrownInteger
abbrev G := ℤ × ℤ
def gm (a b : G) : G := (a.1*b.1-a.2*b.2,a.1*b.2+a.2*b.1)
def ga (a b : G) : G := (a.1+b.1,a.2+b.2)
def squarePow (a : G) : ℕ → G
  | 0 => a
  | n+1 => gm (squarePow a n) (squarePow a n)
def fast200 (a : G) : G := gm (gm (squarePow a 7) (squarePow a 6)) (squarePow a 3)
def A : G := (1032739220328361878392500521100, -48652745387388357474228112476)
def B : G := (3920708307100856446443356, 37760722562692530965280)
def D : ℤ := 1000000000000000000000000000000
def Q4 : ℤ := 1000000000000000000000000
def VN : G := ga (gm (fast200 A) (Q4,0)) (gm (200*(D^200),0) B)
def VD : ℤ := D^200*Q4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem re_bound : -VD < 2*VN.1 ∧ 2*VN.1 < VD := by
  constructor <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem im_bound : -VD < 2*VN.2 ∧ 2*VN.2 < VD := by
  constructor <;> decide +kernel
def fast199 (a : G) : G := gm (gm (gm (gm (squarePow a 7) (squarePow a 6)) (squarePow a 2)) (squarePow a 1)) a
def T : G := (-70471556280655010, 145122281601912486)
def R : G := (-1873775, 1699395)
def DN : G := ga (gm (200,0) (gm (fast199 A) (gm T R))) (gm (800*(D^199)*1000000,0) T)
def DD : ℤ := D^199*Q4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem derivative_bound : 60000*DD < DN.2 := by
  decide +kernel

noncomputable def embed (a : G) : ℂ := (a.1 : ℂ) + (a.2 : ℂ)*Complex.I

theorem embed_ga (a b : G) : embed (ga a b) = embed a + embed b := by
  simp [embed, ga]
  ring

theorem embed_gm (a b : G) : embed (gm a b) = embed a * embed b := by
  simp [embed, gm]
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  calc
    _ = (a.1 : ℂ)*(b.1 : ℂ) - (a.2 : ℂ)*(b.2 : ℂ) +
        ((a.1 : ℂ)*(b.2 : ℂ) + (a.2 : ℂ)*(b.1 : ℂ))*Complex.I := by rfl
    _ = _ := by linear_combination -(a.2 : ℂ)*(b.2 : ℂ)*hI

theorem embed_squarePow (a : G) (n : ℕ) : embed (squarePow a n) = embed a ^ (2^n) := by
  induction n with
  | zero => simp [squarePow]
  | succ n ih =>
    rw [squarePow, embed_gm, ih, pow_succ, pow_mul]
    ring

theorem embed_fast200 (a : G) : embed (fast200 a) = embed a ^ 200 := by
  simp only [fast200, embed_gm, embed_squarePow]
  norm_num only [show (2 : ℕ)^7 = 128 by norm_num, show (2 : ℕ)^6 = 64 by norm_num,
    show (2 : ℕ)^3 = 8 by norm_num]
  rw [← pow_add, ← pow_add]

theorem embed_fast199 (a : G) : embed (fast199 a) = embed a ^ 199 := by
  simp only [fast199, embed_gm, embed_squarePow]
  norm_num only [show (2 : ℕ)^7 = 128 by norm_num, show (2 : ℕ)^6 = 64 by norm_num,
    show (2 : ℕ)^2 = 4 by norm_num, show (2 : ℕ)^1 = 2 by norm_num]
  rw [← pow_add, ← pow_add, ← pow_add, ← pow_succ]

theorem embed_integer (n : ℤ) : embed (n,0) = (n : ℂ) := by simp [embed]
theorem embed_re (a : G) : (embed a).re = (a.1 : ℝ) := by simp [embed]
theorem embed_im (a : G) : (embed a).im = (a.2 : ℝ) := by simp [embed]

theorem VD_pos : (0 : ℝ) < (VD : ℝ) := by
  simp only [VD, D, Q4, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
  positivity

theorem DD_pos : (0 : ℝ) < (DD : ℝ) := by
  simp only [DD, D, Q4, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
  positivity

theorem value_numerator_norm : ‖embed VN‖ < (VD : ℝ) := by
  have hr1 : -(VD : ℝ) < 2*(VN.1 : ℝ) := by
    have h := (Int.cast_lt.mpr re_bound.1 : ((-VD : ℤ) : ℝ) < ((2*VN.1 : ℤ) : ℝ))
    simpa only [Int.cast_neg, Int.cast_mul, Int.cast_ofNat] using h
  have hr2 : 2*(VN.1 : ℝ) < (VD : ℝ) := by
    have h := (Int.cast_lt.mpr re_bound.2 : ((2*VN.1 : ℤ) : ℝ) < (VD : ℝ))
    simpa only [Int.cast_mul, Int.cast_ofNat] using h
  have hi1 : -(VD : ℝ) < 2*(VN.2 : ℝ) := by
    have h := (Int.cast_lt.mpr im_bound.1 : ((-VD : ℤ) : ℝ) < ((2*VN.2 : ℤ) : ℝ))
    simpa only [Int.cast_neg, Int.cast_mul, Int.cast_ofNat] using h
  have hi2 : 2*(VN.2 : ℝ) < (VD : ℝ) := by
    have h := (Int.cast_lt.mpr im_bound.2 : ((2*VN.2 : ℤ) : ℝ) < (VD : ℝ))
    simpa only [Int.cast_mul, Int.cast_ofNat] using h
  have hn := Complex.norm_le_abs_re_add_abs_im (embed VN)
  rw [embed_re, embed_im] at hn
  have hr : |(VN.1 : ℝ)| < (VD : ℝ)/2 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hi : |(VN.2 : ℝ)| < (VD : ℝ)/2 := abs_lt.mpr ⟨by linarith, by linarith⟩
  linarith

theorem derivative_numerator_norm : (60000 : ℝ)*(DD : ℝ) < ‖embed DN‖ := by
  have hi : (60000 : ℝ)*(DD : ℝ) < (DN.2 : ℝ) := by
    have h := (Int.cast_lt.mpr derivative_bound : ((60000*DD : ℤ) : ℝ) < (DN.2 : ℝ))
    simpa only [Int.cast_mul, Int.cast_ofNat] using h
  have h := Complex.abs_im_le_norm (embed DN)
  rw [embed_im] at h
  have hle : (DN.2 : ℝ) ≤ |(DN.2 : ℝ)| := le_abs_self _
  linarith

noncomputable def c : ℂ := ((-574755 : ℂ)/1000000) + ((339879 : ℂ)/1000000)*Complex.I

theorem A_bridge : embed A = (D : ℂ)*(1+c*(1+c)^4) := by
  apply Complex.ext <;> norm_num [embed, A, D, c, pow_succ,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]

theorem B_bridge : embed B = (Q4 : ℂ)*((1+c)^4+4) := by
  apply Complex.ext <;> norm_num [embed, B, Q4, c, pow_succ,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]

theorem T_bridge : embed T = (1000000 : ℂ)^3*(1+c)^3 := by
  apply Complex.ext <;> norm_num [embed, T, c, pow_succ,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]

theorem R_bridge : embed R = (1000000 : ℂ)*(1+5*c) := by
  apply Complex.ext <;> norm_num [embed, R, c,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]

theorem val_scaling (a b d q : ℂ) :
    (d*a)^200*q + 200*d^200*(q*b) = (d^200*q)*(a^200+200*b) := by
  rw [mul_pow]
  ring

theorem der_scaling (a t r d q : ℂ) :
    200*((d*a)^199*((q^3*t)*(q*r))) + (800*d^199*q)*(q^3*t) =
      (d^199*q^4)*(200*a^199*t*r+800*t) := by
  rw [mul_pow]
  ring

theorem value_bridge : embed VN = (VD : ℂ)*((1+c*(1+c)^4)^200 + 200*((1+c)^4+4)) := by
  simp only [VN, embed_ga, embed_gm, embed_fast200, embed_integer, VD,
    Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
  rw [A_bridge, B_bridge]
  exact val_scaling _ _ _ _

theorem derivative_bridge : embed DN = (DD : ℂ)*
    (200*(1+c*(1+c)^4)^199*(1+c)^3*(1+5*c)+800*(1+c)^3) := by
  simp only [DN, embed_ga, embed_gm, embed_fast199, embed_integer, DD,
    Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
  rw [A_bridge, T_bridge, R_bridge]
  have hq : (Q4 : ℂ) = (1000000 : ℂ)^4 := by norm_num [Q4]
  rw [hq]
  exact der_scaling _ _ _ _ _

theorem value_norm : ‖(1+c*(1+c)^4)^200 + 200*((1+c)^4+4)‖ < 1 := by
  have h := value_numerator_norm
  rw [value_bridge, norm_mul, Complex.norm_intCast, abs_of_pos VD_pos] at h
  have h' : (VD : ℝ)*‖(1+c*(1+c)^4)^200 + 200*((1+c)^4+4)‖ < (VD : ℝ)*1 := by simpa only [mul_one] using h
  exact lt_of_mul_lt_mul_left h' VD_pos.le

theorem derivative_norm : 60000 <
    ‖200*(1+c*(1+c)^4)^199*(1+c)^3*(1+5*c)+800*(1+c)^3‖ := by
  have h := derivative_numerator_norm
  rw [derivative_bridge, norm_mul, Complex.norm_intCast, abs_of_pos DD_pos] at h
  have h' : (DD : ℝ)*60000 < (DD : ℝ)*
      ‖200*(1+c*(1+c)^4)^199*(1+c)^3*(1+5*c)+800*(1+c)^3‖ := by simpa only [mul_comm] using h
  exact lt_of_mul_lt_mul_left h' DD_pos.le
end BrownInteger
end

-- ===== from lean/Conjectures/BrownMolRootBound.lean =====
section
/-! A polynomial log-derivative bound gives a root within a prescribed disk. -/
open Polynomial
noncomputable section
namespace BrownMol

theorem root_near_of_log_derivative (p : ℂ[X]) (c : ℂ) (R : ℝ) (hR : 0 < R)
    (hval : ‖p.eval c‖ < 1) (hdegree : p.natDegree ≤ 1000)
    (hderiv : 50000 < ‖p.derivative.eval c‖) (hR' : 1/50 ≤ R) :
    ∃ z, p.IsRoot z ∧ ‖c-z‖ < R := by
  classical
  by_cases hz : p.eval c = 0
  · exact ⟨c, hz, by simpa using hR⟩
  by_contra hnone
  have hfar : ∀ z ∈ p.roots, R ≤ ‖c-z‖ := by
    intro z hzroot
    by_contra hnot
    have hroot : p.IsRoot z := isRoot_of_mem_roots hzroot
    exact hnone ⟨z,hroot,lt_of_not_ge hnot⟩
  let m : Multiset ℝ := (p.roots.map (fun z => ‖(1 : ℂ)/(c-z)‖))
  have hm : ∀ x ∈ m, x ≤ 50 := by
    intro x hx
    obtain ⟨z,hzroot,rfl⟩ := Multiset.mem_map.mp hx
    have hlow : (1/50 : ℝ) ≤ ‖c-z‖ := hR'.trans (hfar z hzroot)
    rw [norm_div, norm_one]
    have hpos : (0 : ℝ) < 1/50 := by norm_num
    have ht := one_div_le_one_div_of_le hpos hlow
    norm_num at ht ⊢
    exact ht
  have hsum : ‖(p.roots.map (fun z => (1 : ℂ)/(c-z))).sum‖ ≤ 50000 := by
    have hn := norm_multiset_sum_le (p.roots.map (fun z => (1 : ℂ)/(c-z)))
    have hc := Multiset.sum_le_card_nsmul m 50 hm
    have hcard : m.card ≤ 1000 := by
      simp only [m, Multiset.card_map, ← (IsAlgClosed.splits p).natDegree_eq_card_roots]
      exact hdegree
    simp only [Multiset.map_map] at hn
    have hn' : ‖(p.roots.map (fun z => (1 : ℂ)/(c-z))).sum‖ ≤ m.sum := by
      simpa [m, Function.comp_def] using hn
    calc
      _ ≤ m.sum := hn'
      _ ≤ (m.card : ℝ) * 50 := by simpa [nsmul_eq_mul] using hc
      _ ≤ 50000 := by exact_mod_cast Nat.mul_le_mul_right 50 hcard
  have hid := (IsAlgClosed.splits p).eval_derivative_eq_eval_mul_sum hz
  have hbound : ‖p.derivative.eval c‖ ≤ ‖p.eval c‖ * 50000 := by
    rw [hid, norm_mul]
    exact mul_le_mul_of_nonneg_left hsum (norm_nonneg _)
  have hp : 0 ≤ ‖p.eval c‖ := norm_nonneg _
  nlinarith

end BrownMol
end
end

-- ===== from lean/Conjectures/BrownMolFiniteRoot.lean =====
section
/-!
The r=200 polynomial has a nonzero root in the forbidden disk. The
identification with the literal subtree polynomial and the infinite family
remain separate obligations.
-/
open Polynomial
noncomputable section
namespace BrownMol
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

def A : ℂ[X] := 1 + X*(1+X)^4
def B : ℂ[X] := (1+X)^4+4
def P : ℂ[X] := A^200 + 200*B

theorem A_degree : A.natDegree ≤ 5 := by
  unfold A
  compute_degree!

theorem B_degree : B.natDegree ≤ 4 := by
  unfold B
  compute_degree!

theorem P_degree : P.natDegree ≤ 1000 := by
  have ha : (A^200).natDegree ≤ 1000 := by
    calc
      _ ≤ 200*A.natDegree := natDegree_pow_le
      _ ≤ 200*5 := Nat.mul_le_mul_left 200 A_degree
      _ = 1000 := by norm_num
  have hb : (200*B).natDegree ≤ 4 := by
    calc
      _ ≤ (200 : ℂ[X]).natDegree + B.natDegree := natDegree_mul_le
      _ ≤ 0+4 := by simpa using B_degree
      _ = 4 := by norm_num
  exact (natDegree_add_le _ _).trans (max_le ha (le_trans hb (by norm_num)))

theorem A_eval (z : ℂ) : A.eval z = 1+z*(1+z)^4 := by simp [A]
theorem B_eval (z : ℂ) : B.eval z = (1+z)^4+4 := by simp [B]
theorem P_eval (z : ℂ) : P.eval z = (1+z*(1+z)^4)^200 + 200*((1+z)^4+4) := by simp [P,A_eval,B_eval]

theorem A_deriv_eval (z : ℂ) : A.derivative.eval z = (1+z)^3*(1+5*z) := by
  simp [A, derivative_add, derivative_mul, derivative_pow, eval_add, eval_mul]
  ring

theorem B_deriv_eval (z : ℂ) : B.derivative.eval z = 4*(1+z)^3 := by
  simp [B, derivative_add, derivative_pow, eval_add, eval_mul]

theorem P_deriv_eval (z : ℂ) : P.derivative.eval z =
    200*(1+z*(1+z)^4)^199*(1+z)^3*(1+5*z)+800*(1+z)^3 := by
  simp only [P, derivative_add, derivative_mul, derivative_pow,
    eval_add, eval_mul, eval_C, eval_pow, A_eval, A_deriv_eval, B_deriv_eval]
  push_cast
  simp only [mul_assoc]
  norm_num
  ring

theorem center_in_disk : ‖BrownInteger.c + (1/2 : ℂ)‖ < (12/25 : ℝ) := by
  have h := Complex.norm_le_abs_re_add_abs_im (BrownInteger.c + (1/2 : ℂ))
  norm_num [BrownInteger.c, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im] at h
  norm_num [BrownInteger.c] at ⊢
  linarith

theorem finite_root : ∃ z : ℂ, P.IsRoot z ∧ z ≠ 0 ∧ ‖z+(1/2 : ℂ)‖ < 1/2 := by
  have hv : ‖P.eval BrownInteger.c‖ < 1 := by rw [P_eval]; exact BrownInteger.value_norm
  have hd : 50000 < ‖P.derivative.eval BrownInteger.c‖ := by
    rw [P_deriv_eval]
    exact lt_trans (by norm_num) BrownInteger.derivative_norm
  obtain ⟨z,hroot,hclose⟩ := root_near_of_log_derivative P BrownInteger.c (1/50)
    (by norm_num) hv P_degree hd (by norm_num)
  refine ⟨z,hroot,?_,?_⟩
  · intro hz
    subst z
    have hh : P.eval 0 = (1001 : ℂ) := by norm_num [P_eval]
    rw [Polynomial.IsRoot, hh] at hroot
    norm_num at hroot
  · have htri := norm_add_le (z-BrownInteger.c) (BrownInteger.c+(1/2 : ℂ))
    have heq : z-BrownInteger.c+(BrownInteger.c+(1/2 : ℂ)) = z+(1/2 : ℂ) := by ring
    rw [heq] at htri
    rw [norm_sub_rev] at htri
    linarith [center_in_disk]

end BrownMol
end
end

-- ===== from lean/Conjectures/BrownMolTree.lean =====
section
/-!
Literal diameter-four tree and subtree enumeration. The graph has a central
vertex, r hubs and four leaves per hub. `subtree_sum` counts its actual
nonempty connected induced vertex sets, for every branch count.
-/

namespace BrownTree
abbrev Vertex (r : ℕ) := Option (Fin r × Option (Fin 4))

def center {r : ℕ} : Vertex r := none
def hub {r : ℕ} (i : Fin r) : Vertex r := some (i,none)
def leaf {r : ℕ} (i : Fin r) (j : Fin 4) : Vertex r := some (i,some j)

def adj {r : ℕ} : Vertex r → Vertex r → Prop
  | none, some (_,none) => True
  | some (_,none), none => True
  | some (i,none), some (j,some _) => i = j
  | some (i,some _), some (j,none) => i = j
  | _, _ => False

def graph (r : ℕ) : SimpleGraph (Vertex r) where
  Adj := adj
  symm := by
    constructor
    intro x y h
    cases x with
    | none => cases y with
      | none => simp [adj] at h
      | some y => rcases y with ⟨i,j⟩; cases j <;> simp_all [adj]
    | some x =>
      rcases x with ⟨i,j⟩
      cases j <;> cases y with
      | none => simp_all [adj]
      | some y => rcases y with ⟨k,l⟩; cases l <;> simp_all [adj]
  loopless := by
    constructor
    intro x
    cases x with
    | none => simp [adj]
    | some x => rcases x with ⟨i,j⟩; cases j <;> simp [adj]

def step {r : ℕ} (s : Finset (Vertex r)) (x y : Vertex r) : Prop :=
  x ∈ s ∧ y ∈ s ∧ adj x y

def connected {r : ℕ} (s : Finset (Vertex r)) : Prop :=
  s.Nonempty ∧ ∀ x ∈ s, ∀ y ∈ s, Relation.ReflTransGen (step s) x y

theorem card_vertices (r : ℕ) : Fintype.card (Vertex r) = 5*r+1 := by
  simp [Vertex, Fintype.card_option, Fintype.card_prod]
  omega

theorem path_to_induced {r : ℕ} (s : Finset (Vertex r)) (x y : Vertex r)
    (hx : x ∈ s) (hy : y ∈ s) (h : Relation.ReflTransGen (step s) x y) :
    Relation.ReflTransGen ((graph r).induce (s : Set (Vertex r))).Adj ⟨x,hx⟩ ⟨y,hy⟩ := by
  induction h with
  | refl => rfl
  | @tail z y hpath hstep ih =>
    have hz : z ∈ s := hstep.1
    have hind := ih hz
    exact hind.tail hstep.2.2

theorem path_from_induced {r : ℕ} (s : Finset (Vertex r)) (x y : {v // v ∈ s})
    (h : Relation.ReflTransGen ((graph r).induce (s : Set (Vertex r))).Adj x y) :
    Relation.ReflTransGen (step s) x.val y.val := by
  induction h with
  | refl => rfl
  | @tail z y hpath hstep ih =>
    exact ih.tail ⟨z.property, y.property, hstep⟩

theorem connected_iff_induced_connected {r : ℕ} (s : Finset (Vertex r)) :
    connected s ↔ ((graph r).induce (s : Set (Vertex r))).Connected := by
  rw [SimpleGraph.connected_iff]
  constructor
  · rintro ⟨⟨v,hv⟩,hconn⟩
    constructor
    · intro x y
      apply (SimpleGraph.reachable_iff_reflTransGen x y).mpr
      exact path_to_induced s x.val y.val x.property y.property (hconn x.val x.property y.val y.property)
    · exact ⟨⟨v,hv⟩⟩
  · rintro ⟨hconn,⟨⟨v,hv⟩⟩⟩
    refine ⟨⟨v,hv⟩,?_⟩
    intro x hx y hy
    let x' : {v // v ∈ s} := ⟨x,hx⟩
    let y' : {v // v ∈ s} := ⟨y,hy⟩
    have hp := (SimpleGraph.reachable_iff_reflTransGen x' y').mp (hconn x' y')
    exact path_from_induced s x' y' hp

theorem leaf_adj_iff {r : ℕ} (i : Fin r) (j : Fin 4) (v : Vertex r) :
    adj (leaf i j) v ↔ v = hub i := by
  cases v with
  | none => simp [adj, leaf, hub]
  | some v =>
    rcases v with ⟨k,l⟩
    cases l <;> simp [adj, leaf, hub, eq_comm]

theorem isolated_leaf_path {r : ℕ} (s : Finset (Vertex r)) (i : Fin r) (j : Fin 4)
    (hno : hub i ∉ s) (v : Vertex r)
    (hp : Relation.ReflTransGen (step s) (leaf i j) v) : v = leaf i j := by
  induction hp with
  | refl => rfl
  | @tail z v hp he ih =>
    subst z
    have hv := (leaf_adj_iff i j v).mp he.2.2
    subst v
    exact False.elim (hno he.2.1)

theorem center_leaf_requires_hub {r : ℕ} (s : Finset (Vertex r))
    (hs : connected s) (hc : center ∈ s) (i : Fin r) (j : Fin 4) (hl : leaf i j ∈ s) :
    hub i ∈ s := by
  by_contra hno
  have hp := hs.2 (leaf i j) hl center hc
  have heq := isolated_leaf_path s i j hno center hp
  simp [center, leaf] at heq

theorem center_closed_connected {r : ℕ} (s : Finset (Vertex r)) (hc : center ∈ s)
    (hclosed : ∀ i j, leaf i j ∈ s → hub i ∈ s) : connected s := by
  have hpath : ∀ v ∈ s, Relation.ReflTransGen (step s) v center := by
    intro v hv
    cases v with
    | none => rfl
    | some v =>
      rcases v with ⟨i,j⟩
      cases j with
      | none =>
        exact Relation.ReflTransGen.single ⟨hv,hc,by simp [adj, center]⟩
      | some j =>
        have hh : hub i ∈ s := hclosed i j hv
        have h1 : step s (leaf i j) (hub i) := ⟨hv,hh,by simp [adj, leaf, hub]⟩
        have h2 : step s (hub i) center := ⟨hh,hc,by simp [adj, hub, center]⟩
        exact (Relation.ReflTransGen.single h1).tail h2
  refine ⟨⟨center,hc⟩,?_⟩
  intro x hx y hy
  have hsym : Function.swap (step s) ≤ step s :=
    fun a b h => ⟨h.2.1,h.1,(graph r).symm.symm b a h.2.2⟩
  have hrev : Relation.ReflTransGen (step s) center y :=
    (Relation.ReflTransGen.mono hsym) _ _ (hpath y hy).swap
  exact (hpath x hx).trans hrev

theorem center_connected_iff {r : ℕ} (s : Finset (Vertex r)) (hc : center ∈ s) :
    connected s ↔ ∀ i j, leaf i j ∈ s → hub i ∈ s := by
  constructor
  · intro hs i j hl
    exact center_leaf_requires_hub s hs hc i j hl
  · exact center_closed_connected s hc

theorem graph_connected (r : ℕ) : (graph r).Connected := by
  have hc : center ∈ (Finset.univ : Finset (Vertex r)) := Finset.mem_univ _
  have h := center_closed_connected (Finset.univ : Finset (Vertex r)) hc (by simp)
  rw [SimpleGraph.connected_iff]
  constructor
  · intro x y
    apply (SimpleGraph.reachable_iff_reflTransGen x y).mpr
    have hm : step (Finset.univ : Finset (Vertex r)) ≤ (graph r).Adj := fun _ _ ht => ht.2.2
    exact (Relation.ReflTransGen.mono hm) _ _ (h.2 x (Finset.mem_univ _) y (Finset.mem_univ _))
  · exact ⟨center⟩

def hubEdge {r : ℕ} (i : Fin r) : Sym2 (Vertex r) := s(center,hub i)
def leafEdge {r : ℕ} (p : Fin r × Fin 4) : Sym2 (Vertex r) := s(hub p.1,leaf p.1 p.2)

theorem hubEdge_injective {r : ℕ} : Function.Injective (@hubEdge r) := by
  intro i j h
  rw [hubEdge, hubEdge] at h
  simp [center, hub] at h
  exact h

theorem leafEdge_injective {r : ℕ} : Function.Injective (@leafEdge r) := by
  rintro ⟨i,j⟩ ⟨k,l⟩ h
  rw [leafEdge, leafEdge] at h
  simp [hub, leaf] at h
  exact Prod.ext h.1 h.2

theorem edge_types_disjoint (r : ℕ) :
    Disjoint (Finset.univ.image (@hubEdge r)) (Finset.univ.image (@leafEdge r)) := by
  classical
  apply Finset.disjoint_left.mpr
  intro e he1 he2
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he1
  obtain ⟨⟨k,l⟩,_,he⟩ := Finset.mem_image.mp he2
  rw [hubEdge, leafEdge] at he
  simp [center, hub, leaf] at he

noncomputable def edges (r : ℕ) : Finset (Sym2 (Vertex r)) := by
  classical
  exact (graph r).edgeFinset

theorem edges_explicit (r : ℕ) :
    edges r = Finset.univ.image (@hubEdge r) ∪ Finset.univ.image (@leafEdge r) := by
  classical
  ext e
  induction e using Sym2.ind with
  | _ x y =>
    change _ ∈ (graph r).edgeFinset ↔ _
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    change adj x y ↔ _
    cases x with
    | none =>
      cases y with
      | none => simp [adj, hubEdge, leafEdge, center, hub, leaf]
      | some y =>
        rcases y with ⟨i,j⟩
        cases j with
        | none => simp [adj, hubEdge, leafEdge, center, hub, leaf]
        | some j => simp [adj, hubEdge, leafEdge, center, hub, leaf]
    | some x =>
      rcases x with ⟨i,j⟩
      cases j with
      | none =>
        cases y with
        | none => simp [adj, hubEdge, leafEdge, center, hub, leaf]
        | some y =>
          rcases y with ⟨k,l⟩
          cases l with
          | none => simp [adj, hubEdge, leafEdge, center, hub, leaf]
          | some l => simp [adj, hubEdge, leafEdge, center, hub, leaf, eq_comm]
      | some j =>
        cases y with
        | none => simp [adj, hubEdge, leafEdge, center, hub, leaf]
        | some y =>
          rcases y with ⟨k,l⟩
          cases l with
          | none => simp [adj, hubEdge, leafEdge, center, hub, leaf, eq_comm]
          | some l => simp [adj, hubEdge, leafEdge, center, hub, leaf]

theorem edges_card (r : ℕ) : (edges r).card = 5*r := by
  classical
  rw [edges_explicit, Finset.card_union_of_disjoint (edge_types_disjoint r),
    Finset.card_image_of_injective _ hubEdge_injective,
    Finset.card_image_of_injective _ leafEdge_injective]
  simp [Fintype.card_prod]
  omega

theorem graph_isTree (r : ℕ) : (graph r).IsTree := by
  classical
  apply SimpleGraph.isTree_iff_connected_and_card.mpr
  constructor
  · exact graph_connected r
  · rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    rw [← SimpleGraph.edgeFinset_card]
    change (edges r).card + 1 = Fintype.card (Vertex r)
    rw [edges_card, card_vertices]

def branch {r : ℕ} : Vertex r → Option (Fin r)
  | none => none
  | some (i,_) => some i

theorem adj_same_branch {r : ℕ} (x y : Vertex r)
    (hx : x ≠ center) (hy : y ≠ center) (h : adj x y) : branch x = branch y := by
  cases x with
  | none => exact False.elim (hx rfl)
  | some x =>
    rcases x with ⟨i,j⟩
    cases y with
    | none => exact False.elim (hy rfl)
    | some y =>
      rcases y with ⟨k,l⟩
      cases j <;> cases l <;> simp_all [adj, branch]

theorem path_same_branch {r : ℕ} (s : Finset (Vertex r)) (hcenter : center ∉ s)
    (x y : Vertex r) (hp : Relation.ReflTransGen (step s) x y) : branch x = branch y := by
  induction hp with
  | refl => rfl
  | @tail z y hp he ih =>
    have hz : z ≠ center := by intro h; subst z; exact hcenter he.1
    have hy : y ≠ center := by intro h; subst y; exact hcenter he.2.1
    exact ih.trans (adj_same_branch z y hz hy he.2.2)

theorem no_center_one_branch {r : ℕ} (s : Finset (Vertex r)) (hs : connected s)
    (hcenter : center ∉ s) (i : Fin r) (hh : hub i ∈ s) :
    ∀ v ∈ s, branch v = some i := by
  intro v hv
  have heq := path_same_branch s hcenter (hub i) v (hs.2 (hub i) hh v hv)
  simpa [branch, hub] using heq.symm

theorem connected_no_hubs_singleton {r : ℕ} (s : Finset (Vertex r)) (hs : connected s)
    (hcenter : center ∉ s) (hno : ∀ i, hub i ∉ s) : s.card = 1 := by
  obtain ⟨v,hv⟩ := hs.1
  cases v with
  | none => exact False.elim (hcenter hv)
  | some v =>
    rcases v with ⟨i,j⟩
    cases j with
    | none => exact False.elim (hno i hv)
    | some j =>
      have heq : s = {leaf i j} := by
        apply Finset.Subset.antisymm
        · intro w hw
          have hp := hs.2 (leaf i j) hv w hw
          have he := isolated_leaf_path s i j (hno i) w hp
          simp [he]
        · exact Finset.singleton_subset_iff.mpr (show leaf i j ∈ s from hv)
      simp [heq]

def branchVertices {r : ℕ} (i : Fin r) : Finset (Vertex r) :=
  insert (hub i) (Finset.univ.image (leaf i))

theorem branch_eq_iff {r : ℕ} (i : Fin r) (v : Vertex r) :
    branch v = some i ↔ v ∈ branchVertices i := by
  cases v with
  | none => simp [branch, branchVertices, hub, leaf]
  | some v =>
    rcases v with ⟨k,l⟩
    cases l <;> simp [branch, branchVertices, hub, leaf, eq_comm]

theorem branch_connected {r : ℕ} (s : Finset (Vertex r)) (i : Fin r)
    (hh : hub i ∈ s) (hsub : s ⊆ branchVertices i) : connected s := by
  have hpath : ∀ v ∈ s, Relation.ReflTransGen (step s) v (hub i) := by
    intro v hv
    have hvb := hsub hv
    simp only [branchVertices, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hvb
    rcases hvb with he | ⟨j,rfl⟩
    · subst v
      rfl
    · exact Relation.ReflTransGen.single ⟨hv,hh,by simp [adj,leaf,hub]⟩
  refine ⟨⟨hub i,hh⟩,?_⟩
  intro x hx y hy
  have hsym : Function.swap (step s) ≤ step s :=
    fun a b h => ⟨h.2.1,h.1,(graph r).symm.symm b a h.2.2⟩
  exact (hpath x hx).trans ((Relation.ReflTransGen.mono hsym) _ _ (hpath y hy).swap)

theorem no_center_hub_iff {r : ℕ} (s : Finset (Vertex r)) (i : Fin r)
    (hcenter : center ∉ s) (hh : hub i ∈ s) : connected s ↔ s ⊆ branchVertices i := by
  constructor
  · intro hs v hv
    exact (branch_eq_iff i v).mp (no_center_one_branch s hs hcenter i hh v hv)
  · exact branch_connected s i hh

noncomputable def branchChoice {r : ℕ} (i : Fin r) : Option (Finset (Fin 4)) → Finset (Vertex r)
  | none => ∅
  | some t => insert (hub i) (t.image (leaf i))

noncomputable def encodeCenter {r : ℕ} (f : Fin r → Option (Finset (Fin 4))) : Finset (Vertex r) :=
  insert center (Finset.univ.biUnion (fun i => branchChoice i (f i)))

noncomputable def decodeCenter {r : ℕ} (s : Finset (Vertex r)) (i : Fin r) : Option (Finset (Fin 4)) :=
  if hub i ∈ s then some (Finset.univ.filter (fun j => leaf i j ∈ s)) else none

theorem mem_branch_hub {r : ℕ} (i k : Fin r) (o : Option (Finset (Fin 4))) :
    hub k ∈ branchChoice i o ↔ i = k ∧ o.isSome := by
  classical
  cases o <;> simp [branchChoice, hub, leaf, eq_comm]

theorem mem_branch_leaf {r : ℕ} (i k : Fin r) (j : Fin 4) (o : Option (Finset (Fin 4))) :
    leaf k j ∈ branchChoice i o ↔ i = k ∧ ∃ t, o = some t ∧ j ∈ t := by
  classical
  cases o <;> simp [branchChoice, hub, leaf, eq_comm, and_comm]

theorem center_mem_encode {r : ℕ} (f : Fin r → Option (Finset (Fin 4))) : center ∈ encodeCenter f := by
  simp [encodeCenter]

theorem hub_mem_encode {r : ℕ} (f : Fin r → Option (Finset (Fin 4))) (i : Fin r) :
    hub i ∈ encodeCenter f ↔ (f i).isSome := by
  classical
  simp only [encodeCenter, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ, true_and]
  have hn : hub i ≠ center := by simp [hub, center]
  simp only [hn, false_or, mem_branch_hub]
  simp

theorem leaf_mem_encode {r : ℕ} (f : Fin r → Option (Finset (Fin 4))) (i : Fin r) (j : Fin 4) :
    leaf i j ∈ encodeCenter f ↔ ∃ t, f i = some t ∧ j ∈ t := by
  classical
  simp only [encodeCenter, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ, true_and]
  have hn : leaf i j ≠ center := by simp [leaf, center]
  simp only [hn, false_or, mem_branch_leaf]
  simp

theorem encode_center_connected {r : ℕ} (f : Fin r → Option (Finset (Fin 4))) :
    connected (encodeCenter f) := by
  apply center_closed_connected _ (center_mem_encode f)
  intro i j hl
  obtain ⟨t, ht, _⟩ := (leaf_mem_encode f i j).mp hl
  apply (hub_mem_encode f i).mpr
  rw [ht]
  rfl

theorem decode_encode {r : ℕ} (f : Fin r → Option (Finset (Fin 4))) :
    decodeCenter (encodeCenter f) = f := by
  classical
  funext i
  cases hfi : f i with
  | none => simp [decodeCenter, hub_mem_encode, hfi]
  | some t =>
    simp only [decodeCenter, hub_mem_encode, hfi, Option.isSome_some, ↓reduceIte, Option.some.injEq]
    ext j
    simp [leaf_mem_encode, hfi]

theorem encode_decode {r : ℕ} (s : Finset (Vertex r)) (hc : center ∈ s)
    (hs : connected s) : encodeCenter (decodeCenter s) = s := by
  classical
  ext v
  cases v with
  | none =>
    change center ∈ encodeCenter (decodeCenter s) ↔ center ∈ s
    simp [center_mem_encode, hc]
  | some v =>
    rcases v with ⟨i,j⟩
    cases j with
    | none =>
      change hub i ∈ encodeCenter (decodeCenter s) ↔ hub i ∈ s
      simp [hub_mem_encode, decodeCenter]
    | some j =>
      change leaf i j ∈ encodeCenter (decodeCenter s) ↔ leaf i j ∈ s
      have hcl := (center_connected_iff s hc).mp hs i j
      by_cases hh : hub i ∈ s
      · simp [leaf_mem_encode, decodeCenter, hh]
      · have hl : leaf i j ∉ s := fun h => hh (hcl h)
        simp [leaf_mem_encode, decodeCenter, hh, hl]

noncomputable def centerEquiv (r : ℕ) :
    (Fin r → Option (Finset (Fin 4))) ≃ {s : Finset (Vertex r) // center ∈ s ∧ connected s} where
  toFun f := ⟨encodeCenter f, center_mem_encode f, encode_center_connected f⟩
  invFun s := decodeCenter s.val
  left_inv := decode_encode
  right_inv s := Subtype.ext (encode_decode s.val s.property.1 s.property.2)

theorem branchChoice_subset {r : ℕ} (i : Fin r) (o : Option (Finset (Fin 4))) :
    branchChoice i o ⊆ branchVertices i := by
  classical
  cases o with
  | none => simp [branchChoice]
  | some t =>
    intro v hv
    simp only [branchChoice, Finset.mem_insert, Finset.mem_image] at hv
    simp only [branchVertices, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
    rcases hv with h | ⟨j,hj,rfl⟩
    · exact Or.inl h
    · exact Or.inr ⟨j,rfl⟩

theorem branchChoice_disjoint {r : ℕ} (i k : Fin r) (h : i ≠ k)
    (a b : Option (Finset (Fin 4))) : Disjoint (branchChoice i a) (branchChoice k b) := by
  apply Finset.disjoint_left.mpr
  intro v hva hvb
  have hi := (branch_eq_iff i v).mpr (branchChoice_subset i a hva)
  have hk := (branch_eq_iff k v).mpr (branchChoice_subset k b hvb)
  exact h (Option.some.inj (hi.symm.trans hk))

theorem leaf_injective {r : ℕ} (i : Fin r) : Function.Injective (leaf i) := by
  intro x y h
  simpa [leaf] using h

def choiceSize : Option (Finset (Fin 4)) → ℕ
  | none => 0
  | some t => 1+t.card

theorem branchChoice_card {r : ℕ} (i : Fin r) (o : Option (Finset (Fin 4))) :
    (branchChoice i o).card = choiceSize o := by
  classical
  cases o with
  | none => simp [branchChoice, choiceSize]
  | some t =>
    have hh : hub i ∉ t.image (leaf i) := by simp [hub, leaf]
    rw [branchChoice, Finset.card_insert_of_notMem hh, Finset.card_image_of_injective _ (leaf_injective i)]
    simp [choiceSize, Nat.add_comm]

theorem encodeCenter_card {r : ℕ} (f : Fin r → Option (Finset (Fin 4))) :
    (encodeCenter f).card = 1 + ∑ i, choiceSize (f i) := by
  classical
  have hn : center ∉ Finset.univ.biUnion (fun i => branchChoice i (f i)) := by
    intro hm
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hm
    have hb := (branch_eq_iff i center).mpr (branchChoice_subset i (f i) hi)
    simp [branch,center] at hb
  rw [encodeCenter, Finset.card_insert_of_notMem hn, Finset.card_biUnion]
  · simp only [branchChoice_card]
    omega
  · intro i _ k _ hne
    exact branchChoice_disjoint i k hne (f i) (f k)

theorem leaf_subset_sum {R : Type*} [CommSemiring R] (z : R) :
    (∑ t : Finset (Fin 4), z ^ t.card) = (1+z)^4 := by
  classical
  have h := (Finset.prod_one_add (R := R) (f := fun _ : Fin 4 => z) Finset.univ)
  simpa only [Finset.powerset_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using h.symm

theorem choice_sum {R : Type*} [CommSemiring R] (z : R) :
    (∑ o : Option (Finset (Fin 4)), z ^ choiceSize o) = 1 + z*(1+z)^4 := by
  classical
  rw [Fintype.sum_option]
  simp only [choiceSize, pow_zero, pow_add, pow_one]
  rw [← Finset.mul_sum, leaf_subset_sum]

noncomputable instance centerFintype (r : ℕ) :
    Fintype {s : Finset (Vertex r) // center ∈ s ∧ connected s} := by
  classical
  exact Fintype.ofFinite _

theorem center_sum {R : Type*} [CommSemiring R] (r : ℕ) (z : R) :
    (∑ s : {s : Finset (Vertex r) // center ∈ s ∧ connected s}, z ^ s.val.card) =
      z*(1+z*(1+z)^4)^r := by
  classical
  have heq := Fintype.sum_equiv (centerEquiv r)
    (fun f => z^(encodeCenter f).card) (fun s => z^s.val.card) (fun _ => rfl)
  rw [← heq]
  simp only [encodeCenter_card, pow_add, pow_one]
  rw [← Finset.mul_sum]
  congr 1
  simp_rw [← Finset.prod_pow_eq_pow_sum]
  rw [← Fintype.prod_sum (fun _ : Fin r => fun o : Option (Finset (Fin 4)) => z^(choiceSize o))]
  simp only [choice_sum, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

abbrev OuterCode (r : ℕ) := (Fin r × Finset (Fin 4)) ⊕ (Fin r × Fin 4)

noncomputable def encodeOuter {r : ℕ} : OuterCode r → Finset (Vertex r)
  | Sum.inl (i,t) => branchChoice i (some t)
  | Sum.inr (i,j) => {leaf i j}

theorem outer_encode_no_center {r : ℕ} (c : OuterCode r) : center ∉ encodeOuter c := by
  cases c with
  | inl p => rcases p with ⟨i,t⟩; simp [encodeOuter, branchChoice, hub, leaf, center]
  | inr p => rcases p with ⟨i,j⟩; simp [encodeOuter, leaf, center]

theorem outer_encode_connected {r : ℕ} (c : OuterCode r) : connected (encodeOuter c) := by
  classical
  cases c with
  | inl p =>
    rcases p with ⟨i,t⟩
    exact branch_connected _ i (by simp [encodeOuter, branchChoice]) (branchChoice_subset i _)
  | inr p =>
    rcases p with ⟨i,j⟩
    refine ⟨⟨leaf i j, by simp [encodeOuter]⟩, ?_⟩
    intro x hx y hy
    have hx' : x = leaf i j := by simpa [encodeOuter] using hx
    have hy' : y = leaf i j := by simpa [encodeOuter] using hy
    subst x
    subst y
    rfl

theorem outer_encode_injective {r : ℕ} : Function.Injective (@encodeOuter r) := by
  classical
  intro c d h
  cases c with
  | inl p =>
    rcases p with ⟨i,t⟩
    cases d with
    | inl q =>
      rcases q with ⟨k,u⟩
      change branchChoice i (some t) = branchChoice k (some u) at h
      have hh : hub i ∈ branchChoice k (some u) := by
        rw [← h]
        simp [branchChoice]
      have hik : i = k := by
        have := (mem_branch_hub k i (some u)).mp hh
        exact this.1.symm
      subst k
      have htu : t = u := by
        ext j
        have he := congrArg (fun v : Finset (Vertex r) => leaf i j ∈ v) h
        simpa [encodeOuter, mem_branch_leaf] using he
      subst u
      rfl
    | inr q =>
      rcases q with ⟨k,j⟩
      change branchChoice i (some t) = {leaf k j} at h
      have hh : hub i ∈ ({leaf k j} : Finset (Vertex r)) := by
        rw [← h]
        simp [branchChoice]
      simp [hub, leaf] at hh
  | inr p =>
    rcases p with ⟨i,j⟩
    cases d with
    | inl q =>
      rcases q with ⟨k,t⟩
      change ({leaf i j} : Finset (Vertex r)) = branchChoice k (some t) at h
      have hh : hub k ∈ ({leaf i j} : Finset (Vertex r)) := by
        rw [h]
        simp [branchChoice]
      simp [hub, leaf] at hh
    | inr q =>
      rcases q with ⟨k,l⟩
      have he : leaf i j = leaf k l := by simpa [encodeOuter] using h
      have : i = k ∧ j = l := by simpa [leaf] using he
      obtain ⟨rfl,rfl⟩ := this
      rfl

theorem outer_encode_surjective {r : ℕ} (s : Finset (Vertex r))
    (hc : center ∉ s) (hs : connected s) : ∃ c : OuterCode r, encodeOuter c = s := by
  classical
  by_cases hh : ∃ i, hub i ∈ s
  · obtain ⟨i,hi⟩ := hh
    let t : Finset (Fin 4) := Finset.univ.filter (fun j => leaf i j ∈ s)
    refine ⟨Sum.inl (i,t), ?_⟩
    change branchChoice i (some t) = s
    apply Finset.Subset.antisymm
    · intro v hv
      simp only [branchChoice, Finset.mem_insert, Finset.mem_image] at hv
      rcases hv with rfl | ⟨j,hj,rfl⟩
      · exact hi
      · exact (Finset.mem_filter.mp hj).2
    · intro v hv
      have hsub := (no_center_hub_iff s i hc hi).mp hs
      have hvb := hsub hv
      simp only [branchVertices, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hvb
      simp only [branchChoice, Finset.mem_insert, Finset.mem_image]
      rcases hvb with rfl | ⟨j,rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨j, by simp [t,hv], rfl⟩
  · have hno : ∀ i, hub i ∉ s := by simpa using hh
    have hc1 := connected_no_hubs_singleton s hs hc hno
    obtain ⟨v,hv⟩ := Finset.card_eq_one.mp hc1
    have hvmem : v ∈ s := by rw [hv]; simp
    cases v with
    | none => exact False.elim (hc hvmem)
    | some v =>
      rcases v with ⟨i,j⟩
      cases j with
      | none => exact False.elim (hno i hvmem)
      | some j =>
        refine ⟨Sum.inr (i,j), ?_⟩
        simpa [encodeOuter,leaf] using hv.symm

noncomputable instance outerFintype (r : ℕ) :
    Fintype {s : Finset (Vertex r) // center ∉ s ∧ connected s} := by
  classical
  exact Fintype.ofFinite _

noncomputable def outerEquiv (r : ℕ) :
    OuterCode r ≃ {s : Finset (Vertex r) // center ∉ s ∧ connected s} :=
  Equiv.ofBijective
    (fun c => ⟨encodeOuter c, outer_encode_no_center c, outer_encode_connected c⟩)
    ⟨fun _ _ h => outer_encode_injective (congrArg Subtype.val h),
      fun s => by
        obtain ⟨c,hc⟩ := outer_encode_surjective s.val s.property.1 s.property.2
        exact ⟨c,Subtype.ext hc⟩⟩

theorem outer_sum {R : Type*} [CommSemiring R] (r : ℕ) (z : R) :
    (∑ s : {s : Finset (Vertex r) // center ∉ s ∧ connected s}, z ^ s.val.card) =
      (r : R)*z*((1+z)^4+4) := by
  classical
  have heq := Fintype.sum_equiv (outerEquiv r)
    (fun c => z^(encodeOuter c).card) (fun s => z^s.val.card) (fun _ => rfl)
  rw [← heq, Fintype.sum_sum_type]
  simp only [Fintype.sum_prod_type]
  have hleft : ∀ i : Fin r, (∑ t : Finset (Fin 4), z ^ (encodeOuter (Sum.inl (i,t))).card) = z*(1+z)^4 := by
    intro i
    simp only [encodeOuter, branchChoice_card, choiceSize, pow_add, pow_one]
    rw [← Finset.mul_sum, leaf_subset_sum]
  have hright : ∀ i : Fin r, (∑ j : Fin 4, z ^ (encodeOuter (Sum.inr (i,j))).card) = 4*z := by
    intro i
    simp [encodeOuter]
  simp only [hleft,hright, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

noncomputable instance connectedFintype (r : ℕ) :
    Fintype {s : Finset (Vertex r) // connected s} := by
  classical
  exact Fintype.ofFinite _

noncomputable def connectedEquiv (r : ℕ) :
    ({s : Finset (Vertex r) // center ∈ s ∧ connected s} ⊕
      {s : Finset (Vertex r) // center ∉ s ∧ connected s}) ≃
    {s : Finset (Vertex r) // connected s} where
  toFun x := match x with
    | Sum.inl s => ⟨s.val,s.property.2⟩
    | Sum.inr s => ⟨s.val,s.property.2⟩
  invFun s := if h : center ∈ s.val then Sum.inl ⟨s.val,h,s.property⟩
    else Sum.inr ⟨s.val,h,s.property⟩
  left_inv x := by
    classical
    cases x with
    | inl s => simp [s.property.1]
    | inr s => simp [s.property.1]
  right_inv s := by
    classical
    dsimp
    split_ifs <;> rfl

theorem subtree_sum {R : Type*} [CommSemiring R] (r : ℕ) (z : R) :
    (∑ s : {s : Finset (Vertex r) // connected s}, z ^ s.val.card) =
      z*((1+z*(1+z)^4)^r + (r : R)*((1+z)^4+4)) := by
  classical
  have heq := Fintype.sum_equiv (connectedEquiv r)
    (fun s => match s with | Sum.inl a => z^a.val.card | Sum.inr b => z^b.val.card)
    (fun s => z^s.val.card) (by intro x; cases x <;> rfl)
  rw [← heq, Fintype.sum_sum_type, center_sum, outer_sum]
  ring

end BrownTree
end

-- ===== from lean/Conjectures/BrownMolCounterexample.lean =====
section
/-!
A literal 1001-vertex tree refutes the translated inner-disk assertion.
Its subtree polynomial is defined as the sum over actual nonempty connected
induced vertex sets; `BrownTree.connected_iff_induced_connected` supplies
the direct Mathlib graph connection. The all-large-parameter family is not
proved in this module.
-/
open Polynomial
noncomputable section
namespace BrownMol

def subtreePolynomial (r : ℕ) : ℂ[X] :=
  ∑ s : {s : Finset (BrownTree.Vertex r) // BrownTree.connected s}, X ^ s.val.card

theorem subtreePolynomial_eval (r : ℕ) (z : ℂ) :
    (subtreePolynomial r).eval z = z*((1+z*(1+z)^4)^r + (r : ℂ)*((1+z)^4+4)) := by
  simp only [subtreePolynomial, eval_finsetSum, eval_pow, eval_X]
  exact BrownTree.subtree_sum r z

theorem concrete_tree_counterexample :
    (BrownTree.graph 200).IsTree ∧ Fintype.card (BrownTree.Vertex 200) = 1001 ∧
    ∃ z : ℂ, (subtreePolynomial 200).IsRoot z ∧ z ≠ 0 ∧ ‖z+(1/2 : ℂ)‖ < 1/2 := by
  refine ⟨BrownTree.graph_isTree 200, ?_, ?_⟩
  · norm_num [BrownTree.card_vertices]
  · obtain ⟨z,hz,hne,hdisk⟩ := finite_root
    refine ⟨z,?_,hne,hdisk⟩
    rw [Polynomial.IsRoot, subtreePolynomial_eval]
    have hp : (1+z*(1+z)^4)^200 + (200 : ℂ)*((1+z)^4+4) = 0 := by
      simpa [Polynomial.IsRoot,P_eval] using hz
    norm_num only [Nat.cast_ofNat]
    rw [hp, mul_zero]

end BrownMol
end
end

-- ===== from lean/Conjectures/BrownMolBasePoint.lean =====
section
noncomputable section
namespace BrownBase

def f (t : ℝ) : ℝ := (t+1/4)^4+3*t-1/4

theorem f_continuous : Continuous f := by
  unfold f
  continuity

theorem exists_t : ∃ t : ℝ, 0 < t ∧ t < 1/12 ∧ f t = 0 := by
  have h0 : f 0 < 0 := by norm_num [f]
  have h1 : 0 < f (1/12) := by norm_num [f]
  have hmem : (0 : ℝ) ∈ Set.Icc (f 0) (f (1/12)) := ⟨h0.le,h1.le⟩
  obtain ⟨t,ht,hft⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ 1/12 by norm_num)
    f_continuous.continuousOn hmem
  have ht0 : 0 < t := by
    by_contra hn
    have he : t = 0 := le_antisymm (le_of_not_gt hn) ht.1
    subst t
    linarith
  have ht1 : t < 1/12 := by
    by_contra hn
    have he : t = 1/12 := le_antisymm ht.2 (le_of_not_gt hn)
    subst t
    linarith
  exact ⟨t,ht0,ht1,hft⟩

def a (z : ℂ) : ℂ := 1+z*(1+z)^4
def b (z : ℂ) : ℂ := (1+z)^4+4
def aprime (z : ℂ) : ℂ := (1+z)^3*(1+5*z)
def point (t : ℝ) : ℂ := -(1/2 : ℂ) + (Real.sqrt t : ℂ)*Complex.I

theorem norm_identity (t : ℝ) (ht : 0 ≤ t) :
    Complex.normSq (a (point t)) - 1 = (t+1/4)*f t := by
  have hs : (Real.sqrt t)^2 = t := Real.sq_sqrt ht
  simp [a, point, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
    Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im, pow_succ]
  dsimp [f]
  rw [← hs]
  rw [Real.sqrt_sq (Real.sqrt_nonneg t)]
  ring

theorem point_normsq (t : ℝ) (ht : 0 ≤ t) :
    Complex.normSq (point t + (1/2 : ℂ)) = t := by
  simp [point, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  nlinarith [Real.sq_sqrt ht]

theorem one_add_normsq (t : ℝ) (ht : 0 ≤ t) :
    Complex.normSq (1+point t) = t+1/4 := by
  simp [point, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
  nlinarith [Real.sq_sqrt ht]

theorem base_properties (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1/12) (hf : f t = 0) :
    ‖a (point t)‖ = 1 ∧ aprime (point t) ≠ 0 ∧ b (point t) ≠ 0 ∧
      ‖point t + (1/2 : ℂ)‖ < 1/2 := by
  have ht : 0 ≤ t := ht0.le
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
  have hnormsq := norm_identity t ht
  rw [hf] at hnormsq
  simp only [mul_zero, sub_eq_zero] at hnormsq
  have hanorm : ‖a (point t)‖ = 1 := by
    rw [Complex.normSq_eq_norm_sq] at hnormsq
    have hn := norm_nonneg (a (point t))
    nlinarith
  have h1 : 1+point t ≠ 0 := by
    intro heq
    have hi := congrArg Complex.im heq
    simp [point, Complex.add_im, Complex.mul_im] at hi
    linarith
  have h2 : 1+5*point t ≠ 0 := by
    intro heq
    have hi := congrArg Complex.im heq
    simp [point, Complex.add_im, Complex.mul_im] at hi
    linarith
  have hprime : aprime (point t) ≠ 0 := mul_ne_zero (pow_ne_zero _ h1) h2
  have hone : ‖1+point t‖ < 1 := by
    have hsq := one_add_normsq t ht
    rw [Complex.normSq_eq_norm_sq] at hsq
    have hn := norm_nonneg (1+point t)
    nlinarith
  have hpow : ‖(1+point t)^4‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hone (by norm_num)
  have hb : b (point t) ≠ 0 := by
    intro heq
    have he : (1+point t)^4 = (-4 : ℂ) := by
      dsimp [b] at heq
      linear_combination heq
    rw [he] at hpow
    norm_num at hpow
  have hdisk : ‖point t + (1/2 : ℂ)‖ < 1/2 := by
    have hsq := point_normsq t ht
    rw [Complex.normSq_eq_norm_sq] at hsq
    have hn := norm_nonneg (point t + (1/2 : ℂ))
    nlinarith
  exact ⟨hanorm,hprime,hb,hdisk⟩

theorem exists_base : ∃ z : ℂ, ‖a z‖ = 1 ∧ aprime z ≠ 0 ∧ b z ≠ 0 ∧ ‖z+(1/2 : ℂ)‖ < 1/2 := by
  obtain ⟨t,ht0,ht1,hf⟩ := exists_t
  exact ⟨point t, base_properties t ht0 ht1 hf⟩

end BrownBase
end
end

-- ===== from lean/Conjectures/BrownMolRootTargets.lean =====
section
open Filter
open scoped Topology
noncomputable section
namespace BrownTargets

def w (a b : ℂ) (n : ℕ) : ℂ := -((n : ℂ)*b)/a^n

def t (a b : ℂ) (n : ℕ) : ℂ := a * Complex.exp (Complex.log (w a b n)/(n : ℂ))

theorem w_nonzero (a b : ℂ) (ha : ‖a‖ = 1) (hb : b ≠ 0) {n : ℕ} (hn : 0 < n) :
    w a b n ≠ 0 := by
  have ha0 : a ≠ 0 := by intro h; simp [h] at ha
  simp [w, ha0, hb, Nat.ne_of_gt hn]

theorem target_power (a b : ℂ) (ha : ‖a‖ = 1) (hb : b ≠ 0) {n : ℕ} (hn : 0 < n) :
    (t a b n)^n = -((n : ℂ)*b) := by
  have ha0 : a ≠ 0 := by intro h; simp [h] at ha
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  rw [t,mul_pow,← Complex.exp_nat_mul]
  have he : (n : ℂ)*(Complex.log (w a b n)/(n : ℂ)) = Complex.log (w a b n) := by field_simp
  rw [he, Complex.exp_log (w_nonzero a b ha hb hn)]
  dsimp [w]
  field_simp

theorem w_norm (a b : ℂ) (ha : ‖a‖ = 1) (n : ℕ) : ‖w a b n‖ = (n : ℝ)*‖b‖ := by
  simp [w, norm_pow, ha]

theorem log_over_n_tendsto_zero (a b : ℂ) (ha : ‖a‖ = 1) (hb : b ≠ 0) :
    Tendsto (fun n : ℕ => Complex.log (w a b n)/(n : ℂ)) atTop (𝓝 0) := by
  have hnormb : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog0 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by norm_num)
  have hlog := hlog0.comp hnat
  have hconst : Tendsto (fun n : ℕ => (|Real.log ‖b‖|+Real.pi)/(n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hnat
  have hmajor : Tendsto (fun n : ℕ => (Real.log (n : ℝ)+|Real.log ‖b‖|+Real.pi)/(n : ℝ)) atTop (𝓝 0) := by
    convert hlog.add hconst using 1
    ext n
    simp only [Function.comp_apply]
    ring
    all_goals simp
  apply squeeze_zero_norm' _ hmajor
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast hn
  have hnne : (n : ℝ) ≠ 0 := ne_of_gt hnpos
  have hlogn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hlogre : (Complex.log (w a b n)).re = Real.log (n : ℝ) + Real.log ‖b‖ := by
    rw [Complex.log_re, w_norm a b ha, Real.log_mul hnne (ne_of_gt hnormb)]
  have him := Complex.abs_arg_le_pi (w a b n)
  have htriangle := Complex.norm_le_abs_re_add_abs_im (Complex.log (w a b n))
  rw [hlogre, Complex.log_im] at htriangle
  have hnum : ‖Complex.log (w a b n)‖ ≤ Real.log (n : ℝ)+|Real.log ‖b‖|+Real.pi := by
    have habs := abs_add_le (Real.log (n : ℝ)) (Real.log ‖b‖)
    rw [abs_of_nonneg hlogn] at habs
    linarith
  rw [norm_div, Complex.norm_natCast]
  exact div_le_div_of_nonneg_right hnum hnpos.le

theorem target_tendsto (a b : ℂ) (ha : ‖a‖ = 1) (hb : b ≠ 0) :
    Tendsto (t a b) atTop (𝓝 a) := by
  have he := Complex.continuous_exp.continuousAt.tendsto.comp (log_over_n_tendsto_zero a b ha hb)
  change Tendsto (fun n => a * Complex.exp (Complex.log (w a b n)/(n : ℂ))) atTop (𝓝 a)
  simpa only [Function.comp_apply, Complex.exp_zero, mul_one] using tendsto_const_nhds.mul he
end BrownTargets
end
end

-- ===== from lean/Conjectures/BrownMolPreimages.lean =====
section
open Polynomial Filter
open scoped Topology
noncomputable section
namespace BrownMol

theorem exists_local_preimages (a : ℂ[X]) (z0 b0 : ℂ)
    (ha : ‖a.eval z0‖ = 1) (ha' : a.derivative.eval z0 ≠ 0) (hb : b0 ≠ 0) :
    ∃ x : ℕ → ℂ, Tendsto x atTop (𝓝 z0) ∧
      ∀ᶠ n in atTop, (a.eval (x n))^n = -((n : ℂ)*b0) := by
  let f : ℂ → ℂ := fun z => a.eval z
  have hf : HasStrictDerivAt f (a.derivative.eval z0) z0 := a.hasStrictDerivAt z0
  let inv := hf.localInverse f (a.derivative.eval z0) z0 ha'
  have hinv : inv (f z0) = z0 := (hf.eventually_left_inverse ha').self_of_nhds
  have ht : Tendsto (BrownTargets.t (f z0) b0) atTop (𝓝 (f z0)) :=
    BrownTargets.target_tendsto _ _ ha hb
  have hx : Tendsto (fun n => inv (BrownTargets.t (f z0) b0 n)) atTop (𝓝 z0) := by
    have hc : Tendsto inv (𝓝 (f z0)) (𝓝 (inv (f z0))) :=
      (hf.to_localInverse ha').hasDerivAt.continuousAt.tendsto
    have hh := hc.comp ht
    rw [hinv] at hh
    exact hh
  refine ⟨fun n => inv (BrownTargets.t (f z0) b0 n), hx, ?_⟩
  have hright := ht.eventually (hf.eventually_right_inverse ha')
  filter_upwards [hright, Filter.eventually_ge_atTop 1] with n hn hnpos
  change f (inv (BrownTargets.t (f z0) b0 n)) = BrownTargets.t (f z0) b0 n at hn
  change (f (inv (BrownTargets.t (f z0) b0 n)))^n = -((n : ℂ)*b0)
  rw [hn]
  exact BrownTargets.target_power _ _ ha hb (by omega)

end BrownMol
end
end

-- ===== from lean/Conjectures/BrownMolGeneralRoot.lean =====
section
open Polynomial
noncomputable section
namespace BrownMol

theorem root_near_of_derivative_bound (p : ℂ[X]) (c : ℂ) (R : ℝ) (hR : 0 < R)
    (n : ℕ) (hdegree : p.natDegree ≤ n)
    (hbound : (n : ℝ)*‖p.eval c‖ < R*‖p.derivative.eval c‖) :
    ∃ z, p.IsRoot z ∧ ‖c-z‖ < R := by
  classical
  by_cases hz : p.eval c = 0
  · exact ⟨c, hz, by simpa using hR⟩
  by_contra hnone
  have hfar : ∀ z ∈ p.roots, R ≤ ‖c-z‖ := by
    intro z hzroot
    by_contra hnot
    exact hnone ⟨z,isRoot_of_mem_roots hzroot,lt_of_not_ge hnot⟩
  let m : Multiset ℝ := (p.roots.map (fun z => ‖(1 : ℂ)/(c-z)‖))
  have hm : ∀ x ∈ m, x ≤ 1/R := by
    intro x hx
    obtain ⟨z,hzroot,rfl⟩ := Multiset.mem_map.mp hx
    rw [norm_div, norm_one]
    exact one_div_le_one_div_of_le hR (hfar z hzroot)
  have hcard : m.card ≤ n := by
    simp only [m, Multiset.card_map, ← (IsAlgClosed.splits p).natDegree_eq_card_roots]
    exact hdegree
  have hsum : ‖(p.roots.map (fun z => (1 : ℂ)/(c-z))).sum‖ ≤ (n : ℝ)/R := by
    have hn := norm_multiset_sum_le (p.roots.map (fun z => (1 : ℂ)/(c-z)))
    simp only [Multiset.map_map] at hn
    have hn' : ‖(p.roots.map (fun z => (1 : ℂ)/(c-z))).sum‖ ≤ m.sum := by
      simpa [m, Function.comp_def] using hn
    have hc := Multiset.sum_le_card_nsmul m (1/R) hm
    calc
      _ ≤ m.sum := hn'
      _ ≤ (m.card : ℝ)*(1/R) := by simpa [nsmul_eq_mul] using hc
      _ ≤ (n : ℝ)*(1/R) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ = (n : ℝ)/R := by ring
  have hid := (IsAlgClosed.splits p).eval_derivative_eq_eval_mul_sum hz
  have hder : ‖p.derivative.eval c‖ ≤ ‖p.eval c‖*((n : ℝ)/R) := by
    rw [hid,norm_mul]
    exact mul_le_mul_of_nonneg_left hsum (norm_nonneg _)
  have hmul := mul_le_mul_of_nonneg_left hder hR.le
  have hid' : R*(‖p.eval c‖*((n : ℝ)/R)) = (n : ℝ)*‖p.eval c‖ := by field_simp
  rw [hid'] at hmul
  linarith


end BrownMol
end
end

-- ===== from lean/Conjectures/BrownMolSequenceRoot.lean =====
section
open Polynomial Filter
open scoped Topology
noncomputable section
namespace BrownMol

theorem roots_near_from_scaled_limits (p : ℕ → ℂ[X]) (x : ℕ → ℂ) (L : ℂ)
    (K : ℕ) (hK : 0 < K) (hL : L ≠ 0)
    (hdeg : ∀ n, (p n).natDegree ≤ K*n)
    (hval : Tendsto (fun n => (p n).eval (x n) / (n : ℂ)) atTop (𝓝 0))
    (hder : Tendsto (fun n => (p n).derivative.eval (x n) / (n : ℂ)^2) atTop (𝓝 L))
    (R : ℝ) (hR : 0 < R) :
    ∀ᶠ n in atTop, ∃ z, (p n).IsRoot z ∧ ‖x n-z‖ < R := by
  have hLpos : 0 < ‖L‖ := norm_pos_iff.mpr hL
  let ε : ℝ := R*‖L‖/(2*(K : ℝ))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hv := (Metric.tendsto_nhds.mp hval) ε hε
  have hd := (Metric.tendsto_nhds.mp hder) (‖L‖/2) (by positivity)
  filter_upwards [hv,hd,Filter.eventually_ge_atTop 1] with n hnv hnd hn
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast hn
  have hv' : ‖(p n).eval (x n)‖ < ε*(n : ℝ) := by
    simp only [dist_zero_right, norm_div, norm_natCast] at hnv
    exact (div_lt_iff₀ hn0).mp hnv
  have hd' : ‖L‖/2 < ‖(p n).derivative.eval (x n)‖/(n : ℝ)^2 := by
    rw [dist_eq_norm] at hnd
    have ht := norm_sub_norm_le L ((p n).derivative.eval (x n)/(n : ℂ)^2)
    rw [norm_sub_rev] at ht
    simp only [norm_div, norm_pow, norm_natCast] at ht
    linarith
  have hd'' : (‖L‖/2)*(n : ℝ)^2 < ‖(p n).derivative.eval (x n)‖ := by
    exact (lt_div_iff₀ (by positivity)).mp hd'
  have hK0 : 0 < (K : ℝ) := by exact_mod_cast hK
  have hdeg' : ((p n).natDegree : ℝ) ≤ (K : ℝ)*(n : ℝ) := by exact_mod_cast hdeg n
  have hcalc : ((p n).natDegree : ℝ)*‖(p n).eval (x n)‖ < R*‖(p n).derivative.eval (x n)‖ := by
    have hv0 : 0 ≤ ‖(p n).eval (x n)‖ := norm_nonneg _
    have hm1 := mul_le_mul_of_nonneg_right hdeg' hv0
    have hm2 := mul_lt_mul_of_pos_left hv' (mul_pos hK0 hn0)
    have hm3 := mul_lt_mul_of_pos_left hd'' hR
    dsimp [ε] at hm2
    field_simp at hm2
    nlinarith
  exact root_near_of_derivative_bound (p n) (x n) R hR _ le_rfl hcalc
end BrownMol
end
end

-- ===== from lean/Conjectures/BrownMolFamily.lean =====
section
open Polynomial Filter
open scoped Topology
noncomputable section
namespace BrownMol

def family (a b : ℂ[X]) (n : ℕ) : ℂ[X] := a^n + C (n : ℂ)*b

theorem family_eval (a b : ℂ[X]) (n : ℕ) (z : ℂ) :
    (family a b n).eval z = (a.eval z)^n + (n : ℂ)*(b.eval z) := by
  simp [family]

theorem family_derivative_eval (a b : ℂ[X]) (n : ℕ) (z : ℂ) :
    (family a b n).derivative.eval z = (n : ℂ)*(a.eval z)^(n-1)*(a.derivative.eval z) +
      (n : ℂ)*(b.derivative.eval z) := by
  simp [family, derivative_add, derivative_pow]

theorem family_degree (a b : ℂ[X]) (n : ℕ) :
    (family a b n).natDegree ≤ (a.natDegree+b.natDegree+1)*n := by
  cases n with
  | zero => simp [family]
  | succ n =>
    have ha : (a^(n+1)).natDegree ≤ (n+1)*a.natDegree := natDegree_pow_le
    have hb : (C ((n+1 : ℕ) : ℂ)*b).natDegree ≤ b.natDegree := by
      calc
        _ ≤ (C ((n+1 : ℕ) : ℂ)).natDegree + b.natDegree := natDegree_mul_le
        _ ≤ b.natDegree := by rw [natDegree_C, zero_add]
    apply (natDegree_add_le _ _).trans
    apply max_le <;> nlinarith

theorem scaled_value_eq (a b : ℂ[X]) (z b0 : ℂ) (n : ℕ) (hn : 0 < n)
    (hpower : (a.eval z)^n = -((n : ℂ)*b0)) :
    (family a b n).eval z / (n : ℂ) = b.eval z-b0 := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  rw [family_eval,hpower]
  field_simp
  ring

theorem scaled_derivative_eq (a b : ℂ[X]) (z b0 : ℂ) (n : ℕ) (hn : 0 < n)
    (hb0 : b0 ≠ 0) (hpower : (a.eval z)^n = -((n : ℂ)*b0)) :
    (family a b n).derivative.eval z / (n : ℂ)^2 =
      -(b0/(a.eval z))*(a.derivative.eval z) + (b.derivative.eval z)/(n : ℂ) := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have ha0 : a.eval z ≠ 0 := by
    intro hzero
    rw [hzero, zero_pow (Nat.ne_of_gt hn)] at hpower
    exact (neg_ne_zero.mpr (mul_ne_zero hn0 hb0)) hpower.symm
  have hpow : (a.eval z)^(n-1)*(a.eval z) = -((n : ℂ)*b0) := by
    rw [← pow_succ, Nat.sub_add_cancel hn]
    exact hpower
  rw [family_derivative_eval]
  field_simp
  linear_combination (a.derivative.eval z)*hpow

theorem family_scaled_limits (a b : ℂ[X]) (z0 : ℂ) (x : ℕ → ℂ)
    (ha : ‖a.eval z0‖ = 1) (hb : b.eval z0 ≠ 0)
    (hx : Tendsto x atTop (𝓝 z0))
    (hpow : ∀ᶠ n in atTop, (a.eval (x n))^n = -((n : ℂ)*b.eval z0)) :
    Tendsto (fun n => (family a b n).eval (x n)/(n : ℂ)) atTop (𝓝 0) ∧
    Tendsto (fun n => (family a b n).derivative.eval (x n)/(n : ℂ)^2) atTop
      (𝓝 (-(b.eval z0 / a.eval z0)*(a.derivative.eval z0))) := by
  have ha0 : a.eval z0 ≠ 0 := by intro h; simp [h] at ha
  have hbcont : Tendsto (fun n => b.eval (x n)) atTop (𝓝 (b.eval z0)) :=
    (b.hasStrictDerivAt z0).hasDerivAt.continuousAt.tendsto.comp hx
  have hacont : Tendsto (fun n => a.eval (x n)) atTop (𝓝 (a.eval z0)) :=
    (a.hasStrictDerivAt z0).hasDerivAt.continuousAt.tendsto.comp hx
  have hadcont : Tendsto (fun n => a.derivative.eval (x n)) atTop (𝓝 (a.derivative.eval z0)) :=
    (a.derivative.hasStrictDerivAt z0).hasDerivAt.continuousAt.tendsto.comp hx
  have hbdcont : Tendsto (fun n => b.derivative.eval (x n)) atTop (𝓝 (b.derivative.eval z0)) :=
    (b.derivative.hasStrictDerivAt z0).hasDerivAt.continuousAt.tendsto.comp hx
  have hval0 : Tendsto (fun n => b.eval (x n)-b.eval z0) atTop (𝓝 0) := by
    simpa using hbcont.sub (tendsto_const_nhds (x := b.eval z0))
  have hvaleq : (fun n => b.eval (x n)-b.eval z0) =ᶠ[atTop]
      (fun n => (family a b n).eval (x n)/(n : ℂ)) := by
    filter_upwards [hpow, Filter.eventually_ge_atTop 1] with n hn hnpos
    exact (scaled_value_eq a b (x n) _ n (by omega) hn).symm
  have hinv : Tendsto (fun n : ℕ => (1 : ℂ)/(n : ℂ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hder0 : Tendsto
      (fun n => -(b.eval z0 / a.eval (x n))*(a.derivative.eval (x n)) +
        (b.derivative.eval (x n))*((1 : ℂ)/(n : ℂ))) atTop
      (𝓝 (-(b.eval z0 / a.eval z0)*(a.derivative.eval z0))) := by
    have hdiv := (tendsto_const_nhds (x := b.eval z0)).div hacont ha0
    have hsum := (hdiv.neg.mul hadcont).add (hbdcont.mul hinv)
    simpa only [mul_zero, add_zero, Function.comp_apply, Pi.div_apply] using hsum
  have hdereq : (fun n => -(b.eval z0 / a.eval (x n))*(a.derivative.eval (x n)) +
      (b.derivative.eval (x n))*((1 : ℂ)/(n : ℂ))) =ᶠ[atTop]
      (fun n => (family a b n).derivative.eval (x n)/(n : ℂ)^2) := by
    filter_upwards [hpow, Filter.eventually_ge_atTop 1] with n hn hnpos
    rw [scaled_derivative_eq a b (x n) _ n (by omega) hb hn]
    ring
  exact ⟨hval0.congr' hvaleq, hder0.congr' hdereq⟩

theorem polynomial_family_roots_converge (a b : ℂ[X]) (z0 : ℂ)
    (ha : ‖a.eval z0‖ = 1) (ha' : a.derivative.eval z0 ≠ 0) (hb : b.eval z0 ≠ 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ z, (family a b n).IsRoot z ∧ ‖z-z0‖ < ε := by
  obtain ⟨x,hx,hpow⟩ := exists_local_preimages a z0 (b.eval z0) ha ha' hb
  obtain ⟨hval,hder⟩ := family_scaled_limits a b z0 x ha hb hx hpow
  have ha0 : a.eval z0 ≠ 0 := by intro h; simp [h] at ha
  have hL : -(b.eval z0/a.eval z0)*(a.derivative.eval z0) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr (div_ne_zero hb ha0)) ha'
  let K := a.natDegree+b.natDegree+1
  have hK : 0 < K := by dsimp [K]; omega
  have hroots := roots_near_from_scaled_limits (family a b) x _ K hK hL (family_degree a b)
    hval hder (ε/2) (by positivity)
  have hxnear := (Metric.tendsto_nhds.mp hx) (ε/2) (by positivity)
  filter_upwards [hroots,hxnear] with n hn hnnear
  obtain ⟨z,hz,hclose⟩ := hn
  refine ⟨z,hz,?_⟩
  rw [dist_eq_norm] at hnnear
  have htri := norm_add_le (z-x n) (x n-z0)
  have he : z-x n+(x n-z0)=z-z0 := by ring
  rw [he] at htri
  have hclose' : ‖z-x n‖ < ε/2 := by rw [norm_sub_rev]; exact hclose
  linarith

end BrownMol
end
end

-- ===== from lean/Conjectures/BrownMolDiameter.lean =====
section
namespace BrownTree

open SimpleGraph

private theorem edist_center_le_two (r : ℕ) (v : Vertex r) :
    (graph r).edist v center ≤ 2 := by
  cases v with
  | none => simp [center]
  | some v =>
    rcases v with ⟨i, j⟩
    cases j with
    | none =>
      let p : (graph r).Walk (hub i) center := .cons (by simp [graph, adj, hub, center]) .nil
      have h := SimpleGraph.edist_le p
      have h1 : (graph r).edist (hub i) center ≤ 1 := by simpa [p, Walk.length] using h
      exact h1.trans (by norm_num)
    | some j =>
      let p : (graph r).Walk (leaf i j) center := .cons (v := hub i) (by simp [graph, adj, leaf, hub])
        (.cons (by simp [graph, adj, hub, center]) .nil)
      have h := SimpleGraph.edist_le p
      simpa [p, leaf, Walk.length] using h

theorem graph_diameter_four (r : ℕ) (hr : 2 ≤ r) : (graph r).diam = 4 := by
  have hupper : (graph r).ediam ≤ 4 := by
    apply SimpleGraph.ediam_le_of_edist_le
    intro u v
    calc
      (graph r).edist u v ≤ (graph r).edist u center + (graph r).edist center v :=
        SimpleGraph.edist_triangle
      _ ≤ 2 + 2 := add_le_add (edist_center_le_two r u) (by
        rw [SimpleGraph.edist_comm]; exact edist_center_le_two r v)
      _ = 4 := by norm_num
  let i : Fin r := ⟨0, by omega⟩
  let j : Fin r := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i, j, Fin.ext_iff]
  let p : (graph r).Walk (leaf i 0) (leaf j 0) :=
    .cons (v := hub i) (by simp [graph, adj, leaf, hub])
      (.cons (v := center) (by simp [graph, adj, hub, center])
        (.cons (v := hub j) (by simp [graph, adj, hub, center])
          (.cons (by simp [graph, adj, leaf, hub]) .nil)))
  have hp : p.IsPath := by
    simp [Walk.isPath_def, p, Walk.support, leaf, hub, center, hij]
  obtain ⟨q, hq, hdist⟩ := (graph_isTree r).connected.exists_path_of_dist (leaf i 0) (leaf j 0)
  have hpq : p = q := ((graph_isTree r).existsUnique_path _ _).unique hp hq
  have hdist4 : (graph r).dist (leaf i 0) (leaf j 0) = 4 := by
    rw [← hdist, ← hpq]
    rfl
  have hne : (graph r).ediam ≠ ⊤ := ne_top_of_le_ne_top (by norm_num : (4 : ℕ∞) ≠ ⊤) hupper
  have hlower := SimpleGraph.dist_le_diam (G := graph r) hne (u := leaf i 0) (v := leaf j 0)
  have hupper' : (graph r).diam ≤ 4 := by
    unfold SimpleGraph.diam
    exact_mod_cast ENat.toNat_le_toNat hupper (by norm_num : (4 : ℕ∞) ≠ ⊤)
  omega

end BrownTree
end

-- ===== from lean/Conjectures/BrownMolInfiniteFamily.lean =====
section
open Polynomial Filter
open scoped Topology
noncomputable section
namespace BrownMol

theorem A_matches (z : ℂ) : A.eval z = BrownBase.a z := by simp [A_eval, BrownBase.a]
theorem B_matches (z : ℂ) : B.eval z = BrownBase.b z := by simp [B_eval, BrownBase.b]
theorem A_deriv_matches (z : ℂ) : A.derivative.eval z = BrownBase.aprime z := by
  simp [A_deriv_eval, BrownBase.aprime]

theorem family_roots_in_disk :
    ∀ᶠ n in atTop, ∃ z : ℂ, (family A B n).IsRoot z ∧ z ≠ 0 ∧ ‖z+(1/2 : ℂ)‖ < 1/2 := by
  obtain ⟨z0,ha,ha',hb,hdisk⟩ := BrownBase.exists_base
  have ha0 : ‖A.eval z0‖ = 1 := by simpa [A_matches] using ha
  have ha0' : A.derivative.eval z0 ≠ 0 := by simpa [A_deriv_matches] using ha'
  have hb0 : B.eval z0 ≠ 0 := by simpa [B_matches] using hb
  let ε : ℝ := (1/2-‖z0+(1/2 : ℂ)‖)/2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hroots := polynomial_family_roots_converge A B z0 ha0 ha0' hb0 ε hε
  filter_upwards [hroots] with n hn
  obtain ⟨z,hz,hclose⟩ := hn
  have htri := norm_add_le (z-z0) (z0+(1/2 : ℂ))
  have he : z-z0+(z0+(1/2 : ℂ)) = z+(1/2 : ℂ) := by ring
  rw [he] at htri
  have hinside : ‖z+(1/2 : ℂ)‖ < 1/2 := by dsimp [ε] at hclose; linarith
  have hne : z ≠ 0 := by
    intro h
    subst z
    norm_num at hinside
  exact ⟨z,hz,hne,hinside⟩

theorem infinite_tree_counterfamily :
    ∀ᶠ n in atTop, (BrownTree.graph n).IsTree ∧ (BrownTree.graph n).diam = 4 ∧
      Fintype.card (BrownTree.Vertex n) = 5*n+1 ∧
      ∃ z : ℂ, (subtreePolynomial n).IsRoot z ∧ z ≠ 0 ∧ ‖z+(1/2 : ℂ)‖ < 1/2 := by
  filter_upwards [family_roots_in_disk, Filter.eventually_ge_atTop 2] with n hn hn2
  obtain ⟨z,hz,hne,hdisk⟩ := hn
  refine ⟨BrownTree.graph_isTree n, BrownTree.graph_diameter_four n hn2, BrownTree.card_vertices n, z, ?_, hne, hdisk⟩
  rw [Polynomial.IsRoot, subtreePolynomial_eval]
  have hp : (1+z*(1+z)^4)^n + (n : ℂ)*((1+z)^4+4) = 0 := by
    simpa [Polynomial.IsRoot, family_eval, A_eval, B_eval] using hz
  rw [hp, mul_zero]

end BrownMol
end
end

namespace BrownMolBridge
open SimpleGraph

variable {V W : Type} {G : SimpleGraph V} {G' : SimpleGraph W}

lemma edist_le_iso (φ : G ≃g G') (u v : V) : G'.edist (φ u) (φ v) ≤ G.edist u v := by
  by_cases h : G.edist u v = ⊤
  · rw [h]; exact le_top
  · obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top h
    rw [← hp]
    calc G'.edist (φ u) (φ v) ≤ (p.map φ.toHom).length := SimpleGraph.edist_le _
      _ = p.length := by rw [SimpleGraph.Walk.length_map]

lemma edist_iso (φ : G ≃g G') (u v : V) : G'.edist (φ u) (φ v) = G.edist u v := by
  apply le_antisymm (edist_le_iso φ u v)
  have h := edist_le_iso φ.symm (φ u) (φ v)
  simpa using h

lemma diam_iso (φ : G ≃g G') : G'.diam = G.diam := by
  rw [SimpleGraph.diam_def, SimpleGraph.diam_def]
  congr 1
  rw [← (φ.toEquiv.prodCongr φ.toEquiv).iSup_comp]
  congr 1
  funext p
  exact edist_iso φ p.1 p.2

/-- An isomorphism restricts to an isomorphism of induced subgraphs. -/
noncomputable def induceIso (φ : G ≃g G') (S : Set V) : G.induce S ≃g G'.induce (φ '' S) where
  toEquiv := Equiv.Set.image φ S φ.injective
  map_rel_iff' := by
    intro a b
    change G'.Adj (φ a) (φ b) ↔ G.Adj a b
    exact φ.map_adj_iff

lemma subtreePolynomial_iso [Fintype V] [Fintype W] (φ : G ≃g G') :
    Prove2MeBrownMol.subtreePolynomial G' = Prove2MeBrownMol.subtreePolynomial G := by
  classical
  unfold Prove2MeBrownMol.subtreePolynomial
  symm
  refine Finset.sum_equiv (Equiv.finsetCongr φ.toEquiv) ?_ ?_
  · intro S
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
      Equiv.finsetCongr_apply, Finset.map_nonempty]
    rw [Finset.coe_map]
    exact and_congr_right fun _ => (induceIso φ (S : Set V)).connected_iff
  · intro S _
    simp [Equiv.finsetCongr_apply, Finset.card_map]

lemma source_eq_platform (r : ℕ) :
    BrownMol.subtreePolynomial r = Prove2MeBrownMol.subtreePolynomial (BrownTree.graph r) := by
  classical
  unfold BrownMol.subtreePolynomial Prove2MeBrownMol.subtreePolynomial
  symm
  apply Finset.sum_subtype
  intro S
  simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
  rw [BrownTree.connected_iff_induced_connected]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    obtain ⟨⟨v, hv⟩⟩ := h.nonempty
    exact ⟨v, hv⟩

end BrownMolBridge

open Prove2MeBrownMol

open scoped BigOperators

theorem solution :
    ∃ N : ℕ, ∀ r ≥ N, ∃ G : SimpleGraph (Fin (5*r+1)),
      G.IsTree ∧ G.diam = 4 ∧
      ∃ z : ℂ, z ≠ 0 ∧ (subtreePolynomial G).IsRoot z ∧ ‖z+(1/2 : ℂ)‖ < 1/2 := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 BrownMol.infinite_tree_counterfamily
  refine ⟨N, fun r hr => ?_⟩
  obtain ⟨htree, hdiam, hcard, z, hz, hne, hdisk⟩ := hN r hr
  let e : BrownTree.Vertex r ≃ Fin (5*r+1) := Fintype.equivFinOfCardEq hcard
  let φ := SimpleGraph.Iso.map e (BrownTree.graph r)
  refine ⟨_, φ.isTree_iff.mp htree, ?_, z, hne, ?_, hdisk⟩
  · rw [BrownMolBridge.diam_iso φ, hdiam]
  · rw [BrownMolBridge.subtreePolynomial_iso φ, ← BrownMolBridge.source_eq_platform]
    exact hz
