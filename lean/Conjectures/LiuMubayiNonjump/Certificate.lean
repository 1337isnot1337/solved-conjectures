/-
Exact Bernstein certificates for the chain construction of
`results/liu-mubayi-nonjump/CHAIN.md`, Section 6.

The checker `certify` works on tensors of Bernstein coefficients (degree three in each
variable, each coefficient a difference of two natural numbers), bisecting axis `d mod k` at
depth `d`, as in `chain_check.py`.  Its soundness (`certify_sound`) is proved below; each
instance is evaluated by the kernel with `decide +kernel` (no `native_decide`), split into
subtrees to bound the kernel's memory use.
-/
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Basic.Real.Basic

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace LiuMubayiNonjump

/-- Dense tensor of Bernstein coefficients, degree three in each variable.  A leaf `leaf p n`
stands for the integer `p - n`; all arithmetic is on natural numbers. -/
inductive Ten where
  | leaf (p n : Nat)
  | node (a b c d : Ten)

namespace Ten

def addC (x y : Nat) : Ten → Ten
  | leaf p n => leaf (x + p) (y + n)
  | node a b c d => node (addC x y a) (addC x y b) (addC x y c) (addC x y d)

def add : Ten → Ten → Ten
  | leaf x y, t => addC x y t
  | node a b c d, leaf x y => node (addC x y a) (addC x y b) (addC x y c) (addC x y d)
  | node a b c d, node a' b' c' d' => node (add a a') (add b b') (add c c') (add d d')

def smul (k : Nat) : Ten → Ten
  | leaf p n => leaf (k * p) (k * n)
  | node a b c d => node (smul k a) (smul k b) (smul k c) (smul k d)

def neg : Ten → Ten
  | leaf p n => leaf n p
  | node a b c d => node (neg a) (neg b) (neg c) (neg d)

def smulI : Int → Ten → Ten
  | Int.ofNat k, t => smul k t
  | Int.negSucc k, t => neg (smul (k+1) t)

def splitL : Nat → Ten → Ten
  | _, leaf p n => leaf (8 * p) (8 * n)
  | 0, node a b c d =>
      node (smul 8 a) (smul 4 (add a b)) (smul 2 (add (add a (smul 2 b)) c))
        (add (add a (smul 3 b)) (add (smul 3 c) d))
  | j+1, node a b c d => node (splitL j a) (splitL j b) (splitL j c) (splitL j d)

def splitR : Nat → Ten → Ten
  | _, leaf p n => leaf (8 * p) (8 * n)
  | 0, node a b c d =>
      node (add (add a (smul 3 b)) (add (smul 3 c) d)) (smul 2 (add (add b (smul 2 c)) d))
        (smul 4 (add c d)) (smul 8 d)
  | j+1, node a b c d => node (splitR j a) (splitR j b) (splitR j c) (splitR j d)

def good (strict : Bool) : Ten → Bool
  | leaf p n => if strict then Nat.blt n p else Nat.ble n p
  | node a b c d => good strict a && good strict b && good strict c && good strict d

def chk (k : Nat) (strict : Bool) : Nat → Nat → Ten → Bool
  | 0, _, t => good strict t
  | f+1, d, t => good strict t ||
      (chk k strict f (d+1) (splitL (d % k) t) && chk k strict f (d+1) (splitR (d % k) t))

def beta (N A B : Nat) : Nat → Ten → Ten
  | 0, t => node (smul (3*N^3) t) (smul (3*N^3) t) (smul (3*N^3) t) (smul (3*N^3) t)
  | 1, t => node (smul (N^2*(3*A)) t) (smul (N^2*(2*A+B)) t) (smul (N^2*(A+2*B)) t)
      (smul (N^2*(3*B)) t)
  | 2, t => node (smul (N*(3*A^2)) t) (smul (N*(A^2+2*A*B)) t) (smul (N*(2*A*B+B^2)) t)
      (smul (N*(3*B^2)) t)
  | 3, t => node (smul (3*A^3) t) (smul (3*A^2*B) t) (smul (3*A*B^2) t) (smul (3*B^3) t)
  | _+4, _ => leaf 0 0

def monoT (N : Nat) : List Nat → List (Nat × Nat) → Ten
  | [], _ => leaf 1 0
  | e :: es, (A, B) :: bs => beta N A B e (monoT N es bs)
  | _ :: _, [] => leaf 0 0

def polyT (N : Nat) (bs : List (Nat × Nat)) : List (Int × List Nat) → Ten
  | [] => leaf 0 0
  | (c, es) :: p => add (smulI c (monoT N es bs)) (polyT N bs p)

end Ten

def validBox : List (Nat × Nat) → Bool
  | [] => true
  | (A, B) :: bs => Nat.blt A B && validBox bs

def validPoly (k : Nat) : List (Int × List Nat) → Bool
  | [] => true
  | (_, es) :: p => (es.length == k) && es.all (fun e => Nat.ble e 3) && validPoly k p

/-- The certificate check for a polynomial `p` on the box `bs` (endpoints divided by `N`). -/
def certify (N : Nat) (bs : List (Nat × Nat)) (p : List (Int × List Nat)) (strict : Bool)
    (fuel : Nat) : Bool :=
  Nat.blt 0 N && validBox bs && validPoly bs.length p &&
    Ten.chk bs.length strict fuel 0 (Ten.polyT N bs p)

end LiuMubayiNonjump
namespace LiuMubayiNonjump
open Ten

noncomputable section

/-- Prepend a coordinate to an infinite coordinate sequence. -/
def scons (a : ℝ) (z : ℕ → ℝ) : ℕ → ℝ
  | 0 => a
  | n+1 => z n

def shift (z : ℕ → ℝ) : ℕ → ℝ := fun n => z (n+1)

@[simp] theorem scons_zero (a : ℝ) (z : ℕ → ℝ) : scons a z 0 = a := rfl
@[simp] theorem shift_scons (a : ℝ) (z : ℕ → ℝ) : shift (scons a z) = z := rfl
theorem scons_shift (z : ℕ → ℝ) : scons (z 0) (shift z) = z := by
  funext n; cases n <;> rfl

/-- Evaluation of a Bernstein tensor at a point of the unit cube. -/
def evB : Ten → (ℕ → ℝ) → ℝ
  | leaf p n, _ => (p:ℝ) - n
  | node a b c d, z => (1 - z 0)^3 * evB a (shift z) + 3 * z 0 * (1 - z 0)^2 * evB b (shift z) +
      3 * z 0 ^ 2 * (1 - z 0) * evB c (shift z) + z 0 ^ 3 * evB d (shift z)

theorem evB_addC (x y : Nat) (t : Ten) (zs : ℕ → ℝ) :
    evB (addC x y t) zs = ((x:ℝ) - y) + evB t zs := by
  induction t generalizing zs with
  | leaf p n => simp [addC, evB]; ring
  | node a b c d iha ihb ihc ihd => simp only [addC, evB, iha, ihb, ihc, ihd]; ring

theorem evB_add (s t : Ten) (zs : ℕ → ℝ) : evB (add s t) zs = evB s zs + evB t zs := by
  induction s generalizing t zs with
  | leaf x y => simp [add, evB_addC, evB]
  | node a b c d iha ihb ihc ihd =>
    cases t with
    | leaf x y => simp only [add, evB, evB_addC]; ring
    | node a' b' c' d' => simp only [add, evB, iha, ihb, ihc, ihd]; ring

theorem evB_smul (k : Nat) (t : Ten) (zs : ℕ → ℝ) : evB (smul k t) zs = k * evB t zs := by
  induction t generalizing zs with
  | leaf p n => simp [smul, evB]; ring
  | node a b c d iha ihb ihc ihd => simp only [smul, evB, iha, ihb, ihc, ihd]; ring

theorem evB_neg (t : Ten) (zs : ℕ → ℝ) : evB (neg t) zs = - evB t zs := by
  induction t generalizing zs with
  | leaf p n => simp [neg, evB]
  | node a b c d iha ihb ihc ihd => simp only [neg, evB, iha, ihb, ihc, ihd]; ring

theorem evB_smulI (k : Int) (t : Ten) (zs : ℕ → ℝ) : evB (smulI k t) zs = k * evB t zs := by
  cases k with
  | ofNat k => simp [smulI, evB_smul]
  | negSucc k =>
    simp only [smulI, evB_neg, evB_smul, Int.cast_negSucc]; push_cast; ring

def halfL : Nat → (ℕ → ℝ) → (ℕ → ℝ)
  | 0, z => scons (z 0 / 2) (shift z)
  | j+1, z => scons (z 0) (halfL j (shift z))

def halfR : Nat → (ℕ → ℝ) → (ℕ → ℝ)
  | 0, z => scons ((1 + z 0) / 2) (shift z)
  | j+1, z => scons (z 0) (halfR j (shift z))

theorem evB_splitL (j : Nat) (t : Ten) (zs : ℕ → ℝ) :
    evB (splitL j t) zs = 8 * evB t (halfL j zs) := by
  induction t generalizing j zs with
  | leaf p n => cases j <;> simp [splitL, evB] <;> ring
  | node a b c d iha ihb ihc ihd =>
    cases j with
    | zero => simp only [splitL, evB, halfL, evB_smul, evB_add, scons_zero, shift_scons]; ring
    | succ j => simp only [splitL, evB, halfL, iha, ihb, ihc, ihd, scons_zero, shift_scons]; ring

theorem evB_splitR (j : Nat) (t : Ten) (zs : ℕ → ℝ) :
    evB (splitR j t) zs = 8 * evB t (halfR j zs) := by
  induction t generalizing j zs with
  | leaf p n => cases j <;> simp [splitR, evB] <;> ring
  | node a b c d iha ihb ihc ihd =>
    cases j with
    | zero => simp only [splitR, evB, halfR, evB_smul, evB_add, scons_zero, shift_scons]; ring
    | succ j => simp only [splitR, evB, halfR, iha, ihb, ihc, ihd, scons_zero, shift_scons]; ring

def Unit01 (zs : ℕ → ℝ) : Prop := ∀ n, 0 ≤ zs n ∧ zs n ≤ 1

def Sgn (strict : Bool) (v : ℝ) : Prop := if strict then 0 < v else 0 ≤ v

theorem bern_pos {z p q r s : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 1) (hp : 0 < p) (hq : 0 < q)
    (hr : 0 < r) (hs : 0 < s) :
    0 < (1-z)^3 * p + 3*z*(1-z)^2 * q + 3*z^2*(1-z) * r + z^3 * s := by
  have e1 : 0 ≤ 1 - z := by linarith
  have a : 0 ≤ (1-z)^3 := pow_nonneg e1 3
  have b : 0 ≤ 3*z*(1-z)^2 := by positivity
  have c : 0 ≤ 3*z^2*(1-z) := by positivity
  have d : 0 ≤ z^3 := pow_nonneg h0 3
  have hsum : (1-z)^3 + 3*z*(1-z)^2 + 3*z^2*(1-z) + z^3 = 1 := by ring
  rcases (show 0 < (1-z)^3 ∨ 0 < 3*z*(1-z)^2 ∨ 0 < 3*z^2*(1-z) ∨ 0 < z^3 by
    by_contra hc
    simp only [not_or, not_lt] at hc
    linarith [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2])
    with h | h | h | h
  · have := mul_pos h hp; nlinarith [mul_nonneg b hq.le, mul_nonneg c hr.le, mul_nonneg d hs.le]
  · have := mul_pos h hq; nlinarith [mul_nonneg a hp.le, mul_nonneg c hr.le, mul_nonneg d hs.le]
  · have := mul_pos h hr; nlinarith [mul_nonneg b hq.le, mul_nonneg a hp.le, mul_nonneg d hs.le]
  · have := mul_pos h hs; nlinarith [mul_nonneg b hq.le, mul_nonneg c hr.le, mul_nonneg a hp.le]

theorem good_sound (strict : Bool) (t : Ten) (h : good strict t = true) (zs : ℕ → ℝ)
    (hz : Unit01 zs) : Sgn strict (evB t zs) := by
  induction t generalizing zs with
  | leaf p n =>
    cases strict <;> simp_all [good, evB, Sgn]
  | node a b c d iha ihb ihc ihd =>
    simp only [good, Bool.and_eq_true] at h
    obtain ⟨⟨⟨ha, hb⟩, hc⟩, hd⟩ := h
    have hz' : Unit01 (shift zs) := fun n => hz (n+1)
    have hz0 := hz 0
    have A := iha ha _ hz'; have B := ihb hb _ hz'
    have C := ihc hc _ hz'; have D := ihd hd _ hz'
    simp only [evB]
    cases strict with
    | true =>
      simp only [Sgn, ite_true] at A B C D ⊢
      exact bern_pos hz0.1 hz0.2 A B C D
    | false =>
      simp only [Sgn, Bool.false_eq_true, ite_false] at A B C D ⊢
      have e1 : 0 ≤ 1 - zs 0 := by linarith [hz0.2]
      have := hz0.1
      positivity

theorem halves (j : Nat) (zs : ℕ → ℝ) (hz : Unit01 zs) :
    ∃ ws, Unit01 ws ∧ (halfL j ws = zs ∨ halfR j ws = zs) := by
  induction j generalizing zs with
  | zero =>
    have hz' : Unit01 (shift zs) := fun n => hz (n+1)
    have hz0 := hz 0
    by_cases hle : zs 0 ≤ 1/2
    · refine ⟨scons (2 * zs 0) (shift zs), ?_, Or.inl ?_⟩
      · intro n; cases n with
        | zero => simp only [scons]; constructor <;> linarith [hz0.1]
        | succ n => exact hz' n
      · simp only [halfL, scons_zero, shift_scons]
        rw [show 2 * zs 0 / 2 = zs 0 by ring, scons_shift]
    · refine ⟨scons (2 * zs 0 - 1) (shift zs), ?_, Or.inr ?_⟩
      · intro n; cases n with
        | zero => simp only [scons]; constructor <;> linarith [hz0.2]
        | succ n => exact hz' n
      · simp only [halfR, scons_zero, shift_scons]
        rw [show (1 + (2 * zs 0 - 1)) / 2 = zs 0 by ring, scons_shift]
  | succ j ih =>
    have hz' : Unit01 (shift zs) := fun n => hz (n+1)
    obtain ⟨ws, hws, h⟩ := ih (shift zs) hz'
    refine ⟨scons (zs 0) ws, ?_, ?_⟩
    · intro n; cases n with
      | zero => exact hz 0
      | succ n => exact hws n
    · rcases h with h | h
      · exact Or.inl (by simp only [halfL, scons_zero, shift_scons, h, scons_shift])
      · exact Or.inr (by simp only [halfR, scons_zero, shift_scons, h, scons_shift])

theorem Sgn_div8 {strict : Bool} {v : ℝ} (h : Sgn strict (8 * v)) : Sgn strict v := by
  cases strict <;> simp only [Sgn, ite_true, Bool.false_eq_true, ite_false] at h ⊢ <;> linarith

theorem chk_sound (k : Nat) (strict : Bool) (f d : Nat) (t : Ten)
    (h : chk k strict f d t = true) (zs : ℕ → ℝ) (hz : Unit01 zs) : Sgn strict (evB t zs) := by
  induction f generalizing d t zs with
  | zero => exact good_sound strict t (by simpa [chk] using h) zs hz
  | succ f ih =>
    simp only [chk, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨hl, hr⟩
    · exact good_sound strict t h zs hz
    · obtain ⟨ws, hws, hw | hw⟩ := halves (d % k) zs hz
      · have := ih _ _ hl ws hws
        rw [evB_splitL, hw] at this
        exact Sgn_div8 this
      · have := ih _ _ hr ws hws
        rw [evB_splitR, hw] at this
        exact Sgn_div8 this

def monoEval : List Nat → List ℝ → ℝ
  | [], _ => 1
  | _ :: _, [] => 0
  | e :: es, x :: xs => x ^ e * monoEval es xs

def evalPoly : List (Int × List Nat) → List ℝ → ℝ
  | [], _ => 0
  | (c, es) :: p, xs => (c : ℝ) * monoEval es xs + evalPoly p xs

def zOf (N : Nat) : List (Nat × Nat) → List ℝ → (ℕ → ℝ)
  | (A, B) :: bs, x :: xs => scons ((x - (A:ℝ)/N) / (((B:ℝ) - A)/N)) (zOf N bs xs)
  | _, _ => fun _ => 0

def inBox (N : Nat) : List (Nat × Nat) → List ℝ → Prop
  | [], [] => True
  | (A, B) :: bs, x :: xs => ((A:ℝ)/N ≤ x ∧ x ≤ (B:ℝ)/N) ∧ inBox N bs xs
  | _, _ => False

theorem beta_eval (N A B : Nat) (hN : 0 < N) (hAB : A < B) (e : Nat) (he : e ≤ 3) (t : Ten)
    (x : ℝ) (zs : ℕ → ℝ) :
    evB (beta N A B e t) (scons ((x - (A:ℝ)/N) / (((B:ℝ) - A)/N)) zs)
      = 3 * (N:ℝ)^3 * x^e * evB t zs := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hAB' : (0:ℝ) < (B:ℝ) - A := by
    have : (A:ℝ) < B := by exact_mod_cast hAB
    linarith
  set z := (x - (A:ℝ)/N) / (((B:ℝ) - A)/N) with hz
  have hx : x = ((A:ℝ) + ((B:ℝ) - A) * z) / N := by
    rw [hz]; field_simp; ring
  rw [hx]
  interval_cases e <;> simp only [beta, evB, evB_smul, scons_zero, shift_scons] <;> push_cast <;>
    field_simp <;> ring

theorem monoT_eval (N : Nat) (hN : 0 < N) :
    ∀ (es : List Nat) (bs : List (Nat × Nat)) (xs : List ℝ),
      validBox bs = true → es.length = bs.length → es.all (fun e => Nat.ble e 3) = true →
      inBox N bs xs →
      evB (monoT N es bs) (zOf N bs xs) = (3 * (N:ℝ)^3) ^ bs.length * monoEval es xs
  | [], [], [], _, _, _, _ => by simp [monoT, evB, monoEval]
  | [], [], _ :: _, _, _, _, h => by simp [inBox] at h
  | [], _ :: _, _, _, h, _, _ => by simp at h
  | _ :: _, [], _, _, h, _, _ => by simp at h
  | _ :: _, _ :: _, [], _, _, _, h => by simp [inBox] at h
  | e :: es, (A, B) :: bs, x :: xs, hv, hl, ha, hi => by
    simp only [validBox, Bool.and_eq_true, Nat.blt_eq] at hv
    simp only [List.all_cons, Bool.and_eq_true, Nat.ble_eq] at ha
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    simp only [inBox] at hi
    simp only [monoT, zOf, monoEval]
    rw [beta_eval N A B hN hv.1 e ha.1, monoT_eval N hN es bs xs hv.2 hl ha.2 hi.2]
    simp only [List.length_cons, pow_succ]
    ring

theorem polyT_eval (N : Nat) (hN : 0 < N) (bs : List (Nat × Nat)) (xs : List ℝ)
    (hv : validBox bs = true) (hi : inBox N bs xs) :
    ∀ p : List (Int × List Nat), validPoly bs.length p = true →
      evB (polyT N bs p) (zOf N bs xs) = (3 * (N:ℝ)^3) ^ bs.length * evalPoly p xs
  | [], _ => by simp [polyT, evB, evalPoly]
  | (c, es) :: p, h => by
    simp only [validPoly, Bool.and_eq_true, beq_iff_eq] at h
    simp only [polyT, evalPoly, evB_add, evB_smulI]
    rw [monoT_eval N hN es bs xs hv h.1.1 h.1.2 hi, polyT_eval N hN bs xs hv hi p h.2]
    ring

theorem zOf_unit (N : Nat) (hN : 0 < N) :
    ∀ (bs : List (Nat × Nat)) (xs : List ℝ), validBox bs = true → inBox N bs xs →
      Unit01 (zOf N bs xs)
  | [], [], _, _ => by intro n; simp [zOf]
  | [], _ :: _, _, h => by simp [inBox] at h
  | _ :: _, [], _, h => by simp [inBox] at h
  | (A, B) :: bs, x :: xs, hv, hi => by
    simp only [validBox, Bool.and_eq_true, Nat.blt_eq] at hv
    simp only [inBox] at hi
    have hN' : (0:ℝ) < N := by exact_mod_cast hN
    have hAB' : (0:ℝ) < ((B:ℝ) - A)/N := by
      have : (A:ℝ) < B := by exact_mod_cast hv.1
      apply div_pos _ hN'; linarith
    intro n
    cases n with
    | zero =>
      simp only [zOf, scons_zero]
      constructor
      · apply div_nonneg _ hAB'.le; linarith [hi.1.1]
      · rw [div_le_one hAB']
        have : (B:ℝ)/N - A/N = ((B:ℝ) - A)/N := by ring
        linarith [hi.1.2]
    | succ n => exact zOf_unit N hN bs xs hv.2 hi.2 n

theorem certify_sound (N : Nat) (bs : List (Nat × Nat)) (p : List (Int × List Nat))
    (strict : Bool) (fuel : Nat) (h : certify N bs p strict fuel = true) (xs : List ℝ)
    (hx : inBox N bs xs) : Sgn strict (evalPoly p xs) := by
  simp only [certify, Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨⟨⟨hN, hv⟩, hp⟩, hc⟩ := h
  have hs := chk_sound _ _ _ _ _ hc (zOf N bs xs) (zOf_unit N hN bs xs hv hx)
  rw [polyT_eval N hN bs xs hv hx p hp] at hs
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hpos : (0:ℝ) < (3 * (N:ℝ)^3) ^ bs.length := by positivity
  cases strict
  · simp only [Sgn, Bool.false_eq_true, ite_false] at hs ⊢
    exact nonneg_of_mul_nonneg_right (by linarith) hpos
  · simp only [Sgn, ite_true] at hs ⊢
    exact pos_of_mul_pos_right hs hpos.le

theorem chk_split (k : Nat) (s : Bool) (f d : Nat) (t : Ten)
    (hl : Ten.chk k s f (d+1) (Ten.splitL (d % k) t) = true)
    (hr : Ten.chk k s f (d+1) (Ten.splitR (d % k) t) = true) : Ten.chk k s (f+1) d t = true := by
  simp [Ten.chk, hl, hr]

end

end LiuMubayiNonjump

namespace LiuMubayiNonjump
theorem certify_of {N : Nat} {bs : List (Nat × Nat)} {p : List (Int × List Nat)} {strict : Bool}
    {fuel : Nat} (h1 : Nat.blt 0 N = true) (h2 : validBox bs = true)
    (h3 : validPoly bs.length p = true)
    (h4 : Ten.chk bs.length strict fuel 0 (Ten.polyT N bs p) = true) :
    certify N bs p strict fuel = true := by
  simp [certify, h1, h2, h3, h4]
end LiuMubayiNonjump
namespace LiuMubayiNonjump

noncomputable section

/-! ## The constants and polynomials of the chain argument (CHAIN.md, Sections 1–3) -/

/-- `c = λ(B) = 91/2187`. -/
def cc : ℝ := 91/2187
def gg : ℝ := 11/200
def LL : ℝ := 1321/24000
def UU : ℝ := 331/6000
def hh (t : ℝ) : ℝ := t * (1 - t)
/-- The maximum of `T_0` at distinguished fraction `t`. -/
def HH (t : ℝ) : ℝ := t * (1-t)^2 / 4 + cc * (1-t)^3
/-- The envelope `A`. -/
def AA (t : ℝ) : ℝ :=
  if t ≤ 1/5 then gg else if t ≤ 1/4 then gg + (5*t-1)*4*(HH (1/4) - gg) else HH t
/-- The value after one step of the chain. -/
def II (t r p a : ℝ) : ℝ := (1-t)^2 * (t * hh r + (1-t) * (r*(1-r)^2*p + (1-r)^3*a))
def DD (t r u : ℝ) : ℝ :=
  t/4 + (1-t)*cc - t*hh r - (1-t)*(r*(1-r)^2*hh u + (1-r)^3*AA u)
/-- The value at the top. -/
def OO (s q t r p : ℝ) : ℝ :=
  s*(1-s)^2*(hh q + (1-q)^2*(1-t)*r/4) + q*(1-s)*s^2*hh t + s^3*p
def WW (s q t r : ℝ) : ℝ := OO s q t r (II t r (1/4) gg)

end

end LiuMubayiNonjump
namespace LiuMubayiNonjump
noncomputable section
def P_base0 : List (Int × List Nat) :=
  [(-91150, [3]), (164100, [2]), (-54750, [1]), (5857, [0])]

def B_base0 : List (Nat × Nat) := [(0, 4)]

def T_base0 : Ten := Ten.polyT 20 B_base0 P_base0

theorem c_base0 : Ten.chk 1 false 24 0 T_base0 = true := by decide +kernel

theorem cert_base0 : certify 20 B_base0 P_base0 false 24 = true :=
  certify_of (by decide) (by decide) (by decide) c_base0

theorem box_base0 (t : ℝ) (ht0 : (0:ℝ)/20 ≤ t) (ht1 : t ≤ (4:ℝ)/20) :
    0 ≤ gg - HH t := by
  have hc := certify_sound 20 B_base0 P_base0 false 24 cert_base0 [t] (by
    simp only [inBox, B_base0]; push_cast
    exact ⟨⟨ht0, ht1⟩, trivial⟩)
  have he : evalPoly P_base0 [t] = 437400 * (gg - HH t) := by
    simp only [evalPoly, monoEval, P_base0]
    simp only [gg, cc, LL, UU, HH, II, hh, OO, WW]
    push_cast; ring
  simp only [Sgn, he] at hc
  simp only [Bool.false_eq_true, ite_false] at hc
  linarith

def P_base1 : List (Int × List Nat) :=
  [(-145840, [3]), (262560, [2]), (-119649, [1]), (15781, [0])]

def B_base1 : List (Nat × Nat) := [(4, 5)]

def T_base1 : Ten := Ten.polyT 20 B_base1 P_base1

theorem c_base1 : Ten.chk 1 false 24 0 T_base1 = true := by decide +kernel

theorem cert_base1 : certify 20 B_base1 P_base1 false 24 = true :=
  certify_of (by decide) (by decide) (by decide) c_base1

theorem box_base1 (t : ℝ) (ht0 : (4:ℝ)/20 ≤ t) (ht1 : t ≤ (5:ℝ)/20) :
    0 ≤ (gg + (5*t-1)*4*(HH (1/4) - gg)) - HH t := by
  have hc := certify_sound 20 B_base1 P_base1 false 24 cert_base1 [t] (by
    simp only [inBox, B_base1]; push_cast
    exact ⟨⟨ht0, ht1⟩, trivial⟩)
  have he : evalPoly P_base1 [t] = 699840 * ((gg + (5*t-1)*4*(HH (1/4) - gg)) - HH t) := by
    simp only [evalPoly, monoEval, P_base1]
    simp only [gg, cc, LL, UU, HH, II, hh, OO, WW]
    push_cast; ring
  simp only [Sgn, he] at hc
  simp only [Bool.false_eq_true, ite_false] at hc
  linarith

def P_base2 : List (Int × List Nat) :=
  [(0, [0])]

def B_base2 : List (Nat × Nat) := [(5, 20)]

def T_base2 : Ten := Ten.polyT 20 B_base2 P_base2

theorem c_base2 : Ten.chk 1 false 24 0 T_base2 = true := by decide +kernel

theorem cert_base2 : certify 20 B_base2 P_base2 false 24 = true :=
  certify_of (by decide) (by decide) (by decide) c_base2

theorem box_base2 (t : ℝ) (ht0 : (5:ℝ)/20 ≤ t) (ht1 : t ≤ (20:ℝ)/20) :
    0 ≤ HH t - HH t := by
  have hc := certify_sound 20 B_base2 P_base2 false 24 cert_base2 [t] (by
    simp only [inBox, B_base2]; push_cast
    exact ⟨⟨ht0, ht1⟩, trivial⟩)
  have he : evalPoly P_base2 [t] = 1 * (HH t - HH t) := by
    simp only [evalPoly, monoEval, P_base2]
    simp only [gg, cc, LL, UU, HH, II, hh, OO, WW]
    push_cast; ring
  simp only [Sgn, he] at hc
  simp only [Bool.false_eq_true, ite_false] at hc
  linarith

def P_chain0 : List (Int × List Nat) :=
  [(-200, [3, 3, 2]), (200, [3, 3, 1]), (-11, [3, 3, 0]), (400, [3, 2, 2]), (-400, [3, 2, 1]), (233, [3, 2, 0]), (-200, [3, 1, 2]), (200, [3, 1, 1]), (-233, [3, 1, 0]), (11, [3, 0, 0]), (600, [2, 3, 2]), (-600, [2, 3, 1]), (33, [2, 3, 0]), (-1200, [2, 2, 2]), (1200, [2, 2, 1]), (-499, [2, 2, 0]), (600, [2, 1, 2]), (-600, [2, 1, 1]), (499, [2, 1, 0]), (-33, [2, 0, 0]), (-600, [1, 3, 2]), (600, [1, 3, 1]), (-33, [1, 3, 0]), (1200, [1, 2, 2]), (-1200, [1, 2, 1]), (299, [1, 2, 0]), (-600, [1, 1, 2]), (600, [1, 1, 1]), (-299, [1, 1, 0]), (33, [1, 0, 0]), (200, [0, 3, 2]), (-200, [0, 3, 1]), (11, [0, 3, 0]), (-400, [0, 2, 2]), (400, [0, 2, 1]), (-33, [0, 2, 0]), (200, [0, 1, 2]), (-200, [0, 1, 1]), (33, [0, 1, 0])]

def B_chain0 : List (Nat × Nat) := [(0, 4), (0, 20), (0, 4)]

def T_chain0 : Ten := Ten.polyT 20 B_chain0 P_chain0

theorem c_chain0 : Ten.chk 3 false 24 0 T_chain0 = true := by decide +kernel

theorem cert_chain0 : certify 20 B_chain0 P_chain0 false 24 = true :=
  certify_of (by decide) (by decide) (by decide) c_chain0

theorem box_chain0 (t r u : ℝ) (ht0 : (0:ℝ)/20 ≤ t) (ht1 : t ≤ (4:ℝ)/20) (hr0 : (0:ℝ)/20 ≤ r) (hr1 : r ≤ (20:ℝ)/20) (hu0 : (0:ℝ)/20 ≤ u) (hu1 : u ≤ (4:ℝ)/20) :
    0 ≤ gg - II t r (hh u) (gg) := by
  have hc := certify_sound 20 B_chain0 P_chain0 false 24 cert_chain0 [t, r, u] (by
    simp only [inBox, B_chain0]; push_cast
    exact ⟨⟨ht0, ht1⟩, ⟨hr0, hr1⟩, ⟨hu0, hu1⟩, trivial⟩)
  have he : evalPoly P_chain0 [t, r, u] = 200 * (gg - II t r (hh u) (gg)) := by
    simp only [evalPoly, monoEval, P_chain0]
    simp only [gg, cc, LL, UU, HH, II, hh, OO, WW]
    push_cast; ring
  simp only [Sgn, he] at hc
  simp only [Bool.false_eq_true, ite_false] at hc
  linarith

def P_chain1 : List (Int × List Nat) :=
  [(-129600, [3, 3, 2]), (135535, [3, 3, 1]), (-8315, [3, 3, 0]), (259200, [3, 2, 2]), (-277005, [3, 2, 1]), (154545, [3, 2, 0]), (-129600, [3, 1, 2]), (147405, [3, 1, 1]), (-154545, [3, 1, 0]), (-5935, [3, 0, 1]), (8315, [3, 0, 0]), (388800, [2, 3, 2]), (-406605, [2, 3, 1]), (24945, [2, 3, 0]), (-777600, [2, 2, 2]), (831015, [2, 2, 1]), (-334035, [2, 2, 0]), (388800, [2, 1, 2]), (-442215, [2, 1, 1]), (334035, [2, 1, 0]), (17805, [2, 0, 1]), (-24945, [2, 0, 0]), (-388800, [1, 3, 2]), (406605, [1, 3, 1]), (-24945, [1, 3, 0]), (777600, [1, 2, 2]), (-831015, [1, 2, 1]), (204435, [1, 2, 0]), (-388800, [1, 1, 2]), (442215, [1, 1, 1]), (-204435, [1, 1, 0]), (-17805, [1, 0, 1]), (24945, [1, 0, 0]), (129600, [0, 3, 2]), (-135535, [0, 3, 1]), (8315, [0, 3, 0]), (-259200, [0, 2, 2]), (277005, [0, 2, 1]), (-24945, [0, 2, 0]), (129600, [0, 1, 2]), (-147405, [0, 1, 1]), (24945, [0, 1, 0]), (5935, [0, 0, 1]), (-1187, [0, 0, 0])]

def B_chain1 : List (Nat × Nat) := [(0, 4), (0, 20), (4, 5)]

def T_chain1 : Ten := Ten.polyT 20 B_chain1 P_chain1

theorem c_chain1 : Ten.chk 3 false 24 0 T_chain1 = true := by decide +kernel

theorem cert_chain1 : certify 20 B_chain1 P_chain1 false 24 = true :=
  certify_of (by decide) (by decide) (by decide) c_chain1

theorem box_chain1 (t r u : ℝ) (ht0 : (0:ℝ)/20 ≤ t) (ht1 : t ≤ (4:ℝ)/20) (hr0 : (0:ℝ)/20 ≤ r) (hr1 : r ≤ (20:ℝ)/20) (hu0 : (4:ℝ)/20 ≤ u) (hu1 : u ≤ (5:ℝ)/20) :
    0 ≤ gg - II t r (hh u) ((gg + (5*u-1)*4*(HH (1/4) - gg))) := by
  have hc := certify_sound 20 B_chain1 P_chain1 false 24 cert_chain1 [t, r, u] (by
    simp only [inBox, B_chain1]; push_cast
    exact ⟨⟨ht0, ht1⟩, ⟨hr0, hr1⟩, ⟨hu0, hu1⟩, trivial⟩)
  have he : evalPoly P_chain1 [t, r, u] = 129600 * (gg - II t r (hh u) ((gg + (5*u-1)*4*(HH (1/4) - gg)))) := by
    simp only [evalPoly, monoEval, P_chain1]
    simp only [gg, cc, LL, UU, HH, II, hh, OO, WW]
    push_cast; ring
  simp only [Sgn, he] at hc
  simp only [Bool.false_eq_true, ite_false] at hc
  linarith

def P_chain2 : List (Int × List Nat) :=
  [(-91150, [3, 3, 3]), (-273300, [3, 3, 2]), (382650, [3, 3, 1]), (-18200, [3, 3, 0]), (273450, [3, 2, 3]), (382500, [3, 2, 2]), (-710550, [3, 2, 1]), (492000, [3, 2, 0]), (-273450, [3, 1, 3]), (54900, [3, 1, 2]), (273150, [3, 1, 1]), (-492000, [3, 1, 0]), (91150, [3, 0, 3]), (-164100, [3, 0, 2]), (54750, [3, 0, 1]), (18200, [3, 0, 0]), (273450, [2, 3, 3]), (819900, [2, 3, 2]), (-1147950, [2, 3, 1]), (54600, [2, 3, 0]), (-820350, [2, 2, 3]), (-1147500, [2, 2, 2]), (2131650, [2, 2, 1]), (-1038600, [2, 2, 0]), (820350, [2, 1, 3]), (-164700, [2, 1, 2]), (-819450, [2, 1, 1]), (1038600, [2, 1, 0]), (-273450, [2, 0, 3]), (492300, [2, 0, 2]), (-164250, [2, 0, 1]), (-54600, [2, 0, 0]), (-273450, [1, 3, 3]), (-819900, [1, 3, 2]), (1147950, [1, 3, 1]), (-54600, [1, 3, 0]), (820350, [1, 2, 3]), (1147500, [1, 2, 2]), (-2131650, [1, 2, 1]), (601200, [1, 2, 0]), (-820350, [1, 1, 3]), (164700, [1, 1, 2]), (819450, [1, 1, 1]), (-601200, [1, 1, 0]), (273450, [1, 0, 3]), (-492300, [1, 0, 2]), (164250, [1, 0, 1]), (54600, [1, 0, 0]), (91150, [0, 3, 3]), (273300, [0, 3, 2]), (-382650, [0, 3, 1]), (18200, [0, 3, 0]), (-273450, [0, 2, 3]), (-382500, [0, 2, 2]), (710550, [0, 2, 1]), (-54600, [0, 2, 0]), (273450, [0, 1, 3]), (-54900, [0, 1, 2]), (-273150, [0, 1, 1]), (54600, [0, 1, 0]), (-91150, [0, 0, 3]), (164100, [0, 0, 2]), (-54750, [0, 0, 1]), (5857, [0, 0, 0])]

def B_chain2 : List (Nat × Nat) := [(0, 4), (0, 20), (5, 20)]

def T_chain2 : Ten := Ten.polyT 20 B_chain2 P_chain2

theorem c_chain2 : Ten.chk 3 false 24 0 T_chain2 = true := by decide +kernel

theorem cert_chain2 : certify 20 B_chain2 P_chain2 false 24 = true :=
  certify_of (by decide) (by decide) (by decide) c_chain2

theorem box_chain2 (t r u : ℝ) (ht0 : (0:ℝ)/20 ≤ t) (ht1 : t ≤ (4:ℝ)/20) (hr0 : (0:ℝ)/20 ≤ r) (hr1 : r ≤ (20:ℝ)/20) (hu0 : (5:ℝ)/20 ≤ u) (hu1 : u ≤ (20:ℝ)/20) :
    0 ≤ gg - II t r (hh u) (HH u) := by
  have hc := certify_sound 20 B_chain2 P_chain2 false 24 cert_chain2 [t, r, u] (by
    simp only [inBox, B_chain2]; push_cast
    exact ⟨⟨ht0, ht1⟩, ⟨hr0, hr1⟩, ⟨hu0, hu1⟩, trivial⟩)
  have he : evalPoly P_chain2 [t, r, u] = 437400 * (gg - II t r (hh u) (HH u)) := by
    simp only [evalPoly, monoEval, P_chain2]
    simp only [gg, cc, LL, UU, HH, II, hh, OO, WW]
    push_cast; ring
  simp only [Sgn, he] at hc
  simp only [Bool.false_eq_true, ite_false] at hc
  linarith

def P_chain3 : List (Int × List Nat) :=
  [(-129600, [3, 3, 2]), (129600, [3, 3, 1]), (-7128, [3, 3, 0]), (259200, [3, 2, 2]), (-259200, [3, 2, 1]), (150984, [3, 2, 0]), (-129600, [3, 1, 2]), (129600, [3, 1, 1]), (-150984, [3, 1, 0]), (7128, [3, 0, 0]), (388800, [2, 3, 2]), (-388800, [2, 3, 1]), (21384, [2, 3, 0]), (-777600, [2, 2, 2]), (777600, [2, 2, 1]), (-323352, [2, 2, 0]), (388800, [2, 1, 2]), (-388800, [2, 1, 1]), (323352, [2, 1, 0]), (-21384, [2, 0, 0]), (-388800, [1, 3, 2]), (388800, [1, 3, 1]), (-21384, [1, 3, 0]), (777600, [1, 2, 2]), (-777600, [1, 2, 1]), (193752, [1, 2, 0]), (-388800, [1, 1, 2]), (388800, [1, 1, 1]), (-193752, [1, 1, 0]), (15449, [1, 0, 0]), (129600, [0, 3, 2]), (-129600, [0, 3, 1]), (7128, [0, 3, 0]), (-259200, [0, 2, 2]), (259200, [0, 2, 1]), (-21384, [0, 2, 0]), (129600, [0, 1, 2]), (-129600, [0, 1, 1]), (21384, [0, 1, 0]), (1187, [0, 0, 0])]

def B_chain3 : List (Nat × Nat) := [(4, 5), (0, 20), (0, 4)]

def T_chain3 : Ten := Ten.polyT 20 B_chain3 P_chain3

theorem c_chain3 : Ten.chk 3 false 24 0 T_chain3 = true := by decide +kernel

theorem cert_chain3 : certify 20 B_chain3 P_chain3 false 24 = true :=
  certify_of (by decide) (by decide) (by decide) c_chain3

theorem box_chain3 (t r u : ℝ) (ht0 : (4:ℝ)/20 ≤ t) (ht1 : t ≤ (5:ℝ)/20) (hr0 : (0:ℝ)/20 ≤ r) (hr1 : r ≤ (20:ℝ)/20) (hu0 : (0:ℝ)/20 ≤ u) (hu1 : u ≤ (4:ℝ)/20) :
    0 ≤ (gg + (5*t-1)*4*(HH (1/4) - gg)) - II t r (hh u) (gg) := by
  have hc := certify_sound 20 B_chain3 P_chain3 false 24 cert_chain3 [t, r, u] (by
    simp only [inBox, B_chain3]; push_cast
    exact ⟨⟨ht0, ht1⟩, ⟨hr0, hr1⟩, ⟨hu0, hu1⟩, trivial⟩)
  have he : evalPoly P_chain3 [t, r, u] = 129600 * ((gg + (5*t-1)*4*(HH (1/4) - gg)) - II t r (hh u) (gg)) := by
    simp only [evalPoly, monoEval, P_chain3]
    simp only [gg, cc, LL, UU, HH, II, hh, OO, WW]
    push_cast; ring
  simp only [Sgn, he] at hc
  simp only [Bool.false_eq_true, ite_false] at hc
  linarith

def P_chain4 : List (Int × List Nat) :=
  [(-25920, [3, 3, 2]), (27107, [3, 3, 1]), (-1663, [3, 3, 0]), (51840, [3, 2, 2]), (-55401, [3, 2, 1]), (30909, [3, 2, 0]), (-25920, [3, 1, 2]), (29481, [3, 1, 1]), (-30909, [3, 1, 0]), (-1187, [3, 0, 1]), (1663, [3, 0, 0]), (77760, [2, 3, 2]), (-81321, [2, 3, 1]), (4989, [2, 3, 0]), (-155520, [2, 2, 2]), (166203, [2, 2, 1]), (-66807, [2, 2, 0]), (77760, [2, 1, 2]), (-88443, [2, 1, 1]), (66807, [2, 1, 0]), (3561, [2, 0, 1]), (-4989, [2, 0, 0]), (-77760, [1, 3, 2]), (81321, [1, 3, 1]), (-4989, [1, 3, 0]), (155520, [1, 2, 2]), (-166203, [1, 2, 1]), (40887, [1, 2, 0]), (-77760, [1, 1, 2]), (88443, [1, 1, 1]), (-40887, [1, 1, 0]), (-3561, [1, 0, 1]), (3802, [1, 0, 0]), (25920, [0, 3, 2]), (-27107, [0, 3, 1]), (1663, [0, 3, 0]), (-51840, [0, 2, 2]), (55401, [0, 2, 1]), (-4989, [0, 2, 0]), (25920, [0, 1, 2]), (-29481, [0, 1, 1]), (4989, [0, 1, 0]), (1187, [0, 0, 1])]

def B_chain4 : List (Nat × Nat) := [(4, 5), (0, 20), (4, 5)]

def T_chain4 : Ten := Ten.polyT 20 B_chain4 P_chain4

theorem c_chain4 : Ten.chk 3 false 24 0 T_chain4 = true := by decide +kernel

theorem cert_chain4 : certify 20 B_chain4 P_chain4 false 24 = true :=
  certify_of (by decide) (by decide) (by decide) c_chain4

theorem box_chain4 (t r u : ℝ) (ht0 : (4:ℝ)/20 ≤ t) (ht1 : t ≤ (5:ℝ)/20) (hr0 : (0:ℝ)/20 ≤ r) (hr1 : r ≤ (20:ℝ)/20) (hu0 : (4:ℝ)/20 ≤ u) (hu1 : u ≤ (5:ℝ)/20) :
    0 ≤ (gg + (5*t-1)*4*(HH (1/4) - gg)) - II t r (hh u) ((gg + (5*u-1)*4*(HH (1/4) - gg))) := by
  have hc := certify_sound 20 B_chain4 P_chain4 false 24 cert_chain4 [t, r, u] (by
    simp only [inBox, B_chain4]; push_cast
    exact ⟨⟨ht0, ht1⟩, ⟨hr0, hr1⟩, ⟨hu0, hu1⟩, trivial⟩)
  have he : evalPoly P_chain4 [t, r, u] = 25920 * ((gg + (5*t-1)*4*(HH (1/4) - gg)) - II t r (hh u) ((gg + (5*u-1)*4*(HH (1/4) - gg)))) := by
    simp only [evalPoly, monoEval, P_chain4]
    simp only [gg, cc, LL, UU, HH, II, hh, OO, WW]
    push_cast; ring
  simp only [Sgn, he] at hc
  simp only [Bool.false_eq_true, ite_false] at hc
  linarith

def P_chain5 : List (Int × List Nat) :=
  [(-145840, [3, 3, 3]), (-437280, [3, 3, 2]), (612240, [3, 3, 1]), (-29120, [3, 3, 0]), (437520, [3, 2, 3]), (612000, [3, 2, 2]), (-1136880, [3, 2, 1]), (787200, [3, 2, 0]), (-437520, [3, 1, 3]), (87840, [3, 1, 2]), (437040, [3, 1, 1]), (-787200, [3, 1, 0]), (145840, [3, 0, 3]), (-262560, [3, 0, 2]), (87600, [3, 0, 1]), (29120, [3, 0, 0]), (437520, [2, 3, 3]), (1311840, [2, 3, 2]), (-1836720, [2, 3, 1]), (87360, [2, 3, 0]), (-1312560, [2, 2, 3]), (-1836000, [2, 2, 2]), (3410640, [2, 2, 1]), (-1661760, [2, 2, 0]), (1312560, [2, 1, 3]), (-263520, [2, 1, 2]), (-1311120, [2, 1, 1]), (1661760, [2, 1, 0]), (-437520, [2, 0, 3]), (787680, [2, 0, 2]), (-262800, [2, 0, 1]), (-87360, [2, 0, 0]), (-437520, [1, 3, 3]), (-1311840, [1, 3, 2]), (1836720, [1, 3, 1]), (-87360, [1, 3, 0]), (1312560, [1, 2, 3]), (1836000, [1, 2, 2]), (-3410640, [1, 2, 1]), (961920, [1, 2, 0]), (-1312560, [1, 1, 3]), (263520, [1, 1, 2]), (1311120, [1, 1, 1]), (-961920, [1, 1, 0]), (437520, [1, 0, 3]), (-787680, [1, 0, 2]), (262800, [1, 0, 1]), (55311, [1, 0, 0]), (145840, [0, 3, 3]), (437280, [0, 3, 2]), (-612240, [0, 3, 1]), (29120, [0, 3, 0]), (-437520, [0, 2, 3]), (-612000, [0, 2, 2]), (1136880, [0, 2, 1]), (-87360, [0, 2, 0]), (437520, [0, 1, 3]), (-87840, [0, 1, 2]), (-437040, [0, 1, 1]), (87360, [0, 1, 0]), (-145840, [0, 0, 3]), (262560, [0, 0, 2]), (-87600, [0, 0, 1]), (15781, [0, 0, 0])]

def B_chain5 : List (Nat × Nat) := [(4, 5), (0, 20), (5, 20)]

def T_chain5 : Ten := Ten.polyT 20 B_chain5 P_chain5

theorem c_chain5 : Ten.chk 3 false 24 0 T_chain5 = true := by decide +kernel

theorem cert_chain5 : certify 20 B_chain5 P_chain5 false 24 = true :=
  certify_of (by decide) (by decide) (by decide) c_chain5

theorem box_chain5 (t r u : ℝ) (ht0 : (4:ℝ)/20 ≤ t) (ht1 : t ≤ (5:ℝ)/20) (hr0 : (0:ℝ)/20 ≤ r) (hr1 : r ≤ (20:ℝ)/20) (hu0 : (5:ℝ)/20 ≤ u) (hu1 : u ≤ (20:ℝ)/20) :
    0 ≤ (gg + (5*t-1)*4*(HH (1/4) - gg)) - II t r (hh u) (HH u) := by
  have hc := certify_sound 20 B_chain5 P_chain5 false 24 cert_chain5 [t, r, u] (by
    simp only [inBox, B_chain5]; push_cast
    exact ⟨⟨ht0, ht1⟩, ⟨hr0, hr1⟩, ⟨hu0, hu1⟩, trivial⟩)
  have he : evalPoly P_chain5 [t, r, u] = 699840 * ((gg + (5*t-1)*4*(HH (1/4) - gg)) - II t r (hh u) (HH u)) := by
    simp only [evalPoly, monoEval, P_chain5]
    simp only [gg, cc, LL, UU, HH, II, hh, OO, WW]
    push_cast; ring
  simp only [Sgn, he] at hc
  simp only [Bool.false_eq_true, ite_false] at hc
  linarith

def P_endp0 : List (Int × List Nat) :=
  [(437400, [3, 2]), (-437400, [3, 1]), (24057, [3, 0]), (-874800, [2, 2]), (874800, [2, 1]), (73629, [2, 0]), (437400, [1, 2]), (-437400, [1, 1]), (-73629, [1, 0]), (30593, [0, 0])]

def B_endp0 : List (Nat × Nat) := [(0, 20), (0, 4)]

def T_endp0 : Ten := Ten.polyT 20 B_endp0 P_endp0

theorem c_endp0 : Ten.chk 2 true 24 0 T_endp0 = true := by decide +kernel

theorem cert_endp0 : certify 20 B_endp0 P_endp0 true 24 = true :=
  certify_of (by decide) (by decide) (by decide) c_endp0

theorem box_endp0 (r u : ℝ) (hr0 : (0:ℝ)/20 ≤ r) (hr1 : r ≤ (20:ℝ)/20) (hu0 : (0:ℝ)/20 ≤ u) (hu1 : u ≤ (4:ℝ)/20) :
    0 < 1/4/4 + (1-1/4)*cc - 1/4*hh r - (1-1/4)*(r*(1-r)^2*hh u + (1-r)^3*(gg)) := by
  have hc := certify_sound 20 B_endp0 P_endp0 true 24 cert_endp0 [r, u] (by
    simp only [inBox, B_endp0]; push_cast
    exact ⟨⟨hr0, hr1⟩, ⟨hu0, hu1⟩, trivial⟩)
  have he : evalPoly P_endp0 [r, u] = 583200 * (1/4/4 + (1-1/4)*cc - 1/4*hh r - (1-1/4)*(r*(1-r)^2*hh u + (1-r)^3*(gg))) := by
    simp only [evalPoly, monoEval, P_endp0]
    simp only [gg, cc, LL, UU, HH, II, hh, OO, WW]
    push_cast; ring
  simp only [Sgn, he] at hc
  simp only [ite_true] at hc
  linarith

def P_endp1 : List (Int × List Nat) :=
  [(699840, [3, 2]), (-731889, [3, 1]), (44901, [3, 0]), (-1399680, [2, 2]), (1495827, [2, 1]), (98577, [2, 0]), (699840, [1, 2]), (-795987, [1, 1]), (-98577, [1, 0]), (32049, [0, 1]), (42539, [0, 0])]

def B_endp1 : List (Nat × Nat) := [(0, 20), (4, 5)]

def T_endp1 : Ten := Ten.polyT 20 B_endp1 P_endp1

theorem c_endp1 : Ten.chk 2 true 24 0 T_endp1 = true := by decide +kernel

theorem cert_endp1 : certify 20 B_endp1 P_endp1 true 24 = true :=
  certify_of (by decide) (by decide) (by decide) c_endp1

theorem box_endp1 (r u : ℝ) (hr0 : (0:ℝ)/20 ≤ r) (hr1 : r ≤ (20:ℝ)/20) (hu0 : (4:ℝ)/20 ≤ u) (hu1 : u ≤ (5:ℝ)/20) :
    0 < 1/4/4 + (1-1/4)*cc - 1/4*hh r - (1-1/4)*(r*(1-r)^2*hh u + (1-r)^3*((gg + (5*u-1)*4*(HH (1/4) - gg)))) := by
  have hc := certify_sound 20 B_endp1 P_endp1 true 24 cert_endp1 [r, u] (by
    simp only [inBox, B_endp1]; push_cast
    exact ⟨⟨hr0, hr1⟩, ⟨hu0, hu1⟩, trivial⟩)
  have he : evalPoly P_endp1 [r, u] = 933120 * (1/4/4 + (1-1/4)*cc - 1/4*hh r - (1-1/4)*(r*(1-r)^2*hh u + (1-r)^3*((gg + (5*u-1)*4*(HH (1/4) - gg))))) := by
    simp only [evalPoly, monoEval, P_endp1]
    simp only [gg, cc, LL, UU, HH, II, hh, OO, WW]
    push_cast; ring
  simp only [Sgn, he] at hc
  simp only [ite_true] at hc
  linarith

def P_endp2 : List (Int × List Nat) :=
  [(1823, [3, 3]), (5466, [3, 2]), (-7653, [3, 1]), (364, [3, 0]), (-5469, [2, 3]), (-7650, [2, 2]), (14211, [2, 1]), (1824, [2, 0]), (5469, [1, 3]), (-1098, [1, 2]), (-5463, [1, 1]), (-1824, [1, 0]), (-1823, [0, 3]), (3282, [0, 2]), (-1095, [0, 1]), (729, [0, 0])]

def B_endp2 : List (Nat × Nat) := [(0, 20), (5, 20)]

def T_endp2 : Ten := Ten.polyT 20 B_endp2 P_endp2

theorem c_endp2 : Ten.chk 2 true 24 0 T_endp2 = true := by decide +kernel

theorem cert_endp2 : certify 20 B_endp2 P_endp2 true 24 = true :=
  certify_of (by decide) (by decide) (by decide) c_endp2

theorem box_endp2 (r u : ℝ) (hr0 : (0:ℝ)/20 ≤ r) (hr1 : r ≤ (20:ℝ)/20) (hu0 : (5:ℝ)/20 ≤ u) (hu1 : u ≤ (20:ℝ)/20) :
    0 < 1/4/4 + (1-1/4)*cc - 1/4*hh r - (1-1/4)*(r*(1-r)^2*hh u + (1-r)^3*(HH u)) := by
  have hc := certify_sound 20 B_endp2 P_endp2 true 24 cert_endp2 [r, u] (by
    simp only [inBox, B_endp2]; push_cast
    exact ⟨⟨hr0, hr1⟩, ⟨hu0, hu1⟩, trivial⟩)
  have he : evalPoly P_endp2 [r, u] = 11664 * (1/4/4 + (1-1/4)*cc - 1/4*hh r - (1-1/4)*(r*(1-r)^2*hh u + (1-r)^3*(HH u))) := by
    simp only [evalPoly, monoEval, P_endp2]
    simp only [gg, cc, LL, UU, HH, II, hh, OO, WW]
    push_cast; ring
  simp only [Sgn, he] at hc
  simp only [ite_true] at hc
  linarith

def P_high0 : List (Int × List Nat) :=
  [(6000, [3, 2, 1]), (18000, [3, 2, 0]), (-24000, [3, 1, 2]), (12000, [3, 1, 1]), (-12000, [3, 1, 0]), (6000, [3, 0, 1]), (-7320, [3, 0, 0]), (-12000, [2, 2, 1]), (-36000, [2, 2, 0]), (24000, [2, 1, 2]), (24000, [2, 1, 0]), (-12000, [2, 0, 1]), (12000, [2, 0, 0]), (6000, [1, 2, 1]), (18000, [1, 2, 0]), (-12000, [1, 1, 1]), (-12000, [1, 1, 0]), (6000, [1, 0, 1]), (-6000, [1, 0, 0]), (1321, [0, 0, 0])]

def B_high0 : List (Nat × Nat) := [(15, 20), (0, 20), (0, 4)]

def T_high0 : Ten := Ten.polyT 20 B_high0 P_high0

theorem c_high0 : Ten.chk 3 true 24 0 T_high0 = true := by decide +kernel

theorem cert_high0 : certify 20 B_high0 P_high0 true 24 = true :=
  certify_of (by decide) (by decide) (by decide) c_high0

theorem box_high0 (s q t : ℝ) (hs0 : (15:ℝ)/20 ≤ s) (hs1 : s ≤ (20:ℝ)/20) (hq0 : (0:ℝ)/20 ≤ q) (hq1 : q ≤ (20:ℝ)/20) (ht0 : (0:ℝ)/20 ≤ t) (ht1 : t ≤ (4:ℝ)/20) :
    0 < LL - OO s q t 1 (gg) := by
  have hc := certify_sound 20 B_high0 P_high0 true 24 cert_high0 [s, q, t] (by
    simp only [inBox, B_high0]; push_cast
    exact ⟨⟨hs0, hs1⟩, ⟨hq0, hq1⟩, ⟨ht0, ht1⟩, trivial⟩)
  have he : evalPoly P_high0 [s, q, t] = 24000 * (LL - OO s q t 1 (gg)) := by
    simp only [evalPoly, monoEval, P_high0]
    simp only [gg, cc, LL, UU, HH, II, hh, OO, WW]
    push_cast; ring
  simp only [Sgn, he] at hc
  simp only [ite_true] at hc
  linarith

def P_high1 : List (Int × List Nat) :=
  [(162000, [3, 2, 1]), (486000, [3, 2, 0]), (-648000, [3, 1, 2]), (324000, [3, 1, 1]), (-324000, [3, 1, 0]), (191675, [3, 0, 1]), (-203575, [3, 0, 0]), (-324000, [2, 2, 1]), (-972000, [2, 2, 0]), (648000, [2, 1, 2]), (648000, [2, 1, 0]), (-324000, [2, 0, 1]), (324000, [2, 0, 0]), (162000, [1, 2, 1]), (486000, [1, 2, 0]), (-324000, [1, 1, 1]), (-324000, [1, 1, 0]), (162000, [1, 0, 1]), (-162000, [1, 0, 0]), (35667, [0, 0, 0])]

def B_high1 : List (Nat × Nat) := [(15, 20), (0, 20), (4, 5)]

def T_high1 : Ten := Ten.polyT 20 B_high1 P_high1

theorem c_high1 : Ten.chk 3 true 24 0 T_high1 = true := by decide +kernel

theorem cert_high1 : certify 20 B_high1 P_high1 true 24 = true :=
  certify_of (by decide) (by decide) (by decide) c_high1

theorem box_high1 (s q t : ℝ) (hs0 : (15:ℝ)/20 ≤ s) (hs1 : s ≤ (20:ℝ)/20) (hq0 : (0:ℝ)/20 ≤ q) (hq1 : q ≤ (20:ℝ)/20) (ht0 : (4:ℝ)/20 ≤ t) (ht1 : t ≤ (5:ℝ)/20) :
    0 < LL - OO s q t 1 ((gg + (5*t-1)*4*(HH (1/4) - gg))) := by
  have hc := certify_sound 20 B_high1 P_high1 true 24 cert_high1 [s, q, t] (by
    simp only [inBox, B_high1]; push_cast
    exact ⟨⟨hs0, hs1⟩, ⟨hq0, hq1⟩, ⟨ht0, ht1⟩, trivial⟩)
  have he : evalPoly P_high1 [s, q, t] = 648000 * (LL - OO s q t 1 ((gg + (5*t-1)*4*(HH (1/4) - gg)))) := by
    simp only [evalPoly, monoEval, P_high1]
    simp only [gg, cc, LL, UU, HH, II, hh, OO, WW]
    push_cast; ring
  simp only [Sgn, he] at hc
  simp only [ite_true] at hc
  linarith

def P_high2 : List (Int × List Nat) :=
  [(4374000, [3, 2, 1]), (13122000, [3, 2, 0]), (-17496000, [3, 1, 2]), (8748000, [3, 1, 1]), (-8748000, [3, 1, 0]), (-3646000, [3, 0, 3]), (6564000, [3, 0, 2]), (2184000, [3, 0, 1]), (-5102000, [3, 0, 0]), (-8748000, [2, 2, 1]), (-26244000, [2, 2, 0]), (17496000, [2, 1, 2]), (17496000, [2, 1, 0]), (-8748000, [2, 0, 1]), (8748000, [2, 0, 0]), (4374000, [1, 2, 1]), (13122000, [1, 2, 0]), (-8748000, [1, 1, 1]), (-8748000, [1, 1, 0]), (4374000, [1, 0, 1]), (-4374000, [1, 0, 0]), (963009, [0, 0, 0])]

def B_high2 : List (Nat × Nat) := [(15, 20), (0, 20), (5, 20)]

def T_high2 : Ten := Ten.polyT 20 B_high2 P_high2

theorem c_high2 : Ten.chk 3 true 24 0 T_high2 = true := by decide +kernel

theorem cert_high2 : certify 20 B_high2 P_high2 true 24 = true :=
  certify_of (by decide) (by decide) (by decide) c_high2

theorem box_high2 (s q t : ℝ) (hs0 : (15:ℝ)/20 ≤ s) (hs1 : s ≤ (20:ℝ)/20) (hq0 : (0:ℝ)/20 ≤ q) (hq1 : q ≤ (20:ℝ)/20) (ht0 : (5:ℝ)/20 ≤ t) (ht1 : t ≤ (20:ℝ)/20) :
    0 < LL - OO s q t 1 (HH t) := by
  have hc := certify_sound 20 B_high2 P_high2 true 24 cert_high2 [s, q, t] (by
    simp only [inBox, B_high2]; push_cast
    exact ⟨⟨hs0, hs1⟩, ⟨hq0, hq1⟩, ⟨ht0, ht1⟩, trivial⟩)
  have he : evalPoly P_high2 [s, q, t] = 17496000 * (LL - OO s q t 1 (HH t)) := by
    simp only [evalPoly, monoEval, P_high2]
    simp only [gg, cc, LL, UU, HH, II, hh, OO, WW]
    push_cast; ring
  simp only [Sgn, he] at hc
  simp only [ite_true] at hc
  linarith

def P_glob : List (Int × List Nat) :=
  [(1500, [3, 2, 1, 1]), (-1500, [3, 2, 0, 1]), (6000, [3, 2, 0, 0]), (-6000, [3, 1, 2, 0]), (-3000, [3, 1, 1, 1]), (6000, [3, 1, 1, 0]), (3000, [3, 1, 0, 1]), (-6000, [3, 1, 0, 0]), (1170, [3, 0, 3, 3]), (3990, [3, 0, 3, 2]), (-5490, [3, 0, 3, 1]), (330, [3, 0, 3, 0]), (-3510, [3, 0, 2, 3]), (-5970, [3, 0, 2, 2]), (10470, [3, 0, 2, 1]), (-990, [3, 0, 2, 0]), (3510, [3, 0, 1, 3]), (-30, [3, 0, 1, 2]), (-2970, [3, 0, 1, 1]), (990, [3, 0, 1, 0]), (-1170, [3, 0, 0, 3]), (2010, [3, 0, 0, 2]), (-2010, [3, 0, 0, 1]), (-330, [3, 0, 0, 0]), (-3000, [2, 2, 1, 1]), (3000, [2, 2, 0, 1]), (-12000, [2, 2, 0, 0]), (6000, [2, 1, 2, 0]), (6000, [2, 1, 1, 1]), (-6000, [2, 1, 1, 0]), (-6000, [2, 1, 0, 1]), (12000, [2, 1, 0, 0]), (-3000, [2, 0, 1, 1]), (3000, [2, 0, 0, 1]), (1500, [1, 2, 1, 1]), (-1500, [1, 2, 0, 1]), (6000, [1, 2, 0, 0]), (-3000, [1, 1, 1, 1]), (3000, [1, 1, 0, 1]), (-6000, [1, 1, 0, 0]), (1500, [1, 0, 1, 1]), (-1500, [1, 0, 0, 1]), (331, [0, 0, 0, 0])]

def B_glob : List (Nat × Nat) := [(0, 15), (0, 20), (0, 20), (0, 20)]

def T_glob : Ten := Ten.polyT 20 B_glob P_glob

theorem c_glob_L : Ten.chk 4 true 23 1 (Ten.splitL 0 T_glob) = true := by decide +kernel

theorem c_glob_RL : Ten.chk 4 true 22 2 (Ten.splitL 1 (Ten.splitR 0 T_glob)) = true := by decide +kernel

theorem c_glob_RRLLLLL : Ten.chk 4 true 17 7 (Ten.splitL 2 (Ten.splitL 1 (Ten.splitL 0 (Ten.splitL 3 (Ten.splitL 2 (Ten.splitR 1 (Ten.splitR 0 T_glob))))))) = true := by decide +kernel

theorem c_glob_RRLLLLRL : Ten.chk 4 true 16 8 (Ten.splitL 3 (Ten.splitR 2 (Ten.splitL 1 (Ten.splitL 0 (Ten.splitL 3 (Ten.splitL 2 (Ten.splitR 1 (Ten.splitR 0 T_glob)))))))) = true := by decide +kernel

theorem c_glob_RRLLLLRRL : Ten.chk 4 true 15 9 (Ten.splitL 0 (Ten.splitR 3 (Ten.splitR 2 (Ten.splitL 1 (Ten.splitL 0 (Ten.splitL 3 (Ten.splitL 2 (Ten.splitR 1 (Ten.splitR 0 T_glob))))))))) = true := by decide +kernel

theorem c_glob_RRLLLLRRRLL : Ten.chk 4 true 13 11 (Ten.splitL 2 (Ten.splitL 1 (Ten.splitR 0 (Ten.splitR 3 (Ten.splitR 2 (Ten.splitL 1 (Ten.splitL 0 (Ten.splitL 3 (Ten.splitL 2 (Ten.splitR 1 (Ten.splitR 0 T_glob))))))))))) = true := by decide +kernel

theorem c_glob_RRLLLLRRRLR : Ten.chk 4 true 13 11 (Ten.splitR 2 (Ten.splitL 1 (Ten.splitR 0 (Ten.splitR 3 (Ten.splitR 2 (Ten.splitL 1 (Ten.splitL 0 (Ten.splitL 3 (Ten.splitL 2 (Ten.splitR 1 (Ten.splitR 0 T_glob))))))))))) = true := by decide +kernel

theorem c_glob_RRLLLLRRRL : Ten.chk 4 true 14 10 (Ten.splitL 1 (Ten.splitR 0 (Ten.splitR 3 (Ten.splitR 2 (Ten.splitL 1 (Ten.splitL 0 (Ten.splitL 3 (Ten.splitL 2 (Ten.splitR 1 (Ten.splitR 0 T_glob)))))))))) = true :=
  chk_split 4 true 13 10 _ c_glob_RRLLLLRRRLL c_glob_RRLLLLRRRLR

theorem c_glob_RRLLLLRRRR : Ten.chk 4 true 14 10 (Ten.splitR 1 (Ten.splitR 0 (Ten.splitR 3 (Ten.splitR 2 (Ten.splitL 1 (Ten.splitL 0 (Ten.splitL 3 (Ten.splitL 2 (Ten.splitR 1 (Ten.splitR 0 T_glob)))))))))) = true := by decide +kernel

theorem c_glob_RRLLLLRRR : Ten.chk 4 true 15 9 (Ten.splitR 0 (Ten.splitR 3 (Ten.splitR 2 (Ten.splitL 1 (Ten.splitL 0 (Ten.splitL 3 (Ten.splitL 2 (Ten.splitR 1 (Ten.splitR 0 T_glob))))))))) = true :=
  chk_split 4 true 14 9 _ c_glob_RRLLLLRRRL c_glob_RRLLLLRRRR

theorem c_glob_RRLLLLRR : Ten.chk 4 true 16 8 (Ten.splitR 3 (Ten.splitR 2 (Ten.splitL 1 (Ten.splitL 0 (Ten.splitL 3 (Ten.splitL 2 (Ten.splitR 1 (Ten.splitR 0 T_glob)))))))) = true :=
  chk_split 4 true 15 8 _ c_glob_RRLLLLRRL c_glob_RRLLLLRRR

theorem c_glob_RRLLLLR : Ten.chk 4 true 17 7 (Ten.splitR 2 (Ten.splitL 1 (Ten.splitL 0 (Ten.splitL 3 (Ten.splitL 2 (Ten.splitR 1 (Ten.splitR 0 T_glob))))))) = true :=
  chk_split 4 true 16 7 _ c_glob_RRLLLLRL c_glob_RRLLLLRR

theorem c_glob_RRLLLL : Ten.chk 4 true 18 6 (Ten.splitL 1 (Ten.splitL 0 (Ten.splitL 3 (Ten.splitL 2 (Ten.splitR 1 (Ten.splitR 0 T_glob)))))) = true :=
  chk_split 4 true 17 6 _ c_glob_RRLLLLL c_glob_RRLLLLR

theorem c_glob_RRLLLR : Ten.chk 4 true 18 6 (Ten.splitR 1 (Ten.splitL 0 (Ten.splitL 3 (Ten.splitL 2 (Ten.splitR 1 (Ten.splitR 0 T_glob)))))) = true := by decide +kernel

theorem c_glob_RRLLL : Ten.chk 4 true 19 5 (Ten.splitL 0 (Ten.splitL 3 (Ten.splitL 2 (Ten.splitR 1 (Ten.splitR 0 T_glob))))) = true :=
  chk_split 4 true 18 5 _ c_glob_RRLLLL c_glob_RRLLLR

theorem c_glob_RRLLRL : Ten.chk 4 true 18 6 (Ten.splitL 1 (Ten.splitR 0 (Ten.splitL 3 (Ten.splitL 2 (Ten.splitR 1 (Ten.splitR 0 T_glob)))))) = true := by decide +kernel

theorem c_glob_RRLLRR : Ten.chk 4 true 18 6 (Ten.splitR 1 (Ten.splitR 0 (Ten.splitL 3 (Ten.splitL 2 (Ten.splitR 1 (Ten.splitR 0 T_glob)))))) = true := by decide +kernel

theorem c_glob_RRLLR : Ten.chk 4 true 19 5 (Ten.splitR 0 (Ten.splitL 3 (Ten.splitL 2 (Ten.splitR 1 (Ten.splitR 0 T_glob))))) = true :=
  chk_split 4 true 18 5 _ c_glob_RRLLRL c_glob_RRLLRR

theorem c_glob_RRLL : Ten.chk 4 true 20 4 (Ten.splitL 3 (Ten.splitL 2 (Ten.splitR 1 (Ten.splitR 0 T_glob)))) = true :=
  chk_split 4 true 19 4 _ c_glob_RRLLL c_glob_RRLLR

theorem c_glob_RRLRLLL : Ten.chk 4 true 17 7 (Ten.splitL 2 (Ten.splitL 1 (Ten.splitL 0 (Ten.splitR 3 (Ten.splitL 2 (Ten.splitR 1 (Ten.splitR 0 T_glob))))))) = true := by decide +kernel

theorem c_glob_RRLRLLRLL : Ten.chk 4 true 15 9 (Ten.splitL 0 (Ten.splitL 3 (Ten.splitR 2 (Ten.splitL 1 (Ten.splitL 0 (Ten.splitR 3 (Ten.splitL 2 (Ten.splitR 1 (Ten.splitR 0 T_glob))))))))) = true := by decide +kernel

theorem c_glob_RRLRLLRLRLL : Ten.chk 4 true 13 11 (Ten.splitL 2 (Ten.splitL 1 (Ten.splitR 0 (Ten.splitL 3 (Ten.splitR 2 (Ten.splitL 1 (Ten.splitL 0 (Ten.splitR 3 (Ten.splitL 2 (Ten.splitR 1 (Ten.splitR 0 T_glob))))))))))) = true := by decide +kernel

theorem c_glob_RRLRLLRLRLR : Ten.chk 4 true 13 11 (Ten.splitR 2 (Ten.splitL 1 (Ten.splitR 0 (Ten.splitL 3 (Ten.splitR 2 (Ten.splitL 1 (Ten.splitL 0 (Ten.splitR 3 (Ten.splitL 2 (Ten.splitR 1 (Ten.splitR 0 T_glob))))))))))) = true := by decide +kernel

theorem c_glob_RRLRLLRLRL : Ten.chk 4 true 14 10 (Ten.splitL 1 (Ten.splitR 0 (Ten.splitL 3 (Ten.splitR 2 (Ten.splitL 1 (Ten.splitL 0 (Ten.splitR 3 (Ten.splitL 2 (Ten.splitR 1 (Ten.splitR 0 T_glob)))))))))) = true :=
  chk_split 4 true 13 10 _ c_glob_RRLRLLRLRLL c_glob_RRLRLLRLRLR

theorem c_glob_RRLRLLRLRR : Ten.chk 4 true 14 10 (Ten.splitR 1 (Ten.splitR 0 (Ten.splitL 3 (Ten.splitR 2 (Ten.splitL 1 (Ten.splitL 0 (Ten.splitR 3 (Ten.splitL 2 (Ten.splitR 1 (Ten.splitR 0 T_glob)))))))))) = true := by decide +kernel

theorem c_glob_RRLRLLRLR : Ten.chk 4 true 15 9 (Ten.splitR 0 (Ten.splitL 3 (Ten.splitR 2 (Ten.splitL 1 (Ten.splitL 0 (Ten.splitR 3 (Ten.splitL 2 (Ten.splitR 1 (Ten.splitR 0 T_glob))))))))) = true :=
  chk_split 4 true 14 9 _ c_glob_RRLRLLRLRL c_glob_RRLRLLRLRR

theorem c_glob_RRLRLLRL : Ten.chk 4 true 16 8 (Ten.splitL 3 (Ten.splitR 2 (Ten.splitL 1 (Ten.splitL 0 (Ten.splitR 3 (Ten.splitL 2 (Ten.splitR 1 (Ten.splitR 0 T_glob)))))))) = true :=
  chk_split 4 true 15 8 _ c_glob_RRLRLLRLL c_glob_RRLRLLRLR

theorem c_glob_RRLRLLRR : Ten.chk 4 true 16 8 (Ten.splitR 3 (Ten.splitR 2 (Ten.splitL 1 (Ten.splitL 0 (Ten.splitR 3 (Ten.splitL 2 (Ten.splitR 1 (Ten.splitR 0 T_glob)))))))) = true := by decide +kernel

theorem c_glob_RRLRLLR : Ten.chk 4 true 17 7 (Ten.splitR 2 (Ten.splitL 1 (Ten.splitL 0 (Ten.splitR 3 (Ten.splitL 2 (Ten.splitR 1 (Ten.splitR 0 T_glob))))))) = true :=
  chk_split 4 true 16 7 _ c_glob_RRLRLLRL c_glob_RRLRLLRR

theorem c_glob_RRLRLL : Ten.chk 4 true 18 6 (Ten.splitL 1 (Ten.splitL 0 (Ten.splitR 3 (Ten.splitL 2 (Ten.splitR 1 (Ten.splitR 0 T_glob)))))) = true :=
  chk_split 4 true 17 6 _ c_glob_RRLRLLL c_glob_RRLRLLR

theorem c_glob_RRLRLR : Ten.chk 4 true 18 6 (Ten.splitR 1 (Ten.splitL 0 (Ten.splitR 3 (Ten.splitL 2 (Ten.splitR 1 (Ten.splitR 0 T_glob)))))) = true := by decide +kernel

theorem c_glob_RRLRL : Ten.chk 4 true 19 5 (Ten.splitL 0 (Ten.splitR 3 (Ten.splitL 2 (Ten.splitR 1 (Ten.splitR 0 T_glob))))) = true :=
  chk_split 4 true 18 5 _ c_glob_RRLRLL c_glob_RRLRLR

theorem c_glob_RRLRR : Ten.chk 4 true 19 5 (Ten.splitR 0 (Ten.splitR 3 (Ten.splitL 2 (Ten.splitR 1 (Ten.splitR 0 T_glob))))) = true := by decide +kernel

theorem c_glob_RRLR : Ten.chk 4 true 20 4 (Ten.splitR 3 (Ten.splitL 2 (Ten.splitR 1 (Ten.splitR 0 T_glob)))) = true :=
  chk_split 4 true 19 4 _ c_glob_RRLRL c_glob_RRLRR

theorem c_glob_RRL : Ten.chk 4 true 21 3 (Ten.splitL 2 (Ten.splitR 1 (Ten.splitR 0 T_glob))) = true :=
  chk_split 4 true 20 3 _ c_glob_RRLL c_glob_RRLR

theorem c_glob_RRR : Ten.chk 4 true 21 3 (Ten.splitR 2 (Ten.splitR 1 (Ten.splitR 0 T_glob))) = true := by decide +kernel

theorem c_glob_RR : Ten.chk 4 true 22 2 (Ten.splitR 1 (Ten.splitR 0 T_glob)) = true :=
  chk_split 4 true 21 2 _ c_glob_RRL c_glob_RRR

theorem c_glob_R : Ten.chk 4 true 23 1 (Ten.splitR 0 T_glob) = true :=
  chk_split 4 true 22 1 _ c_glob_RL c_glob_RR

theorem c_glob : Ten.chk 4 true 24 0 T_glob = true :=
  chk_split 4 true 23 0 _ c_glob_L c_glob_R

theorem cert_glob : certify 20 B_glob P_glob true 24 = true :=
  certify_of (by decide) (by decide) (by decide) c_glob

theorem box_glob (s q t r : ℝ) (hs0 : (0:ℝ)/20 ≤ s) (hs1 : s ≤ (15:ℝ)/20) (hq0 : (0:ℝ)/20 ≤ q) (hq1 : q ≤ (20:ℝ)/20) (ht0 : (0:ℝ)/20 ≤ t) (ht1 : t ≤ (20:ℝ)/20) (hr0 : (0:ℝ)/20 ≤ r) (hr1 : r ≤ (20:ℝ)/20) :
    0 < UU - WW s q t r := by
  have hc := certify_sound 20 B_glob P_glob true 24 cert_glob [s, q, t, r] (by
    simp only [inBox, B_glob]; push_cast
    exact ⟨⟨hs0, hs1⟩, ⟨hq0, hq1⟩, ⟨ht0, ht1⟩, ⟨hr0, hr1⟩, trivial⟩)
  have he : evalPoly P_glob [s, q, t, r] = 6000 * (UU - WW s q t r) := by
    simp only [evalPoly, monoEval, P_glob]
    simp only [gg, cc, LL, UU, HH, II, hh, OO, WW]
    push_cast; ring
  simp only [Sgn, he] at hc
  simp only [ite_true] at hc
  linarith

def P_small : List (Int × List Nat) :=
  [(6000, [3, 2, 1, 1]), (-6000, [3, 2, 0, 1]), (24000, [3, 2, 0, 0]), (-24000, [3, 1, 2, 0]), (-12000, [3, 1, 1, 1]), (24000, [3, 1, 1, 0]), (12000, [3, 1, 0, 1]), (-24000, [3, 1, 0, 0]), (4680, [3, 0, 3, 3]), (15960, [3, 0, 3, 2]), (-21960, [3, 0, 3, 1]), (1320, [3, 0, 3, 0]), (-14040, [3, 0, 2, 3]), (-23880, [3, 0, 2, 2]), (41880, [3, 0, 2, 1]), (-3960, [3, 0, 2, 0]), (14040, [3, 0, 1, 3]), (-120, [3, 0, 1, 2]), (-11880, [3, 0, 1, 1]), (3960, [3, 0, 1, 0]), (-4680, [3, 0, 0, 3]), (8040, [3, 0, 0, 2]), (-8040, [3, 0, 0, 1]), (-1320, [3, 0, 0, 0]), (-12000, [2, 2, 1, 1]), (12000, [2, 2, 0, 1]), (-48000, [2, 2, 0, 0]), (24000, [2, 1, 2, 0]), (24000, [2, 1, 1, 1]), (-24000, [2, 1, 1, 0]), (-24000, [2, 1, 0, 1]), (48000, [2, 1, 0, 0]), (-12000, [2, 0, 1, 1]), (12000, [2, 0, 0, 1]), (6000, [1, 2, 1, 1]), (-6000, [1, 2, 0, 1]), (24000, [1, 2, 0, 0]), (-12000, [1, 1, 1, 1]), (12000, [1, 1, 0, 1]), (-24000, [1, 1, 0, 0]), (6000, [1, 0, 1, 1]), (-6000, [1, 0, 0, 1]), (1321, [0, 0, 0, 0])]

def B_small : List (Nat × Nat) := [(0, 15), (0, 20), (0, 20), (0, 4)]

def T_small : Ten := Ten.polyT 20 B_small P_small

theorem c_small_L : Ten.chk 4 true 23 1 (Ten.splitL 0 T_small) = true := by decide +kernel

theorem c_small_RL : Ten.chk 4 true 22 2 (Ten.splitL 1 (Ten.splitR 0 T_small)) = true := by decide +kernel

theorem c_small_RR : Ten.chk 4 true 22 2 (Ten.splitR 1 (Ten.splitR 0 T_small)) = true := by decide +kernel

theorem c_small_R : Ten.chk 4 true 23 1 (Ten.splitR 0 T_small) = true :=
  chk_split 4 true 22 1 _ c_small_RL c_small_RR

theorem c_small : Ten.chk 4 true 24 0 T_small = true :=
  chk_split 4 true 23 0 _ c_small_L c_small_R

theorem cert_small : certify 20 B_small P_small true 24 = true :=
  certify_of (by decide) (by decide) (by decide) c_small

theorem box_small (s q t r : ℝ) (hs0 : (0:ℝ)/20 ≤ s) (hs1 : s ≤ (15:ℝ)/20) (hq0 : (0:ℝ)/20 ≤ q) (hq1 : q ≤ (20:ℝ)/20) (ht0 : (0:ℝ)/20 ≤ t) (ht1 : t ≤ (20:ℝ)/20) (hr0 : (0:ℝ)/20 ≤ r) (hr1 : r ≤ (4:ℝ)/20) :
    0 < LL - WW s q t r := by
  have hc := certify_sound 20 B_small P_small true 24 cert_small [s, q, t, r] (by
    simp only [inBox, B_small]; push_cast
    exact ⟨⟨hs0, hs1⟩, ⟨hq0, hq1⟩, ⟨ht0, ht1⟩, ⟨hr0, hr1⟩, trivial⟩)
  have he : evalPoly P_small [s, q, t, r] = 24000 * (LL - WW s q t r) := by
    simp only [evalPoly, monoEval, P_small]
    simp only [gg, cc, LL, UU, HH, II, hh, OO, WW]
    push_cast; ring
  simp only [Sgn, he] at hc
  simp only [ite_true] at hc
  linarith

def P_last : List (Int × List Nat) :=
  [(6000, [3, 2, 1]), (18000, [3, 2, 0]), (-24000, [3, 1, 2]), (12000, [3, 1, 1]), (-12000, [3, 1, 0]), (6000, [3, 0, 1]), (-6000, [3, 0, 0]), (-12000, [2, 2, 1]), (-36000, [2, 2, 0]), (24000, [2, 1, 2]), (24000, [2, 1, 0]), (-12000, [2, 0, 1]), (12000, [2, 0, 0]), (6000, [1, 2, 1]), (18000, [1, 2, 0]), (-12000, [1, 1, 1]), (-12000, [1, 1, 0]), (6000, [1, 0, 1]), (-6000, [1, 0, 0]), (1321, [0, 0, 0])]

def B_last : List (Nat × Nat) := [(0, 15), (0, 20), (0, 20)]

def T_last : Ten := Ten.polyT 20 B_last P_last

theorem c_last : Ten.chk 3 true 24 0 T_last = true := by decide +kernel

theorem cert_last : certify 20 B_last P_last true 24 = true :=
  certify_of (by decide) (by decide) (by decide) c_last

theorem box_last (s q t : ℝ) (hs0 : (0:ℝ)/20 ≤ s) (hs1 : s ≤ (15:ℝ)/20) (hq0 : (0:ℝ)/20 ≤ q) (hq1 : q ≤ (20:ℝ)/20) (ht0 : (0:ℝ)/20 ≤ t) (ht1 : t ≤ (20:ℝ)/20) :
    0 < LL - WW s q t 1 := by
  have hc := certify_sound 20 B_last P_last true 24 cert_last [s, q, t] (by
    simp only [inBox, B_last]; push_cast
    exact ⟨⟨hs0, hs1⟩, ⟨hq0, hq1⟩, ⟨ht0, ht1⟩, trivial⟩)
  have he : evalPoly P_last [s, q, t] = 24000 * (LL - WW s q t 1) := by
    simp only [evalPoly, monoEval, P_last]
    simp only [gg, cc, LL, UU, HH, II, hh, OO, WW]
    push_cast; ring
  simp only [Sgn, he] at hc
  simp only [ite_true] at hc
  linarith

def P_aux : List (Int × List Nat) :=
  [(-78, [3]), (134, [2]), (-34, [1]), (3, [0])]

def B_aux : List (Nat × Nat) := [(0, 20)]

def T_aux : Ten := Ten.polyT 20 B_aux P_aux

theorem c_aux : Ten.chk 1 false 24 0 T_aux = true := by decide +kernel

theorem cert_aux : certify 20 B_aux P_aux false 24 = true :=
  certify_of (by decide) (by decide) (by decide) c_aux

theorem box_aux (r : ℝ) (hr0 : (0:ℝ)/20 ≤ r) (hr1 : r ≤ (20:ℝ)/20) :
    0 ≤ 1/16 - (r*(1-r)^2/4 + gg*(1-r)^3) := by
  have hc := certify_sound 20 B_aux P_aux false 24 cert_aux [r] (by
    simp only [inBox, B_aux]; push_cast
    exact ⟨⟨hr0, hr1⟩, trivial⟩)
  have he : evalPoly P_aux [r] = 400 * (1/16 - (r*(1-r)^2/4 + gg*(1-r)^3)) := by
    simp only [evalPoly, monoEval, P_aux]
    simp only [gg, cc, LL, UU, HH, II, hh, OO, WW]
    push_cast; ring
  simp only [Sgn, he] at hc
  simp only [Bool.false_eq_true, ite_false] at hc
  linarith

def P_gH : List (Int × List Nat) :=
  [(-91150, [3]), (164100, [2]), (-54750, [1]), (5857, [0])]

def B_gH : List (Nat × Nat) := [(5, 20)]

def T_gH : Ten := Ten.polyT 20 B_gH P_gH

theorem c_gH : Ten.chk 1 false 24 0 T_gH = true := by decide +kernel

theorem cert_gH : certify 20 B_gH P_gH false 24 = true :=
  certify_of (by decide) (by decide) (by decide) c_gH

theorem box_gH (t : ℝ) (ht0 : (5:ℝ)/20 ≤ t) (ht1 : t ≤ (20:ℝ)/20) :
    0 ≤ gg - HH t := by
  have hc := certify_sound 20 B_gH P_gH false 24 cert_gH [t] (by
    simp only [inBox, B_gH]; push_cast
    exact ⟨⟨ht0, ht1⟩, trivial⟩)
  have he : evalPoly P_gH [t] = 437400 * (gg - HH t) := by
    simp only [evalPoly, monoEval, P_gH]
    simp only [gg, cc, LL, UU, HH, II, hh, OO, WW]
    push_cast; ring
  simp only [Sgn, he] at hc
  simp only [Bool.false_eq_true, ite_false] at hc
  linarith
end
end LiuMubayiNonjump
