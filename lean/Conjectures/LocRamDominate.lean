import Conjectures.LocRamProb

/-!
# Comparison with independent events

If each event `A e` is governed by its own block of bits and has conditional
probability at least `u` whatever the other bits are, then a decreasing function
of the events has at most the expectation it has for independent events of
probability `u`.
-/

namespace LocRam

open Finset

variable {K E : Type*} [Fintype K] [DecidableEq K] [Fintype E] [DecidableEq E] {p : K → ℝ}

omit [Fintype E] [DecidableEq E] in
theorem ex_ind (β : (K → Bool) → Bool) (g : Bool → ℝ) :
    ex p (fun x => g (β x)) =
      g false+(g true-g false)*ex p (fun x => if β x = true then 1 else 0) := by
  rw [← ex_mul_left, ← ex_const (p := p) (g false), ← ex_add, ex_const]
  congr 1; funext x
  cases β x <;> simp

omit [Fintype E] [DecidableEq E] in
theorem ex_bit (a : K) (g : Bool → ℝ) :
    ex p (fun x => g (x a)) = p a*g true+(1-p a)*g false := by
  have h := ex_cylinder (p := p) {a} fun _ => true
  simp only [mem_singleton, forall_eq, prod_singleton, ite_true] at h
  rw [ex_ind (fun x => x a), h]; ring

theorem dominate (h0 : ∀ k, 0 ≤ p k) (h1 : ∀ k, p k ≤ 1) {u : ℝ} (u0 : 0 ≤ u) (u1 : u ≤ 1)
    (B : E → Finset K) (A : E → (K → Bool) → Bool)
    (hA : ∀ e a, e ≠ a → ∀ x y, A e (mix (B a) x y) = A e y)
    (hu : ∀ e y, u ≤ ex p fun x => if A e (mix (B e) x y) = true then 1 else 0)
    {G : (E → Bool) → ℝ} (hG : Antitone G) :
    ex p (fun y => G fun e => A e y) ≤ ex (fun _ : E => u) G := by
  have key (S : Finset E) : ex p (fun y => ex (fun _ : E => u) fun z =>
      G fun e => if e ∈ S then A e y else z e) ≤ ex (fun _ : E => u) G := by
    induction S using Finset.induction_on with
    | empty => simp [ex_const]
    | insert a S ha ih =>
      refine le_trans ?_ ih
      rw [resample (B a)]
      refine ex_mono h0 h1 fun y => ?_
      let g (b : Bool) : ℝ := ex (fun _ : E => u) fun z =>
        G fun e => if e = a then b else if e ∈ S then A e y else z e
      have e1 (x : K → Bool) : (ex (fun _ : E => u) fun z =>
          G fun e => if e ∈ insert a S then A e (mix (B a) x y) else z e) =
          g (A a (mix (B a) x y)) := by
        change _ = ex (fun _ : E => u) _
        congr 1; funext z; congr 1; funext e
        by_cases h : e = a
        · subst h; simp
        · simp [h, hA e a h]
      have e2 : (ex (fun _ : E => u) fun z => G fun e => if e ∈ S then A e y else z e) =
          u*g true+(1-u)*g false := by
        rw [resample {a}]
        have e3 (z : E → Bool) : (ex (fun _ : E => u) fun x =>
            G fun e => if e ∈ S then A e y else mix {a} x z e) =
            u*(G fun e => if e = a then true else if e ∈ S then A e y else z e)+
            (1-u)*(G fun e => if e = a then false else if e ∈ S then A e y else z e) := by
          rw [← ex_bit (p := fun _ : E => u) a
            fun b => G fun e => if e = a then b else if e ∈ S then A e y else z e]
          congr 1; funext x; congr 1; funext e
          by_cases h : e = a
          · subst h; simp [ha, mix]
          · simp [h, mix]
        simp only [e3, ex_add, ex_mul_left]
        rfl
      simp only [e1, e2]
      rw [ex_ind (fun x => A a (mix (B a) x y)) g]
      have h2 : g true ≤ g false := ex_mono (fun _ => u0) (fun _ => u1) fun z => hG fun e => by
        by_cases h : e = a <;> simp [h]
      nlinarith [hu a y]
  have := key univ
  simpa [ex_const] using this

end LocRam
