import Conjectures.CompoundTraceJSVBits

/-! A walk driven by a finite tape of proposal labels and independent
comparison words. The threshold is computed with two integer weights. -/

namespace CompoundTrace.RandomTape.JSV.Chain
open Finset

variable {Ω F : Type} {k s : ℕ}

def threshold (s a b : ℕ) : ℕ := (2^s * min a b)/(2*a)

def draw (flip : F → Ω → Ω) (w : Ω → ℕ) (x : Ω) (u : F × Fin (2^s)) : Ω :=
  let y := flip u.1 x
  if u.2.val < threshold s (w x) (w y) then y else x

def run (flip : F → Ω → Ω) (w : Ω → ℕ) :
    (t : ℕ) → Ω → (Fin t → F × Fin (2^s)) → Ω
  | 0, x, _ => x
  | t+1, x, v => run flip w t (draw flip w x (v 0)) (fun i => v i.succ)

def sample (flip : F → Ω → Ω) (w : Ω → ℕ) (e : Fin (2^k) ≃ F)
    (D B p : ℕ) (x : Ω) (bs : Bits (bits k D B p)) : Ω :=
  let t := steps (2^k) D B p
  run flip w t x (tape e (precision t p) t bs)

noncomputable section

variable [Fintype Ω] [Fintype F] [Nonempty F] {c : Chain Ω F}

def marks (c : Chain Ω F) (s : ℕ) (w : Ω → ℕ) (x : Ω) (j : F) :=
  threshold s (w x) (w (c.flip j x))

theorem accurate_marks (w : Ω → ℕ) (hw : ∀ x, 0 < w x)
    (law : ∀ x, c.μ x = (w x:ℝ)/(∑ y, (w y:ℝ))) (s : ℕ) :
    c.Accurate s (c.marks s w) := by
  intro x j
  have hx : 0 < (w x:ℝ) := by exact_mod_cast hw x
  let Z := ∑ y, (w y:ℝ)
  have hz : 0 < Z := hx.trans_le (single_le_sum (f:=fun y => (w y:ℝ))
    (fun _ _ => Nat.cast_nonneg _) (mem_univ x))
  have eq : c.acceptance x j =
      (min (w x) (w (c.flip j x)) : ℕ) / (2*(w x:ℝ)) := by
    rw [acceptance,law,law,min_div_div_right hz.le,Nat.cast_min]
    change (min (w x:ℝ) (w (c.flip j x):ℝ) / Z) / (2*((w x:ℝ)/Z)) = _
    field_simp
  rw [eq,← mul_div_assoc]
  let a := 2^s * min (w x) (w (c.flip j x))
  let b := 2*w x
  have hb : 0 < b := Nat.mul_pos (by decide) (hw x)
  constructor
  · rw [le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.div_mul_le_self a b
  rw [div_le_iff₀ (by positivity)]
  exact_mod_cast (Nat.lt_mul_div_succ a hb).le.trans_eq (Nat.mul_comm _ _)

variable {w : Ω → ℕ}

theorem Accurate.draw_mean (a : c.Accurate s (c.marks s w)) (g : Ω → ℝ) (x : Ω) :
    mean (fun u : F × Fin (2^s) => g (draw c.flip w x u)) = c.rounded s (c.marks s w) g x := by
  rw [mean_prod,mean,rounded]
  refine congrArg (· / (Fintype.card F:ℝ)) (sum_congr rfl fun j _ => ?_)
  have eq (i : Fin (2^s)) : g (draw c.flip w x (j,i)) =
      if i.val < c.marks s w x j then g (c.flip j x) else g x := by
    unfold draw marks
    simp [apply_ite g]
  simp only [eq]
  exact mean_coin s _ (a.le x j) _ _

theorem Accurate.run_mean (a : c.Accurate s (c.marks s w)) (g : Ω → ℝ) (t : ℕ) (x : Ω) :
    mean (fun v : Fin t → F × Fin (2^s) => g (run c.flip w t x v)) =
      c.approx s (c.marks s w) t g x := by
  induction t generalizing x with
  | zero => simp [mean,run,approx]
  | succ t ih =>
    let E := Fin.consEquiv (fun _ : Fin (t+1) => F × Fin (2^s))
    rw [← mean_reindex E (fun z => g (run c.flip w (t+1) x (E z))) _ (fun _ => rfl),
      mean_prod,approx]
    simp only [E,Fin.consEquiv_apply,run,Fin.cons_zero,Fin.cons_succ,ih]
    exact a.draw_mean _ _

end
end CompoundTrace.RandomTape.JSV.Chain
