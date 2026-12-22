import Conjectures.CompoundTraceJSVDraw

/-! Finite fair-bit sampling from the Metropolis chain. The normalizing
sum of the weights occurs in the hypothesis, never in the sampler. -/

namespace CompoundTrace.RandomTape.JSV.Chain
open Finset
open scoped Classical
noncomputable section

variable {Ω F : Type} [Fintype Ω] [Fintype F] [Nonempty F]
    {c : Chain Ω F} {k D : ℕ}

theorem Poincare.sample_test (h : c.Poincare D) (hd : 1 ≤ D)
    (w : Ω → ℕ) (hw : ∀ x, 0 < w x)
    (law : ∀ x, c.μ x = (w x:ℝ)/(∑ y, (w y:ℝ))) (e : Fin (2^k) ≃ F) {x : Ω} {B : ℕ}
    (hx : 1/(2:ℝ)^B ≤ c.μ x) (p : ℕ) (g : Ω → ℝ) (hg : ∀ y, 0 ≤ g y ∧ g y ≤ 1) :
    |mean (fun bs => g (sample c.flip w e D B p x bs)) - c.average g| ≤ 1/(2:ℝ)^p := by
  let t := steps (2^k) D B p
  let s := precision t p
  have a := accurate_marks w hw law s
  have eq := mean_reindex (tape e s t)
    (fun bs => g (sample c.flip w e D B p x bs))
    (fun v => g (run c.flip w t x v)) (fun _ => rfl)
  erw [eq,a.run_mean]
  have card : Fintype.card F = 2^k := (Fintype.card_congr e.symm).trans (Fintype.card_fin _)
  have b := h.rounded_mix (m:=c.marks s w) hd hg hx p
  rw [card] at b
  exact b a

theorem Poincare.sample_event (h : c.Poincare D) (hd : 1 ≤ D)
    (w : Ω → ℕ) (hw : ∀ x, 0 < w x)
    (law : ∀ x, c.μ x = (w x:ℝ)/(∑ y, (w y:ℝ))) (e : Fin (2^k) ≃ F) {x : Ω} {B : ℕ}
    (hx : 1/(2:ℝ)^B ≤ c.μ x) (p : ℕ) (A : Ω → Prop) :
    |chance fair (fun bs => A (sample c.flip w e D B p x bs)) - chance c.μ A| ≤
      1/(2:ℝ)^p := by
  have le := h.sample_test hd w hw law e hx p (fun y => if A y then 1 else 0)
    (by intro y; split <;> norm_num)
  simpa only [mean_fair,average,mul_ite,mul_one,mul_zero,chance] using le

theorem bits_bound (k D B p : ℕ) :
    let t := 2*D*2^k*(B+2*(p+1))
    bits k D B p ≤ t*(k+(p+1+t)) :=
  Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.add_le_add_left
    (Nat.size_le.mpr Nat.lt_two_pow_self) _) _)

end
end CompoundTrace.RandomTape.JSV.Chain
