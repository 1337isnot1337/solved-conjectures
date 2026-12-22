import Conjectures.UlamOddPolylog

namespace Ulam.Odd
open Finset Function Real Filter
open scoped Classical
noncomputable section

variable {n m d r q h : ℕ} {V : Type} {H : Fin 2 → System V} {A B F : System V}
open Duo

namespace Low
variable [DecidableEq V] {C T U : Finset V} {G M : System V} {p i j : ℕ} {u : Equiv.Perm V}

open Align
variable {t : ℝ} (s : Window d n t) {T : Finset (Fin n)}
include s

theorem Window.lowT (lim : T.card ≤ arity d * height n t) :
    (T.card:ℝ) ≤ (log n)^3*t := by
  have pl := s.pl
  have pt := s.positive
  have ge := one_le_mul_of_one_le_of_one_le s.pt s.ge
  have b : (height n t:ℝ) < t*log n+1 := Nat.ceil_lt_add_one (zero_le_one.trans ge)
  have cap : (height n t:ℝ) ≤ log n*(t*log n) := by nlinarith only [s.large,ge,b]
  calc
    _ ≤ (arity d:ℝ)*height n t := by exact_mod_cast lim
    _ ≤ log n*(log n*(t*log n)) := mul_le_mul s.ar cap (by positivity) s.pl.le
    _ = _ := by ring

theorem Window.lowSum (lim : T.card ≤ arity d * height n t) :
    (T.card:ℝ) + arity d * (petals d n:ℝ) ≤ (log n)^4*t := by
  have u := s.rate.trans ((pow_le_pow_right₀ s.ge
    (show 2*d+10 ≤ budget d+10 by have := bud d; omega)).trans s.wide)
  have cmp : t ≤ (log n)^3*t := le_mul_of_one_le_left s.positive.le (one_le_pow₀ s.ge)
  have p := s.positive
  have w := s.lowT lim
  have large := s.large
  nlinarith only [u,cmp,p,w,large]

theorem Window.rareBound (lim : T.card ≤ arity d * height n t) :
    16 * (rules (arity d) * (((d:ℝ)+1) * ((n:ℝ)^d *
    ((arity d:ℝ)*petals d n * ((T.card:ℝ)+arity d*(petals d n:ℝ))^d)))) ≤
    (n:ℝ)^d*t^(d+1) := by
  have l := s.pl
  have p := s.positive
  calc
    _ ≤ log n * (log n * (log n * ((n:ℝ)^d *
        ((log n)^(2*d+10) * ((log n)^4*t)^d)))) := by
      have x := s.lowSum lim
      have y := s.rate
      have j := s.large
      have a := s.rule
      have k := s.dim
      gcongr
    _ = (n:ℝ)^d * (t^d * (log n)^(6*d+13)) := by
      rw [mul_pow,← pow_mul]
      rw [pow_add (log n) (2*d) 10,pow_add (log n) (6*d) 13,pow_mul,pow_mul,pow_mul]
      ring
    _ ≤ _ := by
      rw [pow_succ t]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (pow_le_pow_right₀ s.ge (by have := bud d; omega)).trans s.wide

end Low

end
end Ulam.Odd
