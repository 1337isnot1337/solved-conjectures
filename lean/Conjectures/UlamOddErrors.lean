import Conjectures.UlamOddShortfall
import Conjectures.UlamOddFew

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

theorem Window.tallBound (lim : T.card ≤ arity d * height n t) :
    16 * ((T.card:ℝ)^(d+2)*(n:ℝ)^(d-1)) ≤ (n:ℝ)^d*t^(d+1) := by
  have l := s.pl
  have p := s.positive
  have hd := s.hd
  have small : (log n)^(3*(d+2)+1)*t ≤ (n:ℝ) := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ s.ge
      (show 3*(d+2)+1 ≤ 2*budget d+10 by have := bud d; omega)) p.le).trans s.short.le
  calc
    _ ≤ log n * (((log n)^3*t)^(d+2)*(n:ℝ)^(d-1)) := by
      have e := s.lowT lim
      have g := s.large
      gcongr
    _ = (log n)^(3*(d+2)+1)*t * ((n:ℝ)^(d-1)*t^(d+1)) := by
      rw [mul_pow,← pow_mul,pow_succ (log n),pow_succ t (d+1)]
      ring
    _ ≤ (n:ℝ)*((n:ℝ)^(d-1)*t^(d+1)) :=
      mul_le_mul_of_nonneg_right small (by positivity)
    _ = _ := by rw [← mul_assoc,← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ d)]

theorem Window.trimBound (lim : T.card ≤ arity d * height n t) :
    16 * ((T.card:ℝ)^(d+1)*((n:ℝ)^d / (log n)^(budget d))) ≤
      (n:ℝ)^d*t^(d+1) := by
  have l := s.pl
  have p := s.positive
  have b : (log n)^(3*(d+1)+1) ≤ (log n)^(budget d) :=
    pow_le_pow_right₀ s.ge (by have := bud d; omega)
  rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ (by positivity)]
  calc
    _ ≤ log n * (((log n)^3*t)^(d+1)*(n:ℝ)^d) := by
      have k := s.lowT lim
      have o := s.large
      gcongr
    _ = (n:ℝ)^d * t^(d+1) * (log n)^(3*(d+1)+1) := by
      rw [mul_pow,← pow_mul,pow_succ (log n)]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left b (by positivity)

def floorSize (d n : ℕ) : ℝ := (n:ℝ)^d / (log n)^(budget d)

theorem Window.coresLarge {A B : System (Fin n)} (b : Uniform (arity d) B)
    (stop : Stop (arity d) (petals d n) A B T)
    (av : Available A d (petals d n)) (lim : T.card ≤ arity d * height n t)
    (half : (n:ℝ)^d*t^(d+1) ≤ 2*B.card) :
    t^(d+1) ≤ 4*(cores B T d (floorSize d n)).card := by
  have l := s.pl
  have p := s.positive
  have hn := s.pn
  have a := mass b stop av (z := floorSize d n) (by unfold floorSize; positivity)
  have j := s.rareBound lim
  have k := s.tallBound lim
  have g := s.trimBound lim
  apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ)^d by positivity)
  unfold floorSize at *
  linarith only [a,j,k,g,half,show 0 ≤ (n:ℝ)^d*t^(d+1) by positivity]

end Low

end
end Ulam.Odd
