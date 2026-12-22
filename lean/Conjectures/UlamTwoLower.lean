import Conjectures.UlamPairExample
import Conjectures.UlamTwoShape

namespace Ulam
open Finset Function Filter
open scoped Classical
noncomputable section

variable {V X Y I : Type} {a n k m : ℕ}

open Examples Real

theorem two_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      ∃ (m : ℕ) (H : Fin 2 → System (Fin n)), Inputs H m ∧ 0 < m ∧
        ∀ F, Piece H F → c * rate 2 n * F.card ≤ m := by
  refine ⟨1/20000,by norm_num,?_⟩
  filter_upwards [two_parameters] with n h
  obtain ⟨big,hl,t,z⟩ := h
  obtain ⟨a,b,ha,hb,l,s,w,room,r,cap⟩ := scales big t z
  have hn : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have pn : (0:ℝ) < n := by linarith
  have pl : 0 < log n := by linarith
  have ra : (1:ℝ) ≤ a := by exact_mod_cast ha
  have ht : 0 < (n-1).choose 2 := Nat.choose_pos (by omega)
  let u := ⌈1500*(a:ℝ)*log n⌉₊
  have hu : 0 < u := Nat.ceil_pos.mpr (by positivity)
  have ceil : 1500*(a:ℝ)*log n ≤ u := Nat.le_ceil _
  have sp : (n:ℝ)^(3*a) < exp u := by
    rw [← exp_log pn,← exp_nat_mul]
    apply exp_lt_exp.mpr
    push_cast
    linarith only [ceil,show 0 < (a:ℝ)*log n by positivity]
  have c : (a:ℝ)^3 ≤ (n:ℝ)*log n := (pow_le_pow_left₀ (by positivity) l 3).trans_eq
    (two_cube hn.le)
  have mean := two_mean (a := a) (b := b) pn (by positivity) (by positivity)
    (show (0:ℝ) < (n-1).choose 2 by exact_mod_cast ht) (by exact_mod_cast room) c
    (pairs_size (by omega))
  obtain ⟨H,f,d⟩ := two_finite (by omega) w room hu ht (many_pairs big room cap) sp
    (mean.trans ceil)
  refine ⟨b*a^3,H,f,by positivity,?_⟩
  intro F hf
  have v : (F.card:ℝ) ≤ 1500*a*log n + 1 :=
    (show (F.card:ℝ) ≤ u by exact_mod_cast d _ hf).trans
      (Nat.ceil_lt_add_one (by positivity)).le
  rw [Nat.cast_mul,Nat.cast_pow]
  exact transition_bound hn ra hl (by exact_mod_cast r) s (two_rate hn) v
end
end Ulam
