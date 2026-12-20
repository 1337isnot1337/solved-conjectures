import Conjectures.UlamManyMean
import Conjectures.UlamManySample

namespace Ulam
open Finset Function Filter
open scoped Classical
noncomputable section

variable {V X Y I : Type} {a n k m : ℕ}

namespace Examples
open Real
variable {M u S L : ℕ}

theorem many_example (hk : 3 ≤ k) :
    ∀ᶠ n : ℕ in atTop, ∃ (a : ℕ) (H : Fin (k+1) → System (Fin n)),
      Inputs H (a^3) ∧ 0 < a ∧ threshold k n ≤ 2*a ∧
        ∀ F, Piece H F → (F.card:ℝ) ≤ factor k * a * log n + 1 := by
  filter_upwards [many_parameters hk] with n h
  obtain ⟨big,hl,a,ha,lo,hi,r⟩ := h
  have hn : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have pn : (0:ℝ) < n := by linarith
  have pl : 0 < log n := by linarith
  have ht : 0 < n.choose 3 := Nat.choose_pos (by omega)
  have pf : 0 < factor k := by unfold factor; positivity
  let u := ⌈factor k * a * log n⌉₊
  have hu : 0 < u := Nat.ceil_pos.mpr (by positivity)
  have ceil : factor k * a * log n ≤ u := Nat.le_ceil _
  obtain ⟨S,B,s,tr,c,supp⟩ := small_host (show 3*a ≤ n by omega)
  have sp : (n:ℝ)^(S.card*k) < exp u := by
    rw [s,← exp_log pn,← exp_nat_mul]
    apply exp_lt_exp.mpr
    push_cast
    have f : 3*(k:ℝ) < factor k := by
      unfold factor
      linarith only [show 0 ≤ (96:ℝ)^k by positivity,Nat.cast_nonneg (α := ℝ) k]
    linarith only [ceil, mul_lt_mul_of_pos_right f (show 0 < (a:ℝ)*log n by positivity)]
  have mean := many_mean hn (Nat.cast_nonneg a) (show (0:ℝ) < n.choose 3 by exact_mod_cast ht)
    lo (triples_size (by omega))
  obtain ⟨H,f,d⟩ := many_sample S B tr c supp (by omega : 0 < k) hu ht (many_room big r) sp
    (by simpa only [Nat.cast_pow] using mean.trans ceil)
  refine ⟨a,H,f,ha,hi,?_⟩
  intro F hf
  exact (show (F.card:ℝ) ≤ u by exact_mod_cast d _ hf).trans
    (Nat.ceil_lt_add_one (by positivity)).le

end Examples
end
end Ulam
